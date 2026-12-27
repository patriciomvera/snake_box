import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34159 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 900827138327379996) (lf 1071965570885075014) (lf 548875)) (node (lf 3154436111) (lf 6420223625954293252120) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 127550328455201) (lf 51132995625029) (lf 51132995625029)) (node (lf 3211535) (lf 891820483057057812) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980976582794) (lf 837764099630121004) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65425170161703) (lf 6862945487022662680606) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087583) (lf 891787497707962376) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 1098960780235522070) (lf 3195187) (lf 3195187))) (node (node (lf 118209782161559) (lf 963877534855512118) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 140203907735727) (lf 76969169682444) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211625) (lf 134148203528228) (lf 3211625) (lf 3211625))) (node (node (lf 86441664369572614550798350) (lf 1144046257687216240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 8043744286519220420662) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13946297033705294348346) (lf 1071934784022134798) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 918823943845543952) (lf 115456640434214) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 22541666230281) (lf 783715955963707422) (lf 137455329034356) (lf 22541666230281)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 7583703087) (lf 7583703087)) (node (lf 52232641470535) (lf 16778215457) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293463) (lf 15570108436) (lf 3293463) (lf 3293463))) (node (node (lf 96216999387275) (lf 819750800632234030) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639541) (lf 7527109338470707314718) (lf 8120639541) (lf 8120639541)) (node (lf 1990851) (lf 891787497708077064) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 115458787917846) (lf 3522881) (lf 3522881))) (node (node (lf 10268893321) (lf 1135009371618508858) (lf 10268893321) (lf 10268893321)) (node (lf 12819325103) (lf 7896125292435443646508) (lf 12819325103) (lf 12819325103)) (node (lf 132507124957360) (lf 891789699952721932) (lf 132507124957360) (lf 132507124957360)) (node (lf 3211639) (lf 945864778902454308) (lf 3211639) (lf 3211639))) (node (node (lf 160532187643941) (lf 5829873768000938803216) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147973) (lf 630578723279699976) (lf 128106595147973) (lf 128106595147973)) (node (lf 14020102025499227619388) (lf 1044913186795225102) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 774708756306296856) (lf 13288128562) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 900812294652559497) (lf 981874339568369694) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 7527172385566955733016) (lf 16174686353) (lf 16174686353)) (node (lf 1761433) (lf 639585917232857096) (lf 1761433) (lf 1761433)) (node (lf 3359007) (lf 1126034055449444372) (lf 3359007) (lf 3359007))) (node (node (lf 82209907429036952849055752) (lf 1135014320159031342) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124083) (lf 9371756729744811786280) (lf 4094124083) (lf 4094124083)) (node (lf 136355549880520) (lf 130851011411976) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490125) (lf 9224470997635414523926) (lf 3490125) (lf 3490125))) (node (node (lf 87421711769739) (lf 954875282128011340) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564861) (lf 7822320302841473335342) (lf 1564861) (lf 1564861)) (node (lf 139104933028021) (lf 1044913185855012878) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375485) (lf 1099009158747635748) (lf 3375485) (lf 3375485))) (node (node (lf 128105521160329) (lf 6715389541134645952528) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 9529729038) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204578824383) (lf 945840589646282772) (lf 140204578824383) (lf 140204578824383)) (node (lf 900827138058944536) (lf 1099005860212703282) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 42334217707533) (lf 900827139132686376) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 9150296715071022415900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 137453652033690) (lf 1125974681820758024) (lf 137453652033690) (lf 137453652033690)) (node (lf 3309863) (lf 82471291224086) (lf 3309863) (lf 3309863))) (node (node (lf 46732801187861) (lf 963869282075697204) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 9371864816135868874792) (lf 4094124077) (lf 4094124077)) (node (lf 16980222125) (lf 76968230027276) (lf 16980222125) (lf 16980222125)) (node (lf 3539291) (lf 115459056353306) (lf 3539291) (lf 3539291))) (node (node (lf 15944730714125) (lf 1080980469741125716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459208065542299714) (lf 9371900851529957670964) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 66528440393833) (lf 9224065669270903930894) (lf 66528440393833) (lf 66528440393833)) (node (lf 684626312694005776) (lf 1044942872669356070) (lf 684626312694005776) (lf 684626312694005776))) (node (node (lf 1342130966965370924) (lf 7379400274593406222360) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7583965257) (lf 82472030093334) (lf 7583965257) (lf 7583965257)) (node (lf 3285391) (lf 311316) (lf 3285391) (lf 3285391)) (node (lf 1135014318682636312) (lf 13154304068) (lf 1135014318682636312) (lf 1135014318682636312))))) (node (node (node (node (lf 1335429) (lf 954852741669879836) (lf 130855977467986) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 7527028270378879615000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 7919255585) (lf 64327135158293) (lf 64327135158293)) (node (lf 3375377) (lf 1071964470836232212) (lf 3375377) (lf 3375377))) (node (node (lf 25840603766799) (lf 918841537910636588) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 7527046288075924013086) (lf 104465954168982) (lf 104465954168982)) (node (lf 8523604047) (lf 1098953083654012936) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 107762206408726) (lf 3326259) (lf 3326259))) (node (node (lf 963857191877664914) (lf 1116992771199623222) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 1144046262788374702) (lf 76969169698828) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244399) (lf 108856349179940) (lf 3244399) (lf 3244399))) (node (node (lf 105014032031887) (lf 1144052854756982908) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 139105067229403) (lf 8560172033800502018062) (lf 139105067229403) (lf 139105067229403)) (node (lf 963859940119330832) (lf 1099009158747635750) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 1188989886728896521) (lf 810734798842003486) (lf 1044950570190569554) (lf 1188989886728896521)) (node (lf 3288670225) (lf 7822230218754297856024) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907527) (lf 134148338384929) (lf 65427317907527) (lf 65427317907527)) (node (lf 3424537) (lf 16778215444) (lf 3424537) (lf 3424537))) (node (node (lf 113811198713999) (lf 927837191689322542) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 7379472340983537303592) (lf 12416639157) (lf 12416639157)) (node (lf 1908841) (lf 1098953083654127624) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 10067296278) (lf 3293509) (lf 3293509))) (node (node (lf 1269787) (lf 927851485340483656) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 8043735273822407524396) (lf 12819292319) (lf 12819292319)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157)) (node (lf 3342711) (lf 1126008766681628708) (lf 3342711) (lf 3342711))) (node (node (lf 161631833489447) (lf 6641539514444890226704) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 9127862280) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980599029) (lf 82465788182548) (lf 16980599029) (lf 16980599029)) (node (lf 783709902542848024) (lf 1098987168514752562) (lf 783709902542848024) (lf 783709902542848024)))) (node (node (node (lf 106507) (lf 1144003926154002462) (lf 106507) (lf 106507)) (node (lf 168229171789875) (lf 9371846792941266337816) (lf 168229171789875) (lf 168229171789875)) (node (lf 2040009) (lf 7748272096877392019464) (lf 2040009) (lf 2040009)) (node (lf 3490079) (lf 84672461881366) (lf 3490079) (lf 3490079))) (node (node (lf 97316510998665) (lf 837768497676632116) (lf 97316510998665) (lf 97316510998665)) (node (lf 8254873651) (lf 7822239234749645635624) (lf 8254873651) (lf 8254873651)) (node (lf 1117024664621220008) (lf 8560235080896750436360) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490127) (lf 84665751093274) (lf 3490127) (lf 3490127))) (node (node (lf 120407060603027) (lf 954876381639639118) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548465) (lf 7527091336166825705524) (lf 1548465) (lf 1548465)) (node (lf 1135043461982863540) (lf 675618011847245838) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3506557) (lf 1126034055449444388) (lf 3506557) (lf 3506557))) (node (node (lf 127555698237576) (lf 6715425569931664982032) (lf 127555698237576) (lf 127555698237576)) (node (lf 15973605574) (lf 1098956383061966862) (lf 15973605574) (lf 15973605574)) (node (lf 17114710206) (lf 3355738132) (lf 17114710206) (lf 17114710206)) (node (lf 954852741401444376) (lf 1126030756914511922) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 86321394720907) (lf 954855490918711336) (lf 86321394720907) (lf 86321394720907)) (node (lf 134153036562613) (lf 7527046286976412385308) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869901) (lf 7231799291609604079624) (lf 6241869901) (lf 6241869901)) (node (lf 3506473) (lf 945838390623125526) (lf 3506473) (lf 3506473))) (node (node (lf 30238650343447) (lf 1116991674574110772) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 8043744278822639026216) (lf 4094074909) (lf 4094074909)) (node (lf 138554170245292) (lf 891789696731086860) (lf 138554170245292) (lf 138554170245292)) (node (lf 3440993) (lf 9002956948562189631514) (lf 3440993) (lf 3440993))) (node (node (lf 85837127663781805736280076) (lf 1144030864524427348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 7379535399074901999670) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712114409) (lf 9529753614) (lf 16712114409) (lf 16712114409)) (node (lf 878288798419763216) (lf 13288128550) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 3355738145) (lf 50033618231379) (lf 50033618231379)) (node (lf 3350935) (lf 134148203528212) (lf 3350935) (lf 3350935)) (node (lf 711654507528044572) (lf 1071964471373447236) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 1597579) (lf 1116982328255512604) (lf 130857453863016) (lf 1597579)) (node (lf 130854635831471) (lf 6641602569237720039448) (lf 130854635831471) (lf 130854635831471)) (node (lf 12544308438262509879316) (lf 1098986069003108385) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3490065) (lf 13288128532) (lf 3490065) (lf 3490065))) (node (node (lf 43432789794827) (lf 963864889196724268) (lf 43432789794827) (lf 43432789794827)) (node (lf 12752183446) (lf 6641611579735509680158) (lf 12752183446) (lf 12752183446)) (node (lf 778273) (lf 882780298319020040) (lf 778273) (lf 778273)) (node (lf 3424567) (lf 882787998256103446) (lf 3424567) (lf 3424567))) (node (node (lf 1253401) (lf 900822190994817082) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 7527109346167288709164) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161132323209264) (lf 882782497342373900) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3457393) (lf 134148203626532) (lf 3457393) (lf 3457393))) (node (node (lf 104464276209806) (lf 6346364587667236257808) (lf 104464276209806) (lf 104464276209806)) (node (lf 44535120453641) (lf 8043744288718243676218) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372081034555501134042) (lf 115458251046926) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 702645109250031640) (lf 1126034055449444390) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 110510650499205) (lf 878304192522305566) (lf 9003083092232709718120) (lf 110510650499205)) (node (lf 11879702697) (lf 7379517368183718068248) (lf 11879702697) (lf 11879702697)) (node (lf 14430134471) (lf 630578717978099720) (lf 14430134471) (lf 14430134471)) (node (lf 3195163) (lf 1126015363751493652) (lf 3195163) (lf 3195163))) (node (node (lf 927828394321764490) (lf 963865988708352046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 12416622761) (lf 12416622761)) (node (lf 66527500509225) (lf 8560172030501967134728) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260743) (lf 945838393039405078) (lf 3260743) (lf 3260743))) (node (node (lf 32437673615371) (lf 963880284506996808) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 68727329169461) (lf 1098955282812141580) (lf 68727329169461) (lf 68727329169461)) (node (lf 3449251) (lf 16375513124) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012041) (lf 891789696731193356) (lf 15638012041) (lf 15638012041)) (node (lf 139105000128700) (lf 891795194289242132) (lf 139105000128700) (lf 139105000128700)) (node (lf 878300893584719896) (lf 15570108466) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 9597722763) (lf 810740302842593320) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 6198817663272125448220) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 74769340989448) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 82465922514966) (lf 3227941) (lf 3227941))) (node (node (lf 96766755176584) (lf 918833290969448500) (lf 96766755176584) (lf 96766755176584)) (node (lf 138001394393243) (lf 7822320299542938452008) (lf 138001394393243) (lf 138001394393243)) (node (lf 1007723) (lf 1044909888260341768) (lf 1007723) (lf 1007723)) (node (lf 3277139) (lf 1125984577425555482) (lf 3277139) (lf 3277139))) (node (node (lf 102815008776331) (lf 1117005968225271886) (lf 102815008776331) (lf 102815008776331)) (node (lf 565315) (lf 7896044232040197341236) (lf 565315) (lf 565315)) (node (lf 69827109511223) (lf 7305586271203111387150) (lf 69827109511223) (lf 69827109511223)) (node (lf 3441023) (lf 409638) (lf 3441023) (lf 3441023))) (node (node (lf 3959791627) (lf 7896107262643771342864) (lf 3959791627) (lf 3959791627)) (node (lf 130855776862350) (lf 127550328414228) (lf 130855776862350) (lf 130855776862350)) (node (lf 1056881) (lf 115454224138260) (lf 1056881) (lf 1056881)) (node (lf 981874339165716504) (lf 108864805060676) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 95118293082253) (lf 981877088682983464) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796967) (lf 7822320292945868685340) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 8559964864919107715080) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 82471291240470) (lf 3244331) (lf 3244331))) (node (node (lf 1252030385236410391) (lf 1144013269854871604) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107741) (lf 7379481350381815316524) (lf 8389107741) (lf 8389107741)) (node (lf 69826572574799) (lf 76973732954124) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 1125984577426210842) (lf 3539297) (lf 3539297))) (node (node (lf 10537353356) (lf 1117010366271782998) (lf 10537353356) (lf 10537353356)) (node (lf 918844288368394372) (lf 8043618185729653817398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056315) (lf 882783596853903374) (lf 2056315) (lf 2056315)) (node (lf 783715955024183312) (lf 1126008766681628710) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 33538124849165) (lf 6862900447727854010392) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 115454224138273) (lf 120410953392339) (lf 120410953392339)) (node (lf 3547567) (lf 108856349179924) (lf 3547567) (lf 3547567)) (node (lf 774708756574732316) (lf 130855172161606) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 9463472261) (lf 756694358199435294) (lf 134156391448686) (lf 9463472261)) (node (lf 1450033) (lf 7895981166252251250712) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 1044943972181000225) (lf 134704470319301) (lf 134704470319301)) (node (lf 3293461) (lf 1098987168514752532) (lf 3293461) (lf 3293461))) (node (node (lf 9961593097067841052682) (lf 1116987276527599660) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655833) (lf 7822203200455068467230) (lf 3825655833) (lf 3825655833)) (node (lf 876611) (lf 1071931485487153160) (lf 876611) (lf 876611)) (node (lf 3408193) (lf 8560181045397803286550) (lf 3408193) (lf 3408193))) (node (node (lf 10330428900450345598996) (lf 963872585778118714) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 16175194345) (lf 107761535320076) (lf 16175194345) (lf 16175194345)) (node (lf 3178869) (lf 945863679390810148) (lf 3178869) (lf 3178869))) (node (node (lf 270361) (lf 6862873421732043227152) (lf 270361) (lf 270361)) (node (lf 12101532530700077023300) (lf 7896161336625625464904) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9372076526007534436538) (lf 9530425358) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 878288798956634136) (lf 945863679390810162) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 756688309946753156) (lf 954852741804097566) (lf 1126030756914577518) (lf 756688309946753156)) (node (lf 11879686289) (lf 8043600154838469885976) (lf 11879686289) (lf 11879686289)) (node (lf 118211594469526) (lf 5534662808028219293704) (lf 118211594469526) (lf 118211594469526)) (node (lf 3391773) (lf 1099009158747635732) (lf 3391773) (lf 3391773))) (node (node (lf 82208726765350394861289480) (lf 1080959579020197934) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 7527082322370501181480) (lf 16711622825) (lf 16711622825)) (node (lf 1621361843598065704) (lf 8560181037701221892104) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490121) (lf 9003083047152732979222) (lf 3490121) (lf 3490121))) (node (node (lf 10404224882845128286218) (lf 1117002669690388552) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 466977) (lf 7600869301964008489006) (lf 466977) (lf 466977)) (node (lf 1675407238955171892) (lf 78068681179150) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3187075) (lf 115456640434212) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 7379454313390888255504) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493409292) (lf 78073982910478) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 115457138711704186634747966) (lf 1098960780235292692) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (node (lf 837759151089598488) (lf 16778215474) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 42332338626571) (lf 878301994170105896) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412517) (lf 7379409283991684235292) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844770185242) (lf 9126969352) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162407) (lf 945838390623109142) (lf 3162407) (lf 3162407))) (node (node (lf 115459056910483) (lf 954862087988478004) (lf 115459056910483) (lf 115459056910483)) (node (lf 137451571470490) (lf 7600977385056530694184) (lf 137451571470490) (lf 137451571470490)) (node (lf 16980517099) (lf 7231763265011608305676) (lf 16980517099) (lf 16980517099)) (node (lf 3424597) (lf 107762474844186) (lf 3424597) (lf 3424597))) (node (node (lf 8043492070650799079562) (lf 963886879429279828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 1684415537923153974) (lf 693632410356760590) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 95668450910254) (lf 134148203626534) (lf 95668450910254) (lf 95668450910254))) (node (node (lf 7181131823) (lf 6346382606463792283672) (lf 7181131823) (lf 7181131823)) (node (lf 5436465169) (lf 82465788272662) (lf 5436465169) (lf 5436465169)) (node (lf 3219847) (lf 137447141048340) (lf 3219847) (lf 3219847)) (node (lf 1116982327987077144) (lf 115461874925636) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 112711552966797) (lf 1144006675268616232) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 8043735265026314502172) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 8559982879317617229832) (lf 8389369885) (lf 8389369885)) (node (lf 3359023) (lf 10066739222) (lf 3359023) (lf 3359023))) (node (node (lf 1252047979033116695) (lf 918834390481076278) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091067) (lf 7379508371979579588652) (lf 16980091067) (lf 16980091067)) (node (lf 69826438094895) (lf 7748308127873434304524) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260771) (lf 311332) (lf 3260771) (lf 3260771))) (node (node (lf 1302559) (lf 1144031964036055126) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 9371846809433940754486) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727731871803) (lf 1098956382188912654) (lf 68727731871803) (lf 68727731871803)) (node (lf 819744752043212816) (lf 16375513126) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 1433647) (lf 7822131139562495524888) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 3355754529) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3326217) (lf 130849266090004) (lf 3326217) (lf 3326217)) (node (lf 810733699330375708) (lf 8560235114981610897478) (lf 810733699330375708) (lf 810733699330375708)))))) (node (node (node (node (node (lf 17314627594) (lf 918823944650850332) (lf 1098987168649347142) (lf 17314627594)) (node (lf 7449468967) (lf 6641584554839210524696) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 108856349179937) (lf 51132995624981) (lf 51132995624981)) (node (lf 3244303) (lf 13153894420) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980775231620) (lf 900814494413422636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 8043537107742221467678) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 9127100424) (lf 6376054863) (lf 6376054863)) (node (lf 3227955) (lf 82471291338774) (lf 3227955) (lf 3227955))) (node (node (lf 100615985488019) (lf 981884785264377910) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 132507191861423) (lf 9395535884) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309929) (lf 7919157284) (lf 3309929) (lf 3309929))) (node (node (lf 86441664369572614550765582) (lf 1135043456478969976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 9371909859828724056118) (lf 113263121064130) (lf 113263121064130)) (node (lf 140204713140467) (lf 1098956382189010958) (lf 140204713140467) (lf 140204713140467)) (node (lf 927831143100301328) (lf 1126015363751493670) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 40133852274697) (lf 783713201077731358) (lf 16778215542) (lf 40133852274697)) (node (lf 3288703017) (lf 6862999526919656341528) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 16778272890) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326231) (lf 15972810772) (lf 3326231) (lf 3326231))) (node (node (lf 113809185431691) (lf 837765199141748782) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825541145) (lf 7822257243650597011486) (lf 3825541145) (lf 3825541145)) (node (lf 1990819) (lf 9127215112) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 127553416003606) (lf 3547567) (lf 3547567))) (node (node (lf 12416393367) (lf 1144016570873266234) (lf 12416393367) (lf 12416393367)) (node (lf 12819325087) (lf 8043699245025388494892) (lf 12819325087) (lf 12819325087)) (node (lf 16846332147) (lf 9224263826554996965388) (lf 16846332147) (lf 16846332147)) (node (lf 3252619) (lf 1044943972181000228) (lf 3252619) (lf 3252619))) (node (node (lf 160532187676709) (lf 6198817656675055681552) (lf 160532187676709) (lf 160532187676709)) (node (lf 110514274869385) (lf 74769341095944) (lf 110514274869385) (lf 110514274869385)) (node (lf 114852675792889672658288700) (lf 9003083042754686468110) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 774702703288090648) (lf 945864778902454322) (lf 774702703288090648) (lf 774702703288090648)))) (node (node (node (lf 1138699) (lf 1116982328389730334) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 7822320290746845429784) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745097) (lf 7231763262812585050120) (lf 1745097) (lf 1745097)) (node (lf 3408159) (lf 693636808403271702) (lf 3408159) (lf 3408159))) (node (node (lf 79724190736521) (lf 1144009973803499566) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254890043) (lf 6863008542915004121128) (lf 8254890043) (lf 8254890043)) (node (lf 136355549880488) (lf 134149546344456) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359055) (lf 1125982378402955286) (lf 3359055) (lf 3359055))) (node (node (lf 102815008792731) (lf 954875284275494988) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9371846805035894243374) (lf 1564857) (lf 1564857)) (node (lf 136905641074869) (lf 1071934784021889038) (lf 136905641074869) (lf 136905641074869)) (node (lf 3391869) (lf 130849803452452) (lf 3391869) (lf 3391869))) (node (node (lf 101166882300040) (lf 7379472327789397770256) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322920488879407095822) (lf 9530515470) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 17114808558) (lf 1098962979258581012) (lf 17114808558) (lf 17114808558)) (node (lf 918823944382414872) (lf 127551268519986) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 42334217805837) (lf 918826693899681832) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 9371657643955939688476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16779010202) (lf 675614713312362504) (lf 16779010202) (lf 16779010202)) (node (lf 3326247) (lf 82466727837718) (lf 3326247) (lf 3326247))) (node (node (lf 1243039680132481045) (lf 963877534721294388) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124061) (lf 7896161319033439420456) (lf 4094124061) (lf 4094124061)) (node (lf 138554573144268) (lf 76968364245004) (lf 138554573144268) (lf 138554573144268)) (node (lf 3318163) (lf 127553684439066) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 1117009266760155220) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463588810818) (lf 8043744285419708792884) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 13872528070710259515448) (lf 78067876003854) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 878285499884830736) (lf 1071964470836232230) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1342130966160048138) (lf 7600761203478323494936) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436416017) (lf 84664811528218) (lf 5436416017) (lf 5436416017)) (node (lf 3293443) (lf 115454224154644) (lf 3293443) (lf 3293443)) (node (lf 1144003925751349272) (lf 137452107808836) (lf 1144003925751349272) (lf 1144003925751349272))))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 134154512400466) (lf 1597573)) (node (lf 131403519221903) (lf 7822176175558769311768) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045589) (lf 891820483057057825) (lf 64327672045589) (lf 64327672045589)) (node (lf 3408145) (lf 1098986069003108372) (lf 3408145) (lf 3408145))) (node (node (lf 43432789811215) (lf 927836092177694764) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752191671) (lf 7822194193255813709854) (lf 12752191671) (lf 12752191671)) (node (lf 6375989279) (lf 74774709829640) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 7748515298953851863062) (lf 3391797) (lf 3391797))) (node (node (lf 963870386017198226) (lf 1135007172595253302) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341815) (lf 8043600165833586163756) (lf 4228341815) (lf 4228341815)) (node (lf 1080995317913600174) (lf 882782497342275596) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3285391) (lf 409636) (lf 3285391) (lf 3285391))) (node (node (lf 105014031999119) (lf 5756068777307456864272) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535120453701) (lf 7896125300132025040954) (lf 44535120453701) (lf 44535120453701)) (node (lf 139105067229371) (lf 8781532962685419290638) (lf 139105067229371) (lf 139105067229371)) (node (lf 963877532305375248) (lf 130849803452454) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1188989886728962057) (lf 819744752982736926) (lf 1071972167954841682) (lf 1188989886728962057)) (node (lf 7583703081) (lf 7896017195049270280216) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 630578715964833800) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473689) (lf 1071972167417741332) (lf 3473689) (lf 3473689))) (node (node (lf 96217938911371) (lf 927848737299611694) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639145) (lf 7822194198753371848744) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642313) (lf 74774709944328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 137449020801046) (lf 3342661) (lf 3342661))) (node (node (lf 32437673631771) (lf 954873083104755784) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 9298113870836938735660) (lf 17114325175) (lf 17114325175)) (node (lf 68727597867093) (lf 9396207628) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375481) (lf 14093533220) (lf 3375481) (lf 3375481))) (node (node (lf 161631833538599) (lf 6862900443329807499280) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638012101) (lf 1044909887320236040) (lf 15638012101) (lf 15638012101)) (node (lf 139105067245757) (lf 82465922400276) (lf 139105067245757) (lf 139105067245757)) (node (lf 878297595049787416) (lf 108859570569266) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 1812062219) (lf 774711505823563816) (lf 1812062219) (lf 1812062219)) (node (lf 168229171806259) (lf 9371864807339775852568) (lf 168229171806259) (lf 168229171806259)) (node (lf 1646745) (lf 8559928836122088685576) (lf 1646745) (lf 1646745)) (node (lf 3522847) (lf 8781343815899115896854) (lf 3522847) (lf 3522847))) (node (node (lf 79724123619464) (lf 900818892459933748) (lf 79724123619464) (lf 79724123619464)) (node (lf 67623924949019) (lf 7896026211044618059816) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925227) (lf 945830696458010632) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 882790193923670042) (lf 3539279) (lf 3539279))) (node (node (lf 102814874558603) (lf 963883580894396494) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515697) (lf 7822239241346715402292) (lf 1515697) (lf 1515697)) (node (lf 1117027414004367540) (lf 675618011981463566) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3539325) (lf 137447141720100) (lf 3539325) (lf 3539325))) (node (node (lf 3959808045) (lf 7379508356586416799760) (lf 3959808045) (lf 3959808045)) (node (lf 13893157006) (lf 2416189460) (lf 13893157006) (lf 13893157006)) (node (lf 1056895) (lf 107756703219732) (lf 1056895) (lf 1056895)) (node (lf 954846689523949592) (lf 134148338384946) (lf 954846689523949592) (lf 954846689523949592)))) (node (node (node (lf 95117487743115) (lf 954870334661230632) (lf 95117487743115) (lf 95117487743115)) (node (lf 16376070325) (lf 7822194192156302082076) (lf 16376070325) (lf 16376070325)) (node (lf 8389369947) (lf 7305586267904576503816) (lf 8389369947) (lf 8389369947)) (node (lf 3522857) (lf 1044917583901671446) (lf 3522857) (lf 3522857))) (node (node (lf 47830836387863) (lf 1116991671687995444) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 9371909852132142661672) (lf 8389107765) (lf 8389107765)) (node (lf 138554572898476) (lf 9395404812) (lf 138554572898476) (lf 138554572898476)) (node (lf 3473761) (lf 945840592062660634) (lf 3473761) (lf 3473761))) (node (node (lf 85837127663781805736230924) (lf 981902377450422358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 7527109351664846848054) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712114361) (lf 1044913185855143950) (lf 16712114361) (lf 16712114361)) (node (lf 756694357259911184) (lf 945864778902454310) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 3288703013) (lf 6346391613663047041048) (lf 3288703013) (lf 3288703013)) (node (lf 1522263958689046594) (lf 8657453092) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3449251) (lf 7919157268) (lf 3449251) (lf 3449251)) (node (lf 878288799225069596) (lf 1126007667170394180) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 134155988795496) (lf 1335443)) (node (lf 130853696299150) (lf 6715389545532692463640) (lf 130853696299150) (lf 130853696299150)) (node (lf 12544308438262509764628) (lf 107760058925089) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3522833) (lf 945864778902454292) (lf 3522833) (lf 3522833))) (node (node (lf 43433863536651) (lf 963877534184423468) (lf 43433863536651) (lf 43433863536651)) (node (lf 1515577) (lf 6862972508620426952734) (lf 1515577) (lf 1515577)) (node (lf 761889) (lf 891787497707978760) (lf 761889) (lf 761889)) (node (lf 3391803) (lf 9224254824853300346902) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 900827140340645946) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 7896044227642150830124) (lf 4228309039) (lf 4228309039)) (node (lf 13577380161132323012656) (lf 9395650572) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3482023) (lf 7919255588) (lf 3482023) (lf 3482023))) (node (node (lf 104464276177038) (lf 6420151563962208682000) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729259986953) (lf 9371909862027747311674) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372081034555501134010) (lf 127552879132686) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 878287699444989976) (lf 137447141720102) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 92919001391241) (lf 900809546275553310) (lf 1071984262582747240) (lf 92919001391241)) (node (lf 11879702673) (lf 7527091320773662916632) (lf 11879702673) (lf 11879702673)) (node (lf 14430134423) (lf 76974940848136) (lf 14430134423) (lf 14430134423)) (node (lf 3277083) (lf 1071984262045827092) (lf 3277083) (lf 3277083))) (node (node (lf 927837190414786698) (lf 963877534318641198) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622745) (lf 7527055300772736909352) (lf 12416622745) (lf 12416622745)) (node (lf 1621361844068098120) (lf 8781532959386884407304) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293511) (lf 9224317875248083648534) (lf 3293511) (lf 3293511))) (node (node (lf 50029859659787) (lf 981894680869027912) (lf 50029859659787) (lf 50029859659787)) (node (lf 9371806279240076607646) (lf 9371927868729675431980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1675407239156768852) (lf 675618010907705358) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3473785) (lf 966692) (lf 3473785) (lf 3473785))) (node (node (lf 22542605918217) (lf 7895918111459421437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1044912086343491596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2089087) (lf 10066509844) (lf 2089087) (lf 2089087)) (node (lf 819744752580083736) (lf 15972810802) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 10403029131) (lf 810740296400142376) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 6346391615862070296604) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626206978131) (lf 74770146295816) (lf 67626206978131) (lf 67626206978131)) (node (lf 3260709) (lf 82466727821334) (lf 3260709) (lf 3260709))) (node (node (lf 10403111059) (lf 918841538447507508) (lf 10403111059) (lf 10403111059)) (node (lf 138001528610971) (lf 7896107275837910876200) (lf 138001528610971) (lf 138001528610971)) (node (lf 1958123) (lf 9224416946743304585224) (lf 1958123) (lf 1958123)) (node (lf 3293523) (lf 10335174682) (lf 3293523) (lf 3293523))) (node (node (lf 120407194820747) (lf 1135020366734786638) (lf 120407194820747) (lf 120407194820747)) (node (lf 581699) (lf 9297996781644673400884) (lf 581699) (lf 581699)) (node (lf 66528440148023) (lf 82472901722126) (lf 66528440148023) (lf 66528440148023)) (node (lf 3473791) (lf 115454224252966) (lf 3473791) (lf 3473791))) (node (node (lf 7181131821) (lf 9371846788543219826704) (lf 7181131821) (lf 7181131821)) (node (lf 5436465229) (lf 134148203487252) (lf 5436465229) (lf 5436465229)) (node (lf 3162371) (lf 127550328438804) (lf 3162371) (lf 3162371)) (node (lf 981868287690825752) (lf 7748524331441874059332) (lf 981868287690825752) (lf 981868287690825752)))) (node (node (node (lf 112710479126669) (lf 1080956280485314600) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 7822338307344378200092) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 9002686722688942260232) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 1125982378402299926) (lf 3260715) (lf 3260715))) (node (node (lf 1252047977422454807) (lf 837769597188259894) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107381) (lf 7527055302971760164908) (lf 12685107381) (lf 12685107381)) (node (lf 69826572574767) (lf 675616913275142156) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162467) (lf 3355754532) (lf 3162467) (lf 3162467))) (node (node (lf 12617752730) (lf 1117010363385823299) (lf 12617752730) (lf 12617752730)) (node (lf 954873085387358340) (lf 7822320307239519846454) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69827377979499) (lf 9529769998) (lf 69827377979499) (lf 69827377979499)) (node (lf 878297594512916496) (lf 14093533222) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 11879686285) (lf 7379409281792660979736) (lf 11879686285) (lf 11879686285)) (node (lf 133605361344659) (lf 134148203511841) (lf 133605361344659) (lf 133605361344659)) (node (lf 3178761) (lf 409620) (lf 3178761) (lf 3178761)) (node (lf 783715955829489692) (lf 134153707094086) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 13221568645) (lf 878294296917508126) (lf 15972876398) (lf 13221568645)) (node (lf 3288719405) (lf 6715398552731947221016) (lf 3288719405) (lf 3288719405)) (node (lf 16443416773) (lf 108859570569249) (lf 16443416773) (lf 16443416773)) (node (lf 3162391) (lf 108859570569236) (lf 3162391) (lf 3162391))) (node (node (lf 9961593105863934074890) (lf 1135001675037114412) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639543) (lf 6862999530218191224862) (lf 8120639543) (lf 8120639543)) (node (lf 23757406274) (lf 74774709846024) (lf 23757406274) (lf 23757406274)) (node (lf 3440961) (lf 9002902903167637831702) (lf 3440961) (lf 3440961))) (node (node (lf 10330428900450345598984) (lf 981886984287633466) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 8043681230626878980140) (lf 8523341871) (lf 8523341871)) (node (lf 16175194289) (lf 882782500697964556) (lf 16175194289) (lf 16175194289)) (node (lf 3277173) (lf 1044942872669356068) (lf 3277173) (lf 3277173))) (node (node (lf 270353) (lf 7379382255796850196496) (lf 270353) (lf 270353)) (node (lf 12101532526851584983048) (lf 9371900862525073948744) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2072701) (lf 137448483930126) (lf 2072701) (lf 2072701)) (node (lf 756694357796782104) (lf 1044942872669356082) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 900803498022609028) (lf 954870333990141982) (lf 1126034055449460852) (lf 900803498022609028)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 1761493) (lf 5682236760618164142088) (lf 1761493) (lf 1761493)) (node (lf 3440925) (lf 130849803452436) (lf 3440925) (lf 3440925))) (node (node (lf 82209907356971112272592904) (lf 1080971124630487086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 7822230227550390878248) (lf 16711622809) (lf 16711622809)) (node (lf 136905372803241) (lf 891787500929466376) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539273) (lf 1071939182606008342) (lf 3539273) (lf 3539273))) (node (node (lf 10404369013426366930954) (lf 1135017068199903304) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056825) (lf 7822230230848925761582) (lf 1056825) (lf 1056825)) (node (lf 139104933028083) (lf 891790796242714638) (lf 139104933028083) (lf 139104933028083)) (node (lf 3219847) (lf 1126015363751493668) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678582280) (lf 7527028265980833103888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13758931085) (lf 78073983025166) (lf 13758931085) (lf 13758931085)) (node (lf 115457138711704186634616894) (lf 82471291109396) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 878304192119652376) (lf 1098993765584617522) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 42334217674763) (lf 837761900606865448) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412501) (lf 7600770212876601507868) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 1044909887320129544) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211559) (lf 1044917583901655062) (lf 3211559) (lf 3211559))) (node (node (lf 29139004497941) (lf 954862082686738484) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705688218) (lf 7822338313941447966760) (lf 137451705688218) (lf 137451705688218)) (node (lf 16980517069) (lf 78074720927756) (lf 16980517069) (lf 16980517069)) (node (lf 3359063) (lf 882790197279359002) (lf 3359063) (lf 3359063))) (node (node (lf 8043618171440365453450) (lf 963886881576763476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 1684412239320891446) (lf 693632410490978318) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 100066497421366) (lf 7919255590) (lf 100066497421366) (lf 100066497421366))) (node (node (lf 7181033483) (lf 6420169582758764707864) (lf 7181033483) (lf 7181033483)) (node (lf 5436448841) (lf 882787994900373526) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 3355754516) (lf 3227907) (lf 3227907)) (node (lf 1116976278525206552) (lf 127556503011396) (lf 1116976278525206552) (lf 1116976278525206552)))) (node (node (node (lf 6346382602072256233604) (lf 783720904101576748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 9298113862040845713436) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087639) (lf 74769341120520) (lf 6376087639) (lf 6376087639)) (node (lf 3457327) (lf 945838390623223830) (lf 3457327) (lf 3457327))) (node (node (lf 100615582834835) (lf 927841589735833654) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 13503521126143666798638) (lf 675616917838544908) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3309923) (lf 115454224154660) (lf 3309923) (lf 3309923))) (node (node (lf 17044242358287) (lf 1144031961552699459) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684866) (lf 9371864823832450269238) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 69827243630683) (lf 78073244729358) (lf 69827243630683) (lf 69827243630683)) (node (lf 837759150552727568) (lf 966694) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 3288719399) (lf 7895918115857467949080) (lf 3288719399) (lf 3288719399)) (node (lf 8929206032956583854226) (lf 107756703236129) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3178765) (lf 134148203626516) (lf 3178765) (lf 3178765)) (node (lf 819744752848519196) (lf 945864781318471750) (lf 819744752848519196) (lf 819744752848519196)))))) (node (node (node (node (node (lf 1138821) (lf 927831143905607708) (lf 1126008766682021958) (lf 1138821)) (node (lf 7449468943) (lf 6715371531134182948888) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158341) (lf 409633) (lf 64327135158341) (lf 64327135158341)) (node (lf 3260687) (lf 945863679390810132) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980976582788) (lf 900827139401121836) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 1044909887320260616) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 1125982378402398230) (lf 3277107) (lf 3277107))) (node (node (lf 118209782210711) (lf 1080963977066709046) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 7379517379178834346028) (lf 16980091037) (lf 16980091037)) (node (lf 140203773255855) (lf 1098955282677268492) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342697) (lf 137447141064740) (lf 3342697) (lf 3342697))) (node (node (lf 87421577519247) (lf 1144050655733727352) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661167575234) (lf 9371927874227233570870) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204713140443) (lf 7305793436785970806798) (lf 140204713140443) (lf 140204713140443)) (node (lf 954852740864573456) (lf 1071984262045827110) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 40134926016521) (lf 878297595452440606) (lf 8781695129655400267858) (lf 40134926016521)) (node (lf 3288702993) (lf 7379508360984463310872) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 1044950569250865185) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375385) (lf 16375513108) (lf 3375385) (lf 3375385))) (node (node (lf 96217938927759) (lf 900815593925050414) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 7896107270340352737310) (lf 8120639529) (lf 8120639529)) (node (lf 1597603) (lf 1044909887320375304) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 130851950936086) (lf 3178821) (lf 3178821))) (node (node (lf 12416393353) (lf 918844286085726280) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 9371864818334892130348) (lf 17114325179) (lf 17114325179)) (node (lf 16443662547) (lf 115458116829196) (lf 16443662547) (lf 16443662547)) (node (lf 3277175) (lf 1098987168514752548) (lf 3277175) (lf 3277175))) (node (node (lf 30239724216359) (lf 6346391609265000529936) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 74775448141832) (lf 15638012103) (lf 15638012103)) (node (lf 14020102025499227422780) (lf 1071934784559497230) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 878296495538143256) (lf 1044943972181000242) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 1006739467) (lf 1116979577060089886) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040021) (lf 7305550239107557474312) (lf 2040021) (lf 2040021)) (node (lf 3440927) (lf 693636808537489430) (lf 3440927) (lf 3440927))) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341811) (lf 7379517376979811090472) (lf 4228341811) (lf 4228341811)) (node (lf 131957033337000) (lf 9127772168) (lf 131957033337000) (lf 131957033337000)) (node (lf 3440975) (lf 10335059994) (lf 3440975) (lf 3440975))) (node (node (lf 120407194837147) (lf 963882481382768716) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 6863008549512073887796) (lf 1564849) (lf 1564849)) (node (lf 139104664330421) (lf 1098956382188765198) (lf 139104664330421) (lf 139104664330421)) (node (lf 3416479) (lf 1126030756914511908) (lf 3416479) (lf 3416479))) (node (node (lf 127555698294953) (lf 7379481334988652527632) (lf 127555698294953) (lf 127555698294953)) (node (lf 100949364644900102929432590) (lf 1044913185855119374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114808510) (lf 1125984577425457172) (lf 17114808510) (lf 17114808510)) (node (lf 927831143637172248) (lf 1099009158747635762) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 9887652997286160605194) (lf 918841537642201128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12617973941) (lf 6715389547731715719196) (lf 12617973941) (lf 12617973941)) (node (lf 137453652033690) (lf 675614713446580232) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375401) (lf 891795194289373206) (lf 3375401) (lf 3375401))) (node (node (lf 1243039680132513813) (lf 981883685752750132) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107771) (lf 8043735271623384268840) (lf 8389107771) (lf 8389107771)) (node (lf 138554573144236) (lf 76969169551372) (lf 138554573144236) (lf 138554573144236)) (node (lf 3375457) (lf 10335731738) (lf 3375457) (lf 3375457))) (node (node (lf 85837127537679366701088780) (lf 1135023665269669972) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459212463857246274) (lf 9371909858729212428340) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 13872528070710259417144) (lf 78068681310222) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 734172510832263184) (lf 1098986069003108390) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 1342130966965354506) (lf 7895909108658213191704) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7583965201) (lf 891797393312587802) (lf 7583965201) (lf 7583965201)) (node (lf 3318163) (lf 127550328455188) (lf 3318163) (lf 3318163)) (node (lf 1143997876692082712) (lf 945863681806843972) (lf 1143997876692082712) (lf 1143997876692082712))))) (node (node (node (node (lf 1204363) (lf 963859940924637212) (lf 14093828178) (lf 1204363)) (node (lf 131404458745999) (lf 7895963151853741735960) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 945863679390810145) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440913) (lf 107760058925076) (lf 3440913) (lf 3440913))) (node (node (lf 43433863553039) (lf 954857689941966892) (lf 43433863553039) (lf 43433863553039)) (node (lf 12349530262) (lf 7895981169550786134046) (lf 12349530262) (lf 12349530262)) (node (lf 8523603999) (lf 1125974681820889096) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 8560172038198548529174) (lf 3424565) (lf 3424565))) (node (node (lf 963870386419859607) (lf 1144014371850010678) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341807) (lf 9371765739143089799212) (lf 4228341807) (lf 4228341807)) (node (lf 1144045712696787118) (lf 891789696731234316) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3342703) (lf 115454224252964) (lf 3342703) (lf 3342703))) (node (node (lf 87421510402190) (lf 5829855753602429288464) (lf 87421510402190) (lf 87421510402190)) (node (lf 57729259987013) (lf 9371864826031473524794) (lf 57729259987013) (lf 57729259987013)) (node (lf 139105067032763) (lf 882783600209592334) (lf 139105067032763) (lf 139105067032763)) (node (lf 1116982327450206224) (lf 1126030756914511910) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 84122371432581) (lf 837759151492251678) (lf 1098993765719113810) (lf 84122371432581)) (node (lf 7583703057) (lf 9371756720948718764056) (lf 7583703057) (lf 7583703057)) (node (lf 12617996332616565440534) (lf 630578717038575624) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3490073) (lf 1098993765584617492) (lf 3490073) (lf 3490073))) (node (node (lf 113811198828687) (lf 954858789453594670) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 7895981175048344272936) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642281) (lf 1125974681821003784) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 8560235088593331830806) (lf 3162439) (lf 3162439))) (node (node (lf 50029859676187) (lf 954873085252239432) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 9371900847131911159852) (lf 12819226783) (lf 12819226783)) (node (lf 68727597867061) (lf 137448349712396) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408249) (lf 15570108452) (lf 3408249) (lf 3408249))) (node (node (lf 1384489) (lf 7379409277394614468624) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 639588115115261964) (lf 13490495625) (lf 13490495625)) (node (lf 16980598973) (lf 82466727706644) (lf 16980598973) (lf 16980598973)) (node (lf 810737553325326360) (lf 1126008766681628722) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 122891) (lf 783718705078321192) (lf 122891) (lf 122891)) (node (lf 1482805) (lf 9371900836136794882072) (lf 1482805) (lf 1482805)) (node (lf 2039961) (lf 675614712372822024) (lf 2039961) (lf 2039961)) (node (lf 3178789) (lf 693636813906198550) (lf 3178789) (lf 3178789))) (node (node (lf 96766755192972) (lf 900818886352986164) (lf 96766755192972) (lf 96766755192972)) (node (lf 8254873627) (lf 7379535391378320605224) (lf 8254873627) (lf 8254873627)) (node (lf 8255299691) (lf 8781695088973470040072) (lf 8255299691) (lf 8255299691)) (node (lf 3162451) (lf 10335076378) (lf 3162451) (lf 3162451))) (node (node (lf 120407060603019) (lf 963883583041880142) (lf 120407060603019) (lf 120407060603019)) (node (lf 104466222612656) (lf 9371765743541136310324) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135041812513849524) (lf 675618012786769934) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3359103) (lf 107756703334438) (lf 3359103) (lf 3359103))) (node (node (lf 3154485259) (lf 7379517363785671557136) (lf 3154485259) (lf 3154485259)) (node (lf 15973605518) (lf 107756703195156) (lf 15973605518) (lf 15973605518)) (node (lf 1056893) (lf 108856349065236) (lf 1056893) (lf 1056893)) (node (lf 954870333587488792) (lf 1126034055449444402) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 86321394720901) (lf 963862690173468712) (lf 86321394720901) (lf 86321394720901)) (node (lf 16376103093) (lf 7895981168451274506268) (lf 16376103093) (lf 16376103093)) (node (lf 6241869853) (lf 82472499068936) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 1071939182068547606) (lf 3162411) (lf 3162411))) (node (node (lf 47832447000599) (lf 1135006073083625524) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 9371927866530652176424) (lf 4094009373) (lf 4094009373)) (node (lf 1957999) (lf 1071933684510261260) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 9224317877447106904090) (lf 3490145) (lf 3490145))) (node (node (lf 103914386186381) (lf 1080981569252753494) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284611965122) (lf 7822257256844736544822) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16712016057) (lf 1071934784022020110) (lf 16712016057) (lf 16712016057)) (node (lf 878294295977984016) (lf 1044943972181000230) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 4094009381) (lf 6420178589958019465240) (lf 4094009381) (lf 4094009381)) (node (lf 1522266157712302146) (lf 107756703219745) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3482023) (lf 137447141064724) (lf 3482023) (lf 3482023)) (node (lf 756694358065217564) (lf 115462009143366) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 15570223208) (lf 1597587)) (node (lf 1071961176731410574) (lf 7379472332187444281368) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916741) (lf 13288128545) (lf 14295916741) (lf 14295916741)) (node (lf 3178773) (lf 1044943972181000212) (lf 3178773) (lf 3178773))) (node (node (lf 43433863667727) (lf 981891932693938220) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 7379481342685233922078) (lf 3825655861) (lf 3825655861)) (node (lf 663585) (lf 9127116808) (lf 663585) (lf 663585)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 927843788759089210) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 9371783753541599313964) (lf 4228309023) (lf 4228309023)) (node (lf 111225898279995991730552880) (lf 1098955282677383180) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3506545) (lf 891820483057057828) (lf 3506545) (lf 3506545))) (node (node (lf 270367) (lf 6641512492847125954576) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 9371927876426256826426) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372081034554964132026) (lf 130851414065166) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 734173610880778264) (lf 891820483057057842) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 110511187435657) (lf 900827138461597726) (lf 1099009158881902702) (lf 110511187435657)) (node (lf 16174686383) (lf 7822239225953552613400) (lf 16174686383) (lf 16174686383)) (node (lf 14430036119) (lf 8559919828922833928200) (lf 14430036119) (lf 14430036119)) (node (lf 3293467) (lf 1099005860212703252) (lf 3293467) (lf 3293467))) (node (node (lf 927837191354310794) (lf 981880387217866798) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 6715425583125804515368) (lf 16711622837) (lf 16711622837)) (node (lf 1621361844068098088) (lf 882780301674709000) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3342663) (lf 8781695096670051434518) (lf 3342663) (lf 3342663))) (node (node (lf 50031738740763) (lf 981894683016511560) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 7379508373079091216430) (lf 516129) (lf 516129)) (node (lf 1675407239156768820) (lf 78067741655054) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3506553) (lf 16778215460) (lf 3506553) (lf 3506553))) (node (node (lf 57727112241189) (lf 6420223621556246741008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 675618011645919246) (lf 1679437) (lf 1679437)) (node (lf 69827243729007) (lf 945838390622994452) (lf 69827243729007) (lf 69827243729007)) (node (lf 819738699561877528) (lf 16375513138) (lf 819738699561877528) (lf 819738699561877528)))) (node (node (node (lf 10403045515) (lf 878300894658461736) (lf 10403045515) (lf 10403045515)) (node (lf 64325524299827) (lf 6420178592157042720796) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626341195859) (lf 882780298318872584) (lf 67626341195859) (lf 67626341195859)) (node (lf 3309861) (lf 891795194289356822) (lf 3309861) (lf 3309861))) (node (node (lf 14161207443) (lf 927840490224205876) (lf 14161207443) (lf 14161207443)) (node (lf 104466222637210) (lf 8043681228427855724584) (lf 104466222637210) (lf 104466222637210)) (node (lf 2056427) (lf 1098953083788886024) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 1098962979258777626) (lf 3342675) (lf 3342675))) (node (node (lf 120409073901723) (lf 1135020368882270286) (lf 120409073901723) (lf 120409073901723)) (node (lf 680003) (lf 9371783757939645825076) (lf 680003) (lf 680003)) (node (lf 69826975031351) (lf 8781325797102559870990) (lf 69826975031351) (lf 69826975031351)) (node (lf 3506559) (lf 127550328553510) (lf 3506559) (lf 3506559))) (node (node (lf 7181017099) (lf 5829873772398985314328) (lf 7181017099) (lf 7181017099)) (node (lf 5436465225) (lf 134149076582420) (lf 5436465225) (lf 5436465225)) (node (lf 3187075) (lf 130849265975316) (lf 3187075) (lf 3187075)) (node (lf 1080953530968047640) (lf 891820486278299716) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 112711552868493) (lf 1116985077504344104) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 8043699236229295472668) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369933) (lf 675614718815289352) (lf 8389369933) (lf 8389369933)) (node (lf 3309867) (lf 882787994900512790) (lf 3309867) (lf 3309867))) (node (node (lf 1252047979033067543) (lf 900819991971561526) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107373) (lf 7822203208151649861676) (lf 12685107373) (lf 12685107373)) (node (lf 62129856700463) (lf 7305586270103599759372) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195235) (lf 107756703236132) (lf 3195235) (lf 3195235))) (node (node (lf 103364630364300) (lf 1135024764781297750) (lf 103364630364300) (lf 103364630364300)) (node (lf 954875284410613892) (lf 7896107283534492270646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69827377979483) (lf 1044913185855160334) (lf 69827377979483) (lf 69827377979483)) (node (lf 810737552788455440) (lf 15570108454) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 12684992653) (lf 7526983234382605828120) (lf 12684992653) (lf 12684992653)) (node (lf 8929206034056162730178) (lf 7919140897) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3211529) (lf 115454224252948) (lf 3211529) (lf 3211529)) (node (lf 878297595318222876) (lf 13288521798) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 13221601413) (lf 774708756708950046) (lf 137454926381166) (lf 13221601413)) (node (lf 3288719401) (lf 7379481339386699038744) (lf 3288719401) (lf 3288719401)) (node (lf 134154714497220) (lf 15570108449) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211543) (lf 1126008766681628692) (lf 3211543) (lf 3211543))) (node (node (lf 9961593105864873598986) (lf 1144008874291871788) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639465) (lf 7379517371482252951582) (lf 3825639465) (lf 3825639465)) (node (lf 1925315) (lf 1125974681820905480) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 891795197510860822) (lf 3473729) (lf 3473729))) (node (node (lf 10330428900450345582600) (lf 1080966176089964602) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 132507192074417) (lf 9224254819355742208012) (lf 132507192074417) (lf 132507192074417)) (node (lf 3309941) (lf 1098986069003108388) (lf 3309941) (lf 3309941))) (node (node (lf 29140078370853) (lf 7526956208386795044880) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532530700077023240) (lf 8043735291414593568844) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68727732084797) (lf 9002956941965119864846) (lf 68727732084797) (lf 68727732084797)) (node (lf 756688304778575896) (lf 1098986069003108402) (lf 756688304778575896) (lf 756688304778575896)))) (node (node (node (lf 900812294115631236) (lf 963859941058854942) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879653521) (lf 7896044216647034552344) (lf 11879653521) (lf 11879653521)) (node (lf 1761481) (lf 639585916293333000) (lf 1761481) (lf 1761481)) (node (lf 3473693) (lf 1126030756914511892) (lf 3473693) (lf 3473693))) (node (node (lf 82209907429036952849072140) (lf 1116988376039227438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9150418326558640242840) (lf 7896017203845363302440) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 132506789159081) (lf 115457848393736) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 9224443976037650251798) (lf 3391821) (lf 3391821))) (node (node (lf 10404369013426501148682) (lf 1135017070347386952) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 401441) (lf 7379517380278345973806) (lf 401441) (lf 401441)) (node (lf 139104664576213) (lf 9529622542) (lf 139104664576213) (lf 139104664576213)) (node (lf 3244411) (lf 1071984262045827108) (lf 3244411) (lf 3244411))) (node (node (lf 89464347826477860678565896) (lf 7822176171160722800656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13758922892) (lf 882783596853862414) (lf 13758922892) (lf 13758922892)) (node (lf 115457138711704186097745982) (lf 1125982378402168852) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (node (lf 900809545872900120) (lf 115456640434226) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 24740957921293) (lf 878304193193394216) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 16779010258) (lf 1098953083653881864) (lf 16779010258) (lf 16779010258)) (node (lf 3227943) (lf 1071939182068531222) (lf 3227943) (lf 3227943))) (node (node (lf 46731190542357) (lf 954870335466537012) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 7896125290236420390952) (lf 1548349) (lf 1548349)) (node (lf 16980517037) (lf 8781289767206029213708) (lf 16980517037) (lf 16980517037)) (node (lf 3359067) (lf 108861986488346) (lf 3359067) (lf 3359067))) (node (node (lf 8043618172539877081226) (lf 981901277938794580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 1684415537855774774) (lf 693632411296284686) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 102265520676922) (lf 13153894438) (lf 102265520676922) (lf 102265520676922))) (node (node (lf 7181131787) (lf 6641530511643681980440) (lf 7181131787) (lf 7181131787)) (node (lf 7583965261) (lf 891795194289332246) (lf 7583965261) (lf 7583965261)) (node (lf 3252619) (lf 107756703236116) (lf 3252619) (lf 3252619)) (node (lf 1134996726496591896) (lf 130855037943876) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 7526974222789667537028) (lf 810742501865848876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 9371900838335818137628) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376087631) (lf 74770146426888) (lf 6376087631) (lf 6376087631)) (node (lf 3522863) (lf 1044917583901769750) (lf 3522863) (lf 3522863))) (node (node (lf 100615985504407) (lf 954863187500105782) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 13503584176538449985582) (lf 84671790792716) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342691) (lf 127550328455204) (lf 3342691) (lf 3342691))) (node (node (lf 86440483642843358226989070) (lf 1144031966183538774) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762355195970) (lf 7896161326730020814902) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69827243499579) (lf 1125977980355788814) (lf 69827243499579) (lf 69827243499579)) (node (lf 900809545336029200) (lf 16778215462) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 3288719375) (lf 9297870665461944008728) (lf 3288719375) (lf 3288719375)) (node (lf 8929206034056095482002) (lf 108856349081633) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3244301) (lf 7919255572) (lf 3244301) (lf 3244301)) (node (lf 837759151358033948) (lf 8781695123058330501190) (lf 837759151358033948) (lf 837759151358033948)))))) (node (node (node (node (node (lf 1204357) (lf 927848736091652124) (lf 127557442535506) (lf 1204357)) (node (lf 61026049777679) (lf 7379454317788934766616) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1056818) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 1044942872669356052) (lf 3293455) (lf 3293455))) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7379472335485979164702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054815) (lf 1071931485487136776) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 7305793441184017317910) (lf 3309875) (lf 3309875))) (node (node (lf 819742003801809042) (lf 1116992774085738550) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9298010295745849426076) (lf 7527091331768779194412) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1144046262788374734) (lf 76973733085196) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3211631) (lf 107756703334436) (lf 3211631) (lf 3211631))) (node (node (lf 105014032031895) (lf 1144050653250650179) (lf 105014032031895) (lf 105014032031895)) (node (lf 117661570228418) (lf 7896107285733515526202) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204713140411) (lf 107761669537806) (lf 140204713140411) (lf 140204713140411)) (node (lf 954870333050617872) (lf 127551268519974) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 40134926082057) (lf 810737553727979550) (lf 9003056058540317540434) (lf 40134926082057)) (node (lf 7583703085) (lf 7527082313574408159256) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 1098993765584617505) (lf 65426781003799) (lf 65426781003799)) (node (lf 3408153) (lf 966676) (lf 3408153) (lf 3408153))) (node (node (lf 113810124972175) (lf 918829992434565166) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 6715389554328785485864) (lf 8120639513) (lf 8120639513)) (node (lf 133056612024482) (lf 1071931485487251464) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195205) (lf 134150485868566) (lf 3195205) (lf 3195205))) (node (node (lf 101165338640520) (lf 918844288233209928) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292335) (lf 7896161321232462676012) (lf 12819292335) (lf 12819292335)) (node (lf 16846315731) (lf 127552744914956) (lf 16846315731) (lf 16846315731)) (node (lf 3309943) (lf 108859570569252) (lf 3309943) (lf 3309943))) (node (node (lf 161631296618535) (lf 6420178585559972954128) (lf 161631296618535) (lf 161631296618535)) (node (lf 13490512009) (lf 9127075848) (lf 13490512009) (lf 13490512009)) (node (lf 14020102025498824769596) (lf 693636807732150292) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 783715955561054232) (lf 1071965570347876402) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 1812045835) (lf 1134996726899245086) (lf 1812045835) (lf 1812045835)) (node (lf 168228903354419) (lf 8043681219631762702360) (lf 168228903354419) (lf 168228903354419)) (node (lf 1745049) (lf 78074452492296) (lf 1745049) (lf 1745049)) (node (lf 3473695) (lf 693636809342795798) (lf 3473695) (lf 3473695))) (node (node (lf 97316511015049) (lf 878301994975412276) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959840795) (lf 7527091329569755938856) (lf 3959840795) (lf 3959840795)) (node (lf 136355079848104) (lf 137448081276936) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457359) (lf 945840589646364698) (lf 3457359) (lf 3457359))) (node (node (lf 102814874558611) (lf 1117004868713644108) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548473) (lf 7379517383576880857140) (lf 1548473) (lf 1548473)) (node (lf 1135043461982863572) (lf 78073244581902) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3441021) (lf 134148338384932) (lf 3441021) (lf 3441021))) (node (node (lf 127555161366664) (lf 7527055287578597376016) (lf 127555161366664) (lf 127555161366664)) (node (lf 131405532684431) (lf 1071934784021995534) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204511707326) (lf 2550431764) (lf 140204511707326) (lf 140204511707326)) (node (lf 927825091357073432) (lf 130849803452466) (lf 927825091357073432) (lf 927825091357073432)))) (node (node (node (lf 9887797121271134789642) (lf 927833893154439208) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134153036562613) (lf 7379472334386467536924) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869909) (lf 675614714251886600) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 10066640918) (lf 3424553) (lf 3424553))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 9371900844932887904296) (lf 4094074925) (lf 4094074925)) (node (lf 131957100478636) (lf 882782497342128140) (lf 131957100478636) (lf 131957100478636)) (node (lf 3408225) (lf 137449289236506) (lf 3408225) (lf 3408225))) (node (node (lf 85837127663781805736280084) (lf 1135023667417153620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 9371927873127721943092) (lf 117111747322053) (lf 117111747322053)) (node (lf 13872528070710125199416) (lf 882783596853886990) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 734173610343907344) (lf 107760058925094) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 1342130966965370890) (lf 8855139800492854706200) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1728595) (lf 10335035418) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 130849265991700) (lf 3326211) (lf 3326211)) (node (lf 734173611149213724) (lf 8781695121958818873412) (lf 734173611149213724) (lf 734173611149213724))))) (node (node (node (node (lf 1335435) (lf 963877533110681628) (lf 137453047332946) (lf 1335435)) (node (lf 104465417232526) (lf 9371702677753190219800) (lf 104465417232526) (lf 104465417232526)) (node (lf 12544200348022960848916) (lf 945863682545041476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3457297) (lf 1126007667169984532) (lf 3457297) (lf 3457297))) (node (node (lf 25840603750411) (lf 954870334929666092) (lf 25840603750411) (lf 25840603750411)) (node (lf 104465954168982) (lf 8043555122140730982430) (lf 104465954168982) (lf 104465954168982)) (node (lf 778333) (lf 74770146443272) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 9002893895968383074326) (lf 3359031) (lf 3359031))) (node (node (lf 963870386419851410) (lf 1144014369366499382) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341791) (lf 7379535393577343860780) (lf 4228341791) (lf 4228341791)) (node (lf 1974385) (lf 9395552268) (lf 1974385) (lf 1974385)) (node (lf 3441009) (lf 127550328553508) (lf 3441009) (lf 3441009))) (node (node (lf 104464276209814) (lf 6198790635077291409424) (lf 104464276209814) (lf 104464276209814)) (node (lf 40136939708425) (lf 9371900854828492554298) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204578660539) (lf 108861181181966) (lf 140204578660539) (lf 140204578660539)) (node (lf 734172511369134104) (lf 134148338384934) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 92918464454789) (lf 837756396606275614) (lf 1126015363751788626) (lf 92918464454789)) (node (lf 11879702701) (lf 6863008534118911098904) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 630578717172793352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522841) (lf 115456640434196) (lf 3522841) (lf 3522841))) (node (node (lf 783713206245908618) (lf 954870335063883822) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 9371720700947792756776) (lf 16711622839) (lf 16711622839)) (node (lf 62129453998121) (lf 107761266884616) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 9002956946363166375958) (lf 3211591) (lf 3211591))) (node (node (lf 50031738724379) (lf 963880282359513160) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 8043744281021662281772) (lf 17114325167) (lf 17114325167)) (node (lf 66528305913909) (lf 1044912087283597324) (lf 66528305913909) (lf 66528305913909)) (node (lf 3424633) (lf 15972810788) (lf 3424633) (lf 3424633))) (node (node (lf 26940786663461) (lf 7526983229984559317008) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 882782497342234636) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980549821) (lf 882787994900283412) (lf 16980549821) (lf 16980549821)) (node (lf 810731500307120152) (lf 14093533234) (lf 810731500307120152) (lf 810731500307120152)))) (node (node (node (lf 221195) (lf 878297596123529256) (lf 221195) (lf 221195)) (node (lf 31339638579237) (lf 9372062965723380514840) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117010369560772760) (lf 74769206771720) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3195173) (lf 9224065673668950442006) (lf 3195173) (lf 3195173))) (node (node (lf 96766755192968) (lf 900827139937992756) (lf 96766755192968) (lf 96766755192968)) (node (lf 94905178124558541550665754) (lf 7527172394363048755240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 909419) (lf 9003056017858387312648) (lf 909419) (lf 909419)) (node (lf 3195219) (lf 84670314496026) (lf 3195219) (lf 3195219))) (node (node (lf 120409073885339) (lf 1080977171206242382) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 7379535397975390371892) (lf 1597507) (lf 1597507)) (node (lf 69827109511255) (lf 7231799294908138962958) (lf 69827109511255) (lf 69827109511255)) (node (lf 3383707) (lf 108856349179942) (lf 3383707) (lf 3383707))) (node (node (lf 7181033517) (lf 7822320286348798918672) (lf 7181033517) (lf 7181033517)) (node (lf 130855776862350) (lf 115454224113684) (lf 130855776862350) (lf 130855776862350)) (node (lf 1056889) (lf 294932) (lf 1056889) (lf 1056889)) (node (lf 963859940656201752) (lf 137447141720114) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 112709673787525) (lf 963877533915988008) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 7748308125674411048968) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 1098960780235423766) (lf 3195179) (lf 3195179))) (node (node (lf 47832447049751) (lf 1144013272338382900) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9372062974519473537064) (lf 8389107757) (lf 8389107757)) (node (lf 62129856929871) (lf 1098955282677137420) (lf 62129856929871) (lf 62129856929871)) (node (lf 3514795) (lf 1071941381629263898) (lf 3514795) (lf 3514795))) (node (node (lf 103364630364300) (lf 1080981571400237142) (lf 103364630364300) (lf 103364630364300)) (node (lf 7822338331541218279556) (lf 7896044233139708969014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905574121656) (lf 78068681326606) (lf 136905574121656) (lf 136905574121656)) (node (lf 774708755769425936) (lf 108859570569254) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 3020201997) (lf 6641539518842936737816) (lf 3020201997) (lf 3020201997)) (node (lf 1522266157846519874) (lf 108856349065249) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3514795) (lf 107756703334420) (lf 3514795) (lf 3514795)) (node (lf 878294296783290396) (lf 127556637229126) (lf 878294296783290396) (lf 878294296783290396))))) (node (node (node (node (lf 873787397950750852) (lf 1144003926019784732) (lf 137454523727976) (lf 873787397950750852)) (node (lf 130854635823246) (lf 7822194189957278826520) (lf 130854635823246) (lf 130854635823246)) (node (lf 16443416787) (lf 13288611910) (lf 16443416787) (lf 16443416787)) (node (lf 3277077) (lf 1071965570347876372) (lf 3277077) (lf 3277077))) (node (node (lf 9961448981879765196810) (lf 1080958479508570156) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825655849) (lf 7527055295275178770462) (lf 3825655849) (lf 3825655849)) (node (lf 12987084340327048937504) (lf 1044909887320277000) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3375425) (lf 7748524306153106620438) (lf 3375425) (lf 3375425))) (node (node (lf 10330320810210796666888) (lf 954865386523361338) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8523341879) (lf 7822320301741961707564) (lf 8523341879) (lf 8523341879)) (node (lf 13577380161131920359472) (lf 76973733199884) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539313) (lf 13153894436) (lf 3539313) (lf 3539313))) (node (node (lf 270365) (lf 6715299469142098378768) (lf 270365) (lf 270365)) (node (lf 57729796874249) (lf 8855365006862502707272) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298289549712696230074) (lf 134149948997646) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 711652308504789016) (lf 13153894450) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 110512261177481) (lf 927831144039825438) (lf 9224471046013926146158) (lf 110512261177481)) (node (lf 11879686313) (lf 7896026202248525037592) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 630578722541502472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 127551268519956) (lf 3375389) (lf 3375389))) (node (node (lf 1187857) (lf 981891932828155950) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 7379508369780556333096) (lf 12416524441) (lf 12416524441)) (node (lf 1621357445551554600) (lf 108860778528776) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424585) (lf 1044917584841736214) (lf 3424585) (lf 3424585))) (node (node (lf 50031738707979) (lf 1080973872671359048) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056831) (lf 7527082325669036064814) (lf 1056831) (lf 1056831)) (node (lf 1675405039931916340) (lf 78067875872782) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539321) (lf 1098993765584617508) (lf 3539321) (lf 3539321))) (node (node (lf 57727112241161) (lf 6641584550441164013584) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222284) (lf 693632416597884942) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69827243728991) (lf 1071939182068416532) (lf 69827243728991) (lf 69827243728991)) (node (lf 878301993096364056) (lf 966706) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 1155085) (lf 819747502097350696) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 6862900449926877265948) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694811) (lf 891787497707831304) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326245) (lf 10066624534) (lf 3326245) (lf 3326245))) (node (node (lf 14161240211) (lf 927840484519862324) (lf 14161240211) (lf 14161240211)) (node (lf 137451705696443) (lf 9371846801737359360040) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846282987) (lf 1125974681821560840) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 84670314594330) (lf 3391829) (lf 3391829))) (node (node (lf 6862900449933387776138) (lf 1144027565989544014) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 7896107282434980642868) (lf 1614019) (lf 1614019)) (node (lf 1684415537923154006) (lf 675618017350172686) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3539327) (lf 130849266090022) (lf 3539327) (lf 3539327))) (node (node (lf 3959808011) (lf 6198808653873847435288) (lf 3959808011) (lf 3959808011)) (node (lf 7583965263) (lf 7919116308) (lf 7583965263) (lf 7583965263)) (node (lf 3195139) (lf 134148203511828) (lf 3195139) (lf 3195139)) (node (lf 1080947480969371672) (lf 9224263857341322543172) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 112710479093893) (lf 1134999476013858856) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680279) (lf 9298077833243826683932) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241755165) (lf 7231817306008113594376) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 891795194289471510) (lf 3326251) (lf 3326251))) (node (node (lf 10256777044239291973655) (lf 900827140072210486) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107357) (lf 6862999537914772619308) (lf 12685107357) (lf 12685107357)) (node (lf 61030076637231) (lf 82472767504396) (lf 61030076637231) (lf 61030076637231)) (node (lf 3228003) (lf 108856349081636) (lf 3228003) (lf 3228003))) (node (node (lf 12617752716) (lf 1135024766928781398) (lf 12617752716) (lf 12617752716)) (node (lf 1630279) (lf 8043681236124437119030) (lf 1630279) (lf 1630279)) (node (lf 69827377979451) (lf 1071934784022036494) (lf 69827377979451) (lf 69827377979451)) (node (lf 810727102260609040) (lf 15972810790) (lf 810727102260609040) (lf 810727102260609040))) (node (node (lf 103365905588364) (lf 7600770210677578252312) (lf 103365905588364) (lf 103365905588364)) (node (lf 8043744303020015894674) (lf 137447141048353) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 127550328553492) (lf 3293449) (lf 3293449)) (node (lf 810737553593761820) (lf 137452242026566) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1122313) (lf 878296495940796446) (lf 16375529588) (lf 1122313)) (node (lf 3288719377) (lf 7527055291976643887128) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 15570313320) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 14093533204) (lf 3277079) (lf 3277079))) (node (node (lf 87420906365067) (lf 810743601377476654) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639449) (lf 7379535385880762466334) (lf 3825639449) (lf 3825639449)) (node (lf 1925283) (lf 882780298319118344) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 9224263832052555104278) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462601) (lf 1116994973108994106) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 7822338316140471222316) (lf 12819325111) (lf 12819325111)) (node (lf 16175145137) (lf 108861046964236) (lf 16175145137) (lf 16175145137)) (node (lf 3342709) (lf 13288128548) (lf 3342709) (lf 3342709))) (node (node (lf 160531650773029) (lf 7822104113566684741648) (lf 160531650773029) (lf 160531650773029)) (node (lf 13490512069) (lf 9298113888429124780108) (lf 13490512069) (lf 13490512069)) (node (lf 14020102025499227619420) (lf 8781695092272004923406) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 878294296514854936) (lf 107760058925106) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 900812294652502148) (lf 963877533244899358) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686377) (lf 9371783742546483036184) (lf 16174686377) (lf 16174686377)) (node (lf 2040023) (lf 639585916427550728) (lf 2040023) (lf 2040023)) (node (lf 3490077) (lf 134148338384916) (lf 3490077) (lf 3490077))) (node (node (lf 82209907429036952849072136) (lf 1135002774548742190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 8043591156435308150824) (lf 1531963) (lf 1531963)) (node (lf 136904835670185) (lf 127552476479496) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457357) (lf 1098960780370280470) (lf 3457357) (lf 3457357))) (node (node (lf 87421711769747) (lf 1144024267454660680) (lf 87421711769747) (lf 87421711769747)) (node (lf 96718788214909369626001440) (lf 7600896323561772761134) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104933028053) (lf 945833992576466958) (lf 139104933028053) (lf 139104933028053)) (node (lf 3277179) (lf 127551268519972) (lf 3277179) (lf 3277179))) (node (node (lf 128104984289417) (lf 9371702673355143708688) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 891790796242821134) (lf 1695823) (lf 1695823)) (node (lf 115457138711701987074490430) (lf 10334978068) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 900803493190197272) (lf 1071984262045827122) (lf 900803493190197272) (lf 900803493190197272)))) (node (node (node (lf 42333143965709) (lf 900812295390167080) (lf 42333143965709) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 8855148809891132719132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698561690) (lf 74774709698568) (lf 14698561690) (lf 14698561690)) (node (lf 3260711) (lf 1098960780235407382) (lf 3260711) (lf 3260711))) (node (node (lf 46732801155093) (lf 963869287243235380) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 8043699242826365239336) (lf 4094124085) (lf 4094124085)) (node (lf 16174915757) (lf 675616911396077580) (lf 16174915757) (lf 16174915757)) (node (lf 3391835) (lf 891797396534116378) (lf 3391835) (lf 3391835))) (node (node (lf 1286173) (lf 981901280086278228) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9298113875234985246772) (lf 46734412161093) (lf 46734412161093)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929)) (node (lf 734170311808974864) (lf 945863679390810150) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 1342104577880981514) (lf 6862891440528599253016) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436448785) (lf 1044917583901630486) (lf 5436448785) (lf 5436448785)) (node (lf 3260675) (lf 108856349081620) (lf 3260675) (lf 3260675)) (node (lf 1134990677303123992) (lf 134153572876356) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 7527046280383705464964) (lf 819749701120606252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307581975) (lf 6420223629252828135454) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604059) (lf 882780298319003656) (lf 8523604059) (lf 8523604059)) (node (lf 3162419) (lf 1071939182068645910) (lf 3162419) (lf 3162419))) (node (node (lf 118208171548823) (lf 963870386754863158) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 7896017206044386557996) (lf 16980091061) (lf 16980091061)) (node (lf 140203907735759) (lf 693631316348059660) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178857) (lf 130849265991716) (lf 3178857) (lf 3178857))) (node (node (lf 86441664369572614550798358) (lf 1117024659922944112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757849154) (lf 9371900852629469298742) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13946306041455445884986) (lf 9529868302) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 900827137522073616) (lf 1098993765584617510) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 4228243495) (lf 6346436649659320827928) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 311329) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 137447141163028) (lf 3293453) (lf 3293453)) (node (lf 900809546141335580) (lf 1044943973120802886) (lf 900809546141335580) (lf 900809546141335580)))))))
set_option maxRecDepth 524288 in
private def p34159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46360c280b0a3170f1c1c3518980a2030c03f515b81a606148865047818602ba384c05522b5085e24d90470e11084e1098345042d13f626684fca30f0d4c33146798e9e19e28c2d0510c9d416600c914686f741641bd46078dc6181a8c1c5610ab51c9638587248e7f1c2c39f504ba09642d28c0c35306fe4144337510f86a60dea326c1a30936443c32650af86a642ba8bfc7390c9a067a39ed0410d4d17762ee873ca2fb034c0c2810ea2f710ac82dc35320b545e632d81a889fb16d427e515b830a02d2383c73b0e0d42be85781aa8dfb1bf424d50538936414c1bd462f823a0e748ad862ea2ef008c112805d227d14f629e84a6a2eb174411584af0a2d45ce11c80cca2e30904067516f803205c228ac5d10a2945b607f8192a2d7088428951698a8a16c28b3c2f10b49123e249848f01d645840bf91658c821892897c01b225d44e6269850c87730d7c1ed83b8a1ff125c89c81828d330bac2e6821b21fe1a642d35163832e0b8c0978166a2c303ac08c515f832e0bb402e816aa2bb0d2403980d08b4f173423885310b4d37c612c825d1be1183e24b860f0231198e33181a88c27184c8adc6a30d75456606b9144a2af03742399134a2ab1c54308c6ef0c21454e11683e5017941360cc82a7023244ec2b3474988f20bc42d381670c7f1d24377863e8d331d0c34c464b86b20354292904c8be317c432550bda17a145a2cac4d50b29453e0cb914ea2a3065c15380dd229f047431c8166a29b0bc423c85a3222e158a890c0552241452e1509149832e036c08c5135833244d28a3c0d3228b014c00b469b867e046c34d86298e6218a28a1c69b067d45062698506a1ef43dc19f513f83320474060913d8c521cc4306468f8e9e1a3a86fd0df02d144ee39a862d8dde18b288dc52d223544e632086e4a26f125c307c6290e621ba22f6c5ed0c1d19063a786408e8f1d1c36c5135823a18e40b551338d021c8639d8720a2634244123512f875e0dc2896c3652257444c0d05129a0a6126a893c6f3093518e631c87450c4d1c462f68710a24b035c00b51238d6e1cc4387466b8be219aa890c0d3002d447e83386aca23b08b41f28516a2370bac2d3511985e211e42b385a7222f1cb43a1c7450e85445629584710ace104436b872ca2271954354c6e30d511d1e3988746a22317c431746a589361a94887c7390de5443602a815c8da30fbc2efc0030da21c2c2ef510b830a0562884c6590be71ce42f946af8cb606aa331c6630d5e0df2883c2792159441621b8386a207035c02a8016a20309740d150ff86260a5419f50fd846e070a87dc5cf05360c4c2a990f9867e159487bc5eb0d350e1e1ac83868297437c0b541478296051c00b50f580a601fa376c4970dda104a879c49721861a2c372474d8e9a1d3c3a050f185ee0c7c1a650efa1ce117a876c34b0686083a875c523094d342613e82831a1143a634c833ea093126c82481e2a1cf0fdc1fc852708c50dce1ab8372a1b3436419f50e5873e0f2a871c2791bd54386029807a949f172c2e78a4e95df17c4378472f8b96173c57745eb8bd61cba86fc4970c721d14373440f88ce11ec207425f8616097a207c3e9092e103c376c6e70daf1d1436b45ef8bde1bb424b50dd9e4e109479c46c18dde1b0286dc2950aaa0cfc86190d98d2e1a2e3a7874c8c3b1cec30e425f85be0a54122833f04be1a2c3a28698a1af0f9c06c50d589aa13a2869c23705f607da131c2630c761a36398868ca1a30bec13350cf85f608dc1a650cd89aa129a865c31f05a9432638586728cbb1974301c7230c0516fe2e584850b7d431e26b84a687030d641c050c58b9612242df50c38b9616fa860c7450c7142fe2e88515217b0cfc38887130d3942ee391873c8db71d3c36d46c38e9e1b0a85cc65b034d1bd637a849aa16f197c30fc70b0c3d1ace37186b2a16b013410081e6a11341dc32c467780a242222f4c5e90ced42ce2f18674a16317a433150af8cc60dfc357c5e90d6917662ec83530d5e0dfa318c6310c031cec30050ada10e06aa841c27b210641ea855c6b30dc619822f0c6850bc242a62ef8002a14f0d54211837f07de4296357873b0d9d428e1b285d58d4a17542e9c5d30005428635287390cfd195e2f48656a13f133c82743ed86aa0fb284ed0770cd9426e83386cc80cf011c033505f8006417c0d146158e72185209dc04702c204ea369c6e30da5426638586d0a12f0e8426050958406078a32dc49b0cb61cec37a509386aa0fbc12590918da61b8c343508f840e06aa846c1b50351422e13d906f893641bc1255089803a005a843c65b0bb21a04125508582c20392841c1ab21034104340507f8d0241f62ec865b035141ee13d824a8df31be424d50798cfe41de39c864ca0eb41cc837849aa0e7096412445fb8e7217ea838c49b049241be37c906d8e161a12835d04b03c941a606180510165176e2ed8002a0cf1ce435250658356415e82b865a8bcb126c37d85e38bca178c001506383424186001905f8c9a1ce42e9406782c2019a82ec051002d416e1bf90598d5e415e2ec85d78bae000a82ac49b06fe414e37a90518e761aba827c49b2092079a338c7230ce117762ee86f78dee126a826c43707f9412e24d90498ce2411e39186f6a08b06ac821c66f20831cec32d503f809e080c26781e6a07b0f8411584af0a29) (ReplayFast.packedGroup 6 0x17a40f251e5a0c24792953c05523194a961a886fca5470d4485c52a1886e0ff28c4c0192311184e309839c89fb17ac3724217842e13f294fc40506c54a7637c929ba0da091a90ad21506c54a66026809aa52f05e40fc80b4a52b196c847529386a61792303c60701394a46011913ea51f0ffc1b1528d859241ba945c17702ad437e0cb82ed00c6437a944c27b215d470600c91c0a4bb06d40d350b3a1664972943c25d034149869308248a11306d40cf9089034d4a168588704a507148c2a4528189a6129a93fd1b706fd414e1c690528aaf15842ab527d899e497293dc38d09a2414a93cc3b506c149de0e78655033d49d610381a6a4e7012c2f152718d4a0d8a937c87310f213cc426526d918613c445c526b8406069a934c7430d3d499e88e915522a5499610181aaa4c715d439c5261a1220fb283ed07d0c9d497e2fc86b4a093080c82447538e221d4a363c6c70ea5497602481e28de707bc37946ad871a1ab28fcd11f221d1ab688791f90d59496e28285c8a4b30cb40c852578a4e116c06b83fa896b158425a525587121312822d045207d494e1939251855a0a2a927c23301a1477e16391dea49b0e241c2524b8e8643a2924c42707d517f62fe85daa48f09ec0d4524586460b52921c2830351490620f923f87fe0fe291ec41f2477116c06b91fc9a9b0a0c6a6426986920d2c134523984fa092a8acc35b22b1440e1ad9102a46f063c05a46b98d720cfa91ac561097148ce2028538a46309ec12345358ac214d2917c4051bd148b6392865ea3db109c8f6522b88460df286cd0d90b7948a62859227848202ca912c3eb0712488e20f8384a443107c1bf521f883e15728f1c3af23c5487621b90a1874a0e12042d0a10491020604280050101486e293843107f14866830819ea42f006401f5215a226067a909c6510ce20792148c3a307090a36148834305194846163907aa41f07e40d5520d836e06a2905c3a106e1482620c8374a40f09ec6334c35836a30d2902c01d06e1480e83b91e4a40310648ffc3f9000e0dd28fec52707f947ee062807aa3f3419c1b051f78d660df28fac5b30ab947ce26b9160a3e310241f546078c0e19d28f7c27d23a547b614180f8a3d708cc10851e980360e8c1b951e7854e1a828f2c1b3033d478e00d8372a3c30a0c0d551df84f61a128eec649067d476e1df8179016947662f58750850308040d54273850209cc35051d787420e12894d12906f9475634990e8a3a7096412351d18516473e1568108a39b0e241ff8372a39706cc85c51c98ab612c40d451ab871246ac1b951c78402078a8e2c38d06f9470e88d85bca383030c01e51bf87260df28dec5610a6d436e86d849aa3770dc41ba838907fe46e61be91b7a14a0faa8dac0f52367187c85451b18bc646be3438246a35b061405751ab87fe0faa8d2c2d1234946a612380df07d5469e12d8246a34b0b4c1a651a3860a05da396c72d0e86168a8d0c6eb0cfd467e126854aa33b0e3c1be519b8846109c72a5199880a10246e54f1d9e3a101c6eb51978372067a8cac6d30ca9464e12b916aa323102412d9131a2620faa8c7c1f90a1e142a8bbc25922d7091c83cd0790345459e029801d06ae005a8b0c35721d54546390855aa29b10141f5511b8bde1d5288cc26f0ab544562b084090a6d439e1aa8002a1b71b4c1f550cf8bae41441be504d86b2451a3a7c5b30aad1d261aa85e48e8b0c5c86d414b832e052a39dc3e322ed1ce62e6914c8e63173488c472386b6439a38dc47322a11c660cb87488e27173488a470b8ba245aa380c5cf20991bfe0cc9160877311bc1dc46ef8b9a459a371c5cf22351b2615890ce8d470aac144436586a20d922b3c5cf0acd15962e7856482d3065c0b44167832e059a0b1c19702c505960cb816482d7065c0b545bb8b9616ea2dec5cb0b7916e62e585b88173066c05c40bb833602ea1b1c35106c50d861a883608ac7173c2b145a18b9a16821bec35306f903060cd80c0817b066c05e45118ba2144228bc5d10a2d04760cc811c822f066408b41198332046208dc1990235168e2e685a28b3f17342cf45a58b9a1692289c5d10a2519f6351867c8d731bbc36446958dde1ae2324c6ef0c91000e34a80028d131a5434446238d2a188a2fcc6950bf118d637186348c431b8c31046198dc618622ffc6e30bfd17de37185f68d8f1c4c36346bf8e261afa33dc7130cf51b6639886d88d6f1cc435b46918e621a4236fc7450dbd1af63a286bc8d271d1434946dd8e9e1b7237dc70b0e3518ce38586328c2f1c2c30b45fd8e4617f2378c73b0e0117d639d85f48dd71ce438c46e98e721bfa24dc6fb0935125e37884968dcf1bac24b46e58dd2125a34fc6e7092d1a763728496867f1a7c19f45e78d3a0cfa001c5e700050fae1aa83ea87df0d541f7467786ae19da0bfc19502fd06060ca818082fb06540be40bf833602fa1bfc35306fd060e0ca8182a2eb0f848ba45a785d6169a8a9c19b22a5458e2369162a23b174488e512f856243f21b8c35706e10dbe1ab836e86eb0d5c1ba43f986b60fe21fbc35b07ed0fd61ad83f4a07b174481e436d86ae0db21c2c35907090e0e1ac838287f70d6c1fd43fd86b60ff2577c357225d199e39886668d430cfc24b8aef0d411bce24d917f0de51a5e34b833ea1930cfc35186a08d0b092c0f390c90d09)) (q (ReplayFast.packedGroup 6 0x50162119231280742441f55401871e4b029ffd36b27fb133c37e53fba266460a9dcc04f27714fe617c82d4a7ef0e9c1c253f585ee05ca9f9c4cf1b294fc61638248a7df03b407153ed865a14326a8c3791aa14fae2f08248a7d3146c28353e7865a064a9f2c233019d34e669c8d4504ae360a9f1c1a125374a6c32953e1865e171a9efd34327bb17c439b41f383ea07cc1a653db8df614da69cc25904ba34e28d0d1a10a714f66101925ca7af10c41c253d5871e0d8a9e9c389278e0e129e8c3a5276b10d41c2522d8caa06826cec1b5050606a491691829a7f34fc9da8d9c9a7f101469f53cf84b248c29e6c363223e48aa8fcd1f906c54f2e1b1911f06f949361a8849b0d524f1c92653af871a4eba9e4c35121721bf42f28657039a067a9e3c41f21b549369268362a78b0ea41c24bab884a2eaa9e1c04f058e4f062f09072a77f069494653bd8592134483a53bb858e41ca69fc40d1a7d4ee626885e4a76f08d410753b5880a101c6a251e78332479a9bec19926f9436e1aa90da8e8b172c3a2469b83321a6a85ec19b217943e60cc90f8a68b066c9a24631809e18c2303c04d0c0d4b3626992cca1bf11dc86f462f833218ba2f3c30b0bcd4e5e14b9396a3bf013c8ef532583364c92874c2df21d144b61a8912ca75314949d44513845a144a9cfc221273d4d061a98002a2930a7c8a452b180324ac238cc5cd0e31072623c9340838f07241a581c6a6b70eac9ad52a181aa4a82964c4d325914b2e26992ca8ddf11e437746a3864e1a8a9b8c32926e14ece19885c4a7630cc40c9532186a64c82986c32526194b8e97184b8a75f10148dbd22b084646da9d6c39506c54eae28c84c2a75310641fc93a7800e0dca9d2c34506960a22289c3e5017a455428953a3895615929d0c22f041d162e17c858b0b61179e16f82950bcd4e7e27a8514a73b08c49cdc327041d4e661a5834904c94e5e18d80ed0aaa06949cac11b050e1a3c31246d7854e1592209c0dd023a104c36b8626a72718a408d469b854e1a6a9c8c4ff0b8d42f611683e521794e3e34f86bd076d4e36163827b11e5496e03d84e100f9165692d8594a093133c82451298dee19c4894538b89a64e2628c85088a2708b428953878c7e05a29c2c4d9094d4e0e2da855c8c7b18f4060534585464d129c0c29f22ad4a262119288a1f30a9c87c52bb891a4aea396c72d0acd4d160108229268a04729bfc5ed0bcd4df6074829923ba060a8efc20323bd4dee21191f0a6f30e0c1c3909b8712107c84d4f1da3323c729bbc5df07d9471e0f7819ea25301348e34a59832e066c0ca89a1006a2962600c199032a10940794bab86a60e348944065832e066c0248064974730045d581b5174530060d981b918014dd610284cf09f518c60cb819b032a074c0e781390c62025a9b9cc0904b22fd29b8c105031d485e0669217019d4dbe11c80d0a6db012c001536b809e000a9b4c2fb04c9181e30381e6a6cf135429185a90b2d4d9600d836ea6c70e540dc9197096e1bc43274617a152185c83680e5025e0922885c007000a442a9b0c4cf09354d7e2a382b50a994d761cf8372a6b710541b95359880e0fb29abc1ef210a068c9aac6170ca54d4e00c905ca6a3084405745d98bb21b3a9a7c42504f246429a6c389269706b42635349a0f209229a3c119268b18a48a15343891a0c740c045d586a217529a0c2f10b454cfe2f0824aa67b419c83b836301be068299dc3bf0161198e1a8838f0cc54ce61d48382a66f10f401f5335802208f411880b2a66708b41f28514a6630d64997c4ff07914cb625085470a960bfc158834ca6570cb428085c8a27b0a9c08d913d017d4ca6044831903054c9e1ac83caa64b0f7c23786e4a6470a9c2b1532186a23f4298fc44308760e1284dc3eb21360d8a98ec32b0b9145a617f9168a63716a42c953198be600a298bc42507d54c566bf8fb307823e82989c33103214c462968e80a61f08cc05480cca61b163c2e2530b865e496a984c383087a0e1a983c6a706c54c161ca8360a6070c5c3504f9b9f4a0e3c7cd45f98bf21aaa980c11300554bfe2038dc8a5fb0bdc0a78172a5f70ca40828192a5f308dc17a834ca5ef10341b152f58daa0faa979c04d0005480e0d981a724061962978c3530cc54bbe28182350a414bb61c684b7221e4bae3598702a5d303e41bf86230d694a36268928ca5cf001c82885f520820df401581a9083e0444137810aa5cb0c8c0aa818ea5c74104828837d0aa606a2970c0510186006496fd18900fa4b761808172a5b7141c054850889af135c87550e986160a5487452d98656171296bc24101a14a160db84b9250a06a296ac43d0896042a969c01902ed4b4631c8118a59f0eac263520587764812966c5190982150427252cb8a324b241978506a59314642854e75810601f411c80ce85b7146427342d99cf6101473a426d85b20d0416d426b84da0d1c13552c78032048495845d58baa0d8a962c0450bc51c76369871c8bbb17742c052c38d120922960d12b06c54afe1df910ea57b0d442f252bb863a16f295cc25b25394ade34585bca56b035c22d815887e30fc422f52b3893e128c2c881550b254ac6061803aa2a705a48a9863d8bda18f2957c2a70aca1cce28a87110e654ab60db81a6a557088427983e5255314548aa80be8cc710ac141866283cb) (ReplayFast.packedGroup 6 0x521402782c7297648e27a3cdbd290d3c1675480d31dc936f66de84071e0a0d44a6d80e704f2036409481152a423d1a08ac279084e0fac36786d50c3a41043908689000647b407a91e1035215749189239032a0c3c08a808f043a172c9a1825323b93d1ea6d827929d253147a386892a6e092c1648f4aa9b70d44a888f330dce53143449210a9ab099415a85468267109c099517786a252f271ec2ab0515370e19885c88267188436981329b7b0d447828dcf1b7a389ca6a8279251a370ca6c8e3c9b8738a4a9d8e249b7b373c7828e2704f636f41a880150026536c25382c7251a546ca7b4dbd86a24a346de95371b860964a8d917703a64a72a6cc4cf29c553562138405280647ba961c03f007608f40e246d1884e09f485486d10c3e41b407c813524713c1696194d5080e0d44a888f0304fa109c8c883eb1e021b54a9b868929b23c12a9dc0150026135aa9ccf352a6e3cc2a6ad2c306a2371c6f595391bd254dca6a8decaa731014a8c91eea70713349c14e3d9c7254dc71e44fb8a1e13eaa9bc01500263712a9ad06d099e1be2a99c4cf24e14b0e6f0952725863be26e2c4d521d536f66e28dbca9bf16a4a6f9366aa5f0b1ca9755318b5215328efc4cf23bd423e82b908eaa5f09eca4e552d899e406aa95c4cf1eed54a608980f4aa4f3b340698e66aa4b13447be552384f2548612b82470d125312a8fc04919b55476268900eaa37101483995198d125282a8bc20503cd54562688e28a93709e4a4d5225880a4892a4dc2c92935544e206900aa587095c961551184ae5314a30c6570d12068ca308248a0971344825550f84b60216206836305920212a86d4c720154b0e96194c4aa17080c827504b8592412aa84c4d11d55541e34482c90491541675584cd1d49540e2678ea4aa0306b4a2d54ffa1ee158a9aad355034135f61028d7ca9af09f4a6b4eeb9dd63ac2a7ec27904fa3e02a06d40d04c951260039448a5374a6ca2d54fb9c5e03546dd4133826647b2a7cc04b02f653c485454f79c4a148c7144dc581a63712a7ac54705fe0992a79d1ed23c2023c001519f8abe467aa78c61f01f14e0e37c8725270553be1648c8ca9db3a8c0698ee2a9d717c43ab5379880e4de2a74c279298a1a248d34eed9dda034c75954e78bc248e2a72c3c72671538e37a828320824992a70c2c91da1537e2c894dd864a1722775c0d31dd5536e2659414a9b30b2491c54d79c9a09e476754d38b36534aa6ac27d251949e61c49278a9a709342a65045858e09e41019044a9a309e483254cf81a63b72792c25b1e49533633f86eb2379439e20393ad21ce1aaaa58c1b52961532ea6286890492195c0d181d324e1532619785050b8d531e12d835127d5531620394a0a98709e48d854c181ba03c2a5fc2831bf952f602782c7267f09e499f54bb86a21782a5cc4cf257952de628918919c552d608980e2a9670e5498054b1a0ae49d2a53c351294d52be32d8280a95b057c07254ab88be165a10bc4cd042d33f60248cfca953012468954a780065282a52c3512145528e164824aa07f0b1c81f54a18daa1aac91253d38d521b4c9125271880e0d449e99270a93f0b1c883549d840242b2099c13307dd526e10190aca933117c2cc54979cf203547d754959cf2034c76954938646063a90cc1b524313b1e7d780d71da5390e76380d701aa390a763cec701a63962373ce5701a63b1235fc6bf0dcd5176a2e86fca0e30b242689070a1af04a407390d6a4e3101c93854919e56035c762548f8cf20822a46c40721b5522ea4580d701aa3922a45cee101a63a82a44c6d72276046aa43ce1f01aa36caa42ce1f01ae36fa6e0c1a303a609226d3d4851b8203546d354858252035c6e046d98db21042a41cdbf01a636ca95fd2bf20d13ba675780d31dd1520602481ef20bd37066da80d31b8148861df9220a88b51140da865920ee516aa3fc1b5238d51f66f7947b83de44029abc25d26ad51e62029316a8370d4ca0d547780924a4a852d417214a4c5aa3ac6150cfd51ce11e80cca8e3033401c546f858e07bc9a4546da2221d2aa35c25719dd51a60dd86038cd61c5a04cc0990c061bdaa33c443088e4ac2a32c6870491518e12d93f0a8c3074400151078402441aa2fc353009a178a83ed07d28b5517632b945b84ae0682a2cc27928af06cca2ad07d0341514e1548264a8a3012c2f2544f809a179204ec6030139508e1df9422a89b1a1c9f852c3858e4b0a30bc04f0c2d49ce1a99272a89707e48f05445836a5112848d09107dd51260618038a6db0d4c9b65447818601eaa22c2790351370e6dc80d31b85510e07980f905320472a20c2e322ad50fe13d9186a87b0444071543b871a3212a1ccf0f036e3bcaa1bc405242944b6203825722594d569aa80e28c2f000c30b86d507d950d60dc9062a8670e3c97b54318cae4a1a88fc405223d50be203911ea85b0e3c887537788124ddaa15c405080e3892a14c1270071509e119834ca84b386c65d85f9880e06e40898395275a17e4015542383f241a2a10c42506fd176621285d9262d507e2cd8590a83b0cb40c7541b8bbe4c5aa0cc407071a447e1b1911f282f10941be5415a6d61bf2093c127089600f2a09c17300f548969128362a82310dc1c2540f89a2366aa06c34905fa0bec067807aa8170bcc133540986a249c2a03d185221d))) (q (q (ReplayFast.packedGroup 6 0x5c406492dd032a05cc1a082fd1046083c54248238d8205c489280c902e60d0415690f1032a208c10781d11525208e89286c1006600b40b880c900d206541378341041e209453f882110462a445ecc017033a03ec4d1c3dd17b11b060cd819513461b044d549a985ee0b524d1d2dd032a066c4d281cb134e4e744d1817305fa2f8c4d451258332066c0ca898d184e066c0ca8199131a27ac36089f1039627b419391178466083a5f1c19d17c60b1c5f44c2780e245ca0bac07302e930660618c18984b00e415586ac98330ca40c84c11a22e159a5e9c35f07d230325e7c35b22492f365e68c0d179e10346134bcd97a62f342048c1097a710142038bd297bf30645ef8425184942ee17e82648d5b0c041a682370d591c2e0a186c185ee432a356c23900710f768d990ba876f06640cb819b032a275401689a080b706d41c686ad25da443c8fc86b508de42c40d3837b00b60f741db86c10e2a080c385555986320602aabc0490bad55560db839325e1554e1aa85e2a967117c9b351c98e424104828842304f647249155109a41a06dc88494b2a87f108ca1f55519db23f6422b8fe2aa9f3b1479a84571e5548be8cd84251e4d3dfe86e8e609ecb3dcc7be84571d993d7e7bf8f5f1eca10246ee4f7f9efe48bc6f14f7f881a101c7bf554d8872552e21e8382aa93063c05755478a5a1cc2aa1c2df2a8555162a98e60aa870a7434b5541814e063233ec67d0ead4cf612080cc8be717cc0d9933d005554fe29283faaa7b139c27183030b6154e6292841907f154c621e8372aa1b131ca7bc4c1047e070aa79c56b089a042ca71c109298f0ca4145545385fa514aa53c26d05ae0c8c0ac548d85e60992a21c26b11894fbe15882b5098d4f7e46588d506f2237a895c43b06e50d868958360a73f0114847537d84063602984d1650301125e1a881d984f207647758496a30f0e3c0d99186a5eb0c549be4745890a1d1292ac3530bc5104e2398412a17b174485e437b86a60dea1ebc3d7273d480629292008d5f080c26786aea3230acc133517784020134a6841d98bca4cfc0ec94d0a0bb0d6482e5133878e4c22888c2f505a9435e2d485908da31014a5343a98b52151a09bc3a9098d04ce1a8913321ad04c621381330da21a1c91c8131026e187436783eea1af45dc7bd50d582f620aa098d1ed02621b4213bc3c72316426c1c1411584ee0454a4a90d7022a09dc86a84071e0a549c21183eb0daa1a24a869230a1af09dc08a948289f713ec37050d584ee0454a7b4eed8b524352600c27b05012df628c84c08e7f0ec4963427784ee1cfc2038df28e7f1cfc02782771f6e4d0421192f48e7f3bb413b8fa08c2f16a427242778c2e1cfc13b8571009e0b1ca6395388c2f1cfc12b840706a2185a39fcde11c4e0d442f0c04f0bc24842370d0512082443c92a81a68dbb04dc1f745f183d213a2200c5232a610cde1a893fe822b17c42038337022a1094200827709963edc1f38eed01ce10e41ae93ef0a5210747a8828d05062df22f8cdf30803045421290d70be2101ca0c85d9262e506c36786d529e6187439086891ef609f48c884008be3378408a8337084a09dc13c85f107fe10147138e250a461cfa2f8c2791dd6506a19bc115084a523419b440184fa15742ad824701f20a8404893df0acd0cde08a842521ae09dc2b8835121b61be424d85e50802187c84c86b318020fbca10941708fa0f541c784590dc21b7488885f10d3a510c19b80910301125e13c86f50bca41bc82081d7035504567768fa1092e538c20390d71dda0d4408a8ff4aa3719543438dc0a7df004c00a90eb1f691cfe2d4873ea267013c368473f8a9a151c126855f048e1156899855a84ef1cfc13b84551d56034c773445584ee3ee422a93ef080e506ca7982771ef954461c681b5230d4fbe13b8e2888ab3bb413b8f2906a23bb413b8e1d080e095ca5d912721b64a7430a93ee84ef1cfc22a94950592134422a82770e7e4a9434482492a1b095c37354038846500c83d54f79dda533ea678e94a9e7101c98b86d50d121b3c820861d20a21094003800d04f20df40d581a901ea091c07c85d907120e3c0fc8093035a044412b8179077e00fc05a8c3ca17706540cc80f088ab115413b84d1080e42ec21290daa1773bb47d0445584ee101c22a84250aff134486d445588aa125e7768f6888ab0d4413c928c84ef1cfca418df329c61094268873f06a20b24946849b0dee1bf486d82770d66188436990bb25e61004a0b8c0107de0e3c1c584550afe125c88885f10302510a2bfc5cb0b9a15fa311c623216253caa74c389282d538e7768e108e7f1cfc02794e31c52101c9a086d52046534e21183ea8e7f538c7768ff68b0341b439f824929a61602a71c04f29b7134495e54bb89a23fdaa45c4571fed3bb61f38eeca90b16a427141338266178aa0acf35099a3cba9bcc4d51f7149c626784d120393bb67768dbd24e2133c7d95271a4e237ca776cdbd1dda37ca7a3c3450b913bb61a89379298a0f1c9798d7e9dd314642624dbd9dd236f4a7e8f4706a23bb412b9193048e1a1c34485e303aa1bf2776cdbd1e553bae0ee81db21593ba6a458f471b7a0d44a428ee9282a3baa774c27b251a505495c8ee92a6e3bb2a45cdbd1ee549560d69254a90b3d1c6de948b2a3a013ca9b82c72a193d1e7138f471b7a) (ReplayFast.packedGroup 6 0x1ae0ca819700d2007c0178031076e29640cd89a10066294424a86b7013201ac52d4099832e06543f387eb0336268403cc0a3002e03ec146406b80ca025c1ce406586f201e2018c02f00d2125419e81970336065400f803100ca268452c8033267a294452f84af00d6296c066930f0472295452980990cce1c3c28b4099867a0ce40dd81bd040207bc5d6406b895e066c0ca8197134212540358a63065602641eb903d14aa13b4119821481330cac15687150d2a0e741bc8a5d02020a3a035c4af032a065c3f48495067a0ce40cc826f09e201ac28a84d10e2a1c5c34a866b073a06ec1bc86f90dfa297430f90b1020203dc1408bb480d7125419e8335092213c428a87530b7900c60178031005e01a40cb819b032a268452c803314a201ac04bc4b1089a2982035c19700d20654017819b134200cc064803514b201ac00f8097273629541008203178a3ba45e34097832e06545288495067a0ce40dd86650cd2199c34586790d2a1c3c1ce837707a2065c0ca8a510fd20efc19e83350922066c276903d14be140c27f8a5514c608242de804d09a20262035c06b032e0654034802f006201e62208a5c80d7107c1c3802f00d2065c0ca806514b2296c1bc8bbf033601a40ca819700d601343f387eb04de025c302861f0c6601e482c8be518060b1c09c4079833206540788bdc80d708045fe4065805e00c619480fd032500be0348199032e06544ea832900ca064c0348065032e06640ca89d5005e1e3c0cd898b0f26040c00b803113b208e403580cc806306640cb80690f1e1e4c0ca89d50206019401780170336262c01880cd069208cc4ed81cb13be05448654031832e0664034878f0f2606544ea810300ca00bc00b804304de41645e08be70062301416386310d0900c61008bfe805f065c0cc819b1316007c00c802f00624cf44eb89e113ce12bc8b989d90af207bc2628bb280cb065c0cc80690f221e3c0cd898b032a27543c980c3014e027c4f18079020604140c2801713ca00c44f0838106f22f945d88bef009e07bc2fe806480f3065c0cc8069032a27541948289032e0664034819b131606544ea80a513b601e44ec81cb13be0ca41a382af05520aac4ee89d7033a0b5c5e58be904b62fcc2d4928280f3065c0cc819b00d2262c0618079068e1c2a03cc197033201a40ca89d506520a22034c079065204fca29806900f20ca43d58141015605bc0c28288815705043d587690d8201e4194819903360bdc1448185104a1d8c3af8799015645bc00b48258ed21b0403c8199014a027c8b7860282831da436080690332066c0a0834905ee4e6c0668798828301e43d587690d8201a41948199103e05bc1a6814125a605240a68233104708c401c47ab8ed21b04034807904de0d2c1a382ab0f564b4ca3847ab82de207c0c287aa903f050c0b747ab8f56029404f819925a6180e0a4814d829a180c00b47ab8332066c3b08995131e26444cc819d03a2268a3ccc9931322072c4cc47698d8201a403c832906021c2c356830125a51c2e1a581f68d8301e4351c3290d4501a603c832900d21a8e156814781fa0a22034c01900f20ca40cc819b00d2030c02887630ebe005c09fc103027e063a034c0790652051c0648069069a05b460c406980f2051c064870b00d201c400c83290332306409f81490d46005c107814c8d4743b4301c7a103961e9a0a6c7a503961eaa0a4c7b90f76005a0a3c01900f20ca40cc819b184a00e44c8939d1326072c4cc8143032101e60cc8079032a066c4c6814900e227ac06480c30d8200643cc8795028e27c40e5939b13d905260ca819900f21e643ca86c10c06206c4f5876902ee0bdc18282fd13e227f44f781cb13da1a8c4f4819d179605240a68be917ee096c9b38bf28d474e7489086a290370c040fb4769832a06640cd898d005e27a401889f300362a1496982f705fa27c44f781cb033a27b498789f70ed227e421d89fb07020de45f74769832a06641af83bd13e9180e0cd8195033201e44c68349047208cc4f589ed039627c496986c1032a066403c87990f2a051a2bcc33d067212bc8ba860303790f7611c81f680f30ab41b7807902ed0dbe1a0828a829b0654164857917d2067440c881b150605260a68149002d01e636082ad088201e440f8019033606541b787670ed2451c0a3812713561a8c0e589a686df1b04156844100f2207c0b68195018600d4064807321e20d34193836f1062072c412436f832a2a44417801904de0dbc2238a8086df06541ff835f06de2ef44118821228e45641ee482384022fea1eecbdb181a2ef41aa804d07b9207e0298019033606544d2881d103e2a3401a807322b2005c5438a890292111c5478a8b06de2f4a03cc6c100a60064220819b032a01e403889af0ece1da44d990590896111c4d6836f179e26c41af8bdb181a10941c28c0a8d83208c3608199033606540b88019018626340578a93055a03ec35181269527066c0ca87670ed2005a41dc83b1072005a41ac833106a005a548ca9f03962a52542cbaf03de2fb2540caa303962a62417ca9703962a82411c6c100a205c2360d1250d8200cc01692dd02e201a40648823105e0d040b94a7f905a20c400b482f855a43c40ca826f069a0bf453f81cd039620b4417883115022f6454d4a7f855a065440e881f002e03ec14448238d82)) (q (ReplayFast.packedGroup 6 0x303601080270ef9302e6068c1918052f1e42888cb0fee23640138bc697ff0b5c60588c510a22324465802717fe300c62681b504f63342626c2c91939302e605885710be216c1228c259832327c650838d194930667cd8c1187260e547ca4c0d98fa3c241c98f0e9817302c44088f3122206740138c7d191609ec63d4c0b98162fcc013824511060674a1c4c0b97fe067443f82451807323c0da8ca497ff53bc63e4bfd8256391a5fdc84d033a21ea5fbc27904f636ea5f9c857004e23d25eecbdd11952fbe5f18bed004e324c6508c571902511465c4bed90ae03b44364bdd91ea217c497892b01da2f3c06f8bdd14b52f9e5f6837910ce2f9c4454bed90da22445f3c027033a318a0ddc43917ca2f8c0dd4be597ca23fc074883c97cb03ac076882a97c73a1c74c839518d506ee21c81bb10be24bc5e78e55036631aa5eec1b318992f6e1228dac900b1ffc406837910092f6606f80db10112f4e05490ec979f399473884231cd12f2e3cd81a50f4d2f1e3d6944111912f1643f80710ff52efe43d80710fe52ef617182ed05d22bda5dacae308de2b725d8c2c5091a2ec25d9c2ab152d2ec616382c9175f05fca7585ba975b174411586969563121c2468978954b14bc150856295470c7c9284aa1884a40aa54fc013001e09b41908924953b09e44504a9ba76e141a54cd4eb21852a3e2518013151d2a5e195828a952b10ec2199257031d2a4e47f837911e92a46118820e951f110c21e83f8951b0eec1ba4a8b80260424929810e951306cc22c460b83de42ca25ec4bd038d16961ef8475017a16943a1860a950f08041018512950b068c889836295070fa4607840e9503038406f878e94c7260c4b2852f11d92986251826b056653d252fc0130012003c48d812d14fd29760e3844b056e53da52dcdc71b96313c6e98395036e217a52cc0130216258c4ac87c911fa03b4aa24a578766295452c8c7f19020e3452b4a5994aa06dc77a839514af24e4256893694ab21cc43a84ab10bd294e4a8837912710286050819094a30be416b4a019bb2096c7a449fd924613e445149fb9e3a3c6479b840d1ba127de31f816693eb097467249f39c4a095c7da4731854e14ac39849f185ea07da4f7c033038527b612c8df293d727ac12b825d1f8127ae71a82591bed27a606f811c93cf0a84371852d18212796009800f294d278e117821093bf128c2a68de893bb54d412449db8a36142a4ecc009001e511a4ebc63f03912756009800f05e6529a4dac921123e14ac48b49b390120d7c40149b1911a018c4a049af80ba017c44349ad893e26b236cc47b07d21b6437249ad89c626ae11d81f6934f007c08d49a3814e13fc1e6447d88fa01961e98064934336e46f482791bf5267e2518009263e22344d1843f087a110421a88990706220c3d0828d134221fc4cf9337007608f40e283430562064c43e854b103a14bc06f80e91b71268e004931f26ba004c448838508920e9c2258899038e1e8442589a5134e4b5443f89a30aa603b42568e9118ea4d8c73049a7870a112c00982a929c60a324d2c1c710961e8444c888d094621f42a5852f01be1eac6eb81b91c69268e22587a108922264448801325aa21fc2a980ed1d6d2686004931f26ba22341e3843d087e110421a888311321e84146887f133e4cdc01d92b1047a029c1de8521103a221c44b80e906be12ac746499f838e212c25880271333325c668827b19492636097914e845b08b405f498b888e0422493c185021124960ac82f705ad20c60248d0e905f09e4412c1ab216e03e23f5c4cd25291fa634086cf2351184e21180070d021a1c82886d30c251f9e18281728f571e4c63e8c8904b6313a3c9c79319520974629479384b2095c62e4769999e321412c8ca48ea7118c1fe474d8a4a1c5e20c86c48cbb0d6c32e470b8402181a0a6c14d02921c0448f414d8dbe05340e5870111311b7e3d3870111791b16a9883f88d83069c35dd0ab06fd1a7e4928927094d1a56004800b094d1a168f6929723c119e68fa85988cd7172c18b91428cd300648a246678746504219cc007067119961ff90a48cbb149c866463386a20ed48514631809207bc90991c68c2746ac915460581ba1eba2fec0db148515e68b2817c8a2f09649f145158b961a82248c1b3034111661a983d7a0ae069a1e2cab1136a008c50043b7aaa619820b7c16f21690e760f7906a8703083c286436b84ae4a6a19ec353219d0ce61b583fa8137026c32e81a6866b06cc831428f880a5002140c50304210856aa98654837b07bc12b887c837706ec5ba80eb153906ee07680e9154905be821828082a309140d54147804e267a0a0c201034d04fe1c984b925d60df2081c43f01f711141fc40f78882111c1fc40ab80360dd2051c23d01a10286194810b0319027e085818e812f161c2e24079890a15dc2dd874d0b4501ae01284b10c2602fa034cedd29163fb2032c46900631a7c36f8458805f00bc15680310652051a018c031005e01a40cb819b032a26841db87eb0fce0194050801701f60c9c156828880cb065c0348195005e066c4d0803314a200c406187e714b21fac1db8495067a0ce4248801f14aa01ac3628097013e019403c8a5a813f1f9c3f58087055a0e7435d866b0376080c1e28a5b0146005c07d828f06820c7c1ee8a570396294a04cc3790789) (q (ReplayFast.packedGroup 6 0x2aca24ac311062e2b0a249c4850b9628342de875509261c7455f8ab908d20f6c2f744938332124c24a8a21144e28a41af8a6e8e3b088c2428a0d0b7a1d5c2e590c905c2288c013871c941b0c4418b8b448e3b12142e585bd0ea21d5c31490c902360b840768b448a67172c38e82230a662d8c5ad8a2b16a211fc23483db03320c4417086a08e3b172c5658add176a2834574831707b6066494a453385ce088c0ce853316de2e0451b831108fe0664a3445338b960c5c2998b91171628f423f846907b606643504533848a3c1c7888f0d080a0fac38e8532931b172c4c68b7516ae2e645228b8715a6066406f8223033a097a4c6c5cb090a26345a38b4f156e289418b82e10446066486c498d931a2b345628ad114d62b524c6c2e70446067450b898d16e628445214a1796ee291c508c1990e89263624283e91e722fc42aa8b69062251a2372caff14d229d45328af914222ef40cb86e514322ab45978b13004e2632372c5cb090a29b41ed8afb0dca285c5558629004e047257fcb0d16062ccc5988b25162a2c74596824507d20d7c7cc4a6994d22be65828b1715f22c645878a6b163529a62e58a6914322c9c5568b21165e2bfc0cc802708de0f6c23f913713d129a65348a6c95f70f6c2e5835f08de29bc5098b0b0332103a537c4850b960c5c2aa8c1321e529a60bb805714d129b658f8b23160e2c4457d8a6b87d215541228fbc94d312142e583db14ce2c2450b8b29062e15540cc846921e5299e1ed8bcd0d7f0ee423786be94cb29945348a6714de29d45368a6b062e0f6c5e685cb090a15548794541856a1504133557b863a16ea4ebc9d702d10ea622e8523075150c621e843f16f91c7e12e91bd036a50c438f5579871a4bdaabbc38d10bd435e29184d521ad54fe20c953eaaeb0d4c24d5573864a171a31ec2250c790ce620c852506da0ce41b9557181aa10cc090810aaa8b442caa2915a98934b541c24c3b86b232da099cc49187231040998c3aa1eb020427490f50fcd47ee02891faa4431c24910917caadf149c1ad90c699fb013c67e556d82f2107c087556ba63e0fe2ab4c4cd093543a612b8fbb080e3e72349c2df048a43a434982ceaacf3d7c0d989faaacb088c173833ea293112c223837307791d1e14c80ed023110462d18747082110b634e86db085918e606d82e9229218e40b35563a78a10ec8f1556186b2129a2efc5df07d5533612d94cd246151d612394752969557e1dd8aeeaabb0d041a4820eaa2f0134a8b555b82ba0564aa2c2f702ed54d698f8372a80f02a49f2516b84b207bc8b5527d840649f292fc2a905160d04133520d84f648328cbc393280e465a015d25f005553de0da827b28a953d60ac925102b548f691e8f3486c30e3c0d98360a7ef10d49fb54ef872a06e41b054eb9d5210dc7fa521f8a1a0e1c2d9921ea9c70cc40c74a79890a29e2909c4852425529e320817ea5a3037423992d102cd18f68af805d0c790a1e14b81a5050d02661ea80988c1f066423980dd0c1d0a8629782a0a917029c9d854698b960b7c2be90d8a8a745d401284af28d119f6861867d0411510623f83170aa216ec8ec856482d311e41788168a87703742398164a8730c542458182a507008c941541197ee438c6d55401865e17129dbc1b3273b09ec83e5097a12e10fc8eb5363863e4be29aec2f9069944fe1f18023053e036c89f533380be036c6155155a6664554116518d8022463296ec48907aa17ba969c19708f249a437752a986be1bb20bac30502e94a6e1d5837285430a842b3529787f2117294ac47f23852e76187818094f3153c2dd4a1194f2284406e8afc94f3038406d8a1694eb2e7453c8a7308ce29d253cc46908de29e25cec47308ee11b45ce529181d24a0e14c811aa4a7122c87f52518646064a885d10b2241484e2aa85ba8133120c04c4097864a025a116c3e5045927a614f89e8a40f4594835503d81be40f2835c0eb023540f61f1829f252139be1798321069931ce28c91408adb2f3c7288e631cde096446f456b85720abc15d856d0f6611245f982b5055e15b446282bb0ad6002415c8c7297df303481e875e8adb2fbc2b584a30026002415c82af057610fc22484450ada042c01f837307f242948fa905720d6044c871c27d21c547d68598c029f133e2412c8f56a3db1eac46251aba356481c63a51b39152253c27989568c07004c004800f0c0546ae859828319552f2e5e587b2a0d7415c3d987c920d63d7a8d4c2df05d624828b9c501042145be1a5834321da084404384ed255145667c281b91dfd451e48292670ef131ce01f87aa97df2fbc15a82b910a215ac00482af057610fc224803f18e545167538e5704b239e2639c79b0026042c5f68c6318ce0964639512584f63a3673b84231cf52fbe00f82b905761e6c0098009055e10fc22484450ada042c5f6885f070a0dcc5f7838f07263a32889ce831cc2096475f50cf8ed6432e011885ea16b095c64250b384fa09e464d50aba15631c2852d0a5133242ae63181b518c9429682b906b1ca2428e0dc8e6aa0d706cc0db827b1e7d415ea1c81b303723d5281ec0250f79374e6e381b71ba5239648188e5048a246a7e0c1b519053e6e64f838d1941317e12b827b18bd3e560da8c91071a324a78ec1b518a1333e640943b18fd300e6018c7c9953219c42f837910d9) (ReplayFast.packedGroup 6 0x222424a889490bb0054085886f10ba1e7c42c80df132303b45ed478786ae0d643488ccf0f0e1e7a4c7c35706b2223c4c7886a92871eec02048c78a661ec4142c23f05091ec6020844d012e1ec422488cf087e0d5c1ac800b007e21540138ccf0f6e1eee21f801529e60a323dbc7b110aa009c471801506ae0d6408588c701da3e546384533812e010400a800b08921134222843f06b60d5c2b782b9055e136c01f810b0a66233c47188dd0f62234c463885506be03b4ab38c688a67002c01f835706b21eac2998c190f0e1edc12287ba8a670d6c1ab892d0a6621823c3c35706b23064013885d048a2162346c00b007e202c49687cd128623744358787004e4cca2a0c25704ba3a02242d5670f55097e2e590f28083010404bc2ff0a81010612f856b028e13740048041012e10fc222844d08921eb43d0879b070a0dcc3de803f131d025e2b5814709ba004c21f844508921a344288869090a037ca798097051a216c5f68bdb10ad1a360888009089200fc2228373087e0e14346892b111a23644c7c19d0d211a360888009089200fc2228373087e0e1400984a307f215ac2b794f3051a1a340138bdc8d1b0a343358c032156037c85988c48083010412f448580120dcc00984a307f22144434885f01be162c26d886287bf3034335426181b6037446c4147847e0712020c4dd0ad6128c009855f089a111421f856f0892040ca798529051a01041df92ef0dda09843e787ad0f661f8c3d087a7090a1554173821b028e1d145fa8c0904ae2f5a0a3c38500120dcc26e850f09da1484120823f09b6051a130c28d070a00241b984dd0332098447e888d12b223644b488ad01da0b9c10d8bcf04061d12130c199051a0e1426e898f12f2224447f88df11620b9c14c80df04360f7ca08868d04c1263e0cc828d09ba143c4c780ed118a243406f85cb090a145426d88f8931f06641468bcf131e21fc45088c5121a0b9c10d831b053e037c2e59346931f24cc06f88ef113e15540d28e911d6e4bb474e493397ee36b2376c28d127e24ac46588f50f7a24bc06f80ed0aaa36ea020c28d0b5211740208933125623d43de892f07d203b4750404189b60e14004837300821f243e787c30f8a0d7c1bc8fd080830a341c284dd0b5e16a43768345048208fc0208bfe8ddb0a341c280090a4207141a69139007e0cb40dd8be517ce4f7a35fc3d50b96122435f46918d1e333c1ca838f1e451a3e63f8f1b036e3bd22fec19d189e17f453880df13c117f607085fc8cd7316c78e8c4e8a2b0f6c23792a887bf172c18d9142850f172c86c4285857207120a3c041050a0a1c0a3866b07be1454521466b96122dcc5a5819d199d14561ef8b9b17324e5c5a043df999e3e5464b81a515ea067459d428787be145414380210cd6333c7ca8c97196206941af8af3033a2cda335c0210cd62cd45788b4301be0b9c2e58317268919ae1518313034a4e546488c97192603b425992eb23890a1e15181990d1e270c4e289cb13a62744173831301da19ac34882868d1f009c6678f95192e32c40d2835f138d145628a89c1139227340ce8027199d14560108515168e2c1459e8b7901be0b9c18d85cb268914566678f9519620d7c5a4819d160d0f7e1ef8a1b144228cc4cb8a13146228ec18d829d08de0f6c0cd82e70a290f7e1ef8991132a264c4cd899d033a06941af8ef487bf0a5c0cd868f144a28745248a1514820c4c2e582e708de0f7c350468f804a333c7ca8c97196206941af8a1e850b01044de828513fe283c5028a031412281c4c782e70b960c5c14a846f07b6066c35042858d1e0a145538ac7156a2b14030903c8d1f06644db89bb137e26e406f846f07b60d7c2e586ec850b0a640cc868f07c60a140768aeb155a2ed455e85cb062e0b9c350468f853206645548ab7159e2b5c173846f07be172c981428587c6008c9418ccf0c4a18ac314868f0bda03041428aaf00c22b82142c2990332172c18b866b264a0a141288ab8937b2aac5718ac915ce282c56889bd157603b40cc829925060b9c314866a828f28340a389ce941b00940108a42931b359c0d98c428f331c748ac8c988e3b06cc0da8ccc878b0f1401380250f311b968188e33081240922dfcdf51bf610146f7458b86be37bc7058e0504b246622c1cc550a770e4c700453393f627ac0da8f5e89b3374471682591be9124e18b85be881f3414a358d1484bf097c2b7853b2709097e2cd855f06960d1c14982bb056a0ae4157852109b2136c26e84ed094e14ec224843f088a16c42c5836d0ae2160c29385890dca103c249825f16aa2b045ac8b5d16ce2d345b08b6505c20c2c11183db08d20d7c23d83e9181e1a8212fc53304be2de45bd8b8516fe28ec24a8b828a672b845768ae715ae2bac507849587b60d7c06f8a8284bf088c0ce849504be2e3c5c48b9517262e341f4835f1e31097e122830b17d63c1c788869304be103409480db0fce29f224aca49149628fc526824506be3c1a249c199147628b45078a3f033a09145f4440f931a14cc249840f092a15549b98c28892b06645028a35147206741f48bf0881f0b9c24285cb092a088c3a2871d16e22dac5b68a2f07b60d7c06f840e8e3b172c18892b72a8512562e584950b7a1d543ab90c904361c74506846908de2b92506cadf08ce2b6a38ec5cb0bde4b741ed8ad925de))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac3148aa5104e26040848795051a2f9499182a71d62102408c498187fe29824aac849002620f44c0855512aa20aa4c0c097104e004c00780090b1a29fc4c0810f105609147418be5089a1e524c0c01312ab25541464977839620724b3c89d0396230a4aac44d0211250e0a789a8927b2ac418e8bae926b46cc93684f909ea2602498c2f503e626b2097ca5f025e04ac420492d8ba2173c4bf491394c2152a467c691119e06e40d98f60919f205465846bf894e07dc431886710d2217c43c80570d7d231e19783210b2520567ca8cce901f0f8c1f283d9172d201e04594389003069427a8d768fc30c7c145477f8906231a335cbef2155167e6c381151b211046335877f1ba510060448d9e86c305e420f8be501de1eca19dc23b0a410ad62468514821b1d0c2cf400b8b52148c2a38401056a4da4005402f8ad21482005c5230b52151c20082b509aa14a42b88eed09ca1044008800b06ae00541ad843f119e0d844899331066224b42cb83bd08be015c22684490252249c0a2810d0b9201ec28d80cf069a007c01782dd1002275c49e896712aa25dc3f0915708e6120c1ea80dd0676052a400c80b102a203c40088070b9a11c42cf848307aa49a2496c8cf08220d6c489833109aa16a427285230a8e100415a82f3069a146c6e1491389aa16a4291859321ae055422f4361919e13542d4852306c2164c97290d686c3233c208801109aa16a427285230a8e100415a933129c64ec41b091a511a708d49134361919e538c09485230b52151c77684d5082210fc1ab85290ae2165c0a283bd00ae0d844bb89d7101d0d8620088cf0a4616a42a393b11dda13542088357077a002ca718597028a4384061856906b20ed412688d306c123de18f8288919f100429185a90a8e0ad477684d509ca1044467835b06b213542d4852311ee244c2c9892d08be0f2428d91a4925b004405a80b1046639ba489c357077a0d6c00a80112662163c058845f00e6055a47bc01121ae4d9c99882f3064a02d4a1380b0919f16a429185470ad216a4291854708020ad448985230b52151c2088449001623dc467491389aa16a40a384e491ef113401f48cf88220d5c00580111dda16a4291854708020ad4a0683bc8d2b109c14188fe8823104420085a909aa148c2c982f329a910462088eed09aa16a427283b50a46151c20082b5049a15a42268449087e233ca9b8695094e13fc2e0851b06e60e1c14581c5069a53cc01f82fd11a621b447f87cf125e25644068c0b214a037487148d391a61094213922f1faa50947ff48d387ce162c4698423233631ac74c8e771d0e06e489648d398ea398475b94ef1d2110462088361883e148ca9b83f909aa1a5477685a909ca0ed42a38401056a09342b4844d0892051c01f8373070a53cc1b088d30856332c79c902929de3f921b0ce591cd23a5c745836118dd234e7d18f211ff2384ca228f6a919f3d1c29048c787aa4b4a208c4d50b52148c2a384010a5215c4226843f118e0bf4253895908221f3c06e880c918f100429185a929a910464ac897511220bbc2388410912b1a3c65881b519211b5e36b8893a2760462444c3c1099a4152442d07920e521be8fb957490cb006482e485d858e216612c91a120e52156207825b04b2338241ac44907091fbe35486d324491f061d192048f77014406195488f6f49ac821927c8f630e84a9a47a580864a4a3cfc0b1283a02ca3c3c00d000a1d323bfc1b3037237923b6cf3704b63c322c5cdb10b1636ea346c68d1b723a3c2038eae8d1b1a346da840d1d151d8e0dc89ea8e33397c729825b1b511a3620484051b5d0436086810b01a60642249c555092517f62fe8b0105c22d4a2fec2ef05d60b9457b45a78b4e2cac1738b5e8b4f0bbc1758afc84c70de45f14167853e0ba406d826302cd162e2118db48b0727a4a3685a68a7714ec185831116fd14ee5c7831716d914ce29880e10e31125624a853308e211cc53b4533892a29cc23c8b9e892b11bc23a847714f5104e0ca8199179a27e2157c2d10b250a161ac80a7079501061428097008200540058449089a111421f849509b613741ad8011007e104c120921701a2020c3f392fd0286249c15788cf110a218449687c1126224d441a819d01d60fa472c42af80821134224800b007e11141ab84db012e13741ac877f012e010400584dd06ae1134224803f088a10fc1ac82af0a661ec44c7853b04ae160c703453b86ae372c34780df0f3d0abe1ad83570ade0abc29d89fb0d1e21aa29dc53306ae0d643db89eb0f56095c29d4413889a1124020800b007e025c22284db09ba004403f878723461a342fe8413001600fc1ad83570f4a14cc3b1852910aa21944fd82570b15104e157856f0a521d8c42a876d0f3e1fbc14f84128f4b1d8c42a876d10b21e7c3f782950827008c209476386ae0d6434887631f2a32c23b1c025004e1d8a3c3c00b002201fc01e835706b2468c2fe877f8f0e1e9434845fd801600f4467888510c21dfc2fe80210f811e963c387a5033a23741af88d28f4b223c1af88888f0f21ac1af88648a670d5c1ac8c24892b010421f8445089a112429988c7092a24b43e0891301be1eec3e08931002a042c4c888f6892b231c2998041001611242268445087e0d6c1ab8285007e250c3c384db09ba16a44c7845d10ba2e8c0ce87a51126) (ReplayFast.packedGroup 6 0x43240c08219010e07f441a49a98b9a065415982b711be21b417585a30e821d2c32090c903020874111808711624e84448499597ca11343e7464392e214b446f410d907a093c192858f12d621642c38975051a190c47f852902192166094812d05aa0bdc406410d862a120423585710219190e127883d051a23fc321885904d6237a42cce530e8f15046d64643862a163c4b58587064a15c43a38e7104e2190c135911311bd190e240897508d614a442c88df05e60b54094810d82fe043432148598a5225d42e681950946093417585490b4615ac3a0874b0c8243240c1821903f6021c41ac34d2aba22c23a3c27b1ccd150e1ff800a849f128c009849f049e216441a89790e8e0a3447f827b04fa15444b8856b132a237c04b85930b220afca0584510a860fe473490910491265614688ff04fa09ec4ca47478e8e20d44bc831d10b22ac42518013093e15c40738a8b021e042445882ad0fc2164c48c82c7039605fc448864909ba1d544b684f30b79265e461854f11792616491854f123d20d642c824f0e8e26141468993132226a441a8555132e16a41468993132220d42aa89b7049a265c25184450a9926de2aa8993132215aca4688c4906b0a344c989910ad6128c009890d04f609f44ca88ef2816150c1fc8835179d26564ca8e509353093c4c2828d1326264442c84a3093e164c04b89a9121a248c12288ee9353093c4c2828d1326264424f84a3106a164c04b8747002615544cb853f07f2113414688fd118a0d843d980df0b15265e14684a300260024226844906c211141b983f90d1a23f24c2c4a30026127c0878109055a1f842c985a91309259e4b38922930b004c0878109055a0a2c1a283090fc22a2c0738859049e1d1c5588195089a497c4ce8997038626142e5854f123e22f443a82c7135126160ca89231186261443c82c70b9e26a610e94a72a85266e4cd825704b238624cdcf251b99265e00981210211263e26c893d8eda095c26c4859849e004c42c893d0846263c0878109089a265c92f899b1e1a3eec6fa825d133b23bc2a788e89337004c1278859127a263c08484a301ed265e1278859127a263c0098109021e0ab43f0849f09464c6a4c7c42b1cf124f642c824f0e8e263c146893d132620d44c849938a9e154c4864991930a1554483493d851a39dc49e8361121a153c2268906931f004c084889d1f4124f673b82831e9d1216251801300121214084485992f2093c3a384a30026002442c810901ee1216223844b02421134530895906e6297446f854b090a21b242cc28d11fe15444b8844d0f9e03a473c48179a9a35ba177c2b12815093e7db874700260bbc42c898f127a0afc00984a307f22ac42b8828d102e243447f83612af61d54324824f26862644212889d293a3dba4c8d49d1f01093e5588571051a243418e8817057e004c25183f9032a129409489911f023ce482290ad03f6093c46290ef05e605cc481812d0ff5264602782bf0496554c343498f802609bc0878ea904f23dea077c0ef058e246242cc01305de1d1c42c826f021e263c48c80ef1d51263e1228ea901d203bc3e788df089a298242cc49f0946164c2cd82ef00122164799898f048e19fc37585a9203e45ac9198d2b151a3f824c7cf331303095c713489d88960e1242cc01309460fe480642ef8e8e0bbc44e8981121a23fc47988591761262612c85629303004c4c5828c92ab166c781885d0b523e3a44ec013113a24f64c8810e913b0bbc3a38571102e0bbc146874711fe2166223836090833c0c12b8dea849f093c1288286902f2ac4146890d2af61d54324831d1ce224f40c18129010e08044aa88a085df1d1c0ca801304de0c54087898f12f203bc73882711302205c0948859113a0bbc889884111dd0bbe73081eb17c215c429485a913120bbc92585a090b339c400782f522220d0c1a2832103ee230c0d2820110f2355c82381c2902f0afc1ff8ab11c9a05fc91d86430c8a3ac43a185eb10b214a440b853f0ac6261240bc4a3093e15c42c88989029e072440b48599cc2128c24f8ebf2226498442c8451283d2606251849f0b26248c122898111dd263e1ff8ab10946127c2b8957b0ea217ac4c98e711cc224f44c782711762164c2cd885d1d7e14fc2b1891e932703a407784470f9d263e558957b0eaa192418a8e711cc224f40c18129010e08044208955132a227a4aac3212aba0b52420c2f305aa0d0c13247478ae220f44248955051a20ac18b855524261d44314898f132621043ca8be505321d1c08d8e711cc206cc12b8819104e0ac4a4648419082111c41c499584ae50424c9c83d051a20ac2aa8fb6931f20f44248955051a20ac2aa88411072128c24f8593131e2f942238794931f004c007800914fe0a344158e83048a209c4c0c54504d5255642088390026262a420c849107a128c009849f07fe0fe44c089550b3221041f4898f051a26468e787e0931f20f4009810f105615547de8f8104f23ac24c0c849107a128c009849f0b26211c4c0856b0fc2043c4158555131e14a4298940b104d263e1ff84a3131e52342a64981908e0ffc41e84a30026151c421852b0a9e26044c78aa3021d263e7e58f8f051a3afc13c882a9303004c0848795051a2f9475f49558026128c1ff83f9107a2124004800f0ae2163453f831112aa210c2a78a790ea2)) (q (ReplayFast.packedGroup 6 0x4cbc529483584f63a74529930b09fe22f41018eba885f06b42a9829b1d0639c47308e9d0aca09d43958641085e1e543de848706f2060c4d4809b809a080404d442f8aca1cd4316872b0dae046c12b801f085e070c15888268a2f190c3d9874b120e0a9c086882b090e0b6447a8103098e130411f81ad049e12a41b08013021e145c47d930b09fe22842e483cf06320d0c04381c30306007c9c986448a2f0de473b8e550a2e0dac38042d98e96093c3218103095204341b08013021e00242b88a8f106a16142c7844325360ec416c87b3120e23f448588f3054e0b9423889958a561cb216cc4a30a8e2f3c42c91ab13120b644b18a5912ca154c0d9852d1d3a0a3c74842d990b20b64202827b1d212626740827b1d7d20d6086864306c2004c0878a8f179e3aa4746827b106a240a42cceb104f639ea41ac44311fa0fa475048078406355236dc00f0db51d2e3218103021a0d84009810f03751b6e1088213046602c20ddc4a3002600242248445253615a41c283f90b1609ac34688d90a821c62081c10d0c861b6c2b583610026043c25180090892040c1c28445179e0dcc3a081c70e6e06ec42f8c1918cd1d0600492c28377071c39b88570f36217c8d5827b03760e3c74846db821a190c1b08013021e1d043a581c710ae206443a879b062a154c14d8c751d0639c4730842f0c4a1cac08c856304ae14a41358850885f121c32086db030610bc026820115111d2e321810d06c2004c0878e67003e1d04321810d06c2004c0878009106a2164741874b007e00ec11e81c506860a4c1588995023618b439a89b7100e241c4c488c4936f210c4c48826932b3a0c3d682571b75201e243827520d618943208183010e08044ca820f11791d2e3218013021e04341b088591d6e3a0c3a08835003e093c54783a71d623a74210874b10ae206443a879b04e22654835474b88420e2400f80370e9609c440388430f2a046c31687350ac614a412c89b7104d201e1388421137212e43ec878d0e0641ac3598625221e190440349b984e209d44ca906b0ebe26a432285eb0ac614a412c87ad136f0ac413481c49353060c994808b0f4e4c2c3e2499584e209d4312862d0c821cd40c1817f0ac608041638259034e4204124474b90561ecc483874b054e481a42cc01f0e82190c08683610026043c1278859151e0e9c746827b10561ecc4838857090e0a9c835803722ca1d2a42cc6430e8220d408683610026043c12784a300120e1401f803b047a071415888591cee39f42118e7b23fa0fe42c283ff0a923a0438f8dac90b3003c13d882b0f66241c47a88c504ae096438084ab120a148428084ff114202d447d80951aa120d600f84a3021a0d84009810f049e39847298e5b04f620ac3d9890710ae121c153906b0ac2189472f86410e9608f401b81c5070a0ac48cd85491cb216148fe474b9056003c3bc932911420cbc98582310162083a3a0c643021a0d84009810f049e002400781ad0e6e00e401f87410e9639847298e5b04f6241c25689050482148427f8501114202d41008d488e97004c08783610e6e007c0da81b11d6e39f413d882b0f66241c835862d0e6a159c294825928851d060098643021e04341d38a8f179d1cde85587410e6d0d861b08be50f29190e0098643055a042414647418366428a39bd0ab1ca206dc72d4643952e093a242c4a30a9600241b9848513f61a4449544858822128c2a5800906e6121446587630f551216251854b1816233c12b88d911d2103420384b1204d04362518013021a042407b848485c70b8c0db81b91ac5168e10082051f090b8e6b581b31ae907f60fe937d1add07f610082051ead0436171810d1232004c007828d11fe07f44b885a30c86091446f82c7061e42ec0ab464383fa25c473c85a3851a26520fec28d11fe0b8c0868919107a093c009800f0c86168c2c2896b02ba07f409a94d68b47157c14688ff1232128c4ba873711be1524122852d0b451cde4ba883d051a23fc07487cf0abe24642518013001e111c85d89590a8e055c406852b0256535c76a464385c6043448c883d049e004c00786430b0a1cdc3a090bb02ae2ff4406474192ea157c251874111bd1cde14688ff123220f4009800f048a237c85d8157101a04ac1874643851a23fc48c883d0026003c4b5815d03fa04d4187ce4504f63932171c83d021a24641878195049e00241a1834b068e0a4c2b589710c861f3c3a588df05520ac447f8be510da08ac39b82e305c20b94406889112ea07dc03884dd0072130c852422b843a08ac458917312d91cde2e790c90d361cdc00f90a5095209ac29485668e970a3412686430f9e15ac4b8810d1232093c25188ff17ca09140fe858512ea1d062a493108c8715ac4b8810d1232093c25182ad056623fc46f824503fa16144ba85490a5a3a042d1cf5905063f2a0fec919107a004c007896b02ba04d476b8e4705063b22086c24f0b0e25d408681fd051a2f943e785a30ad60acc32145a3821a093c2c3897503fa0a345f287cf0a52502c46f8531088e25620fec83d049e0c942c7896b10b212042c3897508d615c42d189710ad60a2447f8315291a237c175829503f9168e086883d049e0c942c7896b10b212042c3897508d615c414688ff17ca0c5414d87cf135207f416e82eb04ca237a0fec5cd032a168c3a0874b0c82) (ReplayFast.packedGroup 6 0xfc3cd885110be29543b580230ed11ce625185a90a9100960818a41276215ac35c84c7001200fc91d8129069615c415e826b0a5216a44d7877f004a08ac06880570e721fb44eb88768e7315ac14984110e6e47d482b811304fa1f643c787390fb91dfe35c856b057a09ac2d4810314824ec41a185c909da021c2638009007e48ec1a3834b093e522c27f89cd09ca07dc02b851312da26ec439422b920e23d447f87fb11f6242c2e7877e804b0d0c2b585c909da021c2638009007e0e141a5800f0166273499589c3101e21b41158a2f12da00948b74a418ad61ae40818a1f0b520a3413582bc8d7348ec2b583430206004c00482ab0562042c35c8a1f143226442d48a3f088610741b8819309b613044e780a7014a27d251fc013021628f451f87d90f5a1f243d9852f1456268251fca3f120e231447e852f01be38fa51fc0ed1ce224cc88982610fed28f6009810b12e223fc4ac88df0a5e2a044d046b980260aac085856b056248ec1a181030b924ec48c586b90886002c365881f12e223fc4ac88df0a5e037c4d0481f85b2241c46288fd0a5e037c70c8db9085638fa365c01302161f3c3ec87ad0f921ecc217852f0aa6400c816842513111ae608183430ad60aac2e4801302164ec48c5808709da0ac4149834716fa071c4e792b1014e02941ee86cb0f9e1f643de87a10f5a1f143d987a70b9e154c1bc809905ce0c4c10d8c1b0d711b2e1a3856b02060d0c15585c916fa273c009810b2762071c95883dd014a029c8c5808709da0ac491d8129052615c40cc881f085e28d448388f510fe228446288fb0b9e0264173821b0d9607fc8644a3b9d3a444c9ef481f8332007c15882ab0ad60a4c1a3897111fe237c44888b10b9e0b9c189821b067e1a4c3168919023a207c06d880c9473241c48188f90b9e11f447d4a35870e10bc3a580ed1d3a39847418a0d126528ce2e7847c9377004c08593b1010e462c27684c3001228c4a45803913762732518c087231613b42618009093e142c052803913862732517c971095a25b24cac56b052621d442887ed10ee2954aa345fd91d21fdc47685fd11b211cc4ca4a2d8ad60a4c404896512c611e4296872c94572a045ec87c894531eac089841094471c645118ef30d2a3c32511c719131e288c34a8dc6944f237c4628a258e9610ba511c76d0e32096c34a8f0093eb127c2858385132224d4507440f90aa103c4fa8d00944330bc61a8c2c943f0d1c1a184a3093e164c2c8815505a91c763cc871d1dfe06dc79e4a1d94321f9a443c49f1436185c251849f09c2164c2c8832302aa44423c0c4a3093e4be411b859306060d323b7c7810ede221a50dc49f29092866251849f028a050c2cc4a1792a212b44a74a158366284e0f787b6942302b41094993927e24dc27988a49323264c4c88970941f3f1c7a190011c76283612b93de94170cb48f54a098f32295c79e4993932625e42a888fe940b0ca471e4807865a201a4bfca0512fe12bc49c4a05895a12c449b46d7854e1b5a501cbef197e3f0464a471d990e1c7464c414d80260024007814c93ff004c00785850b0e056a4fcc02122791fc63f8887d01b61e823b7c7810ede1fc23c0c9f900ba1e024fcc76500c2200a4fbc779048a1dea4e8c38f03663db24d7c4a3093e05144e847818f021dbe4d780630edd27be0e589e98ede008c3d049e1847a27ba4e9c2350421273e00489ce804b24bc012886c93a3050c2cb49cf856e00ec0e342d981da0b62399c7330acd270e009810b137621d442b879b0aa603b475449bb885e1cdc4dd82a5120e270c48249cd8026042c3c487790ed61d7c07687369397127c27241c98ff6072448549c991f6253c48a88d50ba21a4e1858692938f12c47c349c584ea4dfa4e1c4ad1f0e3cfc0d991549383217c52a83791ffd26fe4b8886d12da1e2439b84ad003e4552167c103247604a4198828b0ae20d2416e82d1038a06bc47f891912e221b414d830b0b9e08ac162828304fa0b3c5fc91d4858b3dec152c2791e2606d47e141af81ce10bc4dd90dd137a09e448388f310ae173c15282c5036a06bc2b28bdf21ed26f67d584251f7926ee073869508561d2c7908ff9036a215a0e4c1c908f227da402c7fd0fee1fec40282451f55201e11882108ecf201c6a5408d93762084046876693770254045877084c7217c1318866897715ac25d814693730de40468c448c87368410088a08a2f3c0c0dc8f86849f11c423a8940821b09ec73c4103821a093c25180130c86043c0818517070a03dc21784970e961d6c4d48695085607647d149a98946004c07b842f0e9623d4004844706e6113474689a91cb23a5c745838d1d5a131c2c581ad20f926a647e84a308460fa47438903080a16142a38e9a892f128c226801301ee0e142178009088e0dcc24b8e831cc23ac44d48e90936f0e3c42f49a98b162984203825711b1125e004844706e626a47ea84971f5526a6251801301ee0d4c21281d91f7910be5e7842f084e10ac7b5442f885e403241ac4251fe91d2e13d82831d19145e2258102885f10947b742d9979e44947544103820642843a5824f0c86040c254810d06c2004c08782d9098e130411f8517085e145c3a5810305b213041278643021a0d84009810f136e20d44d48e64936f1d2c08182d90982093c321810d06c2004c0878e771353))) (q (q (ReplayFast.packedGroup 6 0x24d426089c9100e282c3a081af0cd627024dfc4a3093e46941a685ad0b250f4e48388fb121a1fec43f88f90b9e12241e990de824f09ac09349898e96207e67d82791a2d1b2e13c89bc845722f448f81cb1131049e012802f020606240c282890b92294c8d283872476049c115897111d2241c48f842f048a1d2c4de9112824f00bc0818189004a06142e48a530012127c28580a50d96112c26081c5024d1b2e0178103031200940c282890b92127c28580a514a60d3452089af09da021c1c3923b0ada110c26081c5059e28c44df456d903e1b2a115c103004a00bc0c481850512172452089af14a646941a68307001e4cac05984df070e48ec0048571259207cc0a382cf25ae15b41158bcb007e110c40fc81f147908ae1c3856d0012112c223837104561a344c488d90a5a2592529c00f093e082c9144a41893e27fc182834d0416276a017c387247604a40128103094600242b8802f06624ec4520844d0896111c09080fd06e629745308a4d098e152c0a189af090a0c1442b887510a221a442d834d0b9e2f3410c86929483040c01793b106620094009898f8516042a35cc2130d7225443e288a90a5e037c52082051a891ae698a898f13360984520840904b23752130c3c11a7235a212fca2b04c21eb2017c6b90206286491d80250946127ca638a4d032649441848341068a0cb42c9825f005e294c2a2826694a7110c222923b001227d439c84db06e21072017ca4d094609940178449078b152c51f402f8012127c2868387001e0dcc2278a0f0dda24d426e84bb005e136c90b803f095a020c3b78c3704060f1212fc44b088e125c4978959101a25e44a588b1032e11cc1ea848909f2097a526c3870946004c004810b25aa1134223812106e6297453084c70a961214436885110be219c3f6886906f203844cd85be8d73040c50c923b004a128c24f86b902aa164ca638a47070e004c24f810b1322064c04b8445068a0cb4513850d1456293449a8de71b6e1a547154a4d888a28ac004844906e6004c085800f09ba12ec01784db242e136425680830ede1a5466f4a47889a1a8c4c846b98026003c0ad94f50fc2042c2268990804b009422586b92476009452381250ad60adc26383850566111c2424a47804a0adc43682ad10ae15ac43a85530246125a35cc0250686040c091818e804b15ac1a3834b0686040c0098009004a491404f82a905561ce435c803f148e48140688a4b8ed229265f7876b21961e6a523c56b004a040c1a18013068e491404f82ab0d72131c004803f070a0aa439c81730ed21b644d1879b10a2217c3f6899b01b60e4c4f58a5a934710443b187bd1196036c3ff4763804e1a443b187ac8ed3131c3d588e910a2232c4648c0309620b1c63c46d99832415c42f46b9804a040c1a392450946127c5479499004a0d1c08183430026491404f82a90012110c0b98a8f0ad61ce4155819105260d2c2e493ab23161ae42c289a307661da400f8039014a030c0fb83bd14ea1b644fd89eb134b232443e81cb113d268e221800906ea13844d2476980120a4c1a3834b0766007c01c80a5018607dc1de84ad14ea1b644fd81b50c06214442587ed01be0b9c0f791348db323643e4880914560ba44d891348d73040c0128347248a2a3c31cc4a3093e52aa256cf5f122e22340e588ac80cb23a43d688ed11b21cc43fb4025804a0194221800a80cb09ac01286b9247604a42b5834b0686040c15e8443095a2694032887d148a050c46481cb113e292c1074065948e1ae401281030ad60af425689a50012110c137923b0252003c24f8571149228640a289af0db201fc27389a300ca1f244b18941129225740cc8a3280cb2f3431c887510da21c4431806510cd1b660048443071201cc26d8039125a130c3b487ab0f0a2f344fd8f5f0c7227ac942879b10e21dac439852f01be119c1f286d88f0b1f2443480210f09292652386b9004a040c2b582bd095a2694004923b0252003c03d80831492292e0c2828c9493110c515856b05260d2c1a1820f019e258400f83b109b6203c2d389650dc6202423c914e948f1ae401281030ad60af425689a5088648ec0948347069605dc5228a2b077a0a340c280cd0ede21546724a4591d21eb4428887d11b21fdcab382ed0e35269600484430ad60d1c1a592cf06ea0eb44d283bb01a205dc52187ad10a21fdc1308410948728ac208887510d21dac3f6852f00ba33ba256c02508860d1c1a5800903ee2a342b586b9057a12b41464a419c723f144e1c2571e8118e67af89fb2ace06d43d583b113d512b601281030ad61ae4221923b06960d0c0c2820f0c72130c4b088e910a2239c44f88d9095a3d7c4dcc2011a7e36224b0c4c3101e21a44b188ad12c212b44f58efd040235aa407c9fb1ebe27ac69c81b5040221323b4c4c312e221b43e7895911be28bc29780df1c6918e6081818501ce0d1c1a581f700ae009422181290012003c26e84df135e125473a801f0c721b8e3d687c90f1e14cc3ee46398ad60a4c08d86270e86430431c87f72876236231cc63910221b8c40940258ad6004c012810b0552040c1a586b9030a485c1a1820f098e002401f838507961da43cd886d10be219c426876b004626e23b4c73917de1da43d588e90962232a032c4830b9e01923b4c38519721da49ef4025851a00923bfc4c70012) (ReplayFast.packedGroup 6 0x2322167c1c704d600241b987ab0db2266c167892b0ec621a2167c9fb2ace27ac1c9885e82c3128c00994c71b86042c96a8c49089a03dc223812114c2291c52e84c7090a21a443a885710da214443c8aa5062e476490940e18166040c01794e30946063c194849f2926166419683410b26009425280130012003c22f83c921de2a3c20b83ff088a099c0b9899113ea283c40284dd09b6020c07081bd1f6e05844aa41bd91f6228427c890c82c350440b0881e81c3393476b94d707a502ce24f84a3020600bca7194930b321294009931f21dd00be081802f143200940598331060207cc0bb402f8166009408184a300260384017844908864da42a581bd298e042c51f93b1132106f601784430946112401280b301c24da42a581030312061414482cf147e462c2e48990805f00bc1c283c9020600bc1c280e1037a111434a85d9015a029c01294c7016648ec25185bb13fe13fc38893690a911c46004803b21fa131c868877f13761cdc3e78a2911bd16ee24f85bb0a111a5601281030026061c4c741bd816600940708009005e040c1c285d9014e00ec87e8189089e002c2b784c50a3e16ea070c0b3004a4da42258385016648ec0818307088e128c226854b0012112c1b98187030a04849d08a5d098e1214434880f10a102ce0178103016606141e581030166061c012801305163122059c0b3247604a401284a3037a0e1498f83a5073e0e9c2258449038e0a342e8854b01c2291451f8a2b09b21044213868d10d1174625185d0837b02cc01284a3037a112c2248443059e174613582650b56151a167c025020617640c482892476128c2a5856c837b17440078009016600bc08185d9014e01ec91d80250026531c0de844506e61a540ad82d104ca0b3c1de876e859f002401d800f00f60b3c388863d144e28aca088ce48d2b002401781030166176405381bd088a0dcc01294c70ba200ec007807b077e48ec22883bd0ede0b3c38886951a1218f63fd887f11ea23f43bc83e301ba11cc011863c8d2b33e48538cf48bb30f2c01741bd82061a549598025298e26442e8844f07fe02cc01783bf24760024007807b007616b413287110092234c2ec8e611d0606f46dd45d9910e1762469c78f0f4201743af45d99996176465d4887822638bca0d8e1a8e230b3c67d8c37022633c234ac103016600bc24f833113fe1724335c4ff09c91746059923b060d14462268a5d098e125c4b888ff125e21b485284b1054a3e1a183c44709461134530854b00120dcc0128103298e038421784970ba226a452340e18946152c4b888ff101a256446f80e1045714bc4d040b3805e48ec01281030946002424f8a190286098c198834d043202cc226844b088e09941c283730a960b6414481932916021c05685c9045613b427f84e72292015c25685110ba2125c47f892f12b225b45e684ab060d17465138a2305061a5426c825d21d223f2288c1030662009414480090896111c1b983850d1a25644d4849685b306141e540b3820628641988025002602cc4c793b0816702cc221844902062864198802504c60d3410c8143028a00bc91d8185014e02b414485c9231613fc115892d0c06144416c88911232072c458451191fe21fc47988a1120a240c3bc88fd05c20c3423d846707ca479a167c7cf0f66262421741bb83361442059c10314320cc40128263069a26bc0a1802f00120b3c0c280a7007602cc2278097037502ce19884450b9213fc26081c7016506ee0818331089e05dc02b92b10376147e27f85c88377040c19880250512029c043834d043202cc0e384a90b9213b48a381bb24ce0c1c288c1990ebd06ee4b687d501da06ea183c5d10a22499c38887750bce1dea167c0250206004c9d881afa98e042a059c0a7015a090a017c025020600bc0c481af01660d3452985c8824f0ef427440b3835e049c081802f031200941a4826313fe0b3c0048449088a0dcc226800f093e07cc1de84e3097600fc068917301650b3e09384450206098c0d789ff05a20c1c162c00b04d5098e18289ae835f049c081802f0312286495985ad001211242228373004a127c1a681af23f60ef42d484e70a3e15ba0d7c00f047208bc05941278206049c0d785a9256506be0d781270946040c0178189004a1724529834d0b5615242a3844304c64b340e24263824e128c081802f031200940c285c914a60d342d585470836110c2238387001200fc26382cf0e6e098c43641af824e128c081802f031200940d785c914a60d3418182fb0a9106be0938103004a16ec4434127820600bc0c48025030a0a241c3923b093e15c40938991035e1e0486882c50b76141c4f1893520022a8475d45bb8946127c26e823b234a164a162c99112e223fc4bc894b10da237c14d83170912444c2dd8751058a17ac2548564835f040c0178189004a06141448127132228642b881af12e223fc4068979129622442e7829b032e0c5c24482ed0b761d5c8648219137d06be0938103005e0624012800f093e26fc0d788d309cd06be01780090206049c50c8025031226fc8fd8a5304d20614144899109460e1c24f9149147e110c50781af25ca164426d89350982201c505874114061dfa0d7c387005e00940818189137e294c25181850512264450c800923f645245078219247604a424f85710b26201426d8197177a)) (q (ReplayFast.packedGroup 6 0xbf40b9826b0a8a26ba316d3ef2a190b1616282428bb3002400784dd09b601fa2b6c009007615b45f7897f1332451a121c05f059e002401d80b3004a1764182862d14320cc4070825f24ae10fc6e19431038e0af41a681f30a36090c2b6930b07061212316c05f0fce176602f82cf004a26bc21d83df801200ec01284a30a9a05cc9fa8349068e070c21f8a4a80bf0b3c00480b3004a128c007805f00fa01ec1ef85d901c2153426f810304591766007800924b6017a1efc00f0012017c03d807d09c20f7a147c4a3051d0f7e01284a3087610fc147c54704d5017e02f869f04d5017e16780b3004a017c0708103001608b6004803b087e13042f381c70579038621d802480bf009421d800b01c208b40f480b3059e18f414c8009020620bc316803b0946127c02f834306460cc40e1859309b61dbc42a8bc680bf017c012818f01ce08b40f480e101660b3c31e8103001200ec21f8a95086a0a3c0d684c707bd0a3e08182990232189c86081e90bb20024417837300761c3c0e384a90dae1c046288dc71bbe37746f18259051d1c3e004803b098e290c428462d8012017c167803b004a128c1a2818f0c5a08fc9da843b087e2a54263809e8c5b0d2c16780250d3e10ec0128103087e179e004803b0b76131c208877e845b017c167800900760094316822d0bce0d1411b823b031e13149da843b087e2a5400584850efd18b616780b310fe1a7c135862c8d3f009421d800a8c5b220c4f4800900761fc443e8c5118a6317c62745e781c2017c16780090076009411681f713e20d1c0e185e7087e1da45f790ce8bcf009421f873881c3017c1678009007606ec05985710f661ef43af878f01c21e8411687ad052a0ba42f381f713e20d1c2d687b903861f74185879b0b9a1bbc114924a8bcf086411b822f04761e6c5e594530fa908b617d939903ed03863de875f07c61e3c004803b0376017407085e70f362fbc14b822c8bcf0ac49cc81c281c31d7c3c7805d044a07a43de83e3001200ec0dd87ad01c22fbc3cd862d03860d0c1a3856b032249143ec80870f72173c05e85ed0bcd18b61a48231248a180a02fc05f08eb10fc012422d974211d2070c80f185a095c615405f82520b3c004803b016615c4116862d00be16ec0e3823f068e0ac425481f70d3e038449c87bd11ea1ffc3be88cb00ba036c41786d719c5038605982cf0ae204a4116862d00be002401d85bb0562071c254823f068e07dc34f80e10fb21e34408870f11d2089489f40e181660b3c004803b0ae204a4116862d00be16ec14982b1038e12a411f834703ee1a7c39d81bb0b9e207c3b2875f11a61eb411286930f7205543e894410fc627fc070852d0fb91d9601187650eea036c41786d719c607bc6e3482f99ca07bc6e446d784f209ec36b473b8f661de43fd88c501b61cea40fc81f101e173c0dd87150ebe1e3c1f18474903f31ec0f78c2e901f31f40f78c308e2b09e413d94888d3f002401d887f1132220c3f8887d0f4227a46278c5118a6096413c870080bf002401d81bb10ea215c42f879b0ed61fb42e782a700460f8c23a805f109511d6176822500ba030461789c51861017e26e84df10ee218c23a82f10dde017c9c3462d845a0b3c004803b0946127c0d68bef098e2884316870f09621ffc3be805f00ba1a7c26f88828e1f1e34408805f00ba251c26f88988c73241c25888f48c5b0b3c004803b035a131c5f78a21045a02cc64281ef0c5a1de43fd887f00be137c47c462d859e002401d81ad098e2fbc4cc422d859e002401d80b3004a05e420f84c10ada2fbc4bf8c03192e32140d886390c5a45d4116870f0fb21ecc2f5827b274518b6059899911e908b68ba822d0e2a1de43168279023518e60598999120908b68ba87150c2218b4116811b040220ba2b6c009007613040e3885710be1e6c3b58a5510e6008c88e8c97194a1c5413c862d25050c1e004803b0982071c012849f09c6286c27385ad03ee09a43bf84110876040a167c43d0049097e0b8826302ed058650d826a820728ac12f87f681c31f744eb878e81670094082828c813f152c017c485059e2142012c103004a027c22694c702c200bc08184a30026127c08594e32926526204fc103004a531c0b0802f00260c1c13580e10896110c96a809f01660d040b9856c860f040c01294c702c200bc2518013093e0c1c2d5924504ca203c2a543078946004c2a38549088e09941a0809e81c3040c01280e1298e05840178307103e29340b987e705ee18e240fc49f29c64fb40c7463982c200bc31c430782c200bc251849f060e52ac1838103004a531c01780130012003c24f832327ea44440c8809f014e01ec8a484e8860f00bc08187e7060e0c8c9fc430784d60e140818025298e05840178009103e113c1b98307024229742638769090a1b6442b885b048a214240fc161005e040c2518013093e203e223810b29c652620b0c0e1005e009408184a300260024007849f07f203dc20b83ff088a531c085809f29c6524c1a0832d0a1226442c981730a1a137426d859b010655043b78cff1a0e345c42e8d3081c30094081857102c20382402c99b1f5237c4784476384d61f3c3ec87ad0f7a1f743e2852d06f2266c7d44711854e224c9914695a16a300a2ecc96310221e3444c847322bd16ee0e181c7047e13021e9c87d0396) (q (ReplayFast.packedGroup 6 0x20643b5884d14aa1002059c05f0026003c2c3858502b9017e012800900be031c0b18057024e02cc06380250012003c21d8441087a0dcc1c182430252116c0a2954d01ce061c0c880831cea007c99b86c902060bac4ff849502061b8c08b862721821af40b287ff10060ee440442eb835a017c06391170166116c093849f256614343c084dd038224d46f38e3b1c66382470b8df91c560e34a1f4191804a049c059824308b6553402b805f00ea02cc1218145004a110421d8009087a0dcc005826b0206116c094843f018e017c2b880e7032245c426d801f0dc6045c0a6c6270e8643040a6419180be031c1218187222e009409380b3028a110424f850b09ca370c0c84243804a031c12180b284c7136c2604127818e02cc012812704870634219845e824f0024012805f018e058c059800f093e05141e683cb086a522c12193e70c7a1422059c263004a017c06380b3024e286412f948a84c7009406380b3024e004c00794f504bf10d41e5416388821512059c05f018e049c05992b30662445c0128013001e26bca7a80ff01ce128c24f8597025200242b8843b087e10f42198373051e1724081850b22e24cf4120801f00ae469414986e30332046c313874321821af40a68075092a11f40b287ff0772200a0a6c28f0dc6040c251854704be05342d38163101105364fd943b03da1fdc40988110a5e1682059c12700be009400482eb13fe02cc039843b2a620ef2059c0c705d64ec4073805f0662445c012916d0b0e049c09480b3094600242b8814d22e24cf412084dd0876007c99b80372ae24d9402b8263087e0ac414987010a9612b42d587a70fb21ee43d087ad0f92086c2e78bcd0d2516ae251854b0332046c31386bd0b5611f44fd85fd04b2232c1dc88d08bfb16fc204840d1f3116ae80f827b1f690536175833100be031c88b849f02990bae02f80c7093e128c2cc8323222e00948b6800905d6151606680cb047a4cda175c127143200240638025093e128c2cc832322da10ec21f800f025202cc2b8850d032239d40418701266e13743648935020637e471d827b1bcd064624f850d004a10ec26d800b126a09ac0818e22824f031c251849f03224c4c1918598818f017c24f80a7014a151409380c709b605362858dc2818f0094059805f014e02942a280c7088210f495881270b0e16141988a95001244ac21f843b0946003c2b8814d0982131c31684dd0b76152c0418347095a05cc09481850e020bac30184a30a9606642d5847d88fa25022d5c68d0b7e044c651447d92922574519896285d709e434688d9048a245a0a6c05f014e151409385850b0e0094220843d018e4ac4004912b087e10ec2b881c7029a21d442f88670f3621a442d886310e2173c0cc835f08fa0b1c7cb414d804a110421e80c72562017c0538545024e161c2c28331152a0e0c21f843b090a4d9c1354127804a10ec251843f0a8e110421e80c7256215141988a9500be029c1c1826b024e16ec263802e824f009421d84a3087e151c1358127088210f406392b10a8a0cc454a80092256017c05280b30ae20d1c14982bd038e12a417580e7030a05cc16a81030bfa46a451689fb0b7e09640a642eb804a10f421f8441018e4ac421d84a30a8e09ac05982bd038e12a42a28331152a0024895857129c604a44d78103039307240324127804a10ec21f805f018e0314220843d2562151419880b3051e16ac1a682bd024e071a0e4c1c905d60ba440941c9945a27ec7af85bf0d1a096413c81c88b57009402f849f014e15141988a9509460bd42cb845f030a5532063c0250a8a110402f8009018e4dbc1ee8239266e0d1c0e28127a862370a063c025087a002489580c7093e049a12fc77d10f9031e012854506622a5402f80a7087a0e0c004912b088210fc21d873b04be3d443c785ab069a08f40638a53098e1b64653880f18061edc61845ab860a0bfc2d581030ec91e3e18183dc84bf1cec012843f0876174412f47018f66066451c425f8e76017c053849f0a8a161c0128331152a10f4004912b088210fc21d80a50166128c2a5825f020627fca7180e70b92142c96b84dd0e8212b42548e2704f6241c3d988c511fa14bc380473b80be009421e8009225615142c2858706622a54220843f0876029405984a306960d1c06883dd003e4cdc158854b04be12b408189ff0eca538c47280e70c06045c31390c10e7609ec713473b8ff6458c479454580be029c012843d070600248958441087e10ec052841f093e14342a2933701861cec26089350e820d1c1588177020638cc71d8df91bce375470b8e090f1b09eca88473b80be15140618009004a10f489583bd0e751df63d0889b0b0622323b2c82f0b7e223239dc54500120094220933700be029c24f80a50a1a031c29081c109461cec2c984e9064624c239dc49f00be029c012843b0a8a031c052850d0016110400493370a42070413580c304be040c05985ad069a062c38781bd0e7350446f9470f9c7237e46ea8ced1b6e438c8b5454580be029c24f80a50a1a009421e8009225610fc059800f0a8a090496b8521098e16ec50f8a1d0c7b137426d80828a8b127c2868383098224d40e38a0910ae21d452a88790aa240ca131c013001e0d348d2826302b5017e02f82c588820092121d2b30946127ca7194930b25017e02f8243058a) (ReplayFast.packedGroup 6 0x17c05a8065059e05ac0ba887b104222a4450848b062a065417082c71ab635645db818104e207ac8ee4175858e080c6ad416b8eba228c48a84f7040635e483a8d62811b031c007805f016a0194046816b02ea08ec167cd5f1ada368c163825904921d7444088a320da073c37c4175801e017c05a8065093e36040fe8d5d02ea208409a88b505431614272423b82ea08ec44581cb115108ee11d8897039622e211dc4f5114208e6122826b113d05d648e88a309ea24520b5c9351abe36046bb938d1b490236012843f004a031c02f8089087a0e0c03a800f016a0194009849f098205ac11e81c7038a00cc158810702c208e42738175087628ac0cb824513362454130808c847301944e5416b898201d42d0816b03eb09ac0b0416b8b46228c5fd82451e1d031e063800f00be02d401280130876110421e81070706065ca6e81bd03ea0b541a1940b02e605aa0fac2f305ee05ae0819410824f1104083954c818f031c16782bf001e017c05a8025002600246ca808902d60bac21d844100e610fc147812682d7003c05a8383032e365479782f905aa0d0ca05840102c3227c46a8095104d031e007805f016a0194004849f09ce4fd4041933d018d049e08381030119031e044876f19b902366fc8de71b6e441c6a14065804a10f40324075905623ec04a88a080cb009421d801300be0b1400480c7007e01943a082ab020e02341588293047601c403a8475003e07a4012841f0946152c081812702572684a088dfd1bee37246d68d9d1bb5049e02b8bc511f21ecc462847705d244d2032c02500ca10fc2604065895208ec04680c70186009426e843f098e07040938161079a009411d808d018e110421d843f00e20a3c03281030186007c03a805703d2017c009838302564d8c0838db302d6438c0cbd31503fa22a20b5c907178a23f43d98731121504ae14781030946152c24a91a902550586a188024825700241b881610256372c6f782591c1505863de87ff270224aa095c9b302d618dc31d86410bd6058441c88ad1292245c04a848b02562e720b0c35f0541049e109850309bd031e0938161038e43f406383430ad62df44e94161804a058421f84c682c308ec0468127280e0e0c004807506e201c411c805f004a12942518013001e127c0b0852113c60d041a18321065e231c2d48157087e434421d85a10ed2110408189a317a21afa0b0c23b011a049c004807506e201c401281610fda217c4318197087610fc22088690b421e6c06e835f1c0d065e11d808d00e2049c0b087ed032e501c03a8239004a1294251849f0a0207d421d86be82c30234a0384df041a08ec038802502c213740f9856b0876110414781030821058611d808d00e201d4012843b088210440b0810289bf16ac1094127811a08e4067823b011a01c403a805700be00940078571016a10ec21f8441024e137c263856d0822040c147826b09ba286a2b6c00906e21fb4434879b10be218c06e835f1c0e315419d8393078e380226fc009088210ec21f8371038e43f48978545018e12a408184dd092a019419d84df1272279c49d433b8676377226fc49513660ba40b58a2d0c760d7c2f582a18542251a19dc2031c11049e004807506e207a45df88a7114a22b445e87a706be03746e58ddd18aa37bc013884d211243f436b82ab1141031e0e390fd0ad61302046c23b00be0094004800f087e110421e803b011a049c06384c7098243f426e84df068601f4171c5c905f5031e00781f9015e071c19d80c70b420814171412780be003c04681f9015e009421e8009088200ec21f8545098e29242b685830b42049c0448c468b070804625456d804a110421e800900761514524843f098e017c007808d03f202bc64b8c3f01121684093c0090476128c007849f09ba13fc26f85910b264bf403e408d804a10f40048441007644ac21f843b0476015c02f808d024e071c87e912f09820d0c26e89d3117e1dc445288ad0f4e227c0118582824f002401d81e9098e29242dc8cb106a2049c11789e30426148419380870ad916e626385a7045e14842d0c97f14a90236012843d0012110401d843f00be003c2a2808d0b7216842d3897f0a0602c42d545b9804a110421e800900761514524843f098e32fa093c4c71492002401d8c85001e02bc3b888a5115a1e9c4268c4b0452013481e905e811b009421e843f0012110401d8545098e017c00783bf016216ac426808d0b4e049a2d5c4a3093e4e8446385c109ba141a2d3c8a5117a12c442645a190ce21342818a548a8b50c40e3451f8406358a23ec2031af1100612c9018860f4aec2dc88430aa220aa171cd750406367a0b2c00f0162084c38e816505c6049c61e81b5187d0bee251849f0b22250c2c9423b84760b3c012800905d5090e0638009007a130c00780af02ca090c426887309ea219a175d12b0779090e4bf81268477017c251800f093e090c26e823b135a27c440d8341068e0bec2c9830705d64cf428f80b487731edc6ed43078a02278a175c49f0946164c2cb805f001e02bc0098157004a00241f8800b087e172428c81c5088210f4a388a4a8113023441b8783011222a2121c49f09c60c0c3c78025087e110421e8177060d0646416877b0112228a0b2c08d040a22a2093c2e31895031e2628009007a031c4bf87991e79031e262800f015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0418441087e040c290843d098e070c00f803b02c6021c14680130012003c07389670c06045c3128641018e20844bb8a7e818f12340c140c586de00d601a83cd0012019400780c702ea020c0628341060a0b8a062c175004a10f40048065001e031c03f84412562031411c834d04d600d40048065001e031c0ba807f03d6004c02f80250882041c21f843b010610f41b8841f057a05cc0e392570952104c2e4823b0f5609a415f828713f60b3c168c25d21d10b3e00483711ebe27ec2df84d9052a2fdc12c882b11ea424c5ea84810a290a1e44688ad107223f43e4896312d20b9c10d8315050d09a6009810704d2223445688fd0f92258c4b4853b05ce086c143c5510b9e43e2134c68d13f6180c08985bf04b227ca11dc013020e209c46288d90f5a03a4346423982ea009421e800900ca003c063807f08824ac4062843f093e0d0c2dd84c70a42139a0f5c0a9042505d62b8802500ca00d406381750472084c043930f087a09ac0f5843b0882040a0f5c26b0ede00241b88ce519de33b46708ce7099e21541a886f910fa1dd446587f711a21bec17681eb06be169429c423982ea0024012843d018e0dc4032805f002608e400f843b087e11040468107007606b41358163020609a411d8cec84d300241b8826906760a1c4d8829506be018c441429584d6234447c822b128d0a1e4d987fe84d321ec3f98063114d08eea5b8ce7099e080c951423982ea009421e805f047202360098441020e023211cc03500be003c05180af0799089e11881c3068608420bac0c700ca127c0ba41c984023bfa0bad1a309d105ae2209336818f009421e800922560ef4063801300be009401a8441020e10fc21d843d001201cc01d816b0ba216ec52484c70f56209c46288510f5a03a4852416b80be003c1a1834b26a20f32063c01300be009401a8441020e10fc21d843d001244ac032800f0ae209ac081808d018e04a40ab925702b216341e682eb23f64ac48d281c709520722063c025006a10f4009805f0882041c046800922560ef4012843f087610f403284a300260024007849f00f6031c1a1834705aa0f3406181c70982136c2cb81750791031e2dd80c30799023621d8441001209ac081843f083e4cdc26384110256215a01ac06500be009425180130012003c24f803504261b6c058834106860d14190832f118e099c2cc843d225610ec21f8441024e116c0b98103011a0ef426d80c3098216ec05ec41114b616844f58850811b11040818013020e10fc21e8009001e020c068870f266e06b40469411105623ec462890d11ea23f448388f9032a122c2e5852f0a290236672882f077100d6032805f001e02d40468129006a031c0b5887b104222a44508771032a0c5424583d9044a060432386410bda02f402e87f30472089c44f82e7052a1a5c5e48bbb04b22ee211cc013020e07bc11d416b818e00d40468129001e017c05a806503ea04d40b582d10472464446a882710fa1dd4245821b07b2556432385ed03de02f211cc00f016a07d40fe813527e6004c083828682d7003c05a81f5026a004c0ab816b07a6089c0838268844f0bf48c840c7806a003c02f80b500ca0094063843d0706065c11388a10472228a113c16b1ae6004c13c87670882041a111c2031b1505ae43f81cb11e5031e007805f016a023401a93f30252004c16880c7052615ac11382232322041c0b581fd050f09a43ad929c84d3003c05a81fd0ece09e46b9416b801e017c05a8013020e08ec032887b104222a4450816b117a1e9c24585cf03da4bd211dcd631aca07d454e8d48844f003c02f80b5006a35a4063856b006a0234007805f016a019409a887b104222a4450816b117a2fec173848b0b9e0adc97a87a6826b07f412c81348447003c02f80b500ca227c46a8827118a21f447481f5032a0c54245821b0b9e556432081ed0d2d031e01a808d0252003c02f80b500ca502c8d2823d048200dc063813503ea096447388d5118a200442841f58a3e35b209ac47d1b45031e43d88211152228444f884d1172065418a848b052a0b9c5d68641030100de6b281fd17f6227a01ac00f00be02d401280352a96065a01ac05f00ea00d412281f4806b017c03a8089011a003c05a8065006a208445488a3062a04d40b580c7006e0a4c14a940b02c105ae032887b0432088c11391a5109a22e48b881c10a4104d602f8821115202443ac909e818f21ec17381f4806f017c410848b032a00942b882871186161c2c7843d117e22d445285cd08d60f54350403580be01d40468065040a0c4c0638035103a086c01b8819034a3dda01bc06500be20740448571047a4694149856b056e0ac4421879502c2173c0cc82e70d2e1a2c18394dd109100d6102805f00ea0224046800f016a019404a888b006a253c09a91a50ad605ac067856b12a2004c01b8033038224a408387c5095603a475a416b90ce130c0d28a171f0904d61028089047a09a44338161034a067477f403580be004c8b882410a4246942b581c1098e219c01a81a5020e1f140748e6c818f05ac416408d801e017c05a8025018e023409a808900ea45c4120843d0a420e0c21d843f032e131c0e085d102c2091441688a302d7025448a4135818e003c02f80b5004a004c0b581fd1aba20844518135116a065c1f88175a436117a0b5c0c7001e) (ReplayFast.packedGroup 6 0x10fc135805f024e209c46288e90f5a227c18a80e90b9e086c34d41278026017c0128441006a02cc01785c11c7a041c031826b0876040c21e843f00ca00243d5803b024e10c492b81710fce1eec03980e1079604ac3d987dd0f921a643d3412b81be20e447e892b129222b44b2831501d20f5404a824f24a5049e11e826b0206127caa6843909fe0f1c06680b780e6139a059c06304d6009421d84410206002421e8373087e00d4276806500be004c24f8571025605cc0bb9257082602cc0838127047610e41e380b706860a4c87682fb0a1217648b89431003e267c173814d02ca0c6c18e882082cb172c18387510eae18a4864821b1042228494887a6829b1f8c06f8968816f004c012805f0876018c1358441020604ac0b992570166049c0bb843d087e00bc01a80090b761d0401d80c909820d348d28503066502ce0178035004a38f41a2822a80c7018c05980b702570d040b240b7804a10f422080b3005e00d4004849f2862071c05b91410e8200ec5e98508816f00bc0128035016e50c421e8441087610fc059806300be107c11f84db02e605dc92b8057045600241b98013020e04ac415890711ea243447e88f9091a173c53340b78166018c251849f0b224bf42c940b380c600bc01a806500be0094009849f176605341a382b7020e10ec0b980b324ae02da0a6c025006a10fc0178441087a16eca188740806f00dc531852b11d102de335954c80c700bc01a805f004a128c009800f00c60b1405b85c10b1e2ecc0ac843b087e10f408382d507f605d41a3954d038a13fc26040b780c600bc0a683211c7a0534012805f006a00bc03182c5087a08b41909117015210fc0ba8013001e049c95a82d5068e02da0a6c02500be00d40178063058a004c007849f0a1a05341e3824306860d1c15582d5020e4ad421c4243806a009401782c5087a10fc0ba80b6829b00d4012802f058a10f421f8175029a0d0c05b414d80120194007802f004a00d4031843d058a10fc0ba82ef225608b4066808300ae127c2849171087602dc00f806500be003c2b8834705260b5409492b509b61b8c0a6811c845b10f4004803b0a89026e1908a9080c7009404d843d093e128c2cc85930026003c02f8157005e00d403283f100c6117a115c2ab016f50c40e240638012003c24f843f086210cc05b806305d6136c96d807a80c70a341358009001e020c031822d122d018e004800f01060a34135829500c621fc44c822b10f9018e146826b105e504446287fb00c62152116c88d11b223f4122882e816f127c1e5850d0a0e43b4a1881468137004c02f802f035a00d40328025083e00242e08e3d087610fc220843d06e6041c1358261098208b40e380b704d20efc28282a10486026c15ec4310795026e04d84ac854300241b98013001e055c24f87bb077a139a134c02f004a017c03280350b8209842208013087638f408384a3093e553415083fa84c3009402f8035005e17040098e3d0882041c007841f09fe140405a9431048604ac03a42439a82351c69b8d451a66367469a423987f655320bac26b069608f411f85e6805f09ac01740e18b9a173c4c1408d8e6e47d407490570fb21ef413e8279138d00be012843d005d00de2988a62805f00d401b851b006e0d24017805f004a0024895843b0882023411d843f001200fc00987ab00be041c0128035098a168421c954d078e27ac4b089fb04661e12046c05f004a10ec04680bda4ae05ca01bc025088200bc05e800900be00d4012803701c20dcc1a6843f011a05940ba838308620f1c98584ff12c208ea0bac037005e02f41a6802500be004c083808d060a002401f80e100ca127c21c925707be45742744165860a0bea05ec56b057900de0178035004a170405e843b006d031626d8590817b002401f849f0a0e10fc26185a10a12501c1168a490efe1a544cc88c4806f00d42e083410026017c017810709da00942b8843f006e05cc16992570666140caa6402f806a13b402f8025001215c421f84c7017a03141a085c10876110401b803f02e6495c01740c5804a10ec0048025088200fc05e843f098e09bc20f8373018a214443a879b10d21eac06f852f14b637a470c91871c1503160128441017a1044242810324ae05cc1a3828a817b10d4146403780120dcc01f84c70206104452d885110be206443c872f10d21fb43c989eb072e065424692bb08e6446a01ac025001200d421f925f263a02f41a1834b05560ab401b82fb266e10ec21e8103098e10442908994806f02f41a58343006a0ab415580c5006d045e46a84f9113d0316108805f004a00240078089016a4cdc0674089887a0f249da828c806f02f41a58343042200d415682ab004a4c7492f843f00ca017c004800f007202bc06284db09860f3400780af011224d40b280371ada368c12c8850818b02f41a580350556009421f8065093e139c290843d098d02f601a931d017a0d1414540bd818a127c2518035069a0c7c2c98599064e0c2492f8025087e019402f8009088202f40b9817708b6045c27390f5087a148421d84c70386030c1e69339032e269435c899b115a252441c826102ea02546a1417584b6270a08bc00f087a136c03984c1015e07141e68242817b110421f80130012003c0ab83f10206045c21e84db06e613040e287410179045e24f84e70012)) (q (ReplayFast.packedGroup 6 0xf1c7ee80d70d2908ae1a88353025a0e147e8412d8a56105402e8699025a478c1a9822b196e14ac7d083ab27524e9c391899b04d638445be844d05ce1ebc0898e94845704b402e91d6825b14ac0378353025a3fbc1e385a2825b017429583530d32462c20a8fa1025a08aca9c83f90e463fcc25186931fea32dc2b0899b1e3e09ac0dc88eb10a60ae42b7422b8a560d3c00983f3218e08aa096c35307ea0fdc32e8ff31c22035422483ad08963a547fa812d196d1a66037852b0b47139c1e4452b86aa0d4c7f6852b00ba0e12075c0eb108914ae1aa83531fda0d441cf85a280df0d541a9806f0d3e3fb2037c69900de1a7c29583bb06a63e8420c8ff31d2a347c1a986a104f23da2350c35322d63c7a295c06f06a61a7c74a8fa100ba1a6429593a91fe63c7c1b98ff5003a09f48b58d1e8a571a641b4806f00ba0eec1d68a8f22061c8c006852a8d3f01741c3406f8d3201741a780d5082a0fe439184a300aa1c240c2806f01611a6602e835106a60e1c7e84695a08a3b62349c01b220501be00b806f077a006c9274691887e1114391468f8f2e022c3e343f5883214941fa467d814e00ea335ccbb0226386a2dac27928e916262b883510b860a342da8f67196a38347cf82790b1116d62da866b12f6154c487466b930e25cc2aa89088cbb10549d383f68c0b09743fc860511b518fe13e80a28c370d541018f728b13044c3da452b8f3e03449278345246d0ea601290ea845b06d49ce4171804a1972096c56102261f6a079d2d92766041a051d3fb234d01761a8835506a610f421f843b088218fc1b9920506da006c0798d1f196e38447f684331d2a044c3e587bf025a14942a384db09c2468c3eb87a30f2208b402e879d01461d82096c7db06a63fcc297826b0f5d03ce31f843b087a0dcc00d8009000e00149028441087e0d5421884351c3e32f475081130f961f6c079812d08ba0ea426a900b0a5616243ef412d82f20d543e9955b1dc205c4096879081e710fc22083550c7e10f421d83730862387c21a8ea1003632f408987db1e56403420f80f30f2e186c83b866b2016002c80793b30fca16d42a890090f6a0b8c97d466b86aa1584943934b200d18fe1a88355264210c47ec45898b12558231ec419001518ee2938357004a43322fec8950d1e17f40dc8f608c6f42e489381cd22fd179e956918f0bcd0e062e283808c4f0b248834557880e5292287c283221112ce39086f10ac2155c25985b30a1e141a305c25d0ed917f60d9868e8bcf06dc25b45df9882080464745d998d231dca4f8c428ba3095ca4045cd87420b8a2e4d30102260e2491180f482d31bbc31f81688b8312ac39945b9854e046a2d5c44d087e042a2d2d417239a4c5a2d1c3551fb11666a2f95748b2f103438f459389a234b219dc33b230a46fa09fc1b9027d163e0d583bf0b1d164626892928b1f07e4384458d80b6465a2c2c40704ae4b022b9c41f22f915b61e0918105d114ee2118409058905be268827b059205ba07cc42501f114d61a894608a3f07bc8f2451d86424d72245c84f109a005a216c48b03010f5e241837908590b6e26982da8127013410083d6812301242f2408f86a6023c41280f925d2187c04990a8811f0d4c04786b506fe02540489064811f42c49a0808f035514561a893fc89f34ecc27bc45d02b913d63f480f489df14bc2ad44e7873e4f5a26fc1b724d513661aa9376898b01346bf44b5a50e46548f844558ac2109c13e845523dd12960e7925c88fb000437e847783ba07549a4440184f61002235c1b508d511d62688fe288d74184a2d43b7876e4972209c35527fd100683f91d287e309eca2b42a184f20a821f0c323015d0f7e026909e84470f7c1118d7087bf08041028f6287a7096419d43b9804a0d6426b43998a3a130a1cbc4f1218908be117823328250dbe07a90b703550a4600d8291074644aa19dc1b903410c3e18d867c85cb012430541f585324e5203cc2e500f104d609a81f4832f0f440cb42a585060a92184c2ed061d0c1e1a98888853b0a74ab242fb88125332177cc111f3501ae1f1806a82630d5409842d589aa0b52176c0e729ad00de1ff8036818f0c7406342e9899e545a140c23505010b9e069892685c70f1c1c142d58a46537a169c353230646f42b084b50a6a155c25c83e108e20c5c1bf912709de12242b991c2859f034c084402b872606dc01591be858b0d542ef42b5800e1ec2150c27d1ecd0a560278ee284d3013c7664261809233aa127c2571ad9090e08a8e02845b0f84257917522460e62115c45d01ae118a0e4c32d064e041a0a6c00900761d040f58503098104ae1588264824f05943ca87bd0f92293c3f182b50f8502f614c82a7120d02361468795011a1eca059c08d10650196154828a80c7233c4e8869080bf09942a54035840a0722017c2c7209d009634f806304d600bc01a805f004a004c004843b088210f408180b30b8238f4083814d007608f4032930b041e5534061925702e10196032806304d6009421d844102ea017c0b2814d003e00d4059802f0b8238f40818009087a0dcc093812b04760b7405e417590fa1e8406f888c82cb06540cc8794829b004c02f8025088200d4059802f0b8238f4083806304d610ec081843d087e16ec0e38347098205cc27f92572a9904ae01a80b3005e170471e80250882) (ReplayFast.packedGroup 6 0x2415e83bd0142496421e912b04be0f5c21f814d098216eca038a490b4214ac8d585d90266435463c40a1857a0ef4012812f07a6532424c80ab00260f2c050838515160a3422483ad13223aa21e9c499025e004c15e83bd07a6097c07842bd825e00942518013057a1d4a1e9c12f0156009413683f704f214dc29c83cb08620f4a29cc02504da0fdc05582790a6e128c009875307a514de14688f287ef009413683f7114608046a9452b801200ec012826d0026003c1fb8c6d09d7052448880230ef512e62d08c6d192e312c3138cd2893304bc1e58441113904be1f9812e88cb0094251801301ee1182097c02508c604ba0b9c5551d5104be0978441025e009413689151232004c25183fd12360e1c034837908962442097c02504da127c0978173081614341f98915114627f47bb82011b29102e009849f0426072454d4173804a004c98992d9020d04be012826d0026002400783f3029204bc231891a825f009413689150026003c0c6800914fe04bc451809502e623cc0748d5282e7009413689150026003c0c6800914fe228c04a849f25b214344fe8d94825f1144009800f004a09b40c6800914fe55741eb88f301d2392409781730ff90fde05582c7015600941648e4e87e702ac01282c705923b9a1ebd3a527350f4e00083bd0156009416382c91c9e45dc6b043bd804a1194055826d1eca246c16394e0875b2f9413c8361146d0e962088c5b18ae55dc62a439f952623ea0bac17503f2072c3018369922e037c46443678982002401d81c70b42292465243558aa23d6a113c0090982131c281822703d600ea1a9c5511d050d4645388ad06be22921a7c45712350ba601284628157000405584d10dfa4dac76941e7922a255c2bb895283c70024a984197900a2322096c49f0a1a065a078c0a1021102ae0128fb88103109c00690510c3a41041bf83bf0d0901de267806f8bca00061a8800100ed017613d8fe0800304b42958353000205c47fb400189320004055805d03ce04b41a982c91f4101760f181e9069e03c409683530a56017420c8ff31c220ffc7fa806f0cea19b430c86eb01ca14e48de815f0b363fbc174808109d62bbc028917083c703c409683530156000424c81e30cda41dc0d18f1e869f04b41a9852b00ba384420c8ff31a3e0d3ca3d8f1e869f04b41a980ab00021264328867103c607bc78f40f1825a0d4c295805d0832201202ec355025a0d4c78f8ff50a563e840788ff304b20d3c0d6805d27c609f41358e9511c203541de8555276623c21a7c353025a3e8478f80f11fe6096413588531ed206cc1a7801b196d0d56295806f00ba149c8ff40f180de03c4295434f80de0dd2096c06f025a14aa174c01d010508ae16582488273095c70840ab815604e2065c205040635ca055c0cb00de04b430d80aa827302ac1a982031ed1032e1a880ab04063d72055c35101563f740658d8704023d72065c35106a6032c7e840f180ba4802055c0f102720d4c1aa8fed082a01bc055413981e20d4c09c8cb682a70094ab7413986aa0d4c7f6806f1e3e04e41c4843d075648047f78ff31f4206e41e9864f0de212e42b08ff482730d541a98fed082a01bc1b6412d882a0e7c1b640f189ce0d5480480cb06aa36441008f72819701748c5406f80de0174065812d01e20d541a98fed21ca0e1a078c0cb06aa01741a983851fd9032e02e83a500ba032a075d4ad02b5032e1a9812d0272035c065953f1fe601bc6c7923b07ee3fdc7d08e1107fe0d9c7fa825b0592092433f86830dd619c429b91bd0abe3fbc5be82e91fe1032e1a98fa106a604e406b812d01963fcc02e95388197017429480cb027201bc1e58353182e305406b840b1fea09f474a83bd01d6384412d83d6819701741a98ff5027201bc1e58c17182a035c09695391fe6032c0bc814501d638448d3825b0d02187420583d71e3e09ac07881110c0903ae09c8153025a035c1a78369151e005a065c353025a04e406b95391fe601bc1e58d8f07e6032c1b4935b08920eb42258fef0456158407540cb86a604b409c80d72a723fcc03783cb1b1e384412d840b04d6235c41483730116007400d80cb0eed102e20a812c87e70d4c096813901ae54e47f9806f0796305c60a8e951c22096c1f9841507af0d5413588d711c2233446d83d508160f5a1f9c44b02110ef6137810e82730d4c1de805d025a38442d181391fe604ee23183f482730d4c1de805d025a0fcc1b38fa11dba168c7fb82cb00de363c000825b0b12092434086870c3a18d409d845107ee035474a8ff502f609f4a608138827704b41a9813b0add168e09683f306ce01740378353077a363c29383f907960eb422580d5196e3a540c6811304550fce02e812d07e619722c4c25b025a0d4c16582490d0e1864842856f8776347a1f9c12d00ba0d3c20a93a721dd0ef602e83a5870e01bc09690e5070903ae0758972845701bc3e387970d1e02543b093e50f5104b61a8807786a63f4402e83851f2e3d7478b83a5074e17f47f0939d1c0501be02e852b0456110c03780d507f2128c1a8812d1c0614ac115844307f21c8c1de85252206112c7ef80771e2e09ac302406f825a0d44744852b00de0d4c7e8822b08860f1c7ee834f07e60fe490d8723077a11242518fe30cd2112c2c443f386a204b4295806f06a63f447cb8e891eba))) (q (q (ReplayFast.packedGroup 6 0x228c45284410f4e19f4410843f087622f445682a701fe1d0425494312ae6230c9a186450bd618a435b8567023a10341cd40ff804a03fa055c0090152110401d40a1851a009422080ab0862028422e80c7114a1e9c45091ab004e008c4268771047a070c07fc343068e0b5a063c025015a2a7a055c43b088210fc14680fd018e228c47980a90155031e21d8441087e0024895828d018e071c08080a9064203fa080c8a50f4e22845f182830cd5031e25180c681fb0a3407e40ff94920a0407f40fd88820afc05080ef001210fc21d80fd114223d43d980a9044e00ec3bc92ef038e008c07fc5a1197103f605580a9014e1e9c074882081df009473b82c91d3d02ae2518009007602ac52481c7018f18b4113889f0a962012055cca104f231aa050c021004a004c004843108ba1104146910d015a029c33e88a50f4e22843b88023235500861f9802081330bfc1474089822e23ba034c487032a060c32286410c521a5c12986fe8043022405080ab004a09b42518013093e00849d9892300d2228c286831b014e0ba43bd891b0336087c04c88f326e2531c48c8753052615ac154954f123e261412888c88133009413680212766248c044849f00d2143405082e9123611fc45180a70ef6087c0cd831b0a12172c27680ab013209ec13881a52186216c3a88757097608fc2f590c9123e15942b184a904aa071415888c88133009413680212766248c044849f00d2143405082e9123611fc45180a70ef6087c276808700260c3c1de85510d22247a034c021065a01a4073818e80d300941368021014202b448a80a50ef60f6404380130012003c03486a3298e28140a4856b10b6247c11489f880d300941368021014202b448a80a52766248c04484ed010e004c00788f30f3e4b5448880691232124c363809880d3009413680212766248c18b80130012003c07f81f502910086012826d0042248ca00802504da00844918013001e002453f8089014202ac45180b5015e13fc17492d90b8a247448d88f306860d14110848100d203bc1764069804a09b447988a30632022427680a1010e02ac0098009001e060c32286470c5219ec1048271034a216c4f081c3134e0522010c013001e0094136800914fe022427680a1010e127c2d9848d063a03f409e88f3051a039c06386450c8e1924314867b0eaa16f401088a3016a1424174891b0aea248426e8881043608240348919021211344c2406981120284012826d05d2246c1e380e711e6004c004800f083e040421e843f08660524895891f2a9e01a4153811b230e5542010c013001e0094136800914fe028404380fd027a23cc14680e7018e19143148649063a172c0ca8089064e2a2c105828b1c7a04041a3856b0552216c0a4891f119216e414e914b004222043fe877b00e207da09ec02504da15542a88919087e247a07ec013001e0094136800914fe0c74246808909da028404380ab21861d5432480c70302039c14688f301df03a41e980ee81130284012826d0026022448c81eb01fa170c491813d057a23cc0878172827b009413685c31246022448c813d130a15542b594c711e504f60008179004a170c07e826d122a0284055830903160d3c77790391e86013c26892bd093641d47f48635206a0eb409e845720550d3e49189fd09e2274c48e4309804a170c13680fd122a07ac75d818f065a27f207ec02504da022448c80fd11e6170c491855507ae009413688f303d6022405584a300261134222810b07f20c247618eb108c20d3a1ebc02504da03f448f8089123223cc2a980a100260f5c08780ad1146022401284a300261d4c19b83bc88cb111c53042518b9e096412894fe87af0004012826d0112246407e88f30aa607ac05583091ce23aec02795052a1503f60f5802504da022448c80a10156004c004800f07ae02b40538329051a228c3bd85c701fa087c49181490b960c6c1458e3d0ad60aa442d8039123e261446480210d36094464543d781120f5c1fbc01323a20a321ebc02504da0224009800f0142128c1a18327015e0a34084846513c20ff442d8447089611340908385098e298424241eb804a09b405580e703d609e429b42bd801e02d419386da83d7009404484a300261d4c1de4089804a09b404488a327c2248c05580130012003c220843f087a052448f8911054e0af4479831703ea0f5c0f58a11044e1dec01d8a7f25de008c0e380e90b421c5463243d7804a09b4004800f002611040a4808911464f8449182bd11e60c5c0fa84a30876553423183fa857b0094136808911460c9c1eb40898142003c0fc82bd26e2022405a43d7851a10fc21d8441087a00941368009276a10cc1458e3d05524cdc42d84c709090af6012826d057a0f4e22087b8857b009413688f3062602840098111057a041c0c585c703ea248a19bc203203507d607380ab004a09b421a8433087610fc21e846103c6247c488891b0aa207d41e983371db63fac22b8fe487a73b7c80284571ff50cde14c838f071a1c520fac1f51ece0e3c7b742bd804a09b447980ab057a09e413e843b03c60c247c583371ecd0af605582bd1cda0f4c72880ab04ae36aa1e9c00113b90af610182bc875b128c00980090e2d0af600080251d7a4ee4725425f97ca0d843e7413396fa0f3a097c6bb035102861e98213025e140c87684990156) (ReplayFast.packedGroup 6 0x2bc0c48a490376002401f802502e64ecc42b88a111ea24343d98c03043a0a8c1f185cb063602fc308833f05ba0b5c16088f281570474004803f00d602b4977825f02e602ac63841358ad205cc13591ec823b01ac059c385079501ce012849f079e1714284406b804200940098009001e01ac0398441007e02cc06783450692064c16b811d02b902ce03580730012110401f843f098e44ac524813525de02cc2d38025027a30fc64e8c9102c70134a6d413d8002177c10081d9187102ce0128c4b192e02cc65241359492002401f84c7004a12e41b340b399a6189c6384073888210ec21f828d00d600248958021004a004c00780b30b76007c3a0803b029a12a40b1813524a2064c1a0826500e60474a7a40738946152c0108013028a309c03983fb087212b41bb813d02eb05d430188ad01be227a09ec1490c0623d447c80bd07b618ba09ac001004a10fc05985bb0e821304093800900d600ec0b181bf0952053421d828d2256128c00980d1057e04f41a082650a9604d497e8c2707f608ec143868d13f63d7c1688d39009a4cfc2df413580420094009800f026904f601080250026003c1a682f7026b056408ec3cb08621172068c0210026003c0ab8333030502ce21d843f051a01ac004912b004a0d0c1a590ed01fe0ac40c985c50166033c0e384a9098204f40b981190a3210ec21f84a30a960f3c06884310475046645287a700461dc2068c13503fa09140c840b3868e009421d843f09460ac42a585b1001e004c01080ff02ae05dc004849f0076309c03984e880d70a3403540ab91ea215c2578904814300046018025192e4efc669408d898e1ef43ec8bcb0f3612c47b0838f1ed901ae05580a1010e10fc220843b023a16ec263806b01a2063c0ca8313016602343cd40b38b7606542638021025202f40598869103203a40be86450c52046406f948d10a102ce01380b2832b2fcc3d9418f8002131c012817310ae18e4601928d19a501ae055843f023a16ec22080a1010e002489580a71492063c1bb817310ae08740354173a35605cc647406b91ea241c42b806b0ef1063e21f85bb098e10ec22080210946004c21c83fb028a0e94081818b81320992068c11d015602840fc8021004a004c007849f015e44340ab818108620f2406885c50a12090496b818382da0d32068c00f002600840ab849f068a0ccc06884ff016f01c405b411d888210fc05580a103f2009400487410cfa13040c1811d0666049e27f85c2823b0d04220874109524ac400f832504ca10ec220843f010e008409480250946004c004800f0a9605dc2d88159020606041f382eb024e02f408e818b0c4a03f432093431219060e2208009007e02ac3a081bf09524ac433e801f087610fc0438021004a004c00785c5069a0b740c182f305f20bdc0ac810303020f9c1758495031e049e3e48037024d063e0108129017a062c8a780fd0ff5060e0558441001200fc3a081bf069a12a433e801f087610fc05081f9010e00840948013001e44340ab86ad05fa0c140c083e70c0602f40c580fd120e231447e81831215062e0098009001e210c413883b108e060e06f87128303009422e40ab8042004c004800f068e03fc0558441022f19f4958928a815715ac22080ab0fb21ecc07f87b9068602840fc8025094617143f1855108761f2408b82b10f5a152c122852f1f95045e2638bcb0f36145c64d40ab81fe15ac08b84c7015605ae208885b10ae052408040ab822e110400080ab0ad6131c07f8343004a17140b5817311e6215c08081d90e6d05ce8d590b318c905ae2b584c701fe29245f98113014e1cdc40c885b10ea21e42a88bb0815715ac2638343015605cc82b8bf302d621d20b9d1ab1806215a0b5c0ab004a17148d5887902260d4a08bc0ff0ad60d1c1a180a1004a128c0e382b1095213049c8843b0a9616c408b813d2356052408d81130406151473f414997ee52fc499413d868e00942b584a30a9616c407f8293120e23cc462890d11fa242c16f852f0aee11c4396411b804a0da408d88c511de23b413c827b0aee3b0a08dc24501be23f208bc0ab020223cc464891701be5042080c0ab004a31341648e73022637b2055ce63191e044c6ed40a1804a02ac45280a1020211043d3828d1142045c0e3811b068615ac15880ff117a130444f88a3272209141aa88c2822f10fc08b411b804a070c1a28349047a0b5c3b888a3004631346474117914a004c004800f0916131c2d38027192d042607f88f6820302ac04380210252002400f84410cfa1e9c41080fd051a228207ec31501d215e494840a18142107c1df80090d8206b40b5841f077e028436081ad215e02ac45284410f4e03f40538821087e03a4263873681fb009c0cc8297010e0084012800f015e1dc40c483e3045202fc30686110c52046c13c827f195a2e9419f82dd05860b5c45140ab8142107c1df8009015202ac85786c1035a00f42208bef235502ae05480ab0882031c5248c94818f071c11882270ad6070a050c0a101fa031c012845d08623da2063c0ad0042004c063910c81fb028401288a501fa0a3445084410f4e04041e3843f0b8622f446185511bd639c40898c9a8203399464980e900462084053877081fb11040508009256244ac21d800905d60d447ae40a18142007c07e8087004204a401280090156)) (q (ReplayFast.packedGroup 6 0x4f405f80fb132e22c209ec4a30a9624644c287b906d238fa07dc1cb01f63d641008d8281f700941648f492326390205fc0251f960b2481d407991be232446c889f133a23bc4768037061a11c403c40698886128c2a5844b0042008c21e82e7151e039c49684c300d202fc4b0889f11b227ec7af81b5137102fe2258021004610f417390e480d3216c43488730f362134428822103320a7c18682df01be4d1a011c28d004610f401080250026003c0348a8f089226442e2806b864a13e2034c023089201ac0348023087a02fc54780fb023242841d382a50a2e05ca07dce711cc203ec0da83b11d6d02fe05f806b035a008c004844b151e0ec41d380391d5201a4217806b004610f41b090dd014e06d49f38642817f01ac0348023087a009405f8443151e23f407d83612766243409e88f3028e117448141478afa0fa4817413d804200942518155028627541e240fb9ce239840d98c74817f112c011406b804610f405f8857089203ec4c88ea9121a01a4483844b151e01ac3d98361033202f40c98087014e02b43bc88a1043e0c6c09e801f07620e9c21790dd137a0944462824705621a040a39041120a4234955413d843e071c25e84a9120a13cc1f292ae81f7009403585c4817f01a4011843d004a03ec9d980bf1d522a3c22580ed0f36046485083a7038d0466365842e8213000485c40fb80d2008c21e80250892112c1b08ea91322154c2e2887500d70d0c1a2806a80d3008c21e802511fe01a44bc94c9089222c422585c50f9e049c9d98343068a2f9407d806b10d903ee0d681a5145e130c7354069804610f42d98069017f11244c84069804610f405f886d00d203ec4b58021004a004c007815b13aa279446f82f505f222444ba819d0aea3d2a05fc069004610f42d980bf0892264407dc44b01bb25ac47f802501ba24642be8fcf1f2609e476140dd92d611fc47f8317004204a4012814304be2a7c41e8e7102fe22c41018a98817f00840128013001e056c4f280ff069201ae0e183b1038901a6011843d0b6623fc22489910896110c3e7895900d2203406e8dfd17ee37aa034c021029e051448c825f107a2ec47414023851a008c05f82b713c201a403580250946004c22680f7088e264422e8a61092e24bc3c4897912e2256446f896b07c6066c2e58aa508ce11fc27e40d1815e0f2a030c789125e0f8c4a2800906e20084094846f06be0184448823721a607dc40d830311be2034299897480c3172c0cd802500c208941708d1b1a1634742db8272818f3edc19b8a9c817f01a4035802300e7128c0098009089a03dc22384c706e60a344c8849710da25c4497895914c212c42a588df1e7e0b4471b4069804602ac1988325004a004c010800f02ba128c07b845c8047031c01183250155008e063806b004601a4039823d038a0e1424f80bf079e026c9c440bf8002031c084806b057e008c0348073047a07140e180bf004a0024958867d04be04f44c88ec31cc233ec02484d10739031e011806900e608f40e180bf004200940098009001e031c146811901f6034209ec28d04be0024222856906e609ac09e40d1847a064ca39820f01a104660638073004601a411e81c5038601ac1c28021051a04640a684c10666062428c83ce82330a341a080c700e6008c034823d038a02fc0358385001212ec222856906e6099c08c80a927ce097c09ec23b0d1a444c4ac88fd0aaa25a208cc021093e0ccc2848189079d031e03980bf00420094009800f291613da055c0250b8901ce0118069001200ec0e18345004a0d2416b93a5047e08640e384a921fa031c03585c500e64e6408b4073801200ec009800f00e605cc08c84eb001200ec0b981bb05be27bc49f892f126e13cc3a240738376228447a87b311e624343bc890507c60a7c18682df09e642fa011c06900d6009400483430ad60aac07f82b10b8a26440398281015600ec4e784a9022e008c0b98cab19ae047616488f28047046408e88f50f66008c3bc411d837604743e7875f0fb21ee410f813c823b0474011821f125e24e4488813d85be43ea08ec78913ee03b47414117801200ec46288cb0f5a1dd40118172815701a4035856b055600941a180ff0b8a2644158834b022e070406780a704be36ec7418ec31cc2095c055411780d603fc03480bf070a071c1e58021004a004c004800f01f719f427b407380d615ac0348343070a13040e389cf17a603ec03940bf894601ac03480bf05560ac408e801307f20e141e5841701f605cc8f640fb81fe0d1c01080130012003c08b40bf81f601ac03483850b7602fc3a040fb80d603ea08ec06b01f601a400f81c700d60e1405fc4c10a320f22034c28d00d102ae16488c880d304740438009007e01ac01081290156029c12f80690e6e1e6c42b881901fa01ac436885f070a02fc2a9887501f6289205fceb707263a72034c06b023a02ac053825f02ca02a40438009007e0e140108129004a131c05f819501f604d42178bcb10b21d2c14c8be11d3a3a0c7618e61084209d416481b310be213440c839103f643fc034848f08a6100c930413590da1f3c013892e81f7128c00980fa817f097c6358c6517963194010812902e631d442b88a111fe20ac21482a303fe4c2483540ab801200fc52480ab026a131a055ca49023a021c004803f00d6008400789cd0156) (q (ReplayFast.packedGroup 6 0x128c2a580cd088210f42948023020e02dc03a810f01fa03a44a8855112ad03a6011849f01d2021c04a80a7041e4fa410940fd9086154442440e9861603f40108129085a4f74074410f923e154449140fd9272154449f40e980460e0c010812901d21f6407e801f004e18b40e3887481d3008409485510536159c3f180e901fa0e4c077407582ca009400780130042031c0ab83050b6214a4011812911f61ecc48388f3121a20ac47e88f5091202f42e783d500ea2e7432286410bd61a742b3846f0956045a03ac82b004623ec043808b00ea445c3bc40b78026041c012800f0042031c0ab83050b6205940118529016e11442cd8f7b021e23ec3d9890711e6243447e88f50912173c991831107aa1cac39a85ef0d1611bc1cb811791f2136c482410f9f6e03ce000802504f23b0c26882c90bb903362948023004204a401280130012003c1fb810f1322027c12f8ec31d0639c4164891f0f7224644798a7f122a4c8c241827527ba05fa063c02514a102de01080250026003c0ac815d060a0b5a059c0a7102e09f43b340638046003c05a88c5037a01d403140a7918622f42a888a0814309f4044c2571189020e011901b1d52022406388411eb5017e04180a1004a0d042d883450686010401180210026003c02f931f088610ec8b48417059e11740ae851d063e0c9405a812d04be26447308e9d141a36ea02fc025068216c41a180410946017a041c025068216c41a18041094602cc1948041066202dc4c88023014e00941a0832d227200840c38323031202842d8834506860024007844f00761d048b48417019a130413184dd08ba020c01183870c06259c06e8a35085e0cdc45040b7804a0d042d883430082128c21d805e814f00941a08021065201040c38189014216c41a28343019e070c25180a70167110c02f40a79492063a050c025068216c4020809f8946111c489404188921134020406b80420094009800f00d5018e1278d428083018c2b48040812f008c1c18173073e31aa020c0970026018c29f809f014e05dc2b58741087e071c02094f3014202cc1468117149205cc47e80df0f6502ce24f80b6814f025c031853f02060286009856b0046128c21f856929e60fe43a081c708220a34436879b146a215a04fc0630a7e025c2b580210026003c18282f902ae112421f844d0ad2040ca7994c70e82071c208816b0f35018e01080250946004c00785b1060a0be40ad843f088a4a5a011c023087e018a011c0a1013e008c01082e7016502862248062813f11340314069863e0b5a031c06900c611041c280f280c701a401180210026002404f803f27ee018c15582d9020d018e011809f27ee0024034803f00c602841208021038a029c0c28132806f00dc09e88d881831b7c6a282011bd1029e0508023001201a404f803f029a06b49fb83bf0042128c009800f059e041c20f912b087610cc1378e3d0fc20d040ab82650a9605dc03884ad134a04bc402409f8142018c03480230042004c8b880a7276a0b9c083843b086603040be809e81830aac2dd40a180d2008c0108013001206442208435007602842dd82ab020e06142a283ce814300040118191004a10cc031812700d20024220803b086a10ec895841f01ce0efc2638a4925de027c04c80c10bfa02840cc8c8124f63232050cc971972266405090ae833300046018025102a06d449c893f193a326c2a8928c8183292426380090076217c43a879b0ed6213443c872f199e16e41f1821f063618ac34d85ed0182015c0f889ab1095027e26384a3013d0646034802300420e1407982e70795062e2638385004a062c64b8cd3194a32e46688cc90592500a0c5c5a70bbe062c61e820118f5062e2638385004a062c40a81b5189a24420c5c86d10ea1e6c428887906d609642a7871081e701a401183bf0946004c004812101ee111c2328a5d06e6152c263848510ea21a442889fb1ebe201429787ab05a227ac2c68e0a80c701a42518013001213040c885a100c600f40798385031603dc223846506e6152c242886910a227ac4fd418b81e6018c0348023077e008417382cf02f2062a079c00100d200240c88063007a1684260802508820d9c5248cd313324a32031c023004a004c0318199088203ca0ccc0630046009400992d92766043a054c92502b9018e0008069032216842608023004200940098009093e066405392db01524ed40cd803f05ce041c20f912b04de06ec937899300c6334c9c18cd083771c746668fe7136e3ff20cdc5a10982128c009812101ee111c23284850a9621a493786e4833301a4011849f033211040908385280e14241e74199804601a40c881230982004c24f8741242e501c1a2850905160f3c21a810a82470d2c0919216832301a42608023004200940098009093e071c09093f700761d045e982ab020e06141e793b30a11062e2608025001200ec1b381c70b42292464b8cd31896160c26882c90c0d060e1a2834905ad01a60108023087a112c1738069079642849fb81c680d3008c00992d5088601a40bec2a9031503ee01282f305ad01a621e801300464b54010844b05ce0b3c0c380fb00d203fc3f040fba1da0a2a034c4430946152c0118021087a112c167818700264b5413782e7004a01a49c894c7068e16c403cc07901f604f601b8a630a5a258a07dc4a30a96) (ReplayFast.packedGroup 6 0x1ce004807188920dca02fc0350a521114031826b081a1024305803500be018e2518013087e0fe202fc03500460024224843f07060dcc9ef8fd280832314485853111f900d6020828d004200d40208105030a09bc0198023004a128c004849f27662814a63840b069603fc154850d0a9201e422184c7007e029429089350e39010601a80330046008401284a30026127c02080e7030a042c20f843b086a151c0f193b304d6102c01b850d00be050c0968063016e02fc05382c91f22080c81b4063804a37a47208d4502de38fa02fc4a30a8e09ac01b810313be38646eb8dfb1c1638fc3c680c08083017c01a8041004205149728033004a4ecc031843b02060262031c4a30a92008c1c38991147e110c3b18075019a03b448c897112ea237c29680be80bf0104019802504d60a3c20b845c808300d40198021004a128c009800f008209ac2a384170876110c98f93b313223aa402f89d502b5017e4c8800900e642ec08c82b127de241c47a803f032a215c2588cd0808300d401984a300460084012801327660104031838707fa26440a1807300be3aa42218119137a4374044809880c7128c2a48023004a004c9d98041070e0ff44c88a3f08861d8c02f80bd12e225d44bc880d11be25ac296926280c30c0403883dc80bf008c1c384a30a921d8c51a80cc806b00cc0118021004a128c009800f093e017c0ac815d153e03fc17b90bb05ae1524192831f0a1a041c0418023093e143400780b5014e07f403180b304f6058401a82051f11017e012805f00c210cc22e40a184d605d2030c28d0002017c21d80330946151c13580370026041c0308de91b7207646fd40618066017c21d843d00c2004c08384a30a8e09ac01b80230706107c0108103029e02dc1358023004a003ca0080bf016a028406382c91d023ea46c18283011d018600981070946151c135803701c200940308099016e02ac7c880c785923d6205bc3690f7102ae05f8fb504f6046c3d940a1804a3f3476080a11e910266251854704d6009404c8149120e242c479890d118a14b42bb8e408133128c2a380251bd2376c6f682c9136901861358023070600840a7810300c2015c39c802311f6242c48688f50ff60bc423c848907aa052a030c06104d6338c672885502922312030c049004a38a42c88e1080bf000401082cf00be0264146825f015626440308dbb19f63a0c73082bf0092095c9f540ab80420094009800f261a055c2e2834102ed026601082cf051a0262052c26b00460e1c4288ca91009026602f8021059e008c1c38013001e097c04c815701fe4c344c88e9d1b763a0c730844304ae52349ef40998946097c019805f00420b3c0118387004a053c0b68061088617141a182650a9202340778196811b008c1cf93df0e321d1c2a0941080eb008c1c38a3a80c3097c01082cf00460e1c019802513223a747618e8308860b240f3891106f2246202fc4a300260fe40c040418046128c009843b047100ce02f80ab00be031c02080230042009424f8075016e03a4019841f03c610f4220838300c2039c0c2840b0a1a023404c8f9f1b1a3f547f58fe9059215b204cc041016e008c24f803300ea1104010805f01d210f40308185081614340f18025018e039c04680991b4a058c81c4099808202dc019841f00ea03a40f18023087a0e0c010805f088201840c2849f0816143406380e7011a026449a84db04060d4204cc0251f263dbc6bd83071f150236011849f0a1a009405381fd04460234087827b059235f47c6408d8046009447d87b3120e243447e88f5037a0f5405e85cf0912183c1af87fb11f20c1427084db0b6221fc482852904361702030c0230706078c25180c70042004c004954d03260fec228814500c2023406e809904ca02949f7803f031e065413d86d881bb008c1c184a3004204a4012854b020616c40a482dd060623ec3d98907121a23f447a88c50ff621fc1ea80bd0b9e1224297880508e6183c0b3871b033a198c705408d811a02940818de0814b0264095408d80460e0c004803f031e0654524810f014a040404640618b363dec03080251e263d2c079811c80c33aa471380090206026413282b1007e063c08981b30f3500ce07e80b700822644074801309460fe4011838700ea017c0638021004a064c0198061028a3aa4039811911e6243447e8147120501ce06e897880c300940108013001e11740ad40339322009404f844b0b6201cc288849706920d1c1828303038a00cc4ec891911fe25644bc826300c103f6074801309460fe405b8041004600940858465149a152c18285b081d302dc009843b01d2111c08540e9816e010421d89911d5202dc020843b1322008c1c3802522d2017c06380fd0886033407493df022e3d6c78182591f1d045e0a482791f96097478940fd80460e1c1ff80250026110c20b84470216033407493df01fa3a0c7de8fcf137a15fa07ec023070e504412282571efe2462074ce9d1ede09e47d540cd80460e1c462839f1c363eac12b8f26816f01d402f80c70082008c0108025001209bc145834705560ab415480b70b620ffc21d828d01ce0614205841b0886105c01f81231492062a05bc02509460d1c154854b0b6101d602f80c70082008401284a30026003c0ab83050b62033421d854b00ca009400780130042031c0ab83050b62))))) (q (q (q (ReplayFast.packedGroup 6 0x109482d9423076d0c0612b82ff84f607fa174c20305d10bf625b8a8700510be6a6991cd24550bde9a0814d0e0a4b8a176c2c7238e07bc12581a503bd03a613d80e881e3048407842eb809e554c330926a85d3133c10b42e584b203f2170d25d039e01ba084c203099e042216fc1ef03150a3e14783ec85bb059c0de42db809e0b6616382208477133c101823a85a7012c03442d1836a024a0e5c27b03950b3e20693568587013c03742c1836609fc93a40fb899e07bc07d81a2857b09ec12c81fe81670e8c05942b7a51e002a11fc27b047d00de0f780368553006c00b411784fa045a0dcc1b904790a9e12c807480bf149c02f42a58032005a151c2c903f90a7e0778686853b4544095429b84fa07fa14cc04300dd0a5e1018a88852703bca32428fa132051a07bc11301ee281a143c257048d0a069ec827f81de1982139c0030d55099e082812a8443080c1104001800218da131c0010ba1097e000905284ab0004379409180020242128c00123c9093e000846a8127000404942418002418a11fc001295d08f6000945c847700048e542398002196a119c001286908a6000851e805f0004017400980122192113c0092a89089600095688443000484f421d801247ca10dc00129cd086600087ea842f000417242098012442a0ffc001236107f6000904e83f7002433441f780024f020fac0012aad07c600092c483d700042f041e7801241720f1c00129a1076600094c2839700049cf41c3800245da0dec00127f906ee0008622835f000499f41a1800252f20cdc00129b106660009128832f0004a5841958002412a0c9c00129f106460009450831f000495c418b800248620c3c00120bd060e0009480830300049e1417f80024daa0bec00926a505de004928082eb00049b041738012135a0b5c00920b1059e00092f282cb000410b41638012440a0b0c0012369055e0049166829f0024890414d8002175a0a5c0010ba5052600085da828f0004854413f80021bf209ec0010df104d600091268267000437b412d8002126a095c0010de9000e0008002824f00248b041238012413208ec0010c99046e004853c8233002433b40178012005a08bc00120dd043e000908a80b7016c84441058e0e13ea081c463067104060048357250103fe33091e081fb000419a40fba13a4252079c1e91dd249e416d40ef8002178a076c00120e903a60d581a903f206b49c593ab0b66157c2ac4061886e0182070c27b00e503761c491c080bf10dc02f40cf83660262066c3891dd1031e00e83bb237503060048dc4817f101412c93d3245902f6000944e816f109413c91308167006c090803e815700040ec40a7884a00aa052c1a10c9e194c83b90510de21c8437d82d28143102412e9287096a5154329855327b5027e21382832a5242dc921409b884e0a0c92194550cc2197c369872509de4922038c55f00e102660009178812f0024ab0408d8012129a044c0010d4a50ca041cee51d8a3b34769827b000236fc12b824723621a0482081ab048e19fc83b81cd034501e609f919f067501d6000929c8057044c015407380021aba038d05120820df49a681a880d746748c2849080d30004847406380024a32030c52500bf0354ab54041a75a1cf4956403b886e462a01bc001209100ce5be8c730abe1d3a012c3bf0bcd008e102800107bd00860d486610bee18842e44013888e110c01d400fa10e06a2004c009001e048400480250946004c01085c501ee01aa010c0210046002422689910042008c004844d0066111c225809f14c200dc03a80cd1f1e09e47e5403584f609e47544023851a0024090800f8012111c004844b0042004c25183f900460e1c0048033089a119452e84c70a8e003a010c4410011003e24280a4801300cc24f80350ad6017c00484bb001e070c0e284bf00424ac44f884e4804300d421f8061004600d400484bb093e017c04d850b0ad6003c0e2804100420c94191831f126a0b3c12f85691d71018602f80350ad6002425d849f00664be4272400f804a060a004c05f008200d40198023001e018421f844500e2002405a8062801301c4004803f004200941908a9f01f6053c0344071801200fc0108025028605544ea806880c7004c01a843f00be15ac3f0810b088a018c0048061007e008c1c1925104be025c5248135032a033c217823317964e6451a4061889200d202fc041006a017c03980130042003c0ae815b0ad6008c0128009093e1124222803b0e8200fc030856909764ecc2838807014201c2039c0130042003c02f815d02b6010401a8033094610fc1fe80730ad642ec0048449088a0dcc0118383087e0094251854d27660a343768079100a1eac1cf808d071e0a847ce4079851a00241b98023070623643d68a2727be19ac3464073802610fc010800f02ba15ac0d74071926a38e2034c4a30a9a040c03480a51bd206cc6eb4069894615340818c5c80bf00d4012844500c61172020c035088a017c294803500660084094802500c609ac03c88ed0f5a23640388e311bc637d42ce82c9119201cc03487f70106010414c827925a1020e2b587e080d309ac010802502860bdc034823a80e337cc294826b11b210140418025001201c4707408380024ef400080251bb241c46e4407980be27b46e7405f8a5200d4135844500be236412d825d1e15) (ReplayFast.packedGroup 6 0x3eba0f1c053014a077c7f695630b9a046465e9009142a34920efc21703c6077c0418053009e0d6c077829d02fa32bc0a09574853b013c07786750a4e0d6c68c81ef24fa0cea10bc1e303be020c0298217009e149c1ad835101de328c33a903f0539085e1ad817d009e149c1ad80ef0cea085c14ec1771f6607ac80d4217899e080c81f82171a2508060a0806e81bb06b406e41e3810602947ec804f1f5e0604077900b0cea40fc804851903c503ce00180f283c7135400585a907fe18cc27141df83be029404181eb06c9077e7cb80530106029410081df03c509de8c594eb2019077e13b82e307120d640b9817f0d560d8c1ff921b2a26077a13bccb71fda06cc0a983328403029402981e329ca0c420f1c0a51f660d94052819b1f5e3e8490e8e78814b0294041804f058e07acaa986870639050612881cf151104de02782ec819b096444240a581060294066804f08263ecc10e8334819b013c6f98f9700e23eda052c08300a603347d095630742328c17180a51f65025e2918096819b37cc7cb8fa1080e033413b8fb2819b03340528ca2819b133c20393c7278902ce701811919d502960d982ea81373e5c08c8d1280e3108c09b406ba36e534c211803387121b3c93f8721077e00ca029c0b30106014c0698141068a0504059808300a6035c6c881410166020c02980d7000e35fc2cf87b100e2363a034cfd11a32026c657405380d202cc041805300d6078c066820117822f0c6c88d9308b648ec0da953f083e34e46cb80a51b3108066c981b51b3209ec8e480991dd60532066c1e300d6014c034807106ae36440a993f31b2a08ec9498c4700860aa2038cd9904f60334775842304f604ac038829c83c7078c0358d9883c701ac0f1831b00d1078e0358d9900d6014c03481e32ac609ec62381b320fa34f20f1cd8f00d7014c03480b3010601ac026820103c60d5c0a492551512198460082a59d5234ac0b58cc480d7014c03480b3010601ac100804d029203bc3308c0124ba055c697427f84fe3002035c04d01de198460080ef0d0e0b047fa40538166020c03481411b0e014c6c783711b220d6c91d841f054a336c69e825700d6311c0b5836a86e32f0c5e085711a7a0da612b84070a6a00c4a8d92a4854b098c69e40539b0e0da46c980531b22149c22d92a106d5014e0da837119b6014c1528c471a7a0e542c2437186b251fc32a86a90da603049128d9686d30da46c8921d06d702ac6a943699b0e34f412b94ca86cf00c432a414180d2050402680ef0cc230041b2c17120190c460b88fec83bf05c470f4141809a03bc34386750cc219541008311028206ac6e0819d048a077a018c6a90da60d941b183eb00620fb218acc59054a3842018c47b08d20f6c0184311809a1d22168c437247501a60348d7f05a23ec20ddc3570551026e02982a480d305c46bf809b00d23eba09bc407058901a6034804d062204dc0dd9327259506ee0dd820e862305cc19a41bb84620e642248ee8826f4c9c964406980d23eca04dcd7f1f5e0c447d08fb306b205cc7db8fb5062a39e40dd8283084e026c394855b035a06cc2af813719450c569e88fa081e7061c12086ab01e50c467d084ed009a0c5418843619c4638840da8e272a761004712435f8c2648c21aac2f91f6d0d4e08a8fed1b7a3eba1a8c38f00060cf4355841f247e4f521a7c01b0a4e10543624347a48247121a2cd3d1aa6364ca228d7e8683262c1fc43118622328a19fc671207d0c060a69041060206d4923824f1c4d0c067108301202907fe12b81fe867705dc7ee40b382e202ca19cc2c701d90cde19b920b2ac60eec61943379a3e557c65b433382123fc2192cd271fde3f6c3e08cbe816702cc7d781eb201903ce0d680f2816702cc6cc81eb1afd033621182c507fe002c6cb853b1a7902ce05980cd24e61a1c330833304020c9492e8fb0866704a4a59800b057e0cca066c0cd016503a6393866101d10cd67db8fb50a7637ca199d36d0daa0ffca6992730d0e3edc18ec981049103369b686b524e61a1c33a804b025208040348093035a0c741928fb3019a3eda18ec4d529660afc0ef81e9033a185c12485191f65033621180cd06f90c561e69338816702cc26a8fed06b20ea47d78181201502ce18a84d51b1e0d6402783a91afe02cc6cb8d991b0e1014a8c93ce854b0d641524315862a0c7402595530cea1984100925d1f6240fc0c090110772404a18ec2d11fdd0c5602595530d0e0c5416084d506b20ea402581472132052c83395530d0e0c74192d2110643060480f431d9f2e48947da43158096554c3438fa124223fd2098cd13186606cc18a40b39b3235fc0988d530632365c12c840101fa06b40598c468637364c1168d3c8633135409342c189aa0d5cab183a9212e146418b82c11f66406c9e79018862f328c66193cf19890c569238d2a86230b047d9430f9f5e098c70f430da6b233aa0f6c359018106c63928032832f4c640a5408f884a09e4047409d839a069a034c3c1099e080c0268199013a059c049814d032e01a40f683150e1a06c43009375217a4a62185c41f05cd07c613c8425215d052602481ef03e2080433086750356077c1228186813b0134100809d02910c2626783c10ada55b43854307836e0baa009c0c3002504be141842b025d06462678190860b0efc0fc86c08607)) (q (ReplayFast.packedGroup 6 0x2dc05581b501d2095c9ce945b0ca641b412482c71e0903a6a41836103b60b6205bc09f006e045400380311fb603a413c8e2104ae076412380490d0e349c30c83bb06ea0ffc05b94b5064903a6a768e21009e0b1c050c2570525027e02e803700a637cc04f80a1084a00ac0ba8ca31a26076c18140a1822a001c7cb949502fe1ad436a8354813f00dc02e81b51be60284074809f1f6d03a601b805d020a014c0038fa1194605d48f480131a25028608a8f97292a3e8402780a101de094433084a5025902861488ca280bb00c47d8403780ba00dc0da81db01de116493b806e806f017408480370062028404e8cbe81430d5c0188053003e06ec0c0804300aa03bc04186550cea1a1c09b405d8212014c08c8037021203a40e681b503b604c4a3f805d04aa194c65b80a120da0c5a0e6c35700a606ec0be8043049e05d467540e9821200c40298fef0232349c02480e8821300dc0558109039a076e0da800103aa076c84441cd806e00c4180413181de19840984109839a00dc01880530ae23f6c6938c1f183a3a8c0ef8fef013a0604084804f06d23882084c0311fde027465f8053029a4144084901483bf0d640c08e2103664e7480a41cd82ea00c401b82631c410606693817d197d00de01b803100a60d747d88175013500de01b803100a63e5c7d88175030250646f9418180d217e46f9417580920b7a0b9c35902ed050600c80c32851016e973814c806f00dc01880531f6204646898049042a51fa01bc03706ee00c40298e791f623e5c0da838d0282344c0b9805b038e0ecc6518861029e37cc97384070d4e4f5202dc18500a205f4061918d015e0efc0fc805a82e700c47d881b50106013c17b8fb682833e5c0f79437242a150c7da4109884648ac1bf8389077e4ac48e0811f266a0712020c04f010500de020803100a615c47db8fa11f6204640da8d13238e4de4024864f006e3ecc8c583c705c60ee420f838909663ed207fc055037503a602e8037197e40441d182e2808301047cb40e587fe10240058fde808337cc0188053080e3e847d881b501ca010403440e5a8fe02fe9e9865480830e5402090e7039a4852050c4cf07723302040c1b504a901a60728ca2806303fc0188081014201a407481090106034c05f4109858e013c110901a81d3054c80640698142020401881eb0106035c06980688143020407f8031022a02847f082b5064203a480f8f05269e389a05fd01f2a5a00d415340a1810203fc018805301420ad405f80e90c260d7c9e789f281d302aca6740bf856a09ec00380bf0c26484205fcff3009e45ac1728336814309ec08a8fdf04b210048b583f100ea06b468c8caf099e51247ee844d275502067db8031017e0ad404080e91f41020601880bf056a03fc02983e71f4202848f183ff29a61b3c36a808102fe525205fc031020a02fc074c0e902a63eba082c1151f2d02fe0b880be81ff54dc01840e99d8e3ecc02794971f6e080c92a80fe817f0d4c7ec40a19f5e37cc6518fb51f6e06cc05040a58232089a018c171006101c607182fe80db01540c2814f0412089c03680af060a02c2018c0bf00a6029402a8031037601c404e8c5904c604646194071814a014c03881b300ba03a405581091d2a173475240e982324f4468f407180aa06ec62c807104ae00740c18c32817f00c402980a500aa06ec1ae80bf00ae026a05fcca300ba344a04ec0fb040101760248228806300c402e809d197a387c12b83f1201902767d7805d806202746578e0303663e5c02e907c813b00c405280bf025215c404e80e901f605043a440fb836600040ed81d5240503a662c8ba9174e0da204ecdf3080e328c0d9838f0be6485432c809d029502fe01880a5025215c407480fb06b20304a1594a10cae1a2418b81b3092202fc4f940fb996e384460b8c150366101c1b3945a81d33e846518df306b206cc0608fb501423eda038cc3b002d01a60558ea08063014c052806900e200c47ec8e1f1a4a3ebc12b80e31c3e095c12081ad07624702018c0a500a601a403880311a32380c7cb81fb04ae030c02a80ab1d1206148c680af077e07e407484770256041437085031fb903a612080dd06f500c62b880a50252014c034807101d2101c07d8257180a301c7db806b006205d47d940fb81f6057e07192bd02b303bc0c381d328c903ee2038d1303f6030c07d8389285e47e473c83bf231903ee95891c1022206b49aa40e980e233ac6f980ab0e7e36ca071c53508f901c618780711c06098c7cb40718092038c03882631f6d038e6f98749099e03bc71180e91c4d01a62b8801f00aa05cc07180e504ae01a47f680091a49039668980091f41038e18a8cea80d3007c0348055025203ec07280e30301039620380e50012305c74a8fa1182a09e401891ae81cb347c689952319ed038e2038055030a077c0d18a850caa0e2430c86d301ca038c0af811102b24ac4228830c83bf04a40e881cd03be002460b8fa1182a0924018868683bf039c00f8d1f1a260d6484182a48303101c0c38003294a07a41da9189298a347a0b9c18305d205cc12b8fa129ca3eca0b9ce1129ca388a07dc01f062a384467594e5009203ec71140a582e2078c0ef8357014a020c02982171f5e0a5c0c0817320150a5e65e9009009e0a5a10bc357037605f402180ef0caa19d43438d25026e) (q (ReplayFast.packedGroup 6 0x9ec0318eaa839f02ac0e141c789a2408a0e1c1231cce06447bd41bd84f64844a518e4e8247008408bc52702e50086273802081c3477c041402186b200840708e7f1cc639f408b80d7037a42c426f8c6703f633cc1748e52822f39fc723804f04420b3474280311ca503860108fb300420384267819b1f8608e49ec8f1281c33d44010c02101c239b475d8eb51b6e08b472e40e180423aa40708e67004300840558f76804300840558f7b038e149c91d845b083e133c26a81168043048c01081c31f1e3b3c7b385150d12518c6f541c38336073a091c1c30246071c7bd949b2045071e0cd819184fa06420e1c1ed03863dec822949b1de1070e0cd827d038e070c76886892945073e13481c729723b2a0e3c4cf038d045e13e8117027a0afc3928678839b4a1c6f740a581ae02920e5c0491a55071e163811683871454765419180c63df20c7cea7031e36ca0c0d021031e38a2091c45b05a9027e2668060813706440414061859603b2022c4e70089012e268806e808b01140258d7f009a0182042c0911a2501867cb815329b63ee2025c04b1b0e35a40c08d9b013610dc1c280610712365c69e8d390109026e6b98d5300db09e4031404b809601b472b8f17086e0e1402f806107123cd4798950f1b9d01b6025809b00da027c0ca8f7a813f048c21b838507120184025809b00da0b24026809e8247012c04d806d032a399a036cf7d1d5601b421b8259204653dc1f89017278a331a04fc09f02463de483986870d524bdc6f04123853e41ea04fcfdf057a3d7204dc05f02c101b675580612041012e025809f00da189c04d406d838601b47be409f813e3cd40918f32813f3c5c92b83ff02ce1aac1b1838927ad026e0918f7a80db013404f404b8106012c77c806d03963cd2036c1530089012e041806d039600c4025809a80db020c02581c7059603bc343806c838f012c02281530137071c8114045808a35fc02282dd1f6501160e68d95039a3cbc0e6804501363a920c9c22d1c45011602281cd2036064c091901c8327406c13e80070a4e55ac20f804d03260a6c041825908b60b5480c41cd85ba35a416e81cd0136354a0e6c2dd1b3209f40c08d9b099a01d412b8d3c8397012c16581ae82df09240b2d06d0279048e164804d043501b60ec8248808b01b40228f2f1e16340c6b48ef903963cca022c171024601b40228d731b2a0ba466d404580da05c40b280451eee05bc80d4045808a086404d8034808b1334687804503c505967be901d1a5a072c811406d82e201b4091cf511f723ecc6bf82071f6e059409183bf220a39e2091c283043101b60b881cd039e35cc6a98d9b1b2a048c2668083027e3664165806c839f073c0ef41e39eee032c15141df9efa40748118eab04f6048c1698082839b05c40e68d731b36526c6ca41cd82e207320ecc2571bc107360e681cf89a202f20e6c0ab1ef9071e0778687053648e412b82cb1c51062e7858d691e6a008e1648022813f00c47bd8f51013e37820c0cd73006235a20b0ce570062399a09bc25b1e0104c66e382591bd10426165810e81ef09ec03140df8592043a05bc5fb029502ce1a4822e814f03541a7402f809e00ba052c525086255aa04fc27d03fd026e1e69104811f146484b4073836e0e5417e92ac80e30eec902837507120ffc8db402184f201ca009c0311e56045478b8dcf00e2004c37380211e3e023c018809b060e3cba04dc0312a763ccc17d8f30804300c479581151e2e01c400986e71e66472413d84230c261b3c0a686dd0495004e0188f2b00e2373c08a8f1704f2004c78f8021011f0a446414021836e0082009c2790062373c08a8f17011e10940538d6900ba320ca0b8389274e004c1ff8d030092506a038c0311e1501b6344907a8027001c009405d8d62414430f84f480a7109c13c81d902c2037c162403787fe50f2018c037006201b4803835b00ba014c71082570136116c06b809f1d46029480a80711fb5027e13c907d0366098c0c0409b80ba095c036803101060a54077944c80db026c098809f0a4e0d6c07b80b7036a014c03681b5009e05fc949845902ea1ad40e781090165026e07b809b1b6504c604d80f7013e36cc029852700ba3844950843708b6462c713808323be388a04fc09f01ef026c029803700ba06d4116945b0c9e3aa4806904120a241f4127925d04de013c0fc8083244253ac91d40b78136017401b80b71b4e07aca7d40b7813606d402e825728b6194c83680b701ae4fc404140b780ba00dc75080d301064844806409f806e387a04dc0ab00bb00c47d8805d006e3ebc06b8083009e062c077866105c10176029813100ba026a034cd1102fa327a02ec131016e0d6c02e8377013e00c4029835d1f6206d41c68d1302fa071c1d98ca30a4e03dc6f9405d80ba027c029813100d2344c08c8df31f2e143c7db413182ea017204fc037292e39e405b835b013e014c02e81b500da027c05b805d02ea014c098804f02ea06d4029835b06ee04dc028811902fa005c177805b193d04de0278d11048218f42074131809e149c1ad8d1302fa0d446514109836a0e341a3921480db020c22d923b083e01b2082c17d194503a622d8226816f00dc7d7409f806e014c04f803b9f5e39e47d0803b1f65027e02e8037013e020c7d78e7905a23e8204fc04f050100de04f80370062) (ReplayFast.packedGroup 6 0x373c77c80351cae044c101836e82933cac6e795331e2d04ce0d78e548213006c3a6402f804600bc0108f1e81d3008c78f402f831600bc7958dcf1e2e101c0118f1f1e6a4f4c112402fa82a3c2c79a8ef90592080ca4d81091cad008e01780231e5e3c2c06a83e7026603a48228ef88267390c16d8e5082630b0c074c0d7010500be0178f2e80ef149c8fe843b07f500be011802f1cae05c47858f3529363be2017cf0b00ee35a410283c1099e008c017813080ef3c2c03b808305b63be203bc02306b601dc0be80c71e6a3be41018132818f0d6c0744077818e008c77c8f0b0406320c1c784cf005e020c09980771e6904ce16490831e6501de91d9257083e0ffc9e5405f8406420a011cf2f1e5604cc02f80231e2e133c03b8e53084a4bfc86d407780ee010c02680491cae109477c8d691a06080c13c8825018607c40bc933a826704cc020802329723c5a099c0c700be133ca5c8043009a01246b48d03030a030c05880af077e07e412f8f2d04ce3be2063c0231e2d017e0118f171e56031c641838f00bd031e2118f3280bf0df4358909900be0faa04dc40528110116137857280473cbc785804507ce3be40118e5704f2526c82292651e6a020ca48865f08b641b46e7953f234e3cc2011c0451df2031c6b4809b1ad20f0401140c78406133c06a8119018d04c60418023809a008c91e905a818f00bc0848083059204cc22d8f34808b3cac77c8203008a395c212827906de499482087e91b9d011677c8203018e0ddc0988d6907a2084c1e0804501060b1c81f90ad167e19bc339826f04ea09c413686010e0e41b4184929926ea09240098dcf04a642f2022c4cf01a60112098c01b06ae05240a78cfd05b2020a063cef90262395c13c842524ca031c3308d03009203ba098c20302624a247994157823207d4681413181ce080c26783bf078235a408482c701061b9c953870902ae493a084c3570262053c084414986ae006c0a783bb00a2030c96f413386ae089a098c01d03fa045e0248d02821301040fe40e5aa0e04fa02ec279282e109402e40e18712199205fc6d505f1014e1c68407236d00961c98025221d01162cc80ff1ad100b68c582e3080e426a004c021005a3ebc05f8045005a3c2c004808306b207ec0298d12817f04541488f9680a700b401881c303de0ba47d980811f6253940cc8d7e808b3d44016c291017e3ccc05f8f170012020c02280e1004236f41ac81fb1a0603946b48dcf0092014c72b8435005903961ac8167032a1b543558f350182489479840bf8012020c02280e100420d6405f8dbd03f6039408481171a56366480a82e929ca406a08bc109006206d4695902309a20952084c03104f6018ca908e2881cb00c40a481951a5902fe7f080450012020c05f80e180420d647ec8f2b1b7a00c40fd900f2a3a3494164863105d206d4804900729ca364411f900c817f380c12b804500623f8c13d923103fe1a0434393c50e421b4c20f855d07de15f42bd810e808b0114004808300420d647ae8ef91b7a07ec68781ef1bc2045c20380bf034502960728e02808b00847b94009852200240278f511e1600c40984009858603840998009021202940224109899e134408481731e5d002616180e1026600846de803109a2408c268803124e254bc908940f0cfe53940049077202e51fc6964133830211d2070c2c31eba038477c40a58fde1a1c05241099e6a148c79840e1808a03842658359011a54942918f7881c31fbc34393ba814b518c6e7409f89a24082030d3d300bf101c6e7404580420114795802100c23dca022c0211f5e01147b9805f1e550186018951c80bf0084018900f0596043c01083770342065413b8d90808b008480484cf004240247d78f73067e04ca010c02100be020a010c021086e011444e82e680bf02940228021086e462c030805f1e163ecc11d8ca280bf011401084372316078c02f80e11e66406c80f809f20450386070941502123cd2070d27104f6043c06782cb198d01867a881e300be0114010843723163df40708ef900c23de2052c045004210dc1ac802d0106011401080d500be079421b918b278a002433381ff02de02947db8f0b1f6a3ec42cb8df2814b073c0529415040213340c99010840338a41169016814b09ec052810e83cb0d640228021086e00b40f2416f9efa3d4407082cb022e05ba0ffcfe11eba3f6c7cb8f17045a380a0f6ca0105fd079602f84630c9500b60c28055029e0b9c8be811f005a0a2c19380ae83c7017c01080d5086e0114292864b07f2118c0c2898a823b07bc08e41df9e663cb4785920d1905017e02f8020839f3ccc80f8e27059e34aa0cdd4f1028d0646418806e831f133c797418180623c5a09bc1e5027d045e0ec8ef881c33ddc2668f7c814b0b2c0c04021804202947db4021814a39e4010804502e2045c1e380e0822f04dc0528116826f02947a84131838601ba08bc19b1f65029602280a500420f1c0b880e1a592500463940a5814a04c475440a5822e04c4a81827b01c202940c740e181c23a92098c0ab022d048e020806e822f3dec7338171032100ee0988257026d008602283e706ee00842768123022e00ea0e1c4d11f71045e0918fb70042011409181171ea23ee426883c709a60a0c09e813f0e4a42c4a25921e8247008409181c3039e01141f3837704ee)))) (q (q (ReplayFast.packedGroup 6 0x2c79891e32331029e01884cf1e5e054c79580091e3e02360358f32810b00cc0388031010a3c7c0048c82810b00cc03880311e1600cc03880310206320c0428f171b9e3ccc13d8eeb02123cac053863d02c206bc79840858062081479980ab03d60584041808d018e0214795408d82424b1c21e82e6810b040c1c680311a0604ec10d81f10d560adc798407180e213440199271198e07fc0468475003638a409881c7028e03bc8368655017e40840429287036a03aa05fc74d0386035406b80ab0379023626580bf011a027a05fc1ff004252ec26881270b2600640989341017e03cc0754131809a01040b1940e81e71c140da838d246a408a05fd271017e03ca093c1ff030602fe12c81c280e313440199271198e07fca8e80710b2601240f780092976086c0ba80ef0d6a03ac32a819f035a3ba41c4922b204501c60388009297501c602b84d100e23f8ca8a81ff09a230846119271080e02fc0ed80eb00d6408a05fc4070006155c14786d50d5611a41f5836308f60e2c9c7407189a2006c01794bb017e164c0389022817f012405f90228247095c23b8158806754aca928c9502463dcc7bd8033084604ba019cf7b1ee6132c01981270772002c7ae8f6907fe46dc1c4838d1eea15a45be40339ef63dcc7bc80331eea04c47ae82911ea23da409b937b1bc104de7bd8f730d9a1bac0e78de082633de49d7812f80123da2019c0331ef23dec7b98009010a3da47ae914d080a04543678721049e2df42af91190b5500ce7bc8f7b1ee6399c0978009010a3da47ae9479223e1014019412f9ee6399c7bc8f7b1eea3d4422a8ef88247054ca924085a3c60ebc2228b7c805f02140178f35036a405a042d271010a0b8c0498d9a810b0a44017838924e213b480b8cc71e6a076c0ba80930006065c2898084805f0e8401795631c52331c089d023276e3ee2017c02f05c60812084d1c9029904162688fac81bf3c540188fd68137134406f809a820700c479640eb89a2405a070d4bb01bb00c478f404b83b6012a04dc4d100b1014e7a68f531bb63d6c0298f5481230d2c1188140810b1c1425b4079842e399a02ccf0b00f200ac02c81b3279101e67cb802b010a007478587b100de076c7d8406781363cc2015cfa100563c2c04880e10476048c095809d257a3ebc651800100f2030c0338e79034a4a9c1df80dc812300ac04880e1898a4af2048cf0b06b60f9c09f8091013a05fc6898ec7020902260158f0b026a41dc09686a904d608ec6f98fb5250e4bdc044957904ba06b41c48ca31f623ba48e093151f660f441098203167100ae05e802b1afd020605e8d8e80573e5c7d0802b010203840278007017e3eda070c02b01c20202015c02b1f5d02067858f971f4204fc9a080430376097a03cc001025606b482894e9238101a6215924325e204bc32f8389077e06c2033c12b0132414482081ad035647040fc8389257d00ae09880671f2e54e40ef8109005610642928069075615a408985470a9616bc26d826505621322034c41f08321494129402baa72107c0ef802b1e1600c408183891f4252a419e402b83be52a40849539083e1e1c20c8525030a10f421f8b7d0a9600ac115824d010201a41198fa480d301e40348e7c81033eac03c8fc280d30a0c92a820702dd019e1ad80671e0e3e7409f8657010201a40d981cc810351f4783406786b63c2c0188263003603fc0be80eb0106344c0f7808104aa2bbc1da812d026e17fc16680671bfd098e7858fa104bf02746514255a5263e920c2c18508660d02129c0e9045606cc6898a131f4e01e47df422b986205d4652402b9b923c2463e8e5300563c3a09dc1170092076c69340e59d56542407240b78e9a106406b813b06e50116828822b008a4672023c047016e019a002c25b0009069e7cb81151f5d03768209051221e03740d3405180a2511a11fc13f026a04ac85886e9047d093e1c491b68493115c04142478092347a11fd051004908eea54929280ab01540578185285108a606b810884130b1c11440eb8082058c104400585260afc00380050296185426c840901d508e6077868704b6518c17f8eda845f11342258b7c827710f409d4029836e00a2115d0512082163ca164229809e0a4a113c0491a310896104806e801f09e40074221809a012466c421b80924d0210cc0491a5102a602a80a8842f04ac09e909920a2169210ac0211e550826026951e840f198490742059ad23be40268f0b04fe3cca0fec04d03f908060108e9483ff134479a41fb84ae14d205fc0030d6a02fa0fac27327a907c6139929e81d7114407541e589a203920d1c1a3045501660048ca280530e542fb86a90052016498241e3803a2a320efc01d0e99066e26a819a839f096c88a41af885618fa0a4c4cf0291068e83684d1027902361ad852501190686219923a8327109409690db0d66064a0cdc5ad055d02961ff800b28560292017c02f1e89066608a8f1681c3525400392930092344c1dd920501c20dd20c9c3ff29d24e9a0c5c2c909a2055a0b9c0231e41055e024815682e300bc797416f885645ec8ed819a82cf030c00c803882af07bc09b414989a23f22089c41b06d900d60318e30805f13b4017802101d100be0748009005e0b746b4402f9e1603a40a48c8301d200bc01a8f2d1df2077c009904102ad00d68eb93d1083e) (ReplayFast.packedGroup 6 0x10bc07988e280a3005406d40118022048402a40118022020c028809109da01641ad835900ae007c21c828d085e22cc0388087018601ea038c35906b610bc21c8e671ae605ec0c6883e80ab0304993401186b202a402a8051012213b402c801100ae007c9938087015e46b40c48071051201ee1ad8359087210bc3c58901043e02e4189948f0c1101c6a33807080ab0d641e58015015a004403d815b02da0244028815d01621dcc02c835b06ae006402b8087235a0624a3388af1ebe01f403f8071069a08dc02a4071818e0384038407d89da128428988bb09b6146c9af834c80f702c4094805106b6004400c8057264e02bc22e81450ae21fd403d807d09c205a446040b186b202a2056c00300b20afc05680c303fa35ca056c05100320244056835900220342056c12906b2004424e8057050a0c8c0aa81430ee601ec03e88b70fea0bd423682d70796021c05685091176161c8a982f1118102b6250849d26620312028c05106b202b41e5405186b20144054c0c3079501461ac83cb01620244282805906b6082c106805108ba02cc1a680c7015102ce250819a8153519c00a812501c203540594051a8ce016400a801102ba02a40668051234a049407080b3820e01c2058c091003200441ac835b00b20f2c1068503093a117c9709467016201ec3f384e481630d6c25084e103e644442ca935f1eca03c2048c09106b20f22048c05906b202440658d728123004400c80c320d202c4196821101664a9c04840cb842603f445580cb1eed03f67b483c11eed03ce0ec8f5080e30d6c1ab84a106b2152c03840f186b60d5c7af841d12bd00e600c803f088601641ad83570942152c7af803911ba21ac0ce888e8077047c1a5834300b20d6c00a835706b20064085843f08764cdc99681c105623d7c01d88dc81b704840e4405980b2036c075c1210183030c00a8167256210f408580eb01820a2a075c015023e0aac08540bd800621ba02cc205000604fc02c8357017a361c0fd8d3c8133000c04c40e185720aec0b340db86b60d6421c828d01b6038406d835b051a03ac72c803101363aca075c00306b60d6421c80eb1cee395413d890100ea095c2c540db9d520d6c1468359087203cc0788fab04f2036c48040f386b64032078c003084a240413c805881d7108c086890081c30d6c1ac8283120210ac21380ab1f45036e1ad8ea9201a0d6441a405180a2035615682ab02cd014618f801921e20d3417a8050819b030c00882f3018e39bc1f0834c818f0acc1588166818300441938329015d02fe20280032499029e110802c8127000c95e408180060892034c0030101016e001812a80a70124002404f80060a62023c003025900ce00187a4805f000c02c402d80064a4a012c031040900160378003804a00147a88005006654aca928ef900061aac01783b9001600b402d83ff1ee64f5431e8f5c805f00140638f7903a607da016c00501b500960028ef903ba075405380db00a50016012800500625452012c025000b00140558f0a800b001472b4025804a00cc0d980312a3a49c406694bb09a200bc0168474804b0094019825708ee03f2012c031029200840128033036600140198e791f6e55540348fb0804b00c408240058182001401980250106134402780e1017e011c02d802101aa3df40ff951d036600b6016809281ab030401280050106013c07080bf008e016c01083b9013e03543688f7881ab00c43688f30813f3dcc0188f2a808f00cc1c780d5013e0ffc20380470016547205fd515017e378204fc033071e035419e83ff081a107c1fc85250a4e027a06ac1f50065011e2ea84072a25009606a8025000a020c0d3804708ea380ca9b804f1fbe08e47ae4047804a03540d380050106039c08a951d290e011ca9b893c81c3009423a81811eb9033604e803280b703847b44025804a016c6f0404784123eba012c05b004a0eec1da800501063be468781ef008d016e02d8005006203ac04140bf8062373a02dd51500665494002804103fe03f412b81c2804b016c012800b000a020c1ba801d008202fc0758ef8817f00c46f0814b20ee343ca3d8f7880b70094002837506da0e240199525008207fc0d980bf00b652ea05fc0bf2a490306938952b0062063a012c0c1004a5492060c00501060d5c060802507fe132c77c8f791ea22174163859b0be20332012c415000a020c012803101d73c2c0f58f32804b0ffc26580f12a7a03cc0028033099607fc938951d013e06cc28c9553051e053412080eb0cc21c0c124905104ba00940178e1c81e7001402040f189960d5c0028033023613a40f481ff0082094206dd52b2a4a036c1dc8f6881b708747ae800b07fe00cc1c793cd1ef5031e7bc805304b207740c340a7aa5654940a98f72800b029c0028ef902463782002c0a7018e00c410281a11e56034c6e780db06ae046418c814f022e001479840db818e00c41028033099e3cbc0d08f2b22663c7c78b80a5071e011498340c7806607fc063809d2975031e01981ff036649c489980938126503a05fc4d1005d029e0e18f0b00623d4203bc45b00ed021606a843301e1014e7a880cd1ef100ee402803b00a501c621c8f5f085e256a01cc26b0032059c01c8205184e00c47af88dd0f9a202c01d80db1bb500ce0198071006202142678f2f1906054c79580a707fe)) (q (ReplayFast.packedGroup 6 0xec00a802b1886088c4c68001151100ae018801b1b2e34e402c809d03ca3182008c033001e0214019802b001e00440534035809e0062019c0130056089c016402b80660062014c0211c2100960108246801f00ec0078025040231b401d809d1cad00961008025003605848a280e4804b00ec0158205004a00a4749800d1a9d00ae00980668053024c02680e304ae34ca013c0210055005e13d8028800f001c00b401d800e03fa00cc0070375004e0038018801f02ac017400d832a00ba004c119000f00ec00e806b01660034a228007001200d41f3801300da3ca2006c0b3003a001c006800900de3c8a004c01d004e015c0078009001a32fa013c00f001a3cb2007c009003a02cc0359445001e06dc641400f80d602cc01a800f003a51141f3801305923cd200ec01d016601ac13c8098803b001c0068411003a06d40048e14803b001c0048dcc800f00ec03a8006801b00ec00e8037048600d2003c0b300d609e403881ab0352011c0d681f900d600d421280b304f20454003800d0d6618841be942101f203d41c483bf02f202540888027016a00fc6214071a082016a01bc01d016601ac13c8029006d015e059825728b201aa01bc1990069007601b80b300d601c400e4037800e1ec40598035006e01ac00e805d1e3d007601b80070f62015c00e8dcc80af00d403584250179007600e83ff23c601ac00387b1016609e40438c56803b001c3d8805700d6007403b80b304f2528a01bc38900d64e9c1ff801d000e1ec405982791c223c7c14382570d0e19fc2da861920ee32dca808036803b01ac00e803480ef37340188e1c80eb01ac054803480e7335400d8cb4806b00d406b803c806b01cc017807500e601ac13c809f006901d6035807304f200a40358073013e01d2039c06b01ce03640058efb1bc63d4c12b807280eb01b479d407383ca3e0a038c279005100de00383af23c600dc01f406f84ae01ac13c807480d701ac069803c80d701ac7448e571cf2045475081611d56521c06b82570346020a035ce5700d6399c03880071d2a1ec4755804b1d4501ae03381e308864812033c09119ed00a612b8074801700ec005802902a6027a014c0310016085403b81728017002c0188f32801700c401480e90062002c03384d5012e002405f8c88805300a40188f1f22660092014c031005201c401180a500d5002e005806780e20602005c031005213540378f1f01d20e3c033800b07fe0232037c031012e02fc7984029807600c4796807d004200ec04f80b3011200c40048071005231fc03780ab20da42646318c8b20f60afc8ad845126b2313a014c071007600c478b803b0126016c02380290bea410437880728113009401d407d80ee01f406e803a80fb00ec038809f030200c401184d5020602bc03e8051043605846818011190501ee01180af190501de06b807680e300ec0388031004a3c7c6e78f0b02e23ccc8c5821d011e09ec20f8f3101463cb2038c63b06ee00ec01880e9043a01c404f8dcf1e623ccc204825b280901c61bb8088803b1094038401b816601ec20c801d003654c200ec0b10ae2028400e80b6814301ec21980b10592028405c80ad005a20c467b8c330366003a05cc5250042040407440a18042091c05081331ded028601080a1015a33a203dd53901ae02c420c852507ea020c01d8451005e0b1c03d806e816700bc01d40b1807618f420c80b11e6a408c6638e2923c6405c1168fb881633cd40898e28805700bc7a74003800600aa044c0030111019e0018066815f000c11f40ad8006055a054c0030325024600194768117000c3a440878006033a000c003000101fe001823c80fb000c5d5407b8006160203ac00300e901e600180ec80e3000c86d406f800604f2032c00303c10156001810e80773d4402a8f5d1bc23be401d8f7900b3000c076813500de41dc0e8910080ab015477c403b807601c47b980591df2078c1ff9205071203cc03280791ed246dc7bd40799df2481400e8c950742079c7ba8d73009a08ca032c0031ea2378402c8ef9192a019415a81b91ee901c620c81e280cb3da4001813f003a01947b9821702fe549a02cc12f00b23be2032d209077600ea02cc06504520162032cde100063d4412b8f7300ca04746874065800600f400d835702d601e202cc0650832078c02c40658006020c7a883391ef1016668780f303050046008816a80af000c0b240559ea203cc0af4051800604fa01ec041000900ee0018190803300440be40178032004400b40399ae6005602680048023004404884ed00b20d6c1ab835900ae007c00a8087018641a401c8e6708720a34217894d12021e2c1ec80bb0c121b0c01d897d0a0225bc8aa803d1e9e09f47b7403d80063d44a7e8bab054100ee24483c2807303ac00ac01500a2015401c812100f500e601c805100aa00f403881c5055600ea01cc0110122014402a8071093a00641c08121040a005401f844925aa019401c40718022024424e89db024201c201ec091003201f406481bf0732112401e407d80a20044048849d00fa142c197820e80fb1464048407b86620cac083407180320cbc10780c910450156028805906b635cc0088359087210bc9d8894d107e025404588b30f160cbc064820e80a301640088091093a1434283955d046a083c1a1835b040a0d6413280510872) (q (ReplayFast.packedGroup 4 0xe4007802f040a006c006805103f60052006c0df001a361200ac0151a75003e059803b0026347c78f8031001d006e00f80210036007405980831e3e04e4a374021aabe020200dcd1f002632da008c1a500c9003e0c58ff68007000c010800f004e002c0088ef71e5203dc79340118042002c001802700223dc40c58d0c8023000c013800b0042014c69180f71a41003e00180270042003c009803b1fea00a465b93b71e3d003e001802100d1000e0018011003600ec78b805b040a003c01681170082004c0228c8280070084001803a802300ec01780110076008c012802b0067014404990b10a6a075c0a8402b8036002c7f1402580aa01e4011800b06b605dc292903a80470d6c164807902ee149402a901e803700d40118025016600ac00d8021002a365c02c8d3a805702cc0128023007600540154025816600940118009007600b40e5804904c24edc61940258012009400240238036002c010803b00060814004811701de1a1c01182c920f63cca011c1ed1e95002e005803c8023004401d8023005a014400080e3216217a40ce8033040649941228064806700c480d809b2039004601d80330046004400d8009006e0b2403c8219005900de0188005009234b2008c02300623f8c0088023059201e404e8cb300be01ca019c0110046) (ReplayFast.packedGroup 3 0x14059800300760034001803b0016000400380088017000c01d800b001e03ec630400f8016408c0598003002e00ea003c0050086001a004c0b3000600ec02980510bd21a24002800f0066038c004824a801f010c00c8d18801b0b24028800103ca018c2f48009833a0042001c003040a002408b8004800700ec00680031e55003678b8171040a003400981170115003601e800f001a134c03d8f2d19060e3c0178205045e373c203805d23720c2c72b400f80c2011a006c03b001a3c7c65b80b3036601fc708400d807600347f78f1f0062012c7fb400d801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34159 : (runProg 6 (evenMask 217) (s34159,get4 s34159 0) p34159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118 h123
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
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s34159 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4152,(R Z7792 u123 123),(R u1 Z14 1)⟩,⟨(R u21 Z1160 21),Z4938,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2141,(R Z6425 u83 83),Z2141,Z2141⟩,⟨Z3384,(R Z7248 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z297,Z4326,Z297,Z297⟩,⟨Z1378,Z5197,Z1378,Z1378⟩,⟨(R u48 Z2405 48),(R Z6797 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,(R Z7350 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z548,Z4492,Z548,Z548⟩,⟨(R u96 Z1559 96),Z5441,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2822,(R (R Z6948 u82 82) u89 89),Z2822,Z2822⟩,⟨Z3794,(R (R Z7498 u82 82) u83 83),Z3794,Z3794⟩⟩,⟨⟨Z748,Z4718,Z748,Z748⟩,⟨(R Z1812 u115 115),Z5693,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z3130 u57 57),(R Z7124 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4014,(R (R Z7616 u83 83) u123 123),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z158,Z4198,(R (R Z7816 u37 37) u101 101),Z158⟩,⟨(R u32 Z1210 32),Z4979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2200,(R (R Z6625 u37 37) u101 101),Z2200,Z2200⟩,⟨Z3428,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3428,Z3428⟩⟩,⟨⟨Z329,Z4374,Z329,Z329⟩,⟨(R u32 Z1426 32),Z5259,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2518 113),(R Z6830 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R (R Z7370 u37 37) u101 101),Z3619,Z3619⟩⟩,⟨⟨(R u108 Z600 108),Z4546,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1600 96),Z5475,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7007 u123 123),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3852,(R Z7532 u82 82),Z3852,Z3852⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4751,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z5955,Z1847,Z1847⟩,⟨(R Z3180 u54 54),(R Z7161 u123 123),(R Z3180 u54 54),(R Z3180 u54 54)⟩,⟨Z4062,(R (R (R Z7697 u37 37) u89 89) u101 101),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4234,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5012,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z6737 u89 89),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3460,(R Z7291 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z379,Z4416,Z379,Z379⟩,⟨(R u21 Z1471 21),Z5351,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6859 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3677,Z7396,Z3677,Z3677⟩⟩,⟨⟨Z646,Z4594,Z646,Z646⟩,⟨(R u96 Z1643 96),Z5544,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2985,(R Z7047 u74 74),Z2985,Z2985⟩,⟨Z3873,(R Z7561 u82 82),Z3873,Z3873⟩⟩,⟨⟨Z1035,Z4801,Z1035,Z1035⟩,⟨Z1996,(R (R Z6137 u37 37) u101 101),Z1996,Z1996⟩,⟨Z3252,(R Z7195 u74 74),Z3252,Z3252⟩,⟨Z4084,(R Z7720 u89 89),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z263,Z4276,Z263,Z263⟩,⟨Z1330,Z5070,Z1330,Z1330⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6763 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3505,(R (R Z7318 u82 82) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z478,Z4447,Z478,Z478⟩,⟨(R u32 Z1521 32),Z5389,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u118 Z2780 118),(R (R Z6903 u74 74) u82 82),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3741,(R (R Z7461 u37 37) u101 101),Z3741,Z3741⟩⟩,⟨⟨Z676,Z4658,Z676,Z676⟩,⟨(R (R Z1735 u2 2) u50 50),Z5637,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3054,Z7081,Z3054,Z3054⟩,⟨Z3975,(R Z7591 u83 83),Z3975,Z3975⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4911,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2047 48),(R Z6287 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3324,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3324,Z3324⟩,⟨Z4116,(R (R (R Z7746 u37 37) u101 101) u123 123),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,(R (R Z7799 u37 37) u101 101),(R u65 Z22 65)⟩,⟨Z1173,Z4943,Z1173,Z1173⟩,⟨Z2146,(R (R Z6525 u89 89) u123 123),Z2146,Z2146⟩,⟨Z3392,(R Z7253 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z308,Z4336,Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),Z5213,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2409 48),(R Z6803 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3561,(R (R Z7354 u37 37) u101 101),Z3561,Z3561⟩⟩,⟨⟨(R Z560 u67 67),Z4503,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1572,Z5447,Z1572,Z1572⟩,⟨(R Z2835 u115 115),(R (R Z6960 u83 83) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3821,(R (R Z7513 u82 82) u89 89),Z3821,Z3821⟩⟩,⟨⟨Z764,Z4730,Z764,Z764⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨Z3137,Z7131,Z3137,Z3137⟩,⟨Z4026,(R Z7627 u83 83),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4203,(R Z7821 u123 123),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z4984,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2206,(R Z6701 u123 123),Z2206,Z2206⟩,⟨Z3434,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z336,Z4390,Z336,Z336⟩,⟨(R u96 Z1440 96),Z5317,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2628,(R Z6836 u89 89),Z2628,Z2628⟩,⟨Z3639,(R (R (R Z7375 u37 37) u101 101) u123 123),Z3639,Z3639⟩⟩,⟨⟨Z618,Z4558,Z618,Z618⟩,⟨(R u96 Z1604 96),Z5489,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2946,(R (R Z7013 u37 37) u101 101),Z2946,Z2946⟩,⟨Z3857,(R Z7538 u82 82),Z3857,Z3857⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4771,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R (R Z5999 u37 37) u101 101),Z1854,Z1854⟩,⟨(R u118 Z3189 118),(R (R Z7174 u74 74) u82 82),(R u118 Z3189 118),(R u118 Z3189 118)⟩,⟨Z4067,(R Z7702 u89 89),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4250,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5020,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6741,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3465,(R (R Z7299 u37 37) u101 101),Z3465,Z3465⟩⟩,⟨⟨Z391,Z4426,Z391,Z391⟩,⟨(R u21 Z1484 21),Z5356,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2679 u115 115),Z6863,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3686,(R (R Z7412 u83 83) u89 89),Z3686,Z3686⟩⟩,⟨⟨Z651,Z4622,Z651,Z651⟩,⟨(R u96 Z1649 96),Z5589,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2994 u114 114),(R Z7054 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3878,(R Z7565 u82 82),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4826,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R (R Z2024 u101 101) u104 104) u111 111),Z6159,(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R (R Z2024 u101 101) u104 104) u111 111)⟩,⟨(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z4094,(R Z7729 u89 89),Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z275,Z4286,Z275,Z275⟩,⟨(R (R Z1356 u74 74) u89 89),Z5093,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2350 48),Z6769,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3514,(R Z7325 u83 83),Z3514,Z3514⟩⟩,⟨⟨Z518,Z4458,Z518,Z518⟩,⟨(R u32 Z1531 32),Z5403,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6908 u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3760,Z7471,Z3760,Z3760⟩⟩,⟨⟨Z695,Z4670,Z695,Z695⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨(R u108 Z3092 108),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u108 Z3092 108),(R u108 Z3092 108)⟩,⟨Z3984,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3984,Z3984⟩⟩,⟨⟨Z1095,Z4921,Z1095,Z1095⟩,⟨Z2084,(R (R Z6357 u82 82) u89 89),Z2084,Z2084⟩,⟨Z3328,(R (R Z7224 u74 74) u83 83),Z3328,Z3328⟩,⟨Z4123,(R Z7764 u123 123),Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4178,(R (R Z7804 u37 37) u101 101),(R u65 Z30 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4953,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2159 u44 44),Z6557,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3397,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3397,Z3397⟩⟩,⟨⟨Z315,Z4346,Z315,Z315⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5222,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2460 48),(R Z6808 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3575,(R Z7360 u123 123),Z3575,Z3575⟩⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R u32 Z1576 32),Z5455,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2862 u54 54),(R Z6982 u89 89),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3829,(R (R Z7519 u82 82) u89 89),Z3829,Z3829⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4736,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨Z3152,(R (R Z7145 u37 37) u101 101),Z3152,Z3152⟩,⟨Z4051,(R Z7631 u83 83),Z4051,Z4051⟩⟩⟩,⟨⟨⟨Z180,Z4212,Z7837,Z180⟩,⟨(R u96 Z1232 96),Z4992,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u108 Z2217 108),(R Z6720 u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3443,(R Z7277 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R Z348 u67 67),Z4398,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z5330,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2648,Z6842,Z2648,Z2648⟩,⟨Z3647,(R Z7381 u123 123),Z3647,Z3647⟩⟩,⟨⟨Z632,Z4568,Z632,Z632⟩,⟨(R u96 Z1608 96),Z5498,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2965,(R Z7034 u123 123),Z2965,Z2965⟩,⟨Z3861,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3861,Z3861⟩⟩,⟨⟨Z991,Z4777,Z991,Z991⟩,⟨(R u108 Z1864 108),Z6065,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7179 u74 74),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,⟨Z4072,(R (R (R Z7706 u37 37) u89 89) u101 101),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4262,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,Z5057,Z1312,Z1312⟩,⟨Z2295,(R (R Z6751 u74 74) u83 83),Z2295,Z2295⟩,⟨Z3491,(R (R Z7307 u82 82) u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4434,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1502,Z5375,Z1502,Z1502⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6872 u123 123),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3703,(R Z7422 u83 83),Z3703,Z3703⟩⟩,⟨⟨Z658,Z4638,Z658,Z658⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3006,Z7059,Z3006,Z3006⟩,⟨Z3883,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z3883,Z3883⟩⟩,⟨⟨(R u21 Z1050 21),Z4862,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6209 u74 74),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7208 u74 74) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨Z4102,(R (R Z7733 u37 37) u101 101),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z287,Z4294,Z287,Z287⟩,⟨Z1362,Z5150,Z1362,Z1362⟩,⟨(R u48 Z2360 48),Z6773,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,(R (R Z7330 u83 83) u123 123),Z3521,Z3521⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4467,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5421,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2795,(R (R Z6915 u74 74) u123 123),Z2795,Z2795⟩,⟨Z3764,(R Z7488 u123 123),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4682,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R Z1761 u114 114),Z5658,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z3105,(R Z7097 u83 83),Z3105,Z3105⟩,⟨Z3994,(R Z7604 u83 83),Z3994,Z3994⟩⟩,⟨⟨Z1112,Z4926,Z1112,Z1112⟩,⟨Z2110,(R Z6373 u82 82),Z2110,Z2110⟩,⟨Z3339,(R (R Z7239 u74 74) u89 89),Z3339,Z3339⟩,⟨Z4130,(R (R Z7772 u37 37) u101 101),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4190,(R (R Z7812 u37 37) u101 101),(R u65 Z62 65)⟩,⟨Z1201,Z4960,Z1201,Z1201⟩,⟨Z2170,Z6577,Z2170,Z2170⟩,⟨Z3418,(R Z7262 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R Z322 u3 3),Z4358,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1419 32),Z5228,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u49 Z2500 49),(R Z6814 u83 83),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3615,Z7364,Z3615,Z3615⟩⟩,⟨⟨(R Z588 u44 44),Z4530,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1580 32),Z5467,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u118 Z2867 118),(R (R Z6993 u37 37) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3842,(R Z7524 u82 82),Z3842,Z3842⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4740,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1839 u44 44),Z5768,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3157,(R (R (R Z7150 u37 37) u101 101) u123 123),Z3157,Z3157⟩,⟨Z4056,(R Z7690 u89 89),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4226,(R Z7851 u123 123),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),Z4997,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6732,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3452,(R Z7287 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z374,Z4406,Z374,Z374⟩,⟨(R u96 Z1457 96),Z5343,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6850,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3658,Z7392,Z3658,Z3658⟩⟩,⟨⟨(R Z639 u9 9),Z4578,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1637 32),Z5513,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7042 u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3866,(R (R Z7550 u82 82) u123 123),Z3866,Z3866⟩⟩,⟨⟨Z1005,Z4789,Z1005,Z1005⟩,⟨(R Z1950 u54 54),(R Z6115 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3233,(R Z7185 u74 74),Z3233,Z3233⟩,⟨Z4078,(R (R (R Z7711 u37 37) u89 89) u101 101),Z4078,Z4078⟩⟩⟩,⟨⟨⟨Z251,Z4268,Z251,Z251⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨(R Z2319 u37 37),(R (R (R Z6756 u37 37) u74 74) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3498,(R Z7313 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4442,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5382,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u118 Z2762 118),Z6891,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3710,(R (R Z7445 u37 37) u101 101),Z3710,Z3710⟩⟩,⟨⟨Z666,Z4650,Z666,Z666⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7068 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3919,(R (R Z7585 u83 83) u89 89),Z3919,Z3919⟩⟩,⟨⟨(R u21 Z1057 21),Z4906,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2039 48),(R Z6237 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3320,(R (R Z7214 u74 74) u82 82),Z3320,Z3320⟩,⟨Z4110,(R (R Z7741 u37 37) u101 101),Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z293,Z4310,Z293,Z293⟩,⟨Z1374,Z5173,Z1374,Z1374⟩,⟨(R u48 Z2364 48),Z6787,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3536,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3536,Z3536⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4478,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5433,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2807,Z6925,Z2807,Z2807⟩,⟨Z3771,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3771,Z3771⟩⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨Z3115,(R Z7104 u83 83),Z3115,Z3115⟩,⟨Z4002,(R (R (R Z7609 u37 37) u83 83) u101 101),Z4002,Z4002⟩⟩,⟨⟨Z1148,Z4930,Z1148,Z1148⟩,⟨Z2133,(R (R Z6405 u83 83) u89 89),Z2133,Z2133⟩,⟨Z3359,(R (R Z7244 u74 74) u89 89),Z3359,Z3359⟩,⟨Z4139,Z7776,Z4139,Z4139⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4154,(R Z7794 u123 123),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1161 21),Z4939,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2143,(R Z6497 u89 89),Z2143,Z2143⟩,⟨Z3385,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3385,Z3385⟩⟩,⟨⟨Z298,Z4330,Z298,Z298⟩,⟨Z1380,Z5203,Z1380,Z1380⟩,⟨(R u48 Z2406 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3557,(R (R Z7351 u89 89) u123 123),Z3557,Z3557⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨(R u96 Z1560 96),Z5442,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2823,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2823,Z2823⟩,⟨Z3799,(R (R (R Z7499 u82 82) u83 83) u123 123),Z3799,Z3799⟩⟩,⟨⟨Z749,Z4722,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u115 115),Z5697,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3132,(R Z7125 u89 89),Z3132,Z3132⟩,⟨Z4018,(R Z7617 u83 83),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z159,Z4199,(R (R (R Z7817 u37 37) u101 101) u123 123),Z159⟩,⟨(R u32 Z1212 32),Z4980,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,(R (R Z6627 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3430,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z330,Z4378,Z330,Z330⟩,⟨(R u32 Z1430 32),Z5261,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2519 113),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R (R Z7371 u37 37) u101 101),Z3620,Z3620⟩⟩,⟨⟨(R u108 Z601 108),Z4550,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1601 96),Z5476,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2924 113),Z7008,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3854,(R Z7533 u82 82),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4768,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R Z5977 u83 83),Z1848,Z1848⟩,⟨Z3181,Z7167,Z3181,Z3181⟩,⟨Z4063,(R Z7698 u89 89),Z4063,Z4063⟩⟩⟩,⟨⟨⟨Z194,Z4242,Z194,Z194⟩,⟨Z1250,Z5014,Z1250,Z1250⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6738,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3462,(R Z7293 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z380,Z4418,Z380,Z380⟩,⟨(R u21 Z1475 21),Z5352,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6860 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3680,(R Z7397 u123 123),Z3680,Z3680⟩⟩,⟨⟨Z647,Z4596,Z647,Z647⟩,⟨(R u96 Z1644 96),Z5550,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2988,(R Z7049 u74 74),Z2988,Z2988⟩,⟨Z3874,(R (R Z7562 u82 82) u123 123),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4803,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z2001 u37 37),(R (R Z6139 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7199 u74 74),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨Z4086,(R (R Z7721 u89 89) u123 123),Z4086,Z4086⟩⟩⟩,⟨⟨⟨Z267,Z4278,Z267,Z267⟩,⟨Z1333,Z5072,Z1333,Z1333⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R Z6765 u82 82),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3506,(R (R Z7321 u83 83) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4448,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5397,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z6904 u74 74) u83 83),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3756,(R (R Z7462 u37 37) u101 101),Z3756,Z3756⟩⟩,⟨⟨Z692,Z4662,Z692,Z692⟩,⟨(R (R Z1736 u2 2) u50 50),Z5638,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z3075 u44 44),(R (R Z7082 u82 82) u83 83),(R Z3075 u44 44),(R Z3075 u44 44)⟩,⟨Z3976,(R Z7593 u83 83),Z3976,Z3976⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4913,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2048 48),(R Z6293 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3325,(R (R Z7220 u74 74) u83 83),Z3325,Z3325⟩,⟨Z4118,(R (R Z7747 u37 37) u101 101),Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R (R Z7800 u37 37) u101 101),(R u65 Z23 65)⟩,⟨Z1184,Z4945,Z1184,Z1184⟩,⟨Z2155,Z6533,Z2155,Z2155⟩,⟨Z3393,(R Z7254 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z309,Z4338,Z309,Z309⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5215,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2410 48),(R (R Z6804 u82 82) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3564,Z7355,Z3564,Z3564⟩⟩,⟨⟨(R Z562 u67 67),Z4506,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),Z5449,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2836 u115 115),(R Z6961 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3823,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3823,Z3823⟩⟩,⟨⟨Z767,Z4733,Z767,Z767⟩,⟨Z1819,Z5719,Z1819,Z1819⟩,⟨Z3138,Z7133,Z3138,Z3138⟩,⟨Z4028,(R (R Z7628 u83 83) u123 123),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4206,(R Z7828 u123 123),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z4985,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,(R Z6714 u74 74),Z2209,Z2209⟩,⟨Z3436,(R Z7274 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z340,Z4392,Z340,Z340⟩,⟨(R u96 Z1444 96),Z5320,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2645,(R (R Z6837 u89 89) u123 123),Z2645,Z2645⟩,⟨Z3641,(R (R Z7376 u37 37) u101 101),Z3641,Z3641⟩⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨(R u96 Z1605 96),Z5492,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2958,(R (R (R Z7014 u37 37) u101 101) u123 123),Z2958,Z2958⟩,⟨Z3858,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4773,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u108 Z1858 108),Z6005,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z3191,(R (R Z7175 u74 74) u83 83),Z3191,Z3191⟩,⟨Z4068,(R (R Z7703 u89 89) u123 123),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4254,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5028,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z6742,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3467,Z7303,Z3467,Z3467⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4430,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1485,Z5357,Z1485,Z1485⟩,⟨Z2681,(R Z6867 u123 123),Z2681,Z2681⟩,⟨Z3688,(R Z7413 u83 83),Z3688,Z3688⟩⟩,⟨⟨Z652,Z4626,Z652,Z652⟩,⟨(R u96 Z1652 96),Z5591,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2996 u114 114),(R Z7055 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3879,(R (R Z7566 u82 82) u123 123),Z3879,Z3879⟩⟩,⟨⟨(R u21 Z1044 21),Z4828,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R Z6177 u74 74) u82 82),(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R (R Z2025 u101 101) u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7205 u74 74) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨Z4095,(R (R Z7730 u89 89) u123 123),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z276,Z4288,Z276,Z276⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5095,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2351 48),Z6770,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3515,(R Z7326 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z519,Z4459,Z519,Z519⟩,⟨(R u32 Z1532 32),Z5407,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3761,(R Z7472 u123 123),Z3761,Z3761⟩⟩,⟨⟨Z697,Z4674,Z697,Z697⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨(R u108 Z3094 108),(R Z7089 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩,⟨Z3986,(R Z7598 u83 83),Z3986,Z3986⟩⟩,⟨⟨(R u21 Z1096 21),Z4922,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6359 u82 82) u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3333,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3333,Z3333⟩,⟨Z4124,(R Z7768 u123 123),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4182,(R (R Z7805 u37 37) u101 101),(R u65 Z31 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4954,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2162 u44 44),(R Z6561 u123 123),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3399,(R Z7258 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z316,Z4348,Z316,Z316⟩,⟨Z1413,Z5224,Z1413,Z1413⟩,⟨(R u48 Z2464 48),(R Z6809 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3591,Z7361,Z3591,Z3591⟩⟩,⟨⟨Z567,Z4516,Z567,Z567⟩,⟨(R u32 Z1577 32),Z5458,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2864 u54 54),(R (R (R Z6984 u37 37) u89 89) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3830,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3830,Z3830⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4737,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1828,Z5742,Z1828,Z1828⟩,⟨Z3153,(R (R Z7146 u37 37) u101 101),Z3153,Z3153⟩,⟨Z4052,(R (R Z7632 u83 83) u123 123),Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z184,Z4214,(R Z7838 u123 123),Z184⟩,⟨(R u96 Z1235 96),Z4993,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u108 Z2219 108),(R (R Z6723 u37 37) u101 101),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3446,(R Z7279 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R Z349 u67 67),Z4400,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z5331,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6844,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3649,Z7382,Z3649,Z3649⟩⟩,⟨⟨Z633,Z4570,Z633,Z633⟩,⟨Z1624,Z5502,Z1624,Z1624⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7037 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3862,(R (R (R (R Z7544 u37 37) u82 82) u101 101) u123 123),Z3862,Z3862⟩⟩,⟨⟨Z992,Z4778,Z992,Z992⟩,⟨(R Z1867 u104 104),Z6077,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3211,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3211,Z3211⟩,⟨Z4074,(R (R (R Z7708 u37 37) u89 89) u101 101),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4263,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1313,Z5058,Z1313,Z1313⟩,⟨Z2301,(R (R Z6753 u74 74) u89 89),Z2301,Z2301⟩,⟨Z3493,(R (R Z7309 u82 82) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z443 65),Z4436,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1508,Z5376,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6873,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3704,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3704,Z3704⟩⟩,⟨⟨Z659,Z4642,Z659,Z659⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3009,(R (R Z7060 u37 37) u101 101),Z3009,Z3009⟩,⟨Z3884,(R (R Z7581 u83 83) u89 89),Z3884,Z3884⟩⟩,⟨⟨(R u21 Z1051 21),Z4867,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2032 48),(R Z6221 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3317,(R (R Z7209 u74 74) u82 82),Z3317,Z3317⟩,⟨Z4103,Z7734,Z4103,Z4103⟩⟩⟩,⟨⟨⟨Z288,Z4298,Z288,Z288⟩,⟨Z1369,Z5158,Z1369,Z1369⟩,⟨(R u48 Z2361 48),Z6776,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3522,(R Z7331 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4470,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5422,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2796,(R Z6921 u89 89),Z2796,Z2796⟩,⟨Z3765,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4683,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R Z1762 u114 114),Z5665,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z3107,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3107,Z3107⟩,⟨Z3996,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3996,Z3996⟩⟩,⟨⟨(R u118 Z1137 118),Z4927,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2128,(R Z6389 u82 82),Z2128,Z2128⟩,⟨Z3351,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3351,Z3351⟩,⟨Z4134,(R (R Z7773 u37 37) u101 101),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4192,(R (R (R Z7813 u37 37) u101 101) u123 123),(R u65 Z65 65)⟩,⟨(R u32 Z1203 32),Z4967,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u108 Z2176 108),(R Z6593 u123 123),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3422,(R (R Z7263 u74 74) u123 123),Z3422,Z3422⟩⟩,⟨⟨(R Z323 u3 3),Z4362,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1420 32),Z5236,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6816 u83 83) u123 123),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3616,Z7367,Z3616,Z3616⟩⟩,⟨⟨(R Z590 u44 44),Z4534,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1581 32),Z5468,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u118 Z2870 118),(R Z6999 u123 123),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3847,(R Z7525 u82 82),Z3847,Z3847⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4741,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1842 u44 44),Z5773,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3158,(R (R Z7151 u37 37) u101 101),Z3158,Z3158⟩,⟨Z4058,(R Z7691 u89 89),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4228,(R Z7852 u123 123),(R Z189 u67 67)⟩,⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6733,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3454,(R (R Z7288 u74 74) u123 123),Z3454,Z3454⟩⟩,⟨⟨Z375,Z4408,Z375,Z375⟩,⟨(R u96 Z1458 96),Z5345,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2672,(R Z6854 u123 123),Z2672,Z2672⟩,⟨Z3660,(R Z7393 u123 123),Z3660,Z3660⟩⟩,⟨⟨(R Z643 u9 9),Z4582,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1638 32),Z5514,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2973,(R Z7044 u74 74),Z2973,Z2973⟩,⟨Z3868,(R Z7551 u82 82),Z3868,Z3868⟩⟩,⟨⟨Z1014,Z4790,Z1014,Z1014⟩,⟨(R u118 Z1969 118),(R Z6127 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3234,(R (R Z7186 u74 74) u123 123),Z3234,Z3234⟩,⟨Z4080,(R Z7715 u89 89),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z257,Z4270,Z257,Z257⟩,⟨Z1317,Z5065,Z1317,Z1317⟩,⟨Z2340,(R Z6758 u74 74),Z2340,Z2340⟩,⟨Z3500,(R Z7314 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z471,Z4443,Z471,Z471⟩,⟨(R (R Z1518 u85 85) u89 89),Z5383,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u118 Z2774 118),(R (R Z6893 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3716,(R Z7451 u123 123),Z3716,Z3716⟩⟩,⟨⟨Z669,Z4652,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7069 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3927,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3927,Z3927⟩⟩,⟨⟨(R u21 Z1058 21),Z4907,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2041 48),Z6253,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3321,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3321,Z3321⟩,⟨Z4111,(R (R Z7742 u37 37) u101 101),Z4111,Z4111⟩⟩⟩,⟨⟨⟨Z294,Z4314,Z294,Z294⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨(R u48 Z2402 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3540,(R Z7346 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z541,Z4482,Z541,Z541⟩,⟨(R u96 Z1556 96),Z5434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2810 u51 51),(R Z6930 u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3773,(R (R Z7494 u82 82) u83 83),Z3773,Z3773⟩⟩,⟨⟨Z735,Z4691,Z735,Z735⟩,⟨(R (R Z1788 u3 3) u51 51),Z5679,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3119,(R (R Z7105 u83 83) u123 123),Z3119,Z3119⟩,⟨Z4006,(R (R (R (R Z7610 u37 37) u83 83) u101 101) u123 123),Z4006,Z4006⟩⟩,⟨⟨(R u21 Z1149 21),Z4931,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2134,(R Z6409 u83 83),Z2134,Z2134⟩,⟨Z3372,(R (R Z7245 u74 74) u89 89),Z3372,Z3372⟩,⟨Z4142,(R Z7780 u123 123),Z4142,Z4142⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R Z7796 u123 123),(R u65 Z20 65)⟩,⟨(R u21 Z1164 21),Z4940,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2144,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2144,Z2144⟩,⟨Z3386,(R Z7250 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z299,Z4332,Z299,Z299⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u48 Z2407 48),(R Z6800 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,(R Z7352 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z557,Z4498,Z557,Z557⟩,⟨(R u96 Z1561 96),Z5444,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2833,(R Z6956 u82 82),Z2833,Z2833⟩,⟨Z3800,(R (R Z7500 u82 82) u83 83),Z3800,Z3800⟩⟩,⟨⟨Z761,Z4726,Z761,Z761⟩,⟨(R (R Z1815 u67 67) u115 115),Z5701,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3134,Z7128,Z3134,Z3134⟩,⟨Z4022,(R Z7619 u83 83),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z160,Z4200,Z7819,Z160⟩,⟨(R u32 Z1215 32),Z4981,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,Z6629,Z2204,Z2204⟩,⟨Z3432,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3432,Z3432⟩⟩,⟨⟨Z334,Z4382,Z334,Z334⟩,⟨(R u32 Z1431 32),Z5271,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2520 113),(R Z6833 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3632,(R (R Z7373 u37 37) u101 101),Z3632,Z3632⟩⟩,⟨⟨(R u108 Z611 108),Z4554,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1602 96),Z5480,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2927 113),(R (R Z7009 u37 37) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3855,(R Z7536 u82 82),Z3855,Z3855⟩⟩,⟨⟨Z941,Z4769,Z941,Z941⟩,⟨(R u108 Z1852 108),(R Z5987 u89 89),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z3182 u54 54),(R Z7168 u123 123),(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4064,(R Z7699 u89 89),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,Z5015,Z1255,Z1255⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6739,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3463,(R Z7294 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨(R u21 Z1477 21),Z5353,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z6861 u37 37) u101 101) u123 123),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3683,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3683,Z3683⟩⟩,⟨⟨Z648,Z4598,Z648,Z648⟩,⟨(R u96 Z1645 96),Z5587,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2991,(R Z7050 u74 74),Z2991,Z2991⟩,⟨Z3875,(R Z7563 u82 82),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4816,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2002,Z6145,Z2002,Z2002⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7201 u74 74),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨Z4090,(R Z7727 u89 89),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4280,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5090,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z6766 u83 83),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3508,(R Z7323 u83 83),Z3508,Z3508⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4450,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5398,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6906 u74 74) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3758,(R (R (R Z7466 u37 37) u101 101) u123 123),Z3758,Z3758⟩⟩,⟨⟨Z693,Z4666,Z693,Z693⟩,⟨(R (R Z1737 u2 2) u50 50),Z5642,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R Z3077 u44 44),(R (R Z7084 u82 82) u89 89),(R Z3077 u44 44),(R Z3077 u44 44)⟩,⟨Z3978,(R Z7594 u83 83),Z3978,Z3978⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4915,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2050 48),Z6313,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3326,(R (R Z7221 u74 74) u83 83),Z3326,Z3326⟩,⟨Z4119,(R Z7752 u123 123),Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4166,(R (R (R Z7801 u37 37) u101 101) u123 123),(R u65 Z28 65)⟩,⟨Z1194,Z4946,Z1194,Z1194⟩,⟨Z2156,Z6541,Z2156,Z2156⟩,⟨Z3394,(R (R Z7255 u74 74) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z310,Z4342,Z310,Z310⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5216,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2411 48),(R Z6805 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,Z7356,Z3566,Z3566⟩⟩,⟨⟨(R Z563 u67 67),Z4510,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1574 32),Z5453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2839 u115 115),(R Z6962 u83 83),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3825,(R (R Z7515 u82 82) u89 89),Z3825,Z3825⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4734,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1821,Z5724,Z1821,Z1821⟩,⟨Z3141,(R Z7135 u123 123),Z3141,Z3141⟩,⟨Z4038,(R Z7629 u83 83),Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z178,Z4210,(R Z7830 u123 123),Z178⟩,⟨(R u32 Z1221 32),Z4990,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2211 u44 44),(R Z6717 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3437,(R Z7275 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z346,Z4394,Z346,Z346⟩,⟨(R u96 Z1445 96),Z5321,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2646,(R Z6838 u89 89),Z2646,Z2646⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩,⟨⟨Z622,Z4564,Z622,Z622⟩,⟨(R u96 Z1606 96),Z5493,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2959,(R (R Z7015 u37 37) u101 101),Z2959,Z2959⟩,⟨Z3859,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3859,Z3859⟩⟩,⟨⟨Z989,Z4774,Z989,Z989⟩,⟨(R u108 Z1859 108),Z6029,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u118 Z3193 118),(R (R Z7177 u74 74) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩,⟨Z4070,(R Z7704 u89 89),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4258,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6748 u74 74),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3488,(R Z7305 u123 123),Z3488,Z3488⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4431,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u21 Z1486 21),Z5363,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u49 Z2692 49),Z6870,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3697,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3697,Z3697⟩⟩,⟨⟨Z653,Z4628,Z653,Z653⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5597,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2997 u114 114),(R Z7057 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3880,(R (R Z7578 u83 83) u89 89),Z3880,Z3880⟩⟩,⟨⟨(R u21 Z1045 21),Z4839,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R Z2027 u101 101) u104 104) u111 111),(R Z6193 u74 74),(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R (R Z2027 u101 101) u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7206 u74 74) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨Z4096,(R Z7731 u89 89),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z284,Z4290,Z284,Z284⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5096,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z6771 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3517,(R Z7328 u83 83),Z3517,Z3517⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨(R u32 Z1533 32),Z5411,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2787,(R Z6913 u74 74),Z2787,Z2787⟩,⟨Z3762,Z7473,Z3762,Z3762⟩⟩,⟨⟨Z705,Z4678,Z705,Z705⟩,⟨(R Z1759 u114 114),Z5656,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u108 Z3098 108),(R Z7091 u82 82),(R u108 Z3098 108),(R u108 Z3098 108)⟩,⟨Z3988,(R Z7599 u83 83),Z3988,Z3988⟩⟩,⟨⟨(R u21 Z1100 21),Z4923,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6361 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3335,(R (R Z7226 u74 74) u83 83),Z3335,Z3335⟩,⟨Z4126,(R (R Z7769 u37 37) u101 101),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4184,(R (R (R Z7806 u37 37) u101 101) u123 123),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),Z4956,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2164 108),(R (R Z6569 u37 37) u101 101),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3412,(R Z7259 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z320,Z4352,Z320,Z320⟩,⟨(R u32 Z1414 32),Z5225,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2469 48),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3613,(R (R Z7362 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨Z568,Z4522,Z568,Z568⟩,⟨(R u32 Z1578 32),Z5463,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2865,(R Z6989 u89 89),Z2865,Z2865⟩,⟨Z3831,(R Z7522 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4738,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,Z5746,Z1834,Z1834⟩,⟨Z3155,(R (R Z7148 u37 37) u101 101),Z3155,Z3155⟩,⟨Z4054,(R Z7688 u89 89),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z185,Z4216,(R Z7849 u123 123),Z185⟩,⟨(R u96 Z1236 96),Z4995,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u108 Z2224 108),Z6725,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3447,(R Z7280 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R Z352 u67 67),Z4402,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5340,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6846 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3651,Z7384,Z3651,Z3651⟩⟩,⟨⟨Z634,Z4572,Z634,Z634⟩,⟨(R u32 Z1630 32),Z5511,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7039 u74 74) u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3863,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3863,Z3863⟩⟩,⟨⟨Z993,Z4785,Z993,Z993⟩,⟨Z1924,Z6105,Z1924,Z1924⟩,⟨Z3222,(R Z7181 u74 74),Z3222,Z3222⟩,⟨Z4075,(R (R (R Z7709 u37 37) u89 89) u101 101),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4264,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1314,Z5059,Z1314,Z1314⟩,⟨Z2307,(R Z6754 u74 74),Z2307,Z2307⟩,⟨Z3495,(R Z7311 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z447 65),Z4438,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5377,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6881 u123 123),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3706,(R Z7441 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z660,Z4644,Z660,Z660⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩,⟨Z3885,(R (R Z7582 u83 83) u89 89),Z3885,Z3885⟩⟩,⟨⟨(R u21 Z1052 21),Z4904,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2035 48),(R Z6223 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3318,(R (R Z7211 u74 74) u82 82),Z3318,Z3318⟩,⟨Z4106,(R Z7739 u123 123),Z4106,Z4106⟩⟩⟩,⟨⟨⟨Z289,Z4302,Z289,Z289⟩,⟨Z1371,Z5160,Z1371,Z1371⟩,⟨(R u48 Z2362 48),(R Z6777 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3524,(R Z7343 u89 89),Z3524,Z3524⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4474,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5424,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2797,Z6923,Z2797,Z2797⟩,⟨Z3767,(R (R Z7491 u82 82) u83 83),Z3767,Z3767⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4686,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1763 u114 114),Z5666,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z3108,(R Z7101 u83 83),Z3108,Z3108⟩,⟨Z3998,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3998,Z3998⟩⟩,⟨⟨(R u118 Z1141 118),Z4928,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2130,(R (R Z6393 u82 82) u123 123),Z2130,Z2130⟩,⟨Z3352,(R (R Z7241 u74 74) u89 89),Z3352,Z3352⟩,⟨Z4136,(R (R (R Z7774 u37 37) u101 101) u123 123),Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4194,(R (R Z7814 u37 37) u101 101),(R u65 Z68 65)⟩,⟨(R u32 Z1206 32),Z4969,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6605 u37 37) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3424,(R Z7264 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z326 u3 3),Z4366,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1424 32),Z5248,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2516 113),(R Z6817 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7368 u123 123),Z3617,Z3617⟩⟩,⟨⟨(R Z591 u44 44),Z4538,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1582 32),Z5472,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2873,Z7000,Z2873,Z2873⟩,⟨Z3848,(R Z7528 u82 82),Z3848,Z3848⟩⟩,⟨⟨Z894,Z4742,Z894,Z894⟩,⟨(R Z1843 u44 44),Z5797,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3165,Z7155,Z3165,Z3165⟩,⟨Z4059,(R Z7694 u89 89),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4230,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1244 96),Z5006,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6734 u82 82),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3455,(R Z7289 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z377,Z4410,Z377,Z377⟩,⟨Z1463,Z5346,Z1463,Z1463⟩,⟨Z2673,(R (R Z6856 u37 37) u101 101),Z2673,Z2673⟩,⟨Z3672,Z7394,Z3672,Z3672⟩⟩,⟨⟨(R Z644 u9 9),Z4584,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1639 32),Z5522,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2978,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2978,Z2978⟩,⟨Z3869,(R Z7553 u82 82),Z3869,Z3869⟩⟩,⟨⟨Z1015,Z4792,Z1015,Z1015⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),Z6129,(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨Z3235,(R Z7187 u74 74),Z3235,Z3235⟩,⟨Z4082,(R (R Z7716 u89 89) u123 123),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z261,Z4272,Z261,Z261⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z6761 u74 74),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3501,(R Z7316 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z472,Z4444,Z472,Z472⟩,⟨Z1519,Z5384,Z1519,Z1519⟩,⟨(R u118 Z2775 118),Z6897,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3733,(R (R Z7453 u37 37) u101 101),Z3733,Z3733⟩⟩,⟨⟨Z670,Z4654,Z670,Z670⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7071 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3931,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3931,Z3931⟩⟩,⟨⟨(R u21 Z1062 21),Z4908,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2044 48),Z6257,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3322,(R (R Z7217 u74 74) u83 83),Z3322,Z3322⟩,⟨Z4114,(R (R Z7744 u37 37) u101 101),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z295,Z4318,Z295,Z295⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨(R u48 Z2403 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3543,(R Z7347 u89 89),Z3543,Z3543⟩⟩,⟨⟨Z544,Z4486,Z544,Z544⟩,⟨(R u96 Z1557 96),Z5436,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2813 u51 51),(R (R Z6938 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3774,(R (R Z7495 u82 82) u83 83),Z3774,Z3774⟩⟩,⟨⟨Z745,Z4692,Z745,Z745⟩,⟨(R (R Z1789 u3 3) u51 51),Z5687,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3121,(R Z7106 u83 83),Z3121,Z3121⟩,⟨Z4010,(R (R (R Z7611 u37 37) u83 83) u101 101),Z4010,Z4010⟩⟩,⟨⟨(R u21 Z1151 21),Z4935,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2135,(R Z6413 u83 83),Z2135,Z2135⟩,⟨Z3375,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3375,Z3375⟩,⟨Z4146,Z7783,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R (R Z7797 u37 37) u101 101),(R u65 Z21 65)⟩,⟨Z1167,Z4942,Z1167,Z1167⟩,⟨Z2145,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2145,Z2145⟩,⟨Z3388,(R Z7251 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1385,Z5212,Z1385,Z1385⟩,⟨(R u48 Z2408 48),(R Z6802 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3560,Z7353,Z3560,Z3560⟩⟩,⟨⟨(R Z559 u67 67),Z4502,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1570,Z5445,Z1570,Z1570⟩,⟨(R Z2834 u115 115),(R (R Z6957 u82 82) u123 123),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3820,(R (R Z7512 u82 82) u89 89),Z3820,Z3820⟩⟩,⟨⟨Z762,Z4727,Z762,Z762⟩,⟨(R (R Z1817 u67 67) u115 115),Z5711,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3135,(R (R Z7129 u37 37) u101 101),Z3135,Z3135⟩,⟨Z4024,(R (R Z7621 u83 83) u123 123),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z161,Z4202,Z7820,Z161⟩,⟨(R u32 Z1216 32),Z4982,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,Z6641,Z2205,Z2205⟩,⟨Z3433,(R (R (R (R Z7270 u37 37) u74 74) u101 101) u123 123),Z3433,Z3433⟩⟩,⟨⟨Z335,Z4386,Z335,Z335⟩,⟨(R u32 Z1432 32),Z5315,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6835 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3633,(R (R Z7374 u37 37) u101 101),Z3633,Z3633⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4556,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1603 96),Z5488,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2936 113),(R (R Z7010 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3856,(R (R Z7537 u82 82) u123 123),Z3856,Z3856⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4770,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u108 Z1853 108),(R (R Z5997 u37 37) u101 101),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z3184 u54 54),(R Z7173 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4066,(R Z7701 u89 89),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4246,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5016,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R (R Z6740 u37 37) u101 101),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3464,(R Z7296 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z385,Z4424,Z385,Z385⟩,⟨(R u21 Z1483 21),Z5354,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6862 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3684,(R Z7404 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z650,Z4610,Z650,Z650⟩,⟨(R u96 Z1648 96),Z5588,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2993 u114 114),(R (R Z7051 u74 74) u123 123),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3876,(R (R Z7564 u82 82) u123 123),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4817,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2022,Z6153,Z2022,Z2022⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,⟨Z4091,(R (R Z7728 u89 89) u123 123),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4282,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5092,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6768 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3510,Z3510⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u32 Z1530 32),Z5402,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6907 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3759,(R (R Z7467 u37 37) u101 101),Z3759,Z3759⟩⟩,⟨⟨Z694,Z4668,Z694,Z694⟩,⟨Z1749,Z5646,Z1749,Z1749⟩,⟨(R Z3078 u44 44),(R Z7085 u82 82),(R Z3078 u44 44),(R Z3078 u44 44)⟩,⟨Z3982,(R (R Z7595 u83 83) u123 123),Z3982,Z3982⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4917,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2083,(R (R Z6317 u37 37) u101 101),Z2083,Z2083⟩,⟨Z3327,(R (R Z7223 u74 74) u83 83),Z3327,Z3327⟩,⟨Z4122,Z7755,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4168,(R (R Z7802 u37 37) u101 101),(R u65 Z29 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4951,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2158 u44 44),Z6543,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3395,(R Z7256 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z314,Z4344,Z314,Z314⟩,⟨(R (R Z1411 u83 83) u123 123),Z5217,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u48 Z2456 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,Z7359,Z3572,Z3572⟩⟩,⟨⟨(R Z564 u67 67),Z4511,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),Z5454,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2840,(R (R (R Z6963 u37 37) u83 83) u101 101),Z2840,Z2840⟩,⟨Z3828,(R (R Z7516 u82 82) u89 89),Z3828,Z3828⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4735,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1822,Z5737,Z1822,Z1822⟩,⟨Z3147,(R (R Z7137 u37 37) u101 101),Z3147,Z3147⟩,⟨Z4050,(R (R Z7630 u83 83) u123 123),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z179,Z4211,(R Z7832 u123 123),Z179⟩,⟨(R u96 Z1229 96),Z4991,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u44 44),(R Z6718 u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3439,(R (R Z7276 u74 74) u123 123),Z3439,Z3439⟩⟩,⟨⟨(R Z347 u67 67),Z4396,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z5326,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2647,(R (R Z6840 u37 37) u101 101),Z2647,Z2647⟩,⟨Z3644,Z7380,Z3644,Z3644⟩⟩,⟨⟨Z628,Z4566,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5494,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2962,(R Z7025 u123 123),Z2962,Z2962⟩,⟨Z3860,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3860,Z3860⟩⟩,⟨⟨Z990,Z4775,Z990,Z990⟩,⟨Z1860,Z6061,Z1860,Z1860⟩,⟨(R u118 Z3202 118),(R Z7178 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩,⟨Z4071,(R (R (R Z7705 u37 37) u89 89) u101 101),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4260,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1309,Z5055,Z1309,Z1309⟩,⟨(R u108 Z2292 108),(R (R Z6750 u74 74) u82 82),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3489,Z7306,Z3489,Z3489⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4432,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1489,Z5373,Z1489,Z1489⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6871,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3699,(R (R Z7421 u83 83) u123 123),Z3699,Z3699⟩⟩,⟨⟨Z654,Z4634,Z654,Z654⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨Z3005,Z7058,Z3005,Z3005⟩,⟨Z3881,(R (R Z7579 u83 83) u89 89),Z3881,Z3881⟩⟩,⟨⟨(R u21 Z1046 21),Z4861,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6205 u74 74),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨Z4098,(R (R Z7732 u89 89) u123 123),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z286,Z4292,Z286,Z286⟩,⟨Z1360,Z5101,Z1360,Z1360⟩,⟨(R u48 Z2359 48),Z6772,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,(R Z7329 u83 83),Z3519,Z3519⟩⟩,⟨⟨Z531,Z4466,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5416,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2790,(R Z6914 u74 74),Z2790,Z2790⟩,⟨Z3763,(R Z7484 u123 123),Z3763,Z3763⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4680,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1760,Z5657,Z1760,Z1760⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7096 u83 83) u89 89),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩,⟨Z3990,(R (R Z7603 u83 83) u123 123),Z3990,Z3990⟩⟩,⟨⟨(R u21 Z1101 21),Z4924,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6365 u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3337,(R (R Z7238 u74 74) u89 89),Z3337,Z3337⟩,⟨Z4128,(R (R Z7770 u37 37) u101 101),Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4186,(R (R Z7807 u37 37) u101 101),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4959,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u108 Z2165 108),(R (R Z6571 u37 37) u101 101),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3417,(R Z7261 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R Z321 u3 3),Z4354,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1418 32),Z5226,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z6812 u83 83),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3614,Z7363,Z3614,Z3614⟩⟩,⟨⟨(R Z587 u44 44),Z4526,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1579 32),Z5466,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2866 u54 54),(R (R Z6990 u89 89) u123 123),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3832,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3832,Z3832⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4739,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1837,Z5764,Z1837,Z1837⟩,⟨Z3156,(R (R Z7149 u37 37) u101 101),Z3156,Z3156⟩,⟨Z4055,(R (R (R Z7689 u37 37) u89 89) u101 101),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z186,Z4222,Z7850,Z186⟩,⟨(R u96 Z1238 96),Z4996,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2230,(R Z6729 u123 123),Z2230,Z2230⟩,⟨Z3451,(R (R Z7281 u74 74) u123 123),Z3451,Z3451⟩⟩,⟨⟨Z353,Z4404,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5342,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6848 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3654,(R Z7386 u123 123),Z3654,Z3654⟩⟩,⟨⟨Z638,Z4574,Z638,Z638⟩,⟨(R u32 Z1631 32),Z5512,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7040 u74 74) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3864,(R Z7549 u82 82),Z3864,Z3864⟩⟩,⟨⟨Z999,Z4786,Z999,Z999⟩,⟨(R (R Z1948 u37 37) u54 54),Z6111,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3223,(R Z7184 u74 74),Z3223,Z3223⟩,⟨Z4076,(R (R (R (R Z7710 u37 37) u89 89) u101 101) u123 123),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z247,Z4266,Z247,Z247⟩,⟨Z1315,Z5062,Z1315,Z1315⟩,⟨Z2314,(R Z6755 u74 74),Z2314,Z2314⟩,⟨Z3496,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z450 65),Z4439,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5381,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2718 113),(R Z6883 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R (R Z7442 u89 89) u123 123),Z3708,Z3708⟩⟩,⟨⟨Z665,Z4646,Z665,Z665⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5611,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7066 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3886,(R (R Z7584 u83 83) u89 89),Z3886,Z3886⟩⟩,⟨⟨(R u21 Z1056 21),Z4905,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2038 48),(R (R Z6225 u74 74) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3319,(R (R Z7212 u74 74) u82 82),Z3319,Z3319⟩,⟨Z4107,Z7740,Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z291,Z4306,Z291,Z291⟩,⟨Z1372,Z5163,Z1372,Z1372⟩,⟨(R u48 Z2363 48),Z6783,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3525,(R Z7344 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R Z537 u3 3),Z4476,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1548 96),Z5432,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2803,(R (R Z6924 u37 37) u101 101),Z2803,Z2803⟩,⟨Z3769,(R (R Z7492 u82 82) u83 83),Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4688,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z3109,(R Z7103 u83 83),Z3109,Z3109⟩,⟨Z3999,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3999,Z3999⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4929,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2131,(R Z6397 u82 82),Z2131,Z2131⟩,⟨Z3357,(R (R Z7242 u74 74) u89 89),Z3357,Z3357⟩,⟨Z4138,(R (R Z7775 u37 37) u101 101),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4196,(R (R (R Z7815 u37 37) u101 101) u123 123),Z141⟩,⟨(R u32 Z1209 32),Z4970,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R (R Z6607 u37 37) u101 101),Z2189,Z2189⟩,⟨Z3427,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z328,Z4370,Z328,Z328⟩,⟨(R u32 Z1425 32),Z5258,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2517 113),(R Z6829 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,Z7369,Z3618,Z3618⟩⟩,⟨⟨Z599,Z4542,Z599,Z599⟩,⟨(R u96 Z1599 96),Z5474,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u118 Z2879 118),(R (R Z7001 u37 37) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3849,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3849,Z3849⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4744,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u108 Z1846 108),Z5800,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z3179 u54 54),Z7159,(R Z3179 u54 54),(R Z3179 u54 54)⟩,⟨Z4060,(R (R Z7695 u89 89) u123 123),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4232,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1245 96),Z5011,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6735 u83 83),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3456,(R (R Z7290 u74 74) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z378,Z4414,Z378,Z378⟩,⟨Z1466,Z5347,Z1466,Z1466⟩,⟨Z2674,(R (R Z6857 u37 37) u101 101),Z2674,Z2674⟩,⟨Z3675,(R Z7395 u123 123),Z3675,Z3675⟩⟩,⟨⟨Z645,Z4586,Z645,Z645⟩,⟨(R u32 Z1642 32),Z5534,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2984,(R Z7046 u74 74),Z2984,Z2984⟩,⟨Z3870,(R (R Z7555 u82 82) u123 123),Z3870,Z3870⟩⟩,⟨⟨Z1034,Z4798,Z1034,Z1034⟩,⟨Z1977,Z6133,Z1977,Z1977⟩,⟨Z3236,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3236,Z3236⟩,⟨Z4083,(R Z7719 u89 89),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z262,Z4274,Z262,Z262⟩,⟨Z1328,Z5069,Z1328,Z1328⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R Z6762 u74 74) u123 123),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3503,(R Z7317 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z475,Z4446,Z475,Z475⟩,⟨(R u32 Z1520 32),Z5385,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u118 Z2776 118),(R Z6901 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3735,(R Z7459 u123 123),Z3735,Z3735⟩⟩,⟨⟨Z671,Z4656,Z671,Z671⟩,⟨Z1723,Z5636,Z1723,Z1723⟩,⟨Z3052,Z7078,Z3052,Z3052⟩,⟨Z3974,(R Z7590 u83 83),Z3974,Z3974⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4910,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2045 48),Z6269,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3323,(R (R Z7218 u74 74) u83 83),Z3323,Z3323⟩,⟨Z4115,(R (R Z7745 u37 37) u101 101),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z296,Z4322,Z296,Z296⟩,⟨Z1377,Z5194,Z1377,Z1377⟩,⟨(R u48 Z2404 48),(R Z6796 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3553,(R Z7349 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z545,Z4490,Z545,Z545⟩,⟨(R u96 Z1558 96),Z5437,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2821,(R Z6944 u123 123),Z2821,Z2821⟩,⟨Z3793,(R (R Z7497 u82 82) u83 83),Z3793,Z3793⟩⟩,⟨⟨Z747,Z4710,Z747,Z747⟩,⟨(R (R Z1791 u3 3) u51 51),Z5692,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z3127 u57 57),(R (R (R Z7120 u37 37) u89 89) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4012,(R Z7615 u83 83),Z4012,Z4012⟩⟩,⟨⟨(R u21 Z1159 21),Z4937,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2136,(R (R (R Z6417 u37 37) u83 83) u101 101),Z2136,Z2136⟩,⟨Z3378,(R (R Z7247 u74 74) u89 89),Z3378,Z3378⟩,⟨Z4150,(R Z7785 u123 123),Z4150,Z4150⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34159 ok34159)
