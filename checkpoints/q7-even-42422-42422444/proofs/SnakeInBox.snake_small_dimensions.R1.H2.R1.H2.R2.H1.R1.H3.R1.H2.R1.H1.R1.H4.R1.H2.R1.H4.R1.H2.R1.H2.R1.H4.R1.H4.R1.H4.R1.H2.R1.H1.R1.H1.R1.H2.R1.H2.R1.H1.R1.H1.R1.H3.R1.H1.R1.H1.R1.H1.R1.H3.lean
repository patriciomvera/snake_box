import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 9076861042636729712710) (lf 90117)) (node (lf 11879702673) (lf 1135009371618508858) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 1126007669787672644) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 8707773007988211138574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86871083442314) (lf 783715955024183312) (lf 86871083442314) (lf 86871083442314)) (node (lf 12416622761) (lf 1135043456478969976) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 945830694041731080) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 8560181045397803286550) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550660235) (lf 963877533110681628) (lf 12550660235) (lf 12550660235)) (node (lf 1548473) (lf 7527055294175667142684) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 882787994900283404) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1044950569250865188) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678582280) (lf 94568939372588) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 725162012908371982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 1071986461069115404) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440961) (lf 1071964470836232242) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 9224434997425697816650) (lf 22541666230281)) (node (lf 33538661834789) (lf 1135017068199903304) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739748034) (lf 891787497707765768) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 1080971122617221136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 6641539514444890226704) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 1125974681821003784) (lf 8120901719) (lf 8120901719)) (node (lf 16846348511) (lf 9076870023447705403414) (lf 16846348511) (lf 16846348511))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 6715425577628246376478) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 134148203511820) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 1108019656671526948) (lf 3490077) (lf 3490077))) (node (node (lf 163831125213194) (lf 918829992434565166) (lf 163831125213194) (lf 163831125213194)) (node (lf 119860392116362) (lf 909815645481811990) (lf 119860392116362) (lf 119860392116362)) (node (lf 139104396091565) (lf 78068681310222) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375433) (lf 1126010965704917042) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 131952334995534) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 8781289765007005958152) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950812216) (lf 1044917583901655062) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252030385236410391) (lf 878297595049787416) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091061) (lf 918813494055895056) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 8707773004689676255240) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 108856349179940) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 810740302842593320) (lf 270361) (lf 270361)) (node (lf 12027664488512367419458) (lf 6862999537914772619308) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778273) (lf 111055640870924) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 1098986069003108390) (lf 3227943) (lf 3227943))) (node (node (lf 15839232173) (lf 837768497676632116) (lf 15839232173) (lf 15839232173)) (node (lf 121509793849541) (lf 115454224138273) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946257) (lf 1044913185855160334) (lf 62129856946257) (lf 62129856946257)) (node (lf 3440975) (lf 9224263857341322543172) (lf 3440975) (lf 3440975)))) (node (node (node (lf 81000834017446539126980612) (lf 94568939282476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682399894) (lf 1080981569252753494) (lf 135252682399894) (lf 135252682399894)) (node (lf 65426781003847) (lf 74769341120520) (lf 65426781003847) (lf 65426781003847)) (node (lf 1121531562716496056) (lf 1125982378402299926) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10330573028833030774806) (lf 878288799225069596) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 6420223625954293252120) (lf 12819292319) (lf 12819292319)) (node (lf 14967070931) (lf 675618010907656204) (lf 14967070931) (lf 14967070931)) (node (lf 3547567) (lf 1126007667169984548) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 981891932425502760) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614661) (lf 945844441561317384) (lf 114912455614661) (lf 114912455614661)) (node (lf 999920078052524192) (lf 1062958370958917644) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3227955) (lf 1108000964973576230) (lf 3227955) (lf 3227955))) (node (node (lf 130853696299150) (lf 954863187500105782) (lf 130853696299150) (lf 130853696299150)) (node (lf 61029271330891) (lf 127552006717478) (lf 61029271330891) (lf 61029271330891)) (node (lf 132506789224625) (lf 7453367389375915655182) (lf 132506789224625) (lf 132506789224625)) (node (lf 3391835) (lf 7748542346939895201862) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 8707809069770579001418) (lf 1335435)) (node (lf 16174686381) (lf 109964249645128) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1107994367903711265) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 9224281842053018107918) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1187857) (lf 819734301515366416) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 6346364587667236257808) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 1098953083654029320) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067245805) (lf 9076689879462610255894) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119857371906186) (lf 1116982328255512604) (lf 119857371906186) (lf 119857371906186)) (node (lf 1515681) (lf 9298077833243826683932) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 1044917583901540364) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1108000964973576228) (lf 3277079) (lf 3277079))) (node (node (lf 101166882300040) (lf 981879287706239020) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560262142083443753096) (lf 88520215805966) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957033337000) (lf 675618011847245838) (lf 131957033337000) (lf 131957033337000)) (node (lf 3547567) (lf 909835981346619442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300036) (lf 3277173) (lf 9224435001823744327762) (lf 9740205152083120300036)) (node (lf 11363464596172608782372) (lf 954875282128011340) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1744981) (lf 1062924286097981448) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 9003083042754686468110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670937) (lf 1134986279256612880) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 8043492064049366286352) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 8560172030501967134728) (lf 8120901705) (lf 8120901705)) (node (lf 16846151871) (lf 3355754532) (lf 16846151871) (lf 16846151871))) (node (node (lf 10551960982613844549646) (lf 954852741804097566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46734412128261) (lf 7527109338470707314718) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 107756703236108) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 111055640870950) (lf 3440927) (lf 3440927))) (node (node (lf 3288702989) (lf 954870335063883822) (lf 3288702989) (lf 3288702989)) (node (lf 51132458688581) (lf 10804838436) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168812) (lf 945833992576598030) (lf 138554573168812) (lf 138554573168812)) (node (lf 3490121) (lf 1098993765584617522) (lf 3490121) (lf 3490121)))) (node (node (node (lf 5033287691) (lf 3244411) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258007) (lf 138549404860494) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443449557) (lf 675614713312362504) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554777) (lf 1107967979624366102) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033116695) (lf 878304192119652376) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9298010295745849426076) (lf 6862891440528599253016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909905995) (lf 8560235080896750436360) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 129749620244516) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 900812289283219496) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 7896107283534492270646) (lf 117661167575234) (lf 117661167575234)) (node (lf 663585) (lf 135247849472012) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 1044943972181000230) (lf 3424553) (lf 3424553))) (node (node (lf 7449485359) (lf 954862087988478004) (lf 7449485359) (lf 7449485359)) (node (lf 130306960629957) (lf 127552006717476) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991998988336) (lf 1107963581577871374) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162451) (lf 9002920942854914785348) (lf 3162451) (lf 3162451)))) (node (node (node (lf 25840603766799) (lf 117658683621443) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 1135024764781297750) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 909801896485879816) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702428837122097210) (lf 945838390623223830) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12416393367) (lf 783715955829489692) (lf 12416393367) (lf 12416393367)) (node (lf 1564831) (lf 783709903281045528) (lf 1564831) (lf 1564831)) (node (lf 138003407855819) (lf 882783596853706764) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 1062958370958917668) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663461) (lf 1116985077504344104) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 88520215609356) (lf 128107132035271) (lf 128107132035271)) (node (lf 16241934498) (lf 945866977925742604) (lf 16241934498) (lf 16241934498)) (node (lf 3375413) (lf 1108013059601661990) (lf 3375413) (lf 3375413))) (node (node (lf 3288719405) (lf 1080971125167358006) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 107762944606258) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367650955440) (lf 9002893891570336563214) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3408225) (lf 9002920943954426413126) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 9224317903835385970762) (lf 2483101701)) (node (lf 8855234388183685070992) (lf 963880282359513160) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1126010968322555978) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 9002956941965119864846) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849055752) (lf 918823943845543952) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124083) (lf 7526956208386795044880) (lf 4094124083) (lf 4094124083)) (node (lf 8191327264458147414166) (lf 891787497708077064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067180221) (lf 9002920917566147346454) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 3355738124) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 1099005860212703268) (lf 3424537) (lf 3424537))) (node (node (lf 1044936280432255112) (lf 1135001675037114412) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50032947060747) (lf 909815644944941070) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 7305586271203111387150) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 1071965570347876402) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 9076861061328427384936) (lf 110512261177481)) (node (lf 16443187381) (lf 1117004868713644108) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 639585916293333000) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775308983) (lf 9224470993237368012814) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14228553880) (lf 734173610880778264) (lf 14228553880) (lf 14228553880)) (node (lf 8389107757) (lf 6420241635954756255760) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 9224254817156718952456) (lf 14564384969) (lf 14564384969)) (node (lf 137455464202462) (lf 115454224154660) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14966579351) (lf 1080953531370700830) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 6862963506918730334248) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070879) (lf 127550328455180) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 130849266090022) (lf 3178789) (lf 3178789))) (node (node (lf 7315234853) (lf 981891932828155950) (lf 7315234853) (lf 7315234853)) (node (lf 51132458688525) (lf 8657453092) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856700463) (lf 1098956382188896270) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244363) (lf 1108013059601662002) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 981901277938794580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 7305586267904576503816) (lf 16443416773) (lf 16443416773)) (node (lf 136905775325369) (lf 891795194289373206) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782210711) (lf 83568118751256) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 7895909108658213191704) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185290) (lf 9003056017858387312648) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3293443) (lf 891820483057057828) (lf 3293443) (lf 3293443))) (node (node (lf 29139809902597) (lf 92364211773480) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964805) (lf 9298113888429124780108) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 1044942872669356044) (lf 1827025) (lf 1827025)) (node (lf 3195179) (lf 1107994367903711270) (lf 3195179) (lf 3195179))) (node (node (lf 4228243471) (lf 1116991674574110772) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472298815690) (lf 3355754529) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192107217) (lf 909805195020877838) (lf 132507192107217) (lf 132507192107217)) (node (lf 3293523) (lf 9076743947946906239044) (lf 3293523) (lf 3293523)))) (node (node (node (lf 43432789794827) (lf 684626312694005776) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639541) (lf 1117012565295038554) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 1071931485487136776) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1107967979624480790) (lf 16980598971) (lf 16980598971))) (node (node (lf 14564139161) (lf 837759151358033948) (lf 14564139161) (lf 14564139161)) (node (lf 499745) (lf 6346391615862070296604) (lf 499745) (lf 499745)) (node (lf 9224371956933029675210) (lf 1044913185854963724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 1126008766681628708) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663433) (lf 1135014319756378152) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 2550407180) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 1126010965704917004) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 1126029657402867750) (lf 3424567) (lf 3424567))) (node (node (lf 3288703017) (lf 918836589504331834) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 111059332055090) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 7748524301755060109326) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 8707809067571555745862) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630814725) (lf 3375473) (lf 9224416983027188301898) (lf 4630814725)) (node (lf 168229171806259) (lf 1080973869248479299) (lf 168229171806259) (lf 168229171806259)) (node (lf 1522266157712302146) (lf 74769206706184) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1135043461982863540) (lf 8781695092272004923406) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 114910844559497) (lf 963859940119330832) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845873339) (lf 702640711941718032) (lf 16845873339) (lf 16845873339)) (node (lf 9076798001593970114710) (lf 1062924286098292744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054572732) (lf 9076743922658138800150) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020239958028) (lf 810737553727979550) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1614019) (lf 8855211861385427648542) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 115454224138252) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 1099008059235991588) (lf 3375389) (lf 3375389))) (node (node (lf 3959808011) (lf 819750800632234030) (lf 3959808011) (lf 3959808011)) (node (lf 12175256455500754599946) (lf 88520752660502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868396) (lf 8781325797102559870990) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3227975) (lf 1062960569982206002) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109962438246537) (lf 3408249) (lf 9224480056511715786868) (lf 109962438246537)) (node (lf 31339772796967) (lf 116559171977294) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 7305550239107557474312) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393833) (lf 882787994900398102) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 7379481334988652527632) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 8781541966586139164680) (lf 16711885013) (lf 16711885013)) (node (lf 135255903944894) (lf 134148203528228) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 8191210140627843072142) (lf 774711505823563816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 116561655931074) (lf 9150485872852442087464) (lf 116561655931074) (lf 116561655931074)) (node (lf 778333) (lf 135247849373708) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 945863679390810150) (lf 3309861) (lf 3309861))) (node (node (lf 12617908397) (lf 1116988373153112110) (lf 12617908397) (lf 12617908397)) (node (lf 59928551661581) (lf 108856349065249) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 882783596853903374) (lf 16175194287) (lf 16175194287)) (node (lf 3391821) (lf 7453376426261984362564) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465954168982) (lf 1117009266760155220) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426915254355) (lf 8707538817509052563464) (lf 65426915254355) (lf 65426915254355)) (node (lf 136904835801273) (lf 1062931982679588886) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963870386419859607) (lf 1080953530968047640) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325103) (lf 6641539518842936737816) (lf 12819325103) (lf 12819325103)) (node (lf 14832853195) (lf 9003083039456151584776) (lf 14832853195) (lf 14832853195)) (node (lf 3375365) (lf 1062957271447273508) (lf 3375365) (lf 3375365))) (node (node (lf 1315079681179164676) (lf 963862690173468712) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729259970569) (lf 88519813136392) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 1107993268392067084) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 1071967769371164710) (lf 3326251) (lf 3326251))) (node (node (lf 91277957943850287122137102) (lf 900819991971561526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139599) (lf 111061479538726) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507191877809) (lf 1071934784022134798) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424597) (lf 9224434994127162933316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9961593105864873598986) (lf 756694357259911184) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 1117024657037197379) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 74770146443272) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135045111048782010) (lf 9076680872263355498518) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14698143901) (lf 89620667285532) (lf 14698143901) (lf 14698143901)) (node (lf 1564861) (lf 711654508266242076) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 1107963581577674764) (lf 8389369947) (lf 8389369947)) (node (lf 3326223) (lf 1071967769371164708) (lf 3326223) (lf 3326223))) (node (node (lf 57727649128485) (lf 837764099630121004) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 107762944606220) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 1126015363751493644) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506491) (lf 909834881834975282) (lf 3506491) (lf 3506491))) (node (node (lf 7583703081) (lf 981886984287633466) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 945863684692525124) (lf 7583965261) (lf 7583965261)) (node (lf 1126035163149394130) (lf 9002902898769591320590) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3228003) (lf 8781695123058330501190) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 9224434995226674561094) (lf 548869)) (node (lf 16174686383) (lf 918844286085726280) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 909835981346619425) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 8781559984283183562766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667176464522) (lf 878297594512916496) (lf 95667176464522) (lf 95667176464522)) (node (lf 12416622745) (lf 1135043453861691459) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 1044909887320277000) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 8707754997987748134934) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698143883) (lf 981874339434151964) (lf 14698143883) (lf 14698143883)) (node (lf 1548465) (lf 783712102304301084) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 891795194289242124) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 1062964968028782628) (lf 3490065) (lf 3490065))) (node (node (lf 89464347826477860678565896) (lf 954857689941966892) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 78067741761550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 1099008059235991564) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473729) (lf 1098986069003108402) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 9076897073632771997770) (lf 40133852274697)) (node (lf 64324987412517) (lf 1135017065582231619) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639938) (lf 909801896485683208) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 66528440148023) (lf 9003074035555431710734) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 936845490254913672) (lf 1116982327450206224) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124077) (lf 6862900443329807499280) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 7305793433487435923464) (lf 5973401625) (lf 5973401625)) (node (lf 16846348479) (lf 9224443976037650251798) (lf 16846348479) (lf 16846348479))) (node (node (lf 10551816850933027094542) (lf 918823944785068062) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 46734412161093) (lf 7896017198347805163550) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 135247849357324) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 1126035154961088548) (lf 3522845) (lf 3522845))) (node (node (lf 163831125229578) (lf 95668451000366) (lf 163831125229578) (lf 163831125229578)) (node (lf 1679437) (lf 945844442500841494) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 882783596853886990) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408201) (lf 1044950569250865202) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 65425170161715) (lf 131954482479182) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443416787) (lf 9002650693891923230728) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445145505848) (lf 1062931982679572502) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047977422454807) (lf 810737553325326360) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12684992669) (lf 5829873772398985314328) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 8781559980984648679432) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3187075) (lf 111055640870948) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 819747502097350696) (lf 270353) (lf 270353)) (node (lf 1468216364308684866) (lf 7527109346167288709164) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 761889) (lf 115454224252940) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 1107993268392067110) (lf 3260711) (lf 3260711))) (node (node (lf 1433647) (lf 900818892459933748) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 115459526115364) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 1062927584633077774) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457359) (lf 7748542345840383574084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 81000834017453136196747268) (lf 95668450910254) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 74770146426888) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121530463204868280) (lf 882787994900512790) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 84628054252200188107210760) (lf 756694358065217564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 756688305516773400) (lf 1564855) (lf 1564855)) (node (lf 138003676356811) (lf 78067741605900) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178761) (lf 909835981346619428) (lf 3178761) (lf 3178761))) (node (node (lf 161631833489447) (lf 1080956280485314600) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125765) (lf 1044909887320236040) (lf 119310502125765) (lf 119310502125765)) (node (lf 2900034) (lf 1098987168514752524) (lf 2900034) (lf 2900034)) (node (lf 3277107) (lf 1062977062656868390) (lf 3277107) (lf 3277107))) (node (node (lf 1071961176731410574) (lf 963870386754863158) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104534031) (lf 130849265991713) (lf 52232104534031) (lf 52232104534031)) (node (lf 1085498367919587536) (lf 8560172033800502018062) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3539291) (lf 8560199086184591867974) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 8781596046065551425610) (lf 1597579)) (node (lf 11879653521) (lf 954873083104755784) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 945866977925742625) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 8560235084195285319694) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 6420151563962208682000) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 1107960283042988040) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245789) (lf 9224263832052555104278) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119859250970780) (lf 1134996726765027356) (lf 119859250970780) (lf 119859250970780)) (node (lf 1450145) (lf 9298113862040845713436) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1062931982679457804) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1126015363751493668) (lf 3326231) (lf 3326231))) (node (node (lf 127555698294953) (lf 1080958479508570156) (lf 127555698294953) (lf 127555698294953)) (node (lf 1663051) (lf 88520215904270) (lf 1663051) (lf 1663051)) (node (lf 136355079848104) (lf 675618011981463566) (lf 136355079848104) (lf 136355079848104)) (node (lf 3178821) (lf 945864778902454322) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152083657170948) (lf 3309941) (lf 9003083080138081812562) (lf 9740205152083657170948)) (node (lf 93091568025198314593337380) (lf 963882481382768716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 1098953083653816328) (lf 48933972369477) (lf 48933972369477)) (node (lf 205616661053494) (lf 9076870019049658892302) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 14295670941) (lf 1135014318145765392) (lf 14295670941) (lf 14295670941)) (node (lf 4094074909) (lf 9297870661063897497616) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 8707745983091911983112) (lf 5973286937) (lf 5973286937)) (node (lf 16577847519) (lf 107756703236132) (lf 16577847519) (lf 16577847519))) (node (node (lf 86441664369572614550765582) (lf 954870333990141982) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11953868503918762827842) (lf 7822257243650597011486) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 108856349081612) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 115454224252966) (lf 3473695) (lf 3473695))) (node (node (lf 7315267629) (lf 963865988708352046) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710789) (lf 8657354788) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 1044913185855143950) (lf 131957301805228) (lf 131957301805228)) (node (lf 3539273) (lf 1108000964973576242) (lf 3539273) (lf 3539273)))) (node (node (node (lf 614411) (lf 3277179) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 138546787237955) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206597) (lf 675614713446580232) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 1125982378402283542) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985504407) (lf 900809545872900120) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 7379400274593406222360) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 8781596009781667708936) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 130849266090020) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 918826693899681832) (lf 1319057) (lf 1319057)) (node (lf 13423403202) (lf 8855355999663247949896) (lf 13423403202) (lf 13423403202)) (node (lf 106390194915959185433296928) (lf 891820483057057804) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 1062958370958917670) (lf 3457321) (lf 3457321))) (node (node (lf 4228243495) (lf 963869287243235380) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 130849265975329) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279995991730552880) (lf 1125977980355788814) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195219) (lf 9076707919149887209540) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43432789811215) (lf 131952334995523) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 1135024766928781398) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 945830694041714696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 207815952777274) (lf 1062931982679687190) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 14563877015) (lf 878297595318222876) (lf 14563877015) (lf 14563877015)) (node (lf 516157) (lf 6715425574329711493144) (lf 516157) (lf 516157)) (node (lf 14698569931) (lf 891790796242665484) (lf 14698569931) (lf 14698569931)) (node (lf 3244301) (lf 1071965570347876388) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174565) (lf 1116985074618228776) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 88520752545804) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1044946171204288524) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1126027458379579430) (lf 3391797) (lf 3391797))) (node (node (lf 3288719401) (lf 1116992774085738550) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 108862456250418) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085497268139327664) (lf 9076680867865308987406) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3440993) (lf 9076707920249398837318) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 8707908148962381332554) (lf 4630585349)) (node (lf 32439284441139) (lf 963880284506996808) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1044950569250865185) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 9076743918260092289038) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015049) (lf 89619861979152) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341811) (lf 684626313432203280) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061571222) (lf 909801896485994504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527069) (lf 9076707893861119770646) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279055281669775372) (lf 774706001822973982) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 581699) (lf 7527046288075924013086) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 107756703219724) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 1108013059601661988) (lf 3473689) (lf 3473689))) (node (node (lf 3959808045) (lf 1135001672419401772) (lf 3959808045) (lf 3959808045)) (node (lf 99739700883462732043010058) (lf 1098956383061966862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 7453160223793056235534) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 1107994367903711282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261243017) (lf 3277175) (lf 9224435013918372233320) (lf 110512261243017)) (node (lf 16443220149) (lf 1117004865827602499) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230546) (lf 639585916427550728) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577650871) (lf 9224480000436622770190) (lf 16577650871) (lf 16577650871))) (node (node (lf 14228553884) (lf 711652308504789016) (lf 14228553884) (lf 14228553884)) (node (lf 8389107741) (lf 7527046280379342618640) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 7453376393276635529224) (lf 16711885015) (lf 16711885015)) (node (lf 137455464202430) (lf 127550328455204) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 12819095695) (lf 1116982328389730334) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 7527046293573482151976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827031) (lf 129749620146188) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 134148203626534) (lf 3195173) (lf 3195173))) (node (node (lf 7315365933) (lf 1080959579020197934) (lf 7315365933) (lf 7315365933)) (node (lf 59928551710733) (lf 107756703219745) (lf 59928551710733) (lf 59928551710733)) (node (lf 201218144985134) (lf 1107963581577854990) (lf 201218144985134) (lf 201218144985134)) (node (lf 3260747) (lf 1126029657402867762) (lf 3260747) (lf 3260747)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 93696104730989123407757334) (lf 1080980469741125716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 7453160220494521352200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641238745) (lf 909809593067290646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100066162573463) (lf 954852741401444376) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309023) (lf 8043483061248158040088) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 9076842994153359736840) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 909834881834975268) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 107213658636328) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 639585916092006408) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 1062957271447273484) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 1126008766681628710) (lf 3244331) (lf 3244331))) (node (node (lf 7449600047) (lf 1135006073083625524) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464516) (lf 8657453094) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 945833992576712718) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342675) (lf 8781695121958818873412) (lf 3342675) (lf 3342675)))) (node (node (node (lf 43433863667727) (lf 734172510832263184) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 1135026963804553306) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 1098953083654012936) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067032763) (lf 7305793441184017317910) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7969822190145161576584) (lf 900809546141335580) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466977) (lf 6420178592157042720796) (lf 466977) (lf 466977)) (node (lf 1810525) (lf 1062927584632881164) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 945866977925742628) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174537) (lf 783720904101576748) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 10804838412) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 1044950569250865164) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1099009158747635750) (lf 3359035) (lf 3359035))) (node (node (lf 3288702993) (lf 102265520767034) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 129753177489458) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 8560181040999756775438) (lf 16846348531) (lf 16846348531)) (node (lf 3539297) (lf 8781596043866528170054) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 9592613182895642705925) (lf 3408241) (lf 8781713139655863271498) (lf 9592613182895642705925)) (node (lf 1482805) (lf 1080973874818842696) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519874) (lf 74769340923912) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1117027414004367540) (lf 9003056021156922195982) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 792721505079378056) (lf 963877532305375248) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16845889723) (lf 6198817656675055681552) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 1071931485487251464) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 8781695096670051434518) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1548445) (lf 819744752982736926) (lf 1548445) (lf 1548445)) (node (lf 1630403) (lf 7379481342685233922078) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 127550328438796) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 1108015258624950308) (lf 3391773) (lf 3391773))) (node (node (lf 1342104577880981514) (lf 837765199141748782) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 119860459299010) (lf 882794047717539862) (lf 119860459299010) (lf 119860459299010)) (node (lf 1639371844329504812) (lf 9076473702282449567758) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260743) (lf 1071967769371164722) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109962438312073) (lf 3424633) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424767508531) (lf 116561319460942) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785989) (lf 7453124191697502322696) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295513) (lf 891795194289356822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47830836387863) (lf 878296495538143256) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 7527055287578597376016) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 9224263824355973709832) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 135247849373732) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 774711499381112872) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 963862685006020648) (lf 116561924366530) (lf 116561924366530)) (node (lf 778329) (lf 137447141064716) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 1044942872669356070) (lf 3326245) (lf 3326245))) (node (node (lf 129754989985965) (lf 1135002774548742190) (lf 129754989985965) (lf 129754989985965)) (node (lf 100344827939109294114897932) (lf 108862456250404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16108085422) (lf 891790796242862094) (lf 16108085422) (lf 16108085422)) (node (lf 3457357) (lf 7748524331441874059332) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 135252682408119) (lf 1135023665269669972) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254343) (lf 8781325793804024987656) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531563521933528) (lf 1071939182068547606) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117659959279767) (lf 1116982327987077144) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325087) (lf 6862900447727854010392) (lf 12819325087) (lf 12819325087)) (node (lf 16846135515) (lf 9224443968341068857352) (lf 16846135515) (lf 16846135515)) (node (lf 3449251) (lf 1071964470836232228) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447600132) (lf 963877533915988008) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99135164195684672269221896) (lf 74769341095944) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 1126007667169984524) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 1098989367538040870) (lf 3359023) (lf 3359023))) (node (node (lf 131403519221903) (lf 918834390481076278) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534087) (lf 115459526115366) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057856721) (lf 1107963581577969678) (lf 132507057856721) (lf 132507057856721)) (node (lf 3359063) (lf 9003083072441500418116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 87420906365067) (lf 756683906732064784) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639145) (lf 1135039058432458864) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 882780298319020040) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 9224254824853300346902) (lf 2072701) (lf 2072701))) (node (node (lf 12550643851) (lf 954852741669879836) (lf 12550643851) (lf 12550643851)) (node (lf 1564857) (lf 7895918118056491204636) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 1125977980355592204) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 1098989367538040868) (lf 3375377) (lf 3375377))) (node (node (lf 57727112224777) (lf 900814494413422636) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 111061479538700) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 1062977062656868364) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3350935) (lf 945863679390810162) (lf 3350935) (lf 3350935))) (node (node (lf 7583703057) (lf 1080966176089964602) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1062957275004371012) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9076689875064563744782) (lf 2007157) (lf 2007157)) (node (lf 3260771) (lf 9003056051943247773766) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 548875) (lf 3260777) (lf 9224444002425929318470) (lf 548875)) (node (lf 11879686313) (lf 918844288233209928) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 945864784204152902) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 9002920913168100835342) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 95668115996815) (lf 810737552788455440) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 5756068777307456864272) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 1062924286098194440) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672121417788) (lf 8781541974282720559126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373279) (lf 981891931620196380) (lf 14698373279) (lf 14698373279)) (node (lf 1548449) (lf 7527109337371195686940) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 909809593067159564) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 1071972167417741348) (lf 3522833) (lf 3522833))) (node (node (lf 128104984289417) (lf 963864889196724268) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 88520215789582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355549880520) (lf 1108015258624950284) (lf 136355549880520) (lf 136355549880520)) (node (lf 3506497) (lf 1107993268392067122) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 9224471026222716846154) (lf 40134926016521)) (node (lf 64325255864357) (lf 1135017070347386952) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970819895490) (lf 945830694041518088) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 205616728432726) (lf 9076861011850404134926) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 12147990681) (lf 1116971880478695440) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 7526983229984559317008) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 7453367386077380771848) (lf 5973385289) (lf 5973385289)) (node (lf 16846282975) (lf 9076897045045469675542) (lf 16846282975) (lf 16846282975))) (node (node (lf 10551960966121102950414) (lf 918841536971112478) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 42336097181701) (lf 7379517371482252951582) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 137447141048332) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 107756703334438) (lf 3359007) (lf 3359007))) (node (node (lf 1417261) (lf 107214061289518) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1044917583901630486) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 891790796242845710) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424585) (lf 1062964968028782642) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 136350381572174) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 9076437670186895654920) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 1071939182068531222) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047979033067543) (lf 819744752580083736) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091053) (lf 6346382606463792283672) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 9076707886164538376200) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 115454224252964) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 837761900606865448) (lf 1319071) (lf 1319071)) (node (lf 1468220762355195970) (lf 7527172396562072010796) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 127550328553484) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 1126007667169984550) (lf 3309863) (lf 3309863))) (node (node (lf 3288719399) (lf 918833290969448500) (lf 3288719399) (lf 3288719399)) (node (lf 130306960629963) (lf 127550328438817) (lf 130306960629963) (lf 130306960629963)) (node (lf 111225898279995991999184976) (lf 1071934784022036494) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490127) (lf 8560199085085080240196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171471) (lf 100066497421366) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1117010366271782998) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 882780298319003656) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 891795194289471510) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 774708756574732316) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 7822176175558769311768) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 78067875823628) (lf 14967070923) (lf 14967070923)) (node (lf 3211529) (lf 945864778902454308) (lf 3211529) (lf 3211529))) (node (node (lf 161631833538599) (lf 1080956277062393896) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147973) (lf 1044909888998539272) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1107994367903711244) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 1071984262045827110) (lf 3309875) (lf 3309875))) (node (node (lf 130854635823246) (lf 981884785264377910) (lf 130854635823246) (lf 130854635823246)) (node (lf 61028197556239) (lf 130850541649958) (lf 61028197556239) (lf 61028197556239)) (node (lf 1085498367919587504) (lf 8707745986390446866446) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3318163) (lf 8707773038774536716358) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13020446858) (lf 3244397) (lf 9002956974950468698186) (lf 13020446858)) (node (lf 16174686377) (lf 954873077803057219) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 945866981079924810) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 8707809036785230168078) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 900809545336029200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9150418326558640242840) (lf 6641512492847125954576) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116066455) (lf 1125974681820905480) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 7748542320551616135190) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119859250954378) (lf 1135014318951071772) (lf 119859250954378) (lf 119859250954378)) (node (lf 855787295642878112) (lf 6346436652957855711262) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16980353243) (lf 1107967979624251404) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 1062977062656868388) (lf 3375385) (lf 3375385))) (node (node (lf 127555161366664) (lf 1116987276527599660) (lf 127555161366664) (lf 127555161366664)) (node (lf 50033081294923) (lf 78073983025166) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 675618012786769934) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 1044943972181000242) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001391241) (lf 3162487) (lf 9224444009022999085138) (lf 92919001391241)) (node (lf 11363716799950966136882) (lf 981896879892283468) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995625029) (lf 1107960283042775048) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 9224443971639603740686) (lf 16712130775) (lf 16712130775))) (node (node (lf 12080873624) (lf 734172511369134104) (lf 12080873624) (lf 12080873624)) (node (lf 8389107765) (lf 6420223621556246741008) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 8781532959386884407304) (lf 8120901657) (lf 8120901657)) (node (lf 16577716415) (lf 108856349081636) (lf 16577716415) (lf 16577716415))) (node (node (lf 10671546511) (lf 963859941058854942) (lf 10671546511) (lf 10671546511)) (node (lf 11953832472922519257092) (lf 7896107270340352737310) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 111055640772620) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 127550328553510) (lf 3490079) (lf 3490079))) (node (node (lf 4094009381) (lf 963877534318641198) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 3355738145) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 1062927584633061390) (lf 138554371571884) (lf 138554371571884)) (node (lf 3162443) (lf 1126015363751493682) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1171595) (lf 3342715) (lf 1171595) (lf 1171595)) (node (lf 65425170161703) (lf 138551552344142) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804037) (lf 675614714251886600) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456473) (lf 82466727837718) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118208171548823) (lf 918823944382414872) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 7526974227183351070744) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955625001034) (lf 8707908112678497615880) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 135247849472036) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 918826688061136936) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362927298) (lf 9298077857433082495048) (lf 14362927298) (lf 14362927298)) (node (lf 1827037) (lf 909834881834975244) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 1071965570347876390) (lf 3522857) (lf 3522857))) (node (node (lf 3154436111) (lf 981883685752750132) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769924) (lf 130850541649956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 111225898279994892218925104) (lf 882783596854001678) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3227987) (lf 9224281871739832057924) (lf 3227987) (lf 3227987)))) (node (node (node (lf 43433863553039) (lf 138549404860483) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 1080983768276009050) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 1044909887320260616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 1071939182068645910) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507017) (lf 810737553593761820) (lf 119307280507017) (lf 119307280507017)) (node (lf 499769) (lf 7896017195049270280216) (lf 499769) (lf 499769)) (node (lf 16846119123) (lf 909805195020582924) (lf 16846119123) (lf 16846119123)) (node (lf 3293453) (lf 1098987168514752548) (lf 3293453) (lf 3293453))) (node (node (lf 22542605918217) (lf 1134999476013858856) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 2416189452) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 1062960569982205964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 1071986461069115430) (lf 3424565) (lf 3424565))) (node (node (lf 3288719377) (lf 1135007172595253302) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 111055640870945) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9224254820455253835790) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 9224281872839343685702) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 2483134469) (lf 3309935) (lf 8781695125257353756746) (lf 2483134469)) (node (lf 168228903354419) (lf 981894680869027912) (lf 168228903354419) (lf 168228903354419)) (node (lf 12470404365078758056002) (lf 639585914816921608) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104664330421) (lf 9224317870850037137422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 107212048023568) (lf 114908697059465) (lf 114908697059465)) (node (lf 8254873651) (lf 5829873768000938803216) (lf 8254873651) (lf 8254873651)) (node (lf 9076770979996205891734) (lf 945830694041829384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054703836) (lf 9224281846451064619030) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1279072875734892573) (lf 878296495940796446) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 614467) (lf 774706002561171486) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 108856349065228) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 1126027458379579428) (lf 3490073) (lf 3490073))) (node (node (lf 3154485259) (lf 1135014320024813612) (lf 3154485259) (lf 3154485259)) (node (lf 12175202411205714526218) (lf 1125988427059118094) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 68726792233005) (lf 7748308128972945932302) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 945866977925742642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92369178460297) (lf 3342711) (lf 9224444021117626990696) (lf 92369178460297)) (node (lf 134153036562613) (lf 1135019267223158860) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544308438262711230532) (lf 639585917232857096) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1117028513516011702) (lf 82465922514966) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116560313417880) (lf 878288798956634136) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107381) (lf 774698305979777040) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 8560181037701221892104) (lf 14564384921) (lf 14564384921)) (node (lf 137455464071358) (lf 129749620146212) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 14966579343) (lf 1116979577060089886) (lf 14966579343) (lf 14966579343)) (node (lf 954875284611965122) (lf 7379481348182792060968) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 130849265991692) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 891820483057057830) (lf 3227941) (lf 3227941))) (node (node (lf 7315234829) (lf 1080971124630487086) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 107762944606244) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648379043718479918) (lf 1125977980355772430) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3293515) (lf 1108019656671526962) (lf 3293515) (lf 3293515)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669463) (lf 1080980466318344259) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7748308125674411048968) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 945838390623125526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117658348617879) (lf 963859940656201752) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228243487) (lf 6346391613663047041048) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 9224416946743304585224) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 945863679390810148) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447624741) (lf 954855490918711336) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 725157614459142152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 1071964470836232204) (lf 1810649) (lf 1810649)) (node (lf 3260715) (lf 945866977925742630) (lf 3260715) (lf 3260715))) (node (node (lf 7449468943) (lf 1135006070465912884) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 107756703236129) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074449) (lf 1044913185855258638) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375445) (lf 9224416979728653418564) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9961448981879765196810) (lf 734173610343907344) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639529) (lf 1135026961187029059) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1107960283042971656) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 7453367393773962166294) (lf 16846315739) (lf 16846315739))) (node (node (lf 10671595659) (lf 900827138327379996) (lf 10671595659) (lf 10671595659)) (node (lf 401441) (lf 7379409283991684235292) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 1071934784021839884) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 1044946171204288548) (lf 3260687) (lf 3260687))) (node (node (lf 57727112241161) (lf 810742501865848876) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 10804936716) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098120) (lf 1062964968028782604) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391803) (lf 1126030756914511910) (lf 3391803) (lf 3391803))) (node (node (lf 7583703085) (lf 954865386523361338) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 891820483057057825) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 8707754993589701623822) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 9076743949046417866822) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1122313) (lf 3441009) (lf 9003074068540780544074) (lf 1122313)) (node (lf 31339638579237) (lf 1117002669690388552) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 74770146230280) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 9076842997451894620174) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 936836693155233928) (lf 981874338628845584) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 137451705696443) (lf 6346391609265000529936) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 1098953083654127624) (lf 5973401685) (lf 5973401685)) (node (lf 1139544861982818492) (lf 9076843001849941131286) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1810589) (lf 837759151492251678) (lf 1810589) (lf 1810589)) (node (lf 1663171) (lf 7527055295275178770462) (lf 1663171) (lf 1663171)) (node (lf 9298154428528259072156) (lf 129749620129804) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 1126029657402867748) (lf 3440925) (lf 3440925))) (node (node (lf 163831125229612) (lf 900815593925050414) (lf 163831125229612) (lf 163831125229612)) (node (lf 112163810721930) (lf 891801246972297238) (lf 112163810721930) (lf 112163810721930)) (node (lf 1639378441399271468) (lf 9224047654872394416142) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3293511) (lf 1098989367538040882) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424767508519) (lf 117658683621454) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804051) (lf 8559928836122088685576) (lf 14832804051) (lf 14832804051)) (node (lf 66528440295481) (lf 909809593067274262) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 47832447000599) (lf 783715955561054232) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 783705505234534416) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 7748542312855034740744) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 137447141064740) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 783718705078321192) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 107756703334412) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 1062957271447273510) (lf 3162407) (lf 3162407))) (node (node (lf 15839133869) (lf 1135014320159031342) (lf 15839133869) (lf 15839133869)) (node (lf 114912724082885) (lf 108860308766756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 909805195020779534) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 8781541999571487998020) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217674757) (lf 3383707) (lf 42334217674757) (lf 42334217674757)) (node (lf 135252279746710) (lf 1135023662652096579) (lf 135252279746710) (lf 135252279746710)) (node (lf 52232641470535) (lf 9002686722688942260232) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121531563521933496) (lf 1098960780235423766) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 7379409281792660979736) (lf 1564859) (lf 1564859)) (node (lf 122610245066955) (lf 9076897037348888281096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1098986069003108388) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 981877088682983464) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 88519813152776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 909835981346619404) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 1126010965704917030) (lf 3162419) (lf 3162419))) (node (node (lf 104465417232526) (lf 100066497511478) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556295) (lf 127550328455201) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057856689) (lf 1125977980355887118) (lf 132507057856689) (lf 132507057856689)) (node (lf 3424599) (lf 9224444001326417690692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 96217938927759) (lf 878294295977984016) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 1135039055815114819) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 891787497707978760) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732084845) (lf 7453376400973216923670) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127499) (lf 954870333855924252) (lf 14698127499) (lf 14698127499)) (node (lf 1564849) (lf 8855148809891132719132) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 82465788182540) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 1107996566926999588) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999369) (lf 918828892922937388) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 129751030005772) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 1099005860212703244) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 1044942872669356082) (lf 3375425) (lf 3375425))) (node (node (lf 11879702701) (lf 1080971125435793466) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1071964470836232225) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 7748542316153569624078) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309923) (lf 9224416980828165046342) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 141841429250052) (lf 3309929) (lf 8560235117180634153034) (lf 141841429250052)) (node (lf 11879686289) (lf 109962102161480) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1044943972181000225) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 9076707889463073259534) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 95668115988618) (lf 819744752043212816) (lf 95668115988618) (lf 95668115988618)) (node (lf 12416524441) (lf 5829855753602429288464) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 1071931485487153160) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792886373586534460) (lf 9002902903167637831702) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102265185861770) (lf 1080953531236483100) (lf 102265185861770) (lf 102265185861770)) (node (lf 1515697) (lf 7822338307344378200092) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 945838390622994444) (lf 8389369885) (lf 8389369885)) (node (lf 3211543) (lf 1098993765584617508) (lf 3211543) (lf 3211543))) (node (node (lf 128105521160329) (lf 963877534184423468) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 78073982910478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355549880488) (lf 1126029657402867724) (lf 136355549880488) (lf 136355549880488)) (node (lf 3522881) (lf 1126007667169984562) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 9224416987425234813010) (lf 40134926082057)) (node (lf 64325524299813) (lf 112161125417036) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089990970954113218) (lf 1044909887320064008) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 205616728432694) (lf 9224434964440348983310) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 14295474329) (lf 1134996725959720976) (lf 14295474329) (lf 14295474329)) (node (lf 8389107771) (lf 7822131135164449013776) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 7748515291257270468616) (lf 8120901717) (lf 8120901717)) (node (lf 16846282943) (lf 9224480004834669281302) (lf 16846282943) (lf 16846282943))) (node (node (lf 10551960982613844549654) (lf 89620801503262) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 46734143692805) (lf 7379535385880762466334) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054863) (lf 3355754508) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 108856349179942) (lf 3408159) (lf 3408159))) (node (node (lf 3288703013) (lf 954858789453594670) (lf 3288703013) (lf 3288703013)) (node (lf 59928820162635) (lf 2550431777) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168844) (lf 909805195020763150) (lf 138554573168844) (lf 138554573168844)) (node (lf 3457353) (lf 1071972167417741362) (lf 3457353) (lf 3457353)))) (node (node (node (lf 122891) (lf 3219847) (lf 122891) (lf 122891)) (node (lf 65424633258023) (lf 136347495546947) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 9224011622776840503304) (lf 14564368581) (lf 14564368581)) (node (lf 136905775554793) (lf 1098960780235407382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777044239291973655) (lf 837759151089598488) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091037) (lf 6420169582758764707864) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 9224281838754483224584) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 127550328553508) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 900812295390167080) (lf 1319069) (lf 1319069)) (node (lf 1468220762757849154) (lf 7896026217641687826484) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 729121) (lf 129749620244492) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 945864778902454310) (lf 3326247) (lf 3326247))) (node (node (lf 3288719375) (lf 98966985883700) (lf 3288719375) (lf 3288719375)) (node (lf 130306155323589) (lf 127554154201124) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991999184944) (lf 1098956382188912654) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539279) (lf 8707773037675025088580) (lf 3539279) (lf 3539279)))) (node (node (node (lf 17043571204107) (lf 10939383875) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825655849) (lf 1117010363385823299) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 891787497707962376) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 909809593067388950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10268893321) (lf 878296495806578716) (lf 10268893321) (lf 10268893321)) (node (lf 1564847) (lf 7527046284777389129752) (lf 1564847) (lf 1564847)) (node (lf 16846151899) (lf 78068681129996) (lf 16846151899) (lf 16846151899)) (node (lf 3293449) (lf 1044943972181000228) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 1080971124227833896) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1107960283781840904) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 1126008766681628684) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 1099005860212703270) (lf 3326259) (lf 3326259))) (node (node (lf 1450033) (lf 1080963977066709046) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 134148203528225) (lf 61028197523471) (lf 61028197523471)) (node (lf 1085498367919390896) (lf 8781532962685419290638) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3375457) (lf 8781560015069509140550) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 9076743951245441122378) (lf 872488965)) (node (lf 16174686353) (lf 954873085252239432) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823225868432) (lf 1044946175029739594) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 139104933028053) (lf 8781596013080202592270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 900827137522073616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 7379382255796850196496) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 882780298319118344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180253) (lf 8781559988681230073878) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 119859250970762) (lf 756694358199435294) (lf 119859250970762) (lf 119859250970762)) (node (lf 1597507) (lf 6420241643651337650206) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 2550431756) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 1071984262045827108) (lf 3408153) (lf 3408153))) (node (node (lf 127555698237576) (lf 1116987273641484332) (lf 127555698237576) (lf 127555698237576)) (node (lf 43435877294091) (lf 882794047180668942) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 7231799294908138962958) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 1062958370958917682) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187435657) (lf 3211639) (lf 9003074085033454960744) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 1080976071694614604) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 5534662808028219293704) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 9076897040647423164430) (lf 16712130743) (lf 16712130743))) (node (node (lf 14228357272) (lf 878287699444989976) (lf 14228357272) (lf 14228357272)) (node (lf 4094009373) (lf 756683907470262288) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 9076680864566774104072) (lf 14564384981) (lf 14564384981)) (node (lf 16040845503) (lf 111055640772644) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819095703) (lf 981874339568369694) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 918821190637289502) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827035) (lf 115454224154636) (lf 1827035) (lf 1827035)) (node (lf 3522847) (lf 129749620244518) (lf 3522847) (lf 3522847))) (node (node (lf 3020201997) (lf 981880387217866798) (lf 3020201997) (lf 3020201997)) (node (lf 59929625469003) (lf 10804936740) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 1071934784022020110) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 1062977062656868402) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 963886879429279828) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 7231799291609604079624) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456441) (lf 882787994900414486) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782161559) (lf 89620398850072) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 702645109988229144) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 8781695088973470040072) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3285391) (lf 137447141163044) (lf 3285391) (lf 3285391))) (node (node (lf 24741763391493) (lf 92369916117032) (lf 24741763391493) (lf 24741763391493)) (node (lf 1646665) (lf 1080973869248528456) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 945863679390810124) (lf 1827033) (lf 1827033)) (node (lf 3162411) (lf 1098987168514752550) (lf 3162411) (lf 3162411))) (node (node (lf 7449468967) (lf 1080962877555081268) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 135248588226596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192107241) (lf 891790796242960398) (lf 132507192107241) (lf 132507192107241)) (node (lf 3277139) (lf 8560235113882099269700) (lf 3277139) (lf 3277139)))) (node (node (node (lf 25840603750411) (lf 734170311808974864) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639449) (lf 1080983770423492698) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1062924286098178056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 1098960780235522070) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563877001) (lf 819744752848519196) (lf 14563877001) (lf 14563877001)) (node (lf 499761) (lf 6198817663272125448220) (lf 499761) (lf 499761)) (node (lf 16846119115) (lf 945833992576417804) (lf 16846119115) (lf 16846119115)) (node (lf 3326221) (lf 1107994367903711268) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241189) (lf 1134999473396146216) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 10804822028) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 1098989367538040844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1099008059235991590) (lf 3359031) (lf 3359031))) (node (node (lf 7583703087) (lf 900822190994817082) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 111061479538738) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 7453376396575170412558) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 8560235114981610897478) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 4630618117) (lf 3342703) (lf 9003056054142271029322) (lf 4630618117)) (node (lf 168229171789875) (lf 1080973872671359048) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522263958689046594) (lf 675614712372756488) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135043461982863572) (lf 8707908115977032499214) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559503) (lf 954852740864573456) (lf 114910844559503) (lf 114910844559503)) (node (lf 11585104751533025091634) (lf 6420169578360718196752) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061472918) (lf 1044909887320375304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054703804) (lf 8560235088593331830806) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164998020239958028) (lf 783715955963707422) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 7822194193255813709854) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 111055640756236) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 1071986461069115428) (lf 3522841) (lf 3522841))) (node (node (lf 3959791627) (lf 810743601377476654) (lf 3959791627) (lf 3959791627)) (node (lf 12175256454401242972170) (lf 82465788272662) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1639378441600868428) (lf 8559964868217642598414) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3211591) (lf 1044946171204288562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109961364504713) (lf 3375481) (lf 9224471044914414518380) (lf 109961364504713)) (node (lf 1499191) (lf 1135019264605519939) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7231763262812585050120) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 82466727821334) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 756694357796782104) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8043555114444149587984) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 8707754990291166740488) (lf 14564368585) (lf 14564368585)) (node (lf 137454927200446) (lf 130849265991716) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 122606218043535) (lf 1134996726899245086) (lf 122606218043535) (lf 122606218043535)) (node (lf 112163609419970) (lf 900812289685913640) (lf 112163609419970) (lf 112163609419970)) (node (lf 1826975) (lf 134148203528204) (lf 1826975) (lf 1826975)) (node (lf 3260709) (lf 909834881834975270) (lf 3260709) (lf 3260709))) (node (node (lf 59926403915789) (lf 1116988376039227438) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 107760797122596) (lf 44535388872717) (lf 44535388872717)) (node (lf 201218077605934) (lf 78068681326606) (lf 201218077605934) (lf 201218077605934)) (node (lf 3342667) (lf 1126034055449444402) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322647) (lf 1080980471888609364) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 8559964864919107715080) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 1044917583901671446) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117659959230615) (lf 981874339165716504) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325111) (lf 6420178589958019465240) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 9224434961141814099976) (lf 14832853203) (lf 14832853203)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 1315075283132653572) (lf 954870334661230632) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259986953) (lf 74769206878216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 1098986069003108364) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 1062960569982205990) (lf 3309867) (lf 3309867))) (node (node (lf 61026049777679) (lf 837769597188259894) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 108856349081633) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192074417) (lf 1062927584633176078) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391829) (lf 9003074065242245660740) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9961593105863934074890) (lf 878288798419763216) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639513) (lf 1117024659922944112) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 1125974681820889096) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 7748515298953851863062) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550660253) (lf 918823944650850332) (lf 12550660253) (lf 12550660253)) (node (lf 96718788214909369626001440) (lf 7526983236581629083676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1098956382188716044) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 1062960569982205988) (lf 3293455) (lf 3293455))) (node (node (lf 26940786647049) (lf 819749701120606252) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 107756703195148) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098088) (lf 1071972167417741324) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440955) (lf 891820483057057842) (lf 3440955) (lf 3440955))) (node (node (lf 3288670225) (lf 963872585778118714) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 909834887673495620) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 8781541969884674048014) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 8707908146763358076998) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 22541666164741) (lf 3457393) (lf 9076861044835752968266) (lf 22541666164741)) (node (lf 64325255864371) (lf 1117002666804314179) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056162730178) (lf 882780298318807048) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982617780) (lf 9224416950041839468558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 936845490254913678) (lf 1080953530431176720) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1548349) (lf 6420178585559972954128) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 1107960283043086344) (lf 5973401673) (lf 5973401673)) (node (lf 16846348527) (lf 9003083047152732979222) (lf 16846348527) (lf 16846348527))) (node (node (lf 14832607389) (lf 900809546275553310) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 7822203200455068467230) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 130849265975308) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 1126030756914511908) (lf 3473693) (lf 3473693))) (node (node (lf 163830319906826) (lf 900827139535339566) (lf 163830319906826) (lf 163830319906826)) (node (lf 981896882577490058) (lf 891795198249058326) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139104396091597) (lf 78067876003854) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342663) (lf 1107996566926999602) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 119857706909774) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 8707502788712033533960) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 945838390623109142) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47832447049751) (lf 783709902542848024) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 7527109330774125920272) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 8560199052099731406856) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 107756703334436) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 878297596123529256) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 783720898397323308) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056863) (lf 108856349179916) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 1071964470836232230) (lf 3211559) (lf 3211559))) (node (node (lf 129754989985965) (lf 819754099167117364) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323595) (lf 111061479538724) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 945833992576614414) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408207) (lf 9076689904751377694788) (lf 3408207) (lf 3408207)))) (node (node (node (lf 42334217805837) (lf 89620667195420) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 981902377450422358) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907539) (lf 9076473698983914684424) (lf 65427317907539) (lf 65427317907539)) (node (lf 1121531563521802424) (lf 1107967979624382486) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573015638421454856) (lf 734173611149213724) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819292335) (lf 711652309242986520) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 9224479997138087886856) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 1107993268392067108) (lf 3514795) (lf 3514795))) (node (node (lf 1324087980348211239) (lf 981877083783847976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485861384) (lf 909815644542287880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 1044943972181000204) (lf 1712289) (lf 1712289)) (node (lf 3195187) (lf 1071972167417741350) (lf 3195187) (lf 3195187))) (node (node (lf 130854635831471) (lf 107214598160438) (lf 130854635831471) (lf 130854635831471)) (node (lf 43435743043599) (lf 127554154201126) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 7305793436785970806798) (lf 132507057660081) (lf 132507057660081)) (node (lf 3359067) (lf 9224480030123436720196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 783713206245908618) (lf 774708755769425936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 1135039060579942512) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 909801896485896200) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658419804) (lf 7748524306153106620438) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373277) (lf 963859940924637212) (lf 14698373277) (lf 14698373277)) (node (lf 1564833) (lf 6420241642551826022428) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 82465922400268) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 1126010965704917028) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678582308) (lf 918841537910636588) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107668906121) (lf 137449758998540) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803241) (lf 1108013059601661964) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 1062957271447273522) (lf 3408193) (lf 3408193))) (node (node (lf 11879702697) (lf 1116994973108994106) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1098986072023400516) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 8560199055398266290190) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342691) (lf 8781713137456840015942) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p39098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4786205809ea3bf07bc2e451dd8c2a476e2898698a3b30acc34251d78e4a1c328eac54d0aa20f428e9c57d0afe00e28cbc13d07de01cc3f1c54b232e04aa152c6bd094e152a08ac13f054a0452397c127099e1f8c39751d1894602ec07041198286015c2828118a39f04fc15780550231473635d84ff0c061a1a8e5c5f1063e110c212470184ee12b42a5870101c14726016807ea38f072c87847478e8e058a8e2d0a102c51ffe3ff85628e0b1c148e1c7890f55470641187038fe21c0a8dfc1fb080202328dec48301a946ee18d8367066d46e60a08277095a03848ce8644a32b141c1599194a36f2164390c7f10e4146d62f68568a3670d9c01d46e18dc21cba8d8c56f04ea43be87785cca35f0d9c01c51ad90aa1b6e36d87d9086546ae15985070d0645bc32051a9827e04528d3c2b30a0e469609f81188e9720843a54711907a1c428d1c78105ed451e8a382f6a3431c4441e86fe8edf21743b7519f84ee1904072919d90821c563f88714a33707bc2e65199819e440a8b9c5ff22e51b7e36f81410e2a03928cbc7250fcd1c06388883d0fd51b7636e87008fc71b843f151958d0e216436f87210229464e40c872590ba1c92361c6c30e614646423882ea137426c10a518f8f160cba361c6c322fd1b3636680068edb1db4116518d81ce035a8c5c3190675457e265915ea31318648c3c0ab0c2d0cee228833aa30b0dec19b5169a2d205628c1d0550ac54606117876b0e1d45fe3fa8562a107158c8418394a2fb45a40ab4117827e141c159868710b21b7c3908116903f1b7440f517b907e1e9e41087a6a2f31e9441e881c8e9b1b843a65177a0be1e528bac1fb080217328b9c2ad0d0d45c615985070c8a1a1c8b7c83910a3214c428516d8f261cec0ad516b8eb2058a8b4c7390f231f943c851678be215a23b6c76d107a21528b2c6e10e2d458e01980b0a2c30cb43c5c5630f1621143fa515f852a42728aec04d021d456e14e810ea2b3106c3e7c0070f9e204c3665157875a06bc0458ab28dc700a439e88450dc5432e85081648e8f1d1c8658344a2ab0914849505d89064512365c7530d961fe482e5153809a00328a8c57f0cc5453e27d85210e3545361028188a2971af425085210a95452617b8643228f20ec3c0514586360d3238dc71b0231450e18081b8a28303ec006511f8a96447c21a513f81fa003289ec2df03fe077289dc4b7016144e60a382b9226f0b5c186513585be0962899c30722630bec0ee512f80da01ac56b512d8bde15a2895c1fd037d44a6199851107992ba6284850b06752b7e56f806915d11dfe3bf82f6a08b158c822819e86730c6419c512786320cea892c4b7015d448e18d800ca2431b843f9483b8db620ea38dc54b0e36214c3f44229859608a288fc7e9223b214c3eb47ef8dbe1fbc2a5511b9dde118c7844707908e1c1a114c2a104ca084c17b911b04511dae429876aa2371dac429877ea23312f43305117840a0af40dc5115907a1db22f9c5f30ad1444e15e8234a2230a04056510f857a0814186510d88060ccc1c45107815a441c059470986321c22885c8130ea9442618e800ca20f12ec881506f872a41bc0d0510586320032079c149097e03ca881c14901e54306860873ea20301e43798798a1ff40f43d750fd86320c746a650f5856643d287dc7410de720c437950f990ba1dca87bc31b069143d635d850705ee04643bf90f390a61c6a878c6bf0b9643be17b881f10421e0a876c6bb0d7e1662384c44108491b3e06087090d9e1d0c0b150eb90622122874c31906ca0d223edc85d0fb5439e40c882b90ba1ef2369c7d10c161b4c415480b908a202a872d06f20e5438e8508160a1c31fdc2b150df8e8643764098708a1b7431c1a1479d8fca1e72364c6c9000d436602381cd0345435e18986230ae60d123acd0890e791b5e36b8758a1ab1d5c869c00721a31b4c36850cf8dae1d1a866c747068e432e36b879ea18b0c5c86246f1908e1bc2864c31307be41c2849c6c702c9423e1239093211d431e3ce87e50e8943161a3841b21871e5c860c8470f951ec641887b0a17f0cc485ec78b0d861b063608006a17700640ad50b9802a056a85bc75302ae1b2c39a50b5862e10bc84f473b8dae1cea859c317083142c6844874ea15f417c3e45059800e41640ad50ad848e118484e50ab8fca1f42854c8130f9d429e1b28584a14b073c0cf50a382be42862b1873f108e1fda84fc4190f9e1b3c846509d862e106c10c909b8fa21f943b2509983ae059284bc16f02c54256123907f8ac641fc10c46c78e7e1b1c3af8218a1270594848d03d0ebd423e1238218a11b1fec2b1508b8eba42264228730a10f421483f8562a10b088c10b46e9908a1ba2834c31520d1420e82187b0a103158c10b907f8ff641f64098762a0f70e5c83cc0070f6220c43645075863e41d283bd047034141d6220833aa0e70c540258396a0e3418c1cc506f8eae41b63f287b4a0d70c541d59069a0c60e5a833c7510d8e1cfc0b050658d8e1cfc0af5063a0961ec2830d0530f5d417e422878aa0bb0c542b1505b800e416639888450d81415e18a9050a0ab1fdc829c8470f2d4146025904f8ac641140d1504d90621d4a825c6cb20931fe42b150478ac641163a9904390621fe2820c165207f1d4481ec8470e7d105618b8414a0770ff40fc85710b95) (ReplayFast.packedGroup 6 0x88c20c862b086a115423091451e91106618a85630ff6204c3b1821504361fe4418880d0ffa1f943e887b50fee211c417907f05260a441478f730bde106420b8629085218dc30d441997ca2f8c22f846108b211947a68e5b0636106426284c70db237140e382f706761e1c2ce878910b61a0a20cc315083241cc3ea84fd038e0cea21ac3150ac61fe4418880d0ffa1f943e887b50fee211c417828f038606c4315845508be118422c84650e7e10d426386270d7a1b440e3875b06360cec3bec7530b350cee1d183a707560cec3b9c2f70a9644843c3433b97aa0cec5f3475b8d7a13147a78bd70bde0bdc33c87870cf61e242ce87f3074e452a368d1451b7510d618a85630ffa1f943e887b50da21fdc42388030386012c8398435074e0eac3eb800710a600440a887a306b615e43a9c5bd0b751cfe03287d5098a1b648a28e5082bf012c18a8eb31d623aa475a85630ff220c43a9815f033e0a960da8d0e82bf0c542b187fd0fca1f443da87f7108e20bc5d38bab00961cfc121823b0ee606ac0d982f70efa1e1c42e87890eb61fcc0ec815f082e106c27a84c90c4a0a941ec83a707291dce1248e350476090c18a85630ff220c440687530ffa1f943e887f7108e20bc5d38bab0096068414782910ee6367c0e382f70f0e1e243f9885b02be105c20d84f50992189431c82a50d060e9c2ce477382be481c36c473f862a158c3fb8847105e057c31547318766343a0afc45508c24514756401b8036057c7ca8f971d863e6418b816f0362158c3fb87fd0fea211c3f288450e7e1f44398909702ae055411b824f0022086c7338c9301ce035c05884550852105a0afc2470ee639ac8fe9009200e06c40b790a302be000c872d04b0e7939ae3b9824723fa3bca3b9c2470ee639ac8049007036205bc910800322d6055a735c247062e158c84a819921c91dce1238ef3062e158c3fb8847105e18ac22a8461228a3b8a00dc31500361dcc7d78ec902de438c18a85630ffa1f9436887f7108e1cfc02581cd1bae058c11b824f1cd60c5400380111932039c3d0c12d01a51dce18a87731f463b140b781b10ac61fd4422873102ae00546a1477380960c543b987a1036241123d0c04b062a2eb45d885630ff220c43a9819f034606ac0d987a1049a08f491847a1862a432a3b9c04b062a072c91381b10ac61fdc3fe87f90fea211c3f28831108a1cfc401882f0da21d4c39881a1245e08f40ae815702aa006400a80111a8a0a843d082970ee621743b4822d0c7218923d0c46108b2188c2bd857707fa0d6c3d0923390ba1dcc14b522fa12e48bc003523185ee0a5c87c877ca45f00546a25227839a070c6d09227245a093c915522d862a158c3fb8847105e18aa915d0431c6d48a63be82f6a44f11542308bc9a28a3b0200dc01b24362f22851c16f2145486e18a82470096486a912c2f70f121e1a910c24702de47125e4c247062a3c0c5e490caa43b08640d1910ba2161d8a5e4c1cd1b5a070c12383150ac642543fb87fd051e211c3f2882f0fa22f2426286d91c8611943154bc9862a106c23290431c85006e1238315243a2f242b187f7108e1cfc00d909524420592911c12d0101488614783150ac61ff43f287b50fee211c41781cd1b52488426286d91c7e18ac22a8469228a3b92910d0730766346200dc3150ac61fdc423873f048e425400d834d8326059200dc315212a0a3c123921d00960c542b187f910621d4c0cf880d0fee211c417873f00361314315862708aa118431c81630ade166433d86790aca17bc1a68eeca43f45143dece3b0db304b48ae401b839a0c542b187fd0fca1f443da86d10fee211c39f804b083641cc1cc845f08c20fbc1d983ab07d61ef442e86d902c6001c0ba801a9793091c90e83150ac642543fb87fd0ff60a4414988470fca204c39f86d10ec608540b2804b062a07140b18bc5179209b400382f70f0220f43a48183001e346a90ec04b062a486e2b190e58fee1ff43fd88470fca204c39f86d10ec6058c10a8151000d1f56025831520e6106c1cc843507de117c23083eb10561f5221ac31520e6106c20c83af0756116421a5043809a4392408c563208620420f2cf490b7e3d2a0f0c1e105fa0792864c04921911d1e1898746a433206442e875aa42f0c4c8c15215883a185a909d0530ebd484611181548df31dec37c46f78fca1bda904c0192411483e31c8628a41b13ac1d0479b86260d1c314879b1067204c419484b9026212a905c313068e414c3a84797908e1e5c1a1c31306854826361815aa40f131420d479986260d1c2da92050f3141be189906ea1b70c4c86d8164a40348043cc520590622042825c8450e62055a424c66b20962122901c16521a3001c8688744a40320c440885b6a3ff158c00390d10ff947f618b90caa3f704b406d51f986260d1c8fbc0070f2e211c36251f5852a45528f9c24520fd43960968086a19b43540d1480f908e203a837d0cd02c9418e0259082a0ab012c8374b4da1ca0682560c31520c52aee55d8ac100e62a925a5c56320aa0d0a5a2cb4d168a16445a551c381ca0d7438bd1c30e2d47c635f81f90ae217328f7c5b5072a41b440a51ed8a5e1ae28f5c533091d47a6123829502ca40fc0ce4385881a083c05043838706156c1c251e7858e1a6a8f2c4030a1615822e5c6bf0b95478e0a480cd0271)) (q (ReplayFast.packedGroup 6 0x47be8f78334a4bf1dd43bf525d8ec61a0c92dc85110354966925804b062a11841a48ead0362158c824917f0f2241b4855904d0ff242248b98f3524aa17bc7938f4f04461cfc0ad52558362012c0d0858d07163c9c8978339066e10a41d190b3098a1062897c37b24aa31f4109912ea4af0c642b4525586f60dcc63e8011226a086c1118f4f08a2449c30e851707a1494e00c801118f5492e2d7858d2496057a928c34f249f10a419c524d82da438a925c5af0b1a0e2c20892498cca006a923d1ef0671491602581b50766490e20c84c5072d49060e6819ea47f106c1c68346a47b039c01d44158852105220cc1a10b3a0a3c20c523b874648e62149126a46f0ecc1d58d54a46b0e8c8f79126a45f18e43044b9d8292051406a8b9ca3bf0a6c8ef4be197c2158a913c3df072a41841a3520d866e449c1a7920788520d14861d0c3082d47f600990d2a3e3434c3b28214a3df10a420b51e3870e15541e851e1903e172a14dc2990535477e2f786790d4e1a34186429b85360c328ecc4c10161474641c88510d0547362269126a3870eac009832ca37f022c03051b9836246128d8c34f068946ae0da8d1ea33f0d541a2519b88c2119471d5197885e344a8cac1b51a2946160bd91758022055a8b9c3ab00320cc42098396a2e31bb43ab514f802a00646a8509ba136105a8a5c5ef0d1619e23a9c19f0b36070c3a95135842a422e845815aa25f00440ad512b802a055a894c3192259448631c90e1221f464431450f585aa465a86bc0e7015d428e1a7834aa0ab410c36c81c3051e068a81dc3b31a553d260da83b30b3905e631c86050b1e15d20afc179082219940af4be1a156105a5ebd06107291dde1ca8749869e0cee1d18336843b1b14829834482f30874797821d00960c5c33281b10e9243842b1904922fe414c3f99191215641343fc9089033e068487681c305a22f5c7968bd1067605e40aa841b1e4e0d1c1a2838d0ae2166a0bcc2d104ca0a843bb82970c7243e4914817903de15da19dc6650636189431c863d0eee18f40aa81eb0836132419d477785420a5c3bb911504592f5e23086231e5a3c9c5eb8f308e93087418b90e1232218ac23083491e4d1cfe00a8d2a869311548a2433b867615bc1538598847741b41cc421d80960c5c10e8f632092413439f8be10492396418b917f211241248268563215643843f9905300960d2420d84c50e920a3c11d86d91e96370c79ec3df068d1d263a481a08477084c0c9815502b6059c0bd8019190a08ec79e434983863db422a84610c460d247a54e6b8b922f9e40f87e88e7f0c5c87091910e7e18aa5f0c19f0e9306bc699473f88aa11848a28f4a843b012c18b81b1043a411211dc0e72365087610e823b048609240d8804b062e070c8708563209245fc82987f3232242ac82687f921120684109829102aa056c0f5801900221cfc3a4841b0992189486b833b06360c6479a433ba1da15bc31c863b0676166a3a4c23708aa1184311874917ae31f48c68e5097af11541a4421d8362012c18b8665043a4112574c4ab23851cbe09e872e95bf07e48d8485d827e1c6a429c13f229d211e18a91ee908b1aec8d5470182821c0241ec6bb22e120c635e919e905f09ec89a4829827e4652413d12f15bd208609f90f490270144906480d8d7e477a401c31520a9200635e91b88ffb05048e847f18d7647623f2c6bd22e51f1635f919a8f130a04887432b86220caa198c3110661191635e86448c871af43214113827e044a197c311065d0cb6188832c8c831af432046818d761a021a0c31306810d1618983448123050c048408d828602322e3c6bf0b8d171635f85c48b9b1afc2e640e58282039206fc14101bd03860a080e081c7050407146838d761a0a343c6bb0d0d19fe35d867e8d0b1aec3424395862a0e521cbc315072d0e4e18a839287330c541cc45c98d7e1722391c7890e451ea63f887c48ef71fc43d4472d8fe21cb2003c77b000d1d9e3bd87668e171dec38546ef8ef61bba376c7e50dd91b9e3f286e68f8720843e147bb90421eea3eec83d0fb91f6641e87d88f4b20f43d24771907a1dc23f0c8530fc11ee642987b88eeb214c3ba47df90ba1f7a3fdc81310511fe6418880c8dd720c437547f3908e200a372c8470dc91fb642288268fd7211440045638ffa158a2a5c7f30a951fa63f6854a8fcf1fac2a547858fd2152a3c1c7e70a950bde3c282f68dab1e0c17b40078daa001a362c6c5000d105e18b841688370c5c20d4125827a0492093c13d024d04a609e8128824704f4091408f8286023a1a3c313068d04ae09e812a8fef0ff48f847f58a6a478a3ebc14b23c11f5615b912a8fa30ab48e644fb828646fa08ac4fb02291ed635f91748f470c645744787850245323c0c4032251028e0a580a2813b052c04e409b8296026a050c14b01410cde18c8336813f052c04f439d863a0e7209cc1450271108e18f842288430c7c210441f863e107a3b1c6bf20750cd618c833486970c6c1a54425863e1092213c31f084d0e6e18e839a87430c741d0439f863a0e7a1c2c14b07091d6e18c91848e93396c8c68c8686930c6c2dd83490b7a0d3c2ba473f97ba2f840c082f70f021b4641e8748886b086488581a0883319ec33c433b875e0cea10ec1b1062a158c83f87f70ff60a441498847102620bc3b18215043a) (q (ReplayFast.packedGroup 6 0xd0619d83411dd6118418a85632156106c1d7c461062a4384829834707be36bc824904d2322012c26290550f1639121a0c41103b347bc0ec433b8822012c18a8665036243842b1904922fe414c8c890ab209a1fe4844819f0342073c0e581c5075e15dc31d83410ad618f41a28347069e0fc419d859b0b3a172c153881921f20a5c123862a8c7b32e41bd92468c7706c418a83af00964124826819f039e07340e1846108ca37dc8218e848aef05b48ba43af882247bc1a0c1b100960c54824904d033e073c0ecc58d071649220e4c1d5033d05f620a804b03b23adc0be8ead07ba0c542b1906d0e620e520bec41503b23adc1d7833d064205f48f78eb282fb012c20a8eb7062a158c836863b215641243fc904d21c2203c3f98bab174e16fc1a08577039207940d581b3072a0e5c1eb84c702f918ee26483e1073115de31d8575094a105a1d7c33d17562e9c190831508aa1164232845f1c6a43a475990e10ac641243f9880f20da41343fc835b03cb16fc0e48341035606cc0f2435b80960e541cb83e5098a41546cf41e5875e07921a0c1d30b6507262df804b0342067c2cc859b059a072428182a703cb0e9c0bec7730fd218f43d385750aee05f41ad41d983ca06c40258315246243842b1904920a641b4855904d0ff206840cf82cd245a15ac9068f4d08360d041ca859b244e0f540f785cb243207621a0c33b071a0d3c1a0524387ba0d1a91ac3dd068148c60f291ef245b06c40258315209241340cf87f90ac641b42c6815f241b4834915c3950b62166a906c3150ac642ac91a51b18022434a81dc1b10096490a5e4c6390ae9079623081b10632012c18a83491e9a158c824917f215641343fc9089033e07546dd81e524aa159c8a941e583620c5482487f90b1a079481d859a9677131c5fa81648ceb093c0b24415a4960c5420a8b3b245619d412790ca8ceb2f24915920d036606d40d5867500960c543328563209241b482681a3051e46c492c92312459496618a85630f22438481e834b069e0dc40b28247049a08f414b90f924b2470c60c5259976e2ecc91451b1862a43848c8903d0de246c40b283e3048e093411e82970ef21dd4396812700ea18940a186bd0efd2f269158675179148b67688da507560e5c26287bc97930c54870903d08c211540b28247179148ae90681b50cea48b492c922aa47f1cb417b522b8cea48340da922d039a070c18a90e1232248aa916c45508c2451468a520da41a093c232922ca41b19d40258315208a07340e18315209241343fc8753075638e48218da29677492c20a8b3b241a48fc92cc24f245948fe0d981ab23de2cec33a8665247e48c6025831521c24124829903d232241341a383df2456070c0b281a3048e093411e8bb1175a48c291fc3151d82091c760834da1c241fc81e834ca41b492c20a91ef167619d4906522b8c56091c915521fa0c20e62906c04b062a43842b19049232242ac82687f90342067c3a9828f039a0e8c3c5920d243d48ae9158da0a43f369493287bca3df0d941a551b1862a43842b186f1207a41b403c816507320b4c123824f09920a5c093872d0ef141060e681649677115487486751675377e820819e96771184232845f08b2115418a8563209241b482687f9232a2cea0b9c3af074e2fd40b28163039605cc3b94bf5849a08f43b94b3b97722ef42d7804b0342067c3a9828f039a0ebc1d38da50f0620ac1f58399098a487a33ac04b062a06c48708563209245fc82991910f2241b4855904d0ff242240cf81c3039a1d4c33a83ab0f162cec5fa834b247e377a5fac1c3069e2fd41a28ddf9bbe410c7394bf586e218ac123815d02ae2e760088c8e967706c418a8563209241343fc8753074642ac8f78315036243848c88563215641243fc804b209a067c3a9836506ee070c20886210b7647ac2c0862b02ba49ac59d478b849e18aa33ac1b10ea60e9c1d7804b033e07340d0828f21da16bc22a846108b2119422f91730cea0d246ef8bf51ce61e0c41583eb0732131436c467583621d4c1d18675066d1d4e02587528ceb43a40d8804b033e07340e181a1051e0ddc1bd83730ea616ec1d986a50b7a166433d8b9d0bde19d48d8878aa4231f0c3f451b18db233aa5ced0e90cf21e8c5ce85608f173a1c6288e6502da484220ad24b00960c5492c878b082a3ab48d88eab24c343842b190532156105c8698327068946c63c5924b24b21054756926123620ce4214831517c1498618a9182a25f460c1a2441580960c540d8841521c2158c8249053215641343fc926d21060d1c79a4415a25e06c402583150ac64124855904d0ff249843a983a3071a105419a512f8362012c18a834f225e43842b1904920a642ac82687f924d249b63a9926b871a106a934c34121063cd2897c34f03621634025831507160dec870904922fe414c8269089034244bc2f7834518fa3c9c7a780110446056a897c34f068a44bc793478ba4b2492c934878b0695420e18a83ab21051e2e18a834f06e20d946308eab0f16470a934c04b062a06c48708563209245fc8c890ab209a1fe484481a1033e43b4315862504d649a400c8015082e10a493583391a5149ae1b8836524a549a6166866502b6055c150821303d6497e14b8bd124bd499e259865ea4cb131420d5263869e0dc48e18c60a4c341b485583950746) (ReplayFast.packedGroup 6 0x158c3ce90490ff21ec4826804b1a3e06d41d98f490342067c1ca839709f20a9c0e283d507b613143de84550c4a0d1431584a917e905e681d801b24620c54824904d0f621fe4913917f0fda43843f985630f3a05e41a68d1082f32dbc2fb834f068a115421187bd085210dc21f84c509be3484839837302f2346a1a6c337048e0e8c1a68752a463076400d8315209241343fc92271a2948b618a90490ff2413400d815f1e0a3464913c1b507661d4a910c1c3208545d627687bc83b3006c0af804b062a07641d590490ac61ec43c88397098a45d478285f7214648828bac31520921fe43d8904d07561d4c0da804b072e13142b1879102be0d2c1a7832b085245d468c41d9a076006c0ec478b887e0ce20ecc1d9062a43848c8922720ba451471c84550f151cbe292872ea44f0c5482487b1209a1fe42fb924521c240f48f7834b20ba0d9c68d8cfd1832093c0ba816283b3057c0ec8ed4a077006c81d5221865610a421250ed887a109281dc15f1d6217dc18a90490f6241343fc92451a1d2ede2fb84410846109419a846f06c2137a00dc04b0cca06c400d801907560c54824856322fe1ec43fc879121120e5c2ce859b065a0cc40ad815709ea0ab4301925c9007091c62646c3898a1c22148c4410671006e18a86c302be006c40181b100960c54310829120921bac82687b10ff206840cf82cd038a43b481d8bb71aa9486e22a84c50f7946ae27691758bee109281dc1b1009617dc83a83a3072e166c26285bd084a0ccc21b843f17ab16242c283a78512197a148c15f0036200c2fb856b0362012c18a917517aa4124870904d0f621fe48c881a1033e40ec14782cd074e13b43de867908aa19ec312862b0b3209ac0f790f105223c928bac5f7062a110482487b1084a131483983a3224d45ce0c3865e900706c40258315209245fc375904d0f621fe484481a1033e0b344018f39038a43b46a748038362012c18a9049209a06840cf82cd22fe42243fc87b10dd6200c7af81c521da35da401c31522fe42240d88315100615dc824904d0ff21d4c1d1875b24363252401c1b100960c548248563209a1fe43a983a30eb646c4640401b80362edc40190bd89da42f2876c1b100960ecc00a806300c23d2489583950b3604fc15983f502de05ac87850bd8bee1c22610c4b10845137e26a84df0ac12ede2fb831520921fe482681b1009606840cf81c3051e16ec2de85990cf613b433c401b82be2edc2c6838b0cca006c18a81b1209241343fc8753076634ba5fec37106952f961b2833697c70d9c1a54bb782be16341c5866500363d7a5d5c80b22fd200e18a8802958310fc89348039f023cfc9108fd28f7b17dc213463b8462186a2e0c4170f92417c851832a8b67005c0098c1888bf42f4196442d87be10ae3ce8346882b012c1f0c31523fd0f5e10d8214875f2b041ca43418022308211fc5bf0af107960088c1e82fb1bdc3ab41738cbe161a0afc17302fa057c11f8665082a0d040e781e500960c548709049101e4644826819f034606ac0da81b30b661afc3158247049a08f414b90f916da48a20f2c455228a1ef20b9c15f082a05f411f83410c760eac5d98bb7039e1154230845908be3b440f28ed721ee0dc40b98c648683012c18a8edb075643842b190490e0e41b48268397098a0ebc775834107ae46ac0cf43d7838607346d7804d20aa021c722812106b7093c0644341875641b41cb879108aa104c87b834f065508fe0af817d082a012c18a866503624384824917f232241343fc9089033e068487681cf0396071411f859d054e0d043158247047a057414b815721f200645fe92288683057c18a856320da012c82481b1209a067c0e7879102fa105422a846122e645147de423f8362012c0af8315209241340cf81cf02fa105491b415f82fa105402583150cca057c75b8ba717563aac1d5908321c2158c82483e107ae464483690ab209a1fe41ad83971c6a131c2328417085610bc3f387ef107621641a085bf0c56189411f86448683166c2cb81b30d05057e0be841500960c540d8815f0ac64124836904d0ff2067c915833b87560ecc694415f83621634025831517ca057c5f18f3f0ad60eac2168341033e0cec8bf434180320eac3ab874f0f2241b4844880b06620cb41a08394885b00641d581b10096068440187570e9e1e44836908910160cc41968341872e055c2cd842b085a0fc43b184c917cd0cee16680192112417c405815b02ae0cb42cd82a104da07ac1fe90f082fb10540be833b068217048ba863b0f79486610081de8f7b073c025831521c2158c81e906d072a0f7433a87bca2eb17040e7846108ca45d43dec04b062a158c824906d209a0e541cb81a307ca131414787bd1b49483618a85bf21c2203c2d9517588c22ef45dc845f08b2073c19083a303ca3b9c3ad8c6702e7012c18a90e12092438c81e904d02e2067c0d9817283cb0c5487090490fe6203c82687f903c92cee36b819e8f4f0d9c19c463d86c20d2a2e0c5c1039e012c18a90e10ac64124407919120da41340d1828f0c760e541cb83e5098a16cc2df862b049e47bc72086d91b5518ee0e7804b062a4124826819f0ac642ac870880f0b2649ac2da45c188aa073c025831521c2158c824903d101e41b4826819f035606cc874845f08b216cc35f85bf0b82164c5e28b3b072d)))) (q (q (ReplayFast.packedGroup 6 0x4d6e1d6832ca6b309f412c5357899642ca9aac4090bd14d4e7c683551ef90f4e2888560879f0f4c2ab83cea6a348346a0534f86aa0cb29a6c28101614d2e14280b0a69314bc35a5347895e02c29a2c4b123c94d0e1e685aaa683142c1e6533f85c2034429a8138a67b081415b830ca677011c0035339853a041a99bc147029202ba99ac4090bc541c618a90708c63091494743d58c620f52993c591264d4cce2598660a66312bc20e8492a65f12142fa842282ff1d34912824102fd1dfe16582650efd4cb6283805f0b2a4cae8d291b70d094ca613885ff0c814c9e0fa85c8a64b14cc17186330d694c8e1e1839ca643083c051439582ea15ec1ca8162a2e312348a24597836a165c8b89286a63f1304331531d8b9e161430885a8a6370b9c98cc5cf0b754c5e285851108494c5621e9313816602bc1419102a623173c2d5530f9cd210bc731530d89de0e82884c0510ace4422985c04121a5204640885b6a6131d9c10b5307803245a41975305836a4a1a981c96d12c6164449c530189da042297fc06b00d2057a97ec85925f71c848d452f9a34a13ec97bc6dd0e3d4bd613b84ad0c864bce2e592f1903e20fa977c17502c1106e18a85632156106c8a252ed8b9647040474215848a0852975c6d703414ba614a904ea447013491152e7891a096a972c29524394b8e0b790e2a5c3114c05847058e0a0d7296fc2750c894b7600c832ca5b720ec3f352d9885e0cba96bd08d25ab41f410a4b4d80962d32969c3150ac54b460238076a59f1fe42cd417d82fa01e2966c44308454b2e0289108a5930e8c1d752c783aa057a5a5c3df16954b1614a907e8e370acc02b871aa58704fc157805f0e354b06370854a8837115420d52bf8bea15a25d5cbab0b394af63f6917ea577091c83752b980320cc295bc6dd0e554ad60b781608e9f417c3a7426180320982822c04b208908ee025823aa5671074278415f8096057a3acc75902c10e56867880882bf057c1ca52b1a0be0cba957d0c3068d4ab61a98b4aa5571e741a1516186a64582954c41d08a54a9e0eb8160a54b073c0b0423b8476068a951c8510f094a863da91c109f508ee11d8756a197073c865529f8996106a94ec62710664232831c31520c54a6e0258394a37f01048df529980a20e8221ac295008610d294bc42f252b0cc43c883110ac54a4e3928126a52343843f9857aa51f43440b14797872a1e5c3d7528d839e411236fc6df05ed4a2e0258398a513115489752878086067a942c1af0ffe1cec8955283809e4422940c27f0cc149fe100809ea4fb027c04e820b007549ee1b18338a4f316fc5d5859aa4ef0f940ea8730a4eb47dc1a15273869e1622398c04b062a412482687b1240a1cc2938c2df04fa096a937c087010249b610080a2a4d70f741ca5213a4260852934c34f21ed498e153868310a21dfa92ec465082d0f5e11b83d68e631cc40cf5259885213142125255a1aa0682925c06d011d49261278162a48f11542148422a48b0c7c8a94419863e106291bc2bd03fa0c323d4c7a905ed2f2e18a8bcaa4630fac87385caa45b43540cf46078c72181a915c4050bd541968328750a44f123c06a520d87660eac69e51c3829215640a3855d08a602ba8bec2090bcd442e4198742a0b7059c11b8162a0ab039c01b435b88ca0d6a5dbc46106892cee1ac91c28d9716ec10780828b2f06d403042a5882e0d3c22a90f682bf2cec3db401b80360c5482492050f6241340af859700961b2c0cf81b5054a1cc61ca85930b690a961ee8d1482bf057c2cb801b062a41242b190e10f621e448c88731176e41cc26282a5241a41543de8455090618ac12782471c6d41567558eb324c60d2a152c31520921ec402587f9039e0a9281dc01318c12ede398801b062a438481e815f0b2e0eac75581cf20ba19d471c473180360c54870903d0b2e1b2c90691ef1d6605941238ec68d97006c18a90490ff21ec42cb804b039e1cc4152c2a52455057e2cb815f1d62165c0af801b039e012c365819f036a34622cbc01b0b2e012c18a90490f6206c43fc904d033e48ac1d583b3039e34a22cbd03b0036165c18a90490f621fe42b1879d0362012c8268bb7033d2f7e2208422976f012c0d8922b0766073c69583dd073213143de84552485165e81d801b00960c5482487b103621fe4826819f24560e8c0e7917f211247bc5db91b9088217dc212842317c60cd426a846f16ba0d842cb4bb797be2eda81dc04b00360c5482487b103621fe4826819f24560ecc0e7815f1a5d2fd61bd8338979b0eac1984bcba146117a3bbd07d0d991d4e82d81568b2f137c2b0847b0f79116e33c82e323d910662fb856887b70b0434e43d584fe197a1a8c36906950d362fb842284c345f4196417987be05e212ec735209a068211ec1a12216085a0ecc26105f609720bcc7770685006e025903b02f2420c0ec83df07aa48b42fb831520921ec41d58397098a148c2b1879d0ff2413400d8419035606cc1a88247049e08f4126834d098a0eac02587bd08aa0d141a983db20aa38da1edcb8717061dcc87884f90b2d0766916903b062a41243d8804b02f20eac1cb84c503b2006c1a882471d810d4687091910f7a1154315434d86a2116c1a24179803648b40bc8edb062a412482687f9244e344a0bcd03b003607640bc8eeb17962f3418a90e12322) (q (ReplayFast.packedGroup 6 0x439495a47cf86261f3aa36c01728d7010ca305469806a1f5c01d5165a2ca216aa33c3130ac5513e0c0874d10495126111944ea12308548489448a20344041a15465839a4552a31c7eb0af5518618991fea8bf05b4a2ed16b02b1515e00c9456a8b71d5c5ee479987ce1e62a2cc6f300f1515e02391fea8ab091410c544982de515290bd21728914986000846306264982a2ac24502c54276262909ca8a70d4c63654519d8e05d475447c9885e1f22130c037006a0d3c0b38260a89f1ce40ad520984460c44904484d8ece2132a26c35506854b3e967878ea8970804186544988c60d1a3e7c7cf1f21511e2318344a88b15342aa8490a5bb1ce4851c79121464b72a21c16f02da30f28c7c311231d51061d58c3ea87f0af40dd543d846a0afc057543b850612d48815439856a08d2a1bc283015d4c1e0ad859d0ff21cd295cc355260d45b68b692b8a86b0c448ff4b4786fa00e2591c36b006d2c8614a8d9c95db0cfc6c84aeb968e2c8405d8aea95b32b6459180b915d92b6605f80bd15b150ce1ee8e00a8630b9409c542f8292051c056542d8402028296ac15925aa1cdaa15c2e70d6d50662579418a85312d401d47c98446006420b86d30f92422482f815b0b2a4ae2a13c2890cc550961b5834a88ef11849fc436d86da11dc87b54238a1214441cf54218972196aa0fc24f02c6442c907541d8872108aa0dc3a126ba0e72a0cc4b50161499693283a0a7eb0cbc8bb8344a4d30c442b18791283249a2971c35327e913a627483a082af05bc00c831125c61ffc8ff873b032a055aa0cc45527f1505e1b890f6a4d349a41974391872242ca10ac2230429503e00c940ea82b4fdc3ff54138096504600c91fea81f0c44a06c04b23fd502e1a9918ea813132c84f5407852a500aa02c16f06a64c1aa01c1b12162422aa00d34507414ffe88180f3096a43da9fec42f27f14fee84f9295098a0e8c1cf417f84ce05fa948c96b252105e60248178a46b050491a53f9862e2f8222fc31108bd2f9e35f8be6a1df050c8774e6b828639aa8a4c14122914dfe024937e82fb011c0be45978086165a961c50525852ba60a08ae895bf1af456f53d985964f629e7c143279d4b6e0a092daa7670fc49d9529580324a523bfc2a10efd1c0635e87009063050441853e983f64fa29ebc1ef27ad490600a9240a7ef0c4c00351bf801e46fa996c2b1265920a635d8828a7c318449f053d1895a4f429e3c401278d4e062839380831f114419c418d831e0c1c0c6443786ee10da9bac4ad26e94cc629693308fe3141c3f85151851245429c5c04f27154e8617493a0a6e70ba49b9537186264dc298fc28b263d0f5625983d4a6431034990536385ba4d8a8f3c51b23cd4fd621793f3976e430e23090c2a7e3131422a8426a7df173c2c353ed87ce075c83753eb85fa0c1c12c53e9880202348e093c6a7cf0bf40dc53e588d20d129f1c4a90ada190a9f0c2c1050a1a642aa8662a7bf143434c53dd83fa07729edc1ef0b954f6615082650da94f5e2d885caa7ab37cc70c83dd1bfd4f4e29786b6a7a309dc32153cf854607cc91253cd8a0e1a1a877c1fb080243ba9e5c4f90cfd2f9e2008be70f691b4e11186d3082d4f268c19242a78f07ec2e453c5a36e4692735c1fb080239aa582c0551609042e0a2814702154bde97b8090a787435494353c189f2199c26853bf8c8e16129dec6470b0d4aee23092baa58f0f94963514984ee12b48a441158e42045297dd2fb05ed4eee8e88644a7731c5407047dda4521dbc128446b8fce1f7423552db8d7a09dc25692db0c8548fe36e86d4a46b02e4134923f02552f5e1ee8339224e0d3c1d18bd72469452e285914a994f0c5c1888ca6a48306bc0ab4fcf862e0c447e74bdd808e490257ac13f028604f454a802f15e9030612280c096c70c4c1a9912e96b72f745b1816f16b52f760b6817b17b94ede0ea85b4a76b005400c83baa767127c293854aa76300ec050444b840e028a222c44508961582845c1b1211606829d7c1a1216342c40ad53ad858a07f40dc417d82fa068a9d5c5ef0d1219e29d4c50b07a14e9e3f98732a69f004c9a747cd8ec21f3410b90b304364e9621480b2a74706f44be53a18a6e1ad29cfc42f245d204e18e8812886f10dc19c539d890245129cdc517224d4e6628b8694a13f0c5c84f539786ca16229cac1b722554b9e184814505fe052406992e701a94e4e0a58149006d2da601f938b00862da29c8c463048a42729c7c34f02ce162a9c6d0c706854e2e0a581450101422e000908b042d46f60a2814923794e26323861896f7012c0218b7aa70f19f45d5538581c24e0e38891a2a7030acc34146ff90761bfa958c2cd05ed1dde3bb82188f2b4ac43ca4b69808e2da20e0c21b016906f60de830303814dfe1ef91f8a6fb00ec01a84b1081615829bdc1fb0802172a8d0c2e50a6e16e435c449984ee12b407191a1011d125624c854f09294de6258848ea6ef01a416a812aa6eb09dc32053738a6e04e29b8c311062a3ee2857c417215e0cba9b7c2e30a6618cc35c51dd858247729b6c04f07394dae9aa85e9081a00e29b4c4b30cb53e4623184169b9f373c7c883e507ce3e227c8cf9b07be3e429b3c50d0d354d962ff8e6e9b9f37646e783dd1ba14d8e29786770d694d8617186b4a6bf080c2f5535d869645149a2c52d2689) (ReplayFast.packedGroup 6 0x64c45e41979176064c46040c7918e23240064075823601d409e8141116a22c48a08075027a050406380fb15aa050c54388b5116204ec56d819315ae1eac13d946f15ba1f5c89f915c81f70b0c0dc40c7828604f40a08075150e081c1008ad515ae064c56d813d028201d445a88b1228101d613e80e7032e01d408d892b06be04ec13e87ab005e029c08e813d22722c6c4898921080e021c04f4075814a04f40a18aa1018e2aac0538aa70c0621dc43a80e7023603ec8a08075153a08140dc40fb8a860bcc1788143027a2a6c07d8a9d16da053488a868681f709f437a40c781ce046c13e8143027a03ec0638a9d0deb06e40cbc2fd04b1031e0a1813d01f621dc43a914100eb050c053813d154e0294550887710ea039c0a082371546064c0cb8a9f105e2a6c0a68b97124a44fc0268aa9170601d437a90dd018e11542098421178103ee053811b023a09f409d813d005e24ac1af87ab122a03ec4898b1a922b04ec13e802f01de039c49084070ac224540878b0d85ae096248ac4e727be13940c78b1e922704f407d805106722ca458f8b1c8f570b7ca25435f805e00b4053811d0a92151c17a82f3027a007448a803f00a201346038913161a2c4458b8b190ae22c9c1af87ab0ef61d344118181251a1d8a593c32106462c4c58fc40707992c7658e8323163d133e20984ce922b04f448a8925058624ae10381b8924b050c09e887510ee0032490c13d005e0cd4594892112560c8c4918925001924ae49589290019248648f892100192c6e593819316352ca65bb81af17652c7e5958193163d2c7658e819316512db60d881b516d9445642a9115045d24564888915001945be8b78644982714641e84c07881a548a5d2cc07174a118c609553d85c25322a9dc2c3061a0814103803495d709f4575519984fa4662956c3132559203640f81cf101954e616a8128a26f09e489b5537862e434a575c4b523312b6656c8aeaaa6b0dcc2c455338a1214bc2b04759802205b43ac8158807b02640c2837d007954c67ab8f37077234b2a97c80f0b6d54b624a84932a5712c41a5483d8bfe20f2a94c40d0bd1549e3118e48aa4b039c06a5523841e027aa90c5f10849547e25e865aaa3b17bc30e8617097a0a14330540b80320c44a0551db8b9e16ac2d382c523b5546e2f8843f084549d61ab9274aa331424257852d0ac1545e88b8588aa0b541419c5515946a4e8c2c88a2e872f01141d68396aa2710242d355118b16543e2c2820d03115436224861aaa170a7416d8108aa1303343168492aa0f12cc299862d0696123aa82d127268a1092857c42f215d540e14082850b1545a64e189c7067e272a1e9c339066e12bc1e9432da2d20cb2a80c1070a6204327afc1cd03aa3d7aa7fc9b312e616444dd54fd83624392a7dd4fb24c253ec00c80171a2a01445b7941aa9f70c4483f54f988524fe291ac2d3246943d629590f4a43f012490f54f78626434a8acc31722b12f9e0a18be69cd71afc73550ef8d7e43baa7ac31324e953ce18e85f2822f1aec08b53d787e64f5aa46c051291953c6028930ca9df07346d754ed850608d2a75c4e5074106fe10282c5037d0dc61b8858a865f013c19753898bda4e229e4c3112791530ea619272a9d31a242d654e7848e4102a72c5cf0b0951ee34485a8a4e7414c81e834324e605828b2d16501c142be00c90aea0ff091487091ff20fe40f40cc81648f2b0d4c3ca947aa9c7073c0b085710b6946068c080e4a9c30c442b1879d08c20c9e1a2832727f1537e30685a8a9bb12bc31a406f8e16433c03754db841a179aa6cc461082d535e09b8080a9ab17b43238616a9a717b4a4fd07d1096085ca4f8668a18b0f7486254bd8622427ca5e9068a9a31a242d354cf8a661ac28f6c2fd23d953362058388a997173c2c4484d909a19aa939c16724e5532613d825aa98f0ba435c54c5807600dc105818aa98716f42da5099a1a24262a60d4a5275552fe344861ca97b0ca48ff540d8622004ca0654bb808633b28fec31123f952e62568830a96f07540d14b4d875a06bc5a65481848a5202152c42f0549520614a9480a96b132c14a823aa9671f6c23654b1839e413a86ac295008e4352a57d1470c81166612282491ec1036611b80d886b7202c2cc406f86b619d40378006a95b0a5463b54ab8092011467254a9889e1872a53c42f0691529616e86b8a947187430b8285266552863db9072a93f19ec10d861ca4070914901549982de5262934c42f24d1435686a90d8a93b0a3c10c51f1848a47c2a4dc0171a311dde1228776a2f7190c8bd835ca74f06c40cf423fa74e08faa4cd0d1254d0e4618894350ac600043c890ab07220cc2a4bc2fd037552568509040a92701248ff5491890e4512a47d1b70fe15236277839ea917010c6a0545b808e434ca2d52cfa59e0cc2a44c0192869521e34191b7234d48b60ea922c8b830c4485f434986921702a42c47506de43daa00c1dd0b754e2e16f81dc865f4e2ca0042a5854a0cbaa41c245213152060e79092a8af0c44a2b5401a6da0d2ca0091448ea705bc3a9521f87be487c79e547f852a068a8ced3d1233a038aa3ec197042d51ee1a99446a3ef0c4c8fb9446a2c30c4c8b054798032005c68b547780325182a3ac1b5034151ce00a8043035e4162a38c04323fd51be1a7803aa56b05bc92050e582de))) (q (ReplayFast.packedGroup 6 0x2c4c578805715392a5e0d78bb484bb010c0d7825d24811cd6028839c85ff2b1c18282ff053a042c5b484c515322a1455a87350eee2a5c5f48bef075a41ea54bc921156a042c2628a97180230445ca83ad2676528254bcab50296051c14a8a97171e2e441d68b43160a2afa54bc29516d2434c3ab81a303862a5a3bbc017002a2ed239acab516d22dd45bc8b7f0e6a00645b74735852a01043bb8b728ddb07344b94085835e067a030c429255d01060308b6b00c250bc10d804117021bb45d08b99008a052c0a28015035e056c39a904d033e070c04246ed80c201045c0804f00c22da4a17821b0dda2e62020caa9154e01040308aad17360c4485f83a3075a2a7c0288ba0955b50bc10d806115de2e8c18b947317312aa6030801517312a9e2149336953f01841d6839d17412a660a2814700a22bd408446ed802a05140a38107051e06bc9d7415582de05522a9c165218e0d12185c31301b343440b040618aa62dd403080d9028a051c5544261835e05b4832819a81b32a9c5bd806102160a3c579831515f203645aa8b85001e06bc92a40d986160c2457c818905fe07745798261154e2dec490806102160a3c0a581490dda2ea45ac80d9039a022c5dd8aad1516009c55d836515711bb60a58145028e06bc0d087570dda2a645ae81cd15622c3c57f805725fd2a660d7814b028a022c54f91bf153a01cc54c4af984c20c240a5830b02924e4c01a837b03152bce1308aa71242052c18582ff17222efc0d7801503ba2f640e68a9f21ca2d7c607837b2725098655389210abe156418582ff079a07741308a9706160c240c485590abe0f344908b55170a2e245c88b8f035e05b41d68b3284c32a9c5798b8517222e3c0d783ad04c12bce553830b05fe07742ac855f079a248454b40d987be073486c80d90ea12b8659a8aad00462b8255dc16d02ea2f1a553c061028a051c02881089543003c9854a9f811606bc5584a97829605140a38a9715762a7c59e805516012a7e034806d165d244e55390d88f5b00640ac4061898a154c0a2814915ea2fbc0308a8517162bcc06a406195ea2a842a98bef1242154c5d78309060a2dd400a81af00c20e8c1d98bf30b5a1a24489406196d213142a9814b028a41cc3d687b70dd21b5c030819f03862a7c5b484c520e61edc36b819f028a2e2c97f806d16292bd627584ef158d2bce22a8553237a487c5f54a85809a2a1210ec3130439154e0a2855302920c2406982ff01aa121412d4aef828e052422080ae95bb0f0c19b455386120c142a9891295b701dc87d816095af10bc95c4ad5a2b2434c2628765293a042a569c4ad159f09dc3208ac9a7722102562c3dd0f2d154e564833d0aa605140a480d3046e2b241898acf17b62b145b08bc3002205b45b4928e959f05140a480d301aa115411b85ed159e2b46004800b0ad115762b788008aa715742a981450292489a567c145028e041c084828f21392b265648147029202bca178429043605140a480d301aa08dc22a909a959754dc39c4ac9a5ce3012563c145028e0c1417f8aa1053a01440834ac5828a052406980d5046e11542468bdb180a052c0a48035006e059c1a78746956b0c4418a8bf6954707348714a97829605145518ab5152e017c54e807315612a5e0a58145028e2a5c0398a94956b05140a3805900d6015c5784aa39532015c5514a998296051c55a805f15312b0e026808095572aac5a480bb16492aae05e80b916592aa60268108872b18e41ca4aa7a07e410206cc1450292414c81e834702ca115406c4aa3828a051c581806915f12a862a983050ab20bfc14e84f102152a7e026807e950b05140a3830505fe4c0499c492587be0d0a490c30b060a06e248ac21302c9244e11a942e91c307340b048df809641e494d48c9839e0f740af42618296052413048c1888e11342b048bb8972476245ac35327e922be33093330972108a402c7fb100921de25a84bb08451f5e22180b28f57449c1c0477b8416028a382cdbd1b8a0f746dd4549895e144c2b0435d8c6a1ad2170c6710d69097e33893a0845b0994109822c827712a401285730e0a023a067c38d09ee1e143f084d080eb04ec03a407b867e0d7203ac075019e01ea0f1c33f07d5033e09f813d11be23848a9407b80f601d409f8143027a007409d8a9515ea00b46038aef15fa2be42b88143027a04fc54a85490a8e0b8c06793d70ec62bcc2d7820103c5033e171827d10461dec1ae833f15f6033c319825e82771eac03d4101980e00e203dc07500f604fc0a0813d15864cfc56888ad02862a14457800d02022b14103809f0fae101c56790f715962b3419f80510206300c1c68ad28203050409f8075115a22bc09e8ac300f600340a18a850276102c04f8201020104ee0a0813f00ea22b4457813d158601ec006803b227a0406563819302022b2203dc13f028201d409e8ac302862a1403d88ad115e003203ac07505c222ec09d812d04b104ee45a887700ea050409d830305724e2c07a82f2827701d445d88b510ee0b840a0813b01ee0c3407a80c7032e08040ff8034917722d443b8075060e09eca3480f7006a01f403d814105e7031c0cbc19705e6003245ac87700ea0b8409d82c32a760c1c0dc487780ea1eae17086f584fa032c12c454383021d34421435f863a0c642d485ad0a3210141e642f39172) (q (ReplayFast.packedGroup 6 0x3b22594c71d166a21340da8b2913e121363e4811d02b6147426d85950436056c3e4811d074a16b428e84c5166a449c5a48b5511e2017c6a3884d042d2d5659584d916292d265a18d8700be23c25a1cb2b035e3c7259ec009020d2cd615a871d16670b7414e47a38b2a20a238ec7c902b6047426d851c89af04740ad80af050608d415a85670f92135c26d867889af056c0578283046a0ad400484d70f46043226bc15b015e0a0c11a82b50012135c285810c89af056c0578283046a0ad43e484d70e3a2cd40da8b2996662ca259aca010b2a27c2599c1b1165f0a546884b298362349238ec4d7074a1f242d68b2902b602bc1418235053e0c0c10d855709e625f44c889830b1e262c2f5856b00b6469438e883b165e0c8c4bd8b1b0afa24e44c684a70bfa4b7a597cd570cfa356a02dc97d00ae0ee41d9805b10fe027c9b68fcd1ef2501c76944d7874a1f242d68b2902b602bc1418235056a0c0c2ab84d712fa260c4bc8b2b00ae21fc051802f12f60c8c596cfd9052a3dfa26bc3a50f9216b40ad851d165202bc1418235056a0a7c18182f90aaa135c4f889f500be360c6a98d471a662c9c217865f1aea4cbc12c8d0b048a275a26bc5571656015402f8891146a027c051802f0d76159c502813f09e600248d48723020e135c096834b144e51149d98a2a9657361c14a8d4696532ca40ad87c9074a239448188fb0a161e8c2d688f7160a135c26c8b151b06354c2178d749653056c0578283046a0ad400484c502192c9e50089ff0bfa27d23e4c15b0582146c3e4943704691f2628680090a361f2408482db02192c9647188ef02ba23a258ec8fb064623da3e4c50d0d160b0428d87c8963700cc0c44b1980aa015c4be4b1780324c1a588c57119991b6e2d88cf4876b0ed40de46938b1a06f21d2c2bd037a24ac0dc858d05fa079c18381fd041208d42fd86930b4e146428583a50db620a453946db857a24ac0de858d03720bf40f381fd04120c1c11a85fb0d26169c28c850b074a04fc0ad80af0ace4c5c30b85550a9a13cc004882914b6229c53d84010d7e0424304950914d118262908413093a1b6c3f343a59206242c43988e9120e182420093cb10ae207c2e485b111f1056e2888513076e0e940ad8b1703790ed658885a6874b0e942c681bd07690e962898511074a16b458bc5a7057a2c4610481b8961f0a7406347c980120a7408647378a461c061f780ce8c131994333829d11e10e9628a81bd0c120e9447246098a120edc28a85130012508c27981bd074a26441598b10876f155c2a688c082b70e94288897d0a1226243e480092846144c28885ad076a0e944be8b130a2a239402d8509131210a410d84f31eae3e647e383b702b61ce439b90ab20fa1fec227901d087a02a410a9009117218243808521082d0ed628a83a511ca144c4c882b30d7614244c4851112fa0024a11821b0aae153422788c1087a02a445c8b0f10a60ed468b485393121f261c68980876b35bc6a68d691a821f241da84a310a52c3e2b383b90766016c7bc8ed31f92500c33e828f0cf23f321d2c0090a2a14442848513284610a410d85570a9a13cc22788c1087a02a41d281b5001206c468c8d11062e043442fc28f21010e962d6800904362c3c42f890311ee22b458a8d6d1a66354c6ba8d1d1a8e012c1d280190992132c8f887011b0e04344848299050a08d258ac1af16273b641d68ef6961f16b41578b0f1622017c51681af1e063bdc265948f23512c4610d80091ada34cc6a98d1d1a8e469418a804b003247c43908d0b10b20424097810d0fe20ad4332829c961f0abc09f8a3514e6237402f8d6d16fa354c6ba8d1d1b06351c8d283a509921b4c87984a30f092c16485859511ed2c0e6418cd3048e325a580c56b00ea2d6c5d3817516ad2bfe13a856f0c852bf60f792b095f712e405a4af983f6023a57bc44100812bd609680d495e7042415c829c95e3135c2b04aef8096010c6964ae7848a059486f80c895ab40741118ef6959b33446368223192d2b1e1b98336957f42dc0d04abb895e123a55cc4cb20e12ad68418f02832f065c063880113fd065e5598197032620044c64ab3917a20044db4ab187be4aba020c041084528165018a050ad12ab615a830c80830104a8243d380820f4a460c04111811526020854895530104a994aa780825462552c041226d2a7e020953a953b0104a0d44458082111254cc04126b92a5e020937c952b01049a24a9180824cf2542c041246d248602091de89bf010426f429b80820a6a3c4c04123c91dde02087888ac301042b0430d80820c322afc3c3224d156692793f888bf013c1d04309809a04d493743058bee107a0a4c3190be5051e443815d110101061848305008205240a380ad015e114411a40419532010217fc35308bd052e18883a3217d0106020855f0ab20f320a2c1cd20ce2f72085c31723fd010617f948d12422a545fb8b79152e05140228be9156a0bfc020814b02162ffc3bb94e917f60ecc5488ab3017202ec97f8ad5171e2a145fc410b952a2fa417f8147029202b42fd821b238613b4085828f04792a5e54b8a95952a006400b8b6e952b0bfca46831116f647fa0a2c14515392a460a38149159a052c0a48ae700aa2a420a2c14b028a051c54a8af700aa2a9254ac14b028a051c02f805915292a760a58145028e) (ReplayFast.packedGroup 6 0x2cc08a84d709b2016c08c80092846144428489c5139a14741d28b6c822b046426b84d9022a144428485ad0d0e0e9615b83a48d0f2d7408ac4d900b604644e981150aaa159c30e885f13921a1c10281b909920be4180818b0fa2169c4e291510b02173c4e889c303be17f419189971e82073c7ed47d18a161472343c05b023227242b384d709b218744e981150aaa16a44ba9151035e27442fe811689930814155c2b70371046626c805b0ace52a408c84d900b6155c2a68009055602cca118511118209bc1118ad51fae360c0d783ad27450aae02d815b0b4d09be6a381af14024e8a08cc4d709b20454106826f0d0e0a1c58d818903162884016856b0afe229c54083ff095209c445382ab09e61324322883921e604648e78a3513221f162d181bc89931af445382ab09e60024111860114b6508c2888509146a29cc02b8d4110ba10f42648d428d0f016c056426f822a083402d826f0ad62032137c115041a016c4068115041a135c26c805b0afe16043e28a1d16be1a1c42a88590e2209bc0ad8a3084df1c84155855709e6469402b88a30ef6007401688db04de0392343c2ab09e600243e887f10d0e29643328223284614442848337146229c433389ff16d60adc2d68a0116d12d7e26b82ab09b204542ab84f3093e12942558a6514b2236c5538511050e29c45188189005a228c02b87e50fe21a1c3328667044627fc5b48b59856e2daa3f2c05727891f1615584f30fca1f1442c84a9095a129c39088cb14160a1c2888189140600b408c888c89af045402d84f311da135c26c890b16b215ac2bf8581121223cc25487c496b3045426b805b041a20360c5828701591f1613887e50bfe45ba26bc115001213643e285a70b52142c10284d703711f1602d88ed09b2242c1568907022a13cc00480b32846144428488f7101a240c1fc82f906060c040c4818b0eb615ac3e2881b10a21a143438667044623c450082b716d11f162e287c50b5e077c474480d80b623b426c890b055a241c08a84f3015a02cc22782870a12240c4068b6b11e2199c7d98223206d203647b83f91216159c33286790d0a0b7442b8a91061a23940ff81af11d22034699411580b6045428980b28b430b142d085c7841206ea26cc51309b1045602d8009022a1364a1185110a122d7c5ac89d311da25044e289cd056604fc0b4816b02de2d842e38b6b056e16b45b6c975035e35b41c689c68b8f016c4e986bb09e6199434282dd10ae216c40f92250396265c0ef85af0b72171c4e74b6180b623b418183a5874a2daa5accb5f09b214242888009284604542798b5902d205ac0b7814d018216b44c888e512fa262435d82ad027e2d841818b6b0cca1a1442c885b0e4248948d281cb00ae25cc100887e96c30ab435d855709e60b745b085af16da262c2dc8973130207340e5852307de0e3491287c707d12db62d782ad0b8e206c4288687044626041c68f9896c3179c0ef898b12e60fe40e791c696b325b447182ad16b22d845b482b716d619949954b6b8012542a5b4c5ad1a8d2d860d780c112712d7e26c8b5d8a1214725acc22316692cb62918aa187de0e341f4485f8792449a3e4c1fd03bd135e15b810c874b016c4e289d30cca0a6499683b512e904560048115074a135c1da82b709b21d76284810c89b3016c05944d780b6056a1d2c05b074a06bc4ba89910446180c79789830a2216b21d2c05b1a6616b40adc5110165045608a805b1ede113c059411580b6002405985110a1216b408680c1856e0ed202dc5670436056c1d287c909ae17ec30b8285023a016c98b811509b2452c14782b505ba0c3405780c110be06c43ae85a9079217741068b35165a34bc5508d26965b05b40b78fcf1a8a309c07391f31a111d7642f81150362030408e800900b6142c26b84d922961f242b3810902b6185c057828f0bf6086c6998d47042e1d748448b2d166a1eb46a983390b062d56019818c965b05b40b78c29165a35ea59ac96d1052238a596c0e717ea4dcc22f83ce964b25b42c8896290bf030402d8567262e346442f80c11a21217e18b821b00b6135c26c885f229503060ad811d0ace1f2426b8617050a016c26c914b056a02bc28582dd061a0a3c08a9317074a086c2a681b5035e03047588ea915430c5c84040c18012042409080dd164a3b247818317042e1d7c3b28707154203047214aa1825a039c6d68aa118dd2c962fd85a90ba6083c101820d298218bc59280551052229a426c5d30b751476004810c89b3002408e805b0a161364086411580b6142c08e84d70bf61f241d289910a3a045238ed1b72701136600484d88a3b0e943e48991023a239415984d70bf613cc33292fd27010456004811512f2136615a950a822b262447286672702045442c405b823a1f241d2815b0436155c893851d0b5a2cd438e897d132223944bc884d00ae21fc26d84d90b1e262c107805a89b3136c59683ad16aa13647cc4b55852a13648104a019efe0eb47cc484d874a1f2438e8991023a23941598b3512f2056c4be85ad0a3a449c26b85fb09e621343329486909b0acc2798b2b09b2469439088590d060a549a8471d966a0e943e485ad023a056c28e91270e3a242c51a8a0100be213426c8b4983622ca668983ab1a2d213626d8b2a8e3b2cd41d287c90b5a21344f8871d16522cac5a18295035e))))) (q (q (q (ReplayFast.packedGroup 6 0x25d44e29169139e009c2c98cb697870d2c2b38bc70cf203dc5e14bc7869603e45e1c09b17062aac0328b8512f6288448f82a903e21aec91a4bbb918a22dc4658bbb01452efe5d48baf17352eee46e840d080e236446685a70b1e15c48188faf048e3d8a5dac141138e270c1f884ab139a274c35d80cf13892e8e14e8ba3137e25044e089c3004e2e645cd8bb302de091c6694bb3852a32325d1cba31286251c4a28213175e323c6488353192d2ebe9a9835706b23dda5d4cc631d820d5c7634ba3974625e44eb89ef029a009c6318ba798ea091c6304ba397462e54013821312f60534a284ba3973205344bb8ba184262e6e63c816f192d2e66a568c62972f24f40a68972972b250c01389d8972300448724b8f8a6a123a5c5c943017a25625c4c981067e26125c2cb89067e253c5c28980971325644c28b85804e05346244aab892a2e0c5c08aaa97072e0c4f180b912592e0e05d80bd12352e067398e8106b23142555c4951556251c5088b7d1c7605b46284b7f91e623fc19f88f896f7195432b8289051600d401d840b16f62dfc228838096ff016c01d803508161584299914496fb394472f84611ca92dee145934a96f322dc0ae88bc907309ec41c4b77841a016c25a82870ac217540c54b758d7e07e49144b6f8c0209c432047d1901a04d4299880d00960c54004808710421f44004880d010e070c5b7804b048a48741478b738a5e043a5b7c80d00960c547668b6f0d2635225b7c00903862db629b808696d700240874b69821e2d8600482d915e52036299880c965309144cc480d901a45146fd81cd1dde012c18a86931ac920362998b6103c2159c40683df147a14bc2138a3f1652132c2318b690d4a3a9a594cb2916d304c44294b299f5607645948e98901b159c4068e1309c2109a406cddb101a14c442981d91b36091423189e2901b36cc5b08b69147e297c19f8463142a20346cd4b6983c2132c3528e3296c3159c5b081cd039e376c71585370d4a14cc29788531c66109c6cd82951c26132c9c84b618ace268c1ef83dd1c561a94299852f1c66109c4d784cb1c252d7e18a90e120a650541c7834290bf159c42f4b5d8ace50725acc0eb0ac12ca612289dc963712bc8d54afd8cde169a42fc4b71841217613c80b0901b0c540259411069e2034098928910a520361ee83df00960cf4208831500b64de4429812d1c5637ac42e856108120dd42dd880d188921761bc8c4500225052429c0d501b609f441cc2e304b5208606a927101b520360e1830a8fa33924004808703861a4c68647879c92105400a8d0c8ebb159c211852d08491d3e23d8560861705b4008830a8d2706bc00a93c28d0f007401180211386250428ec58303190fee1fd8503011a1a1442886fc8a2b07340e793e88a1300740b6818d128113665408a5b0c02274a26bc403080a161221ec18d097e0a1ca8743b781ae296452788d313c202f4a9343a58706087c1d28c6518ce0d4c1a443a5843e05d47558359069328742b78a16843f258c4b4856d128d056e01b88db119622dc2b98c6d004a21ba08cc56702321e1c30c41198b16229c5408a2112da00942b98c6c822b291419f8a1c81830aec14e405b8012045402d85110a26508c0ad80c10b5a087c08c8a351322017c68e83a51651087e02d85130a22056c06085ad00121454a11811511ee23945828d1d089a2c4a08cc11900b6144c288815b018216b40049423085204542ab854d0086087c77b8315118210f45898ed91e06005ca0a83491dd1087e02d844d02b60304004805b2846144408a81b512fa0ee41d98ed28233016c08a8119089e348208cc1150012016c288815b0182144c2d68d1d28460e9459493a30356345c0258d111a1e0a3c08c821f1042072c120921c874b113402d40c180b6144c28880c082b7002426b805b80b604740594119876e047402d80b30a12145428e805b0a2a23b4288850913a604641d285ac8233016c28a88ed0a22271408a81bd12ea165402f8d1c822b016c08a858d023206c40de89748233016c0ad811889af14543ae4119822a06c408c82230b1a016c2b38009037a4e8c1db89910b1e262c26b84d9224e187434983b90d0e3f22349c05b001235bc343c39f0a1e02ca26cc58d27460024a1184d90772113c6b744d98b1a06f428a88e50012508c2ab84d9163221fc10793210bd61d6c2278fc889b335bc2288d4c89af04542c681bd03624e8c08c83b70446016c08f83ab09ae142442944d78ace449c30e8d56876f016c26b411980b60edc08c84d78a26146c05943b7822a016c0d8869312e9056e28c815a823f16340db83b32745046608a805b00120464059811f0a32143c1da9127073e0edc9068f79077235021dbc1b112f9046608c86650a1214542888009284604542ab854d089e230421e83b70cfa06c44c88b5902190ede7c18f9d1f520eac2658a2c82330024a118119076e113c7ce43b7876e142421481150ace113c7c18fb70362135a08cc227044a04540d885090a2a144400494230852155c2a684f30ace230421e81191f5a3e547bd84d78cf2012c00c828f03421d3c5e641198362159c18b81191f4219e4147948b20ed046618b81b1009604647928f87251a006c7c0869f1f09046602581b100320eac5e692cf11ee1e3c35f813f2352413439081a115fa067a08ac11d00b6) (ReplayFast.packedGroup 6 0x35bc5888009081610240418ddb03aa21ac6cf8dc710ce421a6edc8bd00422202435c1d50b62367c6e3886b210d35be7b2817b1d6d334e17d855119a53426036870498bb23145ca80210816221a610cb7902ba009c010899d081622023d0c551076205dc13f828b060e0bec3d080d71842077c6028c5d19a7193c35c4c5d97ee1c3c29d8245039e2662610c28b04fe1e8406b817717ee0a14058855b07620c0417d8c210cb62b34387853b0d3e05bc122829d1732275a610c55b0aa205dc02d828905f6193c2ea86b52a6a45d422947a18516156c2a8817704fe0bec316865b0f421ae25fcc5d50b752fde63c87dd9912088c63043b182ee0a2413f828b05f62fdc3ee865b17f215441d84c0598e2334c64d47dd8fba0a14144894102ee09fc14584b3097a00ec6024bf78ca20a2402d800905160c0417d8c5d184200ec2058bf70ac133667488e3d0446399a610c7dd050a0a244a0817704fe0a2c6104cd38446336262ec2890fba0a144a0817704fe0a2c01a8c218c5a3012608c879006a253c45b89430012034c48780810172303e0358c2e980b22dc06b8b8b17ff3124626822318b91f76144828b116e0504142894104fe250c131830105f62fe44a78bff0c42193c607840b0806102443c894b12c607ec35f862d12b22e2c2518c05128a084c16582a10fb9303e45b894f0282250c1a589470956008c43c840d080e258c4a583370d7e2ebc1098945180b0a7433287370cee25725ffc28905162fe42a88bcd04fe05dc17d865b07631ae41d885510f430d442ea85bb092e1e8489943b18ad6253c2a883ed116e050417d89590a4e128c35c85af0baa16ec4b18bd522661afc205840300ca21e44a581fb26f62064411882b0e061fbc1f483b101192fe65e682850512250414588b704fe250c0bb805b0ace15845fc8bff228a035c4ac8b8b175214bc2138b7d1807091c600ce6508c239a25ffcbcd00b62fee299856097f32f3418082fb00b615840048bf78d4214bc29b915a979b0a1445d4ba99ce239241118ea496f721e432ac023128d192e4a5896310f224e42d580590b2630a229fc14d037225da29ec249048a322a29dcc57189205bc625453982f6395a24ac16d175108be63a8c61170a091c4ec417796f6192c32a85fb0ace0a24142827f0516098c17d84950a3e14e429d8177045e25044a785270a4625644ae86b526c619bc33289450c3a25b415093310d0602dc8b2422f8cae016c24a851f0ac2150429f85390c9617ec2b3828504fe098c17d822f137e271c29385231396273435a93630cde19944e0861d13a60b2c153841d0d06123c42d834b244a102c0fb8884845f0bec131828b04fe0a1414485fb0caa192c5bd849502ee195c02d851f0ac22fdc117870f13ba084c4f980ad01fe03dc51f8525124d08be32a8b7b04fe0a2432584950cae016c28f856105f6098c14582850bf605dc5fb870f0a7a14ec0048301060e148c117840b08062fbc1ce81f701ca1c4c0dc86dd011e01941f1806d22662e5c634422f892a149c13f82890caa192c32b805b0a3e158417d826305160a142fd8b7b02ee0c04183822f016211445e6422f8cae016c24a851f0ac2101c206834b05f6098c145827f050a0a242fd86550c962dec0bb853d06020c1c058860f0886169c24781bb045e28425fbc02700422c445f5852317de102c5ca8a1504264d8c4f74bef910e2274109936311152fae503840b11252ea60ba82471e252c46a28816d02f63cb20bbc5410a7e14e428f8009118a230c45b88cf0a46235c35a93630cde199406388dd04260b2c150870f0d06514442d8177244912561458301060e12545888bea974f00944654b1185161254588886f17de233414488b7050a230c13f88c516f6192c32a86570ace05345fb861d221a0d2c4658025174e2ea25fbc28b050a2fca5f7c28b051222dc14288c317de2fce30780b097df21bc180830711ba2fa45f5c1b911712fa61d181a5029a01642ca85ad1a39125624a8b7b0c96195432b8567050a09fc14582fb016202b422184510c1e0e241c18551228a54b406980f901ee19e435a4bdb93ca273410989f897b305bc6344bbb871a4f0224ac18f09292e8e647835319212e6e0b78c7b06a631f25c2cc6728a63192387cb9b18c512561a5814116222dec32586550cae17ec144828504fe0a2c1318301060e0bec05880ad0886183c5e6870f17862e144ec89c3140e288444686bb07ea07dc5d089ef01ee06e4069849517752e865d08228970b016c2b0834b170a159c0dc8ba3176b139c33c4b85815a0d2c02d829d29e203dc07f866503720f340698aab176a12545c18b848e1f05044a18941129e251c4b6887909560fc435d82ad0046039438787110ed61f9c11684f9128a03fc4ae4bcd8162110c1a585fb07da154424780d703722eea5e3c94f128e0cfc4ac4bc38042009c4464bbb86962eec5e389c322d22f0a5e3c34b045e27644bd8a11111a053405e8021189108be255802701ca1c3c3b58bc317120534154822e9787009c6338c7d02de2ba25ddc34b17852c465bd864b0caa195c144828504fe0a2c180830705f602c4056844308a2183ca66834b1776028c2a8840d080e123c2d380d703762c445e1c941128e2e2c5c28b8096230d2c2d381bb17462f1c5e189db13b225dc4f38b950b262c425e3c34b1386)) (q (ReplayFast.packedGroup 6 0x3dce00b8045217d3dbe2f892cc9ebf0acc9e64ea7827e141c95187f08b0308342c093549d2315f488c4e5786ee0ce2719c2710c89377e307866299a707ec2b690f08c9b19342b04c9f86060be435b86910bcd303e3298560980b0b3c0944bff80d207b40474bd5817209a40714b6f894e2dba5e6c13d07ea01ac5e6446b882614842354bcd8a561f8a5e1c28b0982440a16dc2db02712eb620185608897101c2254ba789820a2c32f41e38a4e078a5b6c62d24cd0b8616e82e095f3100457c4b5f95b246547744ad9836206bc6b0484b8a4202ec0924803a3ae1d3605d80e28e9746b434146d19ebe36fa334c4cb20d1196683e90a91096085c85986030cd1194633381a0847f05ec11f91b88c9f0c4c8c18bb68763012c6ef427f8446272a0d1c1a3028e2fdc56c8c4a834723144df8b8317fd05de46188d9119615c4566413797862e9c43740e58a7a1c3a063c3b100b609fc14580c7175a039409b81a30e1e05dc2b08651096614f406b853a82ef2eb407283b103461c3c09b80c702ee0a1413f828b0a9e1d2c343853b069609145fb8c7d118645a405c85351231068e07280c702ee016c144828b006a00ec25e951f0ac20c1c32c809e8303068c4319046826f03945d680c702ee016c144828504fe0a2c18382fb137e277409b8bf7007612f4a8f85610c9e279c35581df133216c47b98eb704463cc209bc28b04fe277414280e5175a031c1d8817700b60a241318301060e0bec09b803b097a547c2b0864f13ce1aac0ef8999030205bc32c85b129dd196618382fb0d56077c0048b6c8c9f0c1c35585e8826f09fc4ee8285137e03945d680c7076205dc02d828b159a05bc05888bb0ac21a1c1a589d918ce2e1419f84412a0e278a072c0c705120a2c18380e5026e15f429fc03b014504de09b828b04fe031c02d86590ac21d2c3278bad02ee0a1429f86d1028f051c4018c5e8da30c1c06380e5051609fc142817707622eb432c864f0a7e028402d85610ad6098c18089dd030201f45af453f97aa016c2b0856706f614cc5e6418383f207c44c54181937e279c4cc81f927ae20943a6853f030504de2b58bad076205dc144828504fe0a2c131830705f604dc4df89dd17ee00ec2be89e703f20fcc0c086d1103a172c9eb85af03be266209bc0e5018e016c32c85610c9e2eb40bb8289050a09fc1458307026e00ec1bd853318092f6e00483a1147e2f6c6e74bcd8a5e2f32602c05b0ac230142708c0e85e700241794c0f80b64b82602c05b0ace2f3621392e08e97034c29a80d6826f028463c853d189604dc06940e5818e016c32c85610c9e2eb41d8817700120a24142827f051600d40728c7917ee26fc435853d2266535c62540e5818e016c32c8561001238cc07241478a7a093c64f40e5876209fc899814704fe0ec48998bef05160a245bc8035018e016c32c85610ad62eb40bb828504c60c041838bcd0afa03944df899900da310c6188223186903960fb886b02ba267425580e50e261d2c0dc8b9703052f365f785bb179a26cc0ae89e697df27740ae89a2979b2f344df89990b6230125e6c15d0a6614dc06b8b83181e245a5bccb7911892eb606383b102ee016c144827f051600745e68561175a2fbc46288cf10de009446586870afa2364721913316f2334a721c0091c6714dc0404cd3a26616ec6ed85b100da37125f7c0c700b62f342b08bad003a0ec40bb827f05162f0c343864f0a66008444385670012451406b8899017a14bc29b842701022df4899815d1bb52eb618380c7003a028409a8b5f80120c0418382fb010e077c3528b0f8a5e456a433c5b903bd1e868c9812a8d0f196ca488386818f0ec4142828b0f42031c4618687004e221420589c28f430a2c14481710ab60ec40bb805b00120a143d089c710ce0d2c4e18b0f081a101c4e78589073a0cdc4e28571195232d465f832322d20e344e492a913992c3e1458285051205c43d08867138609fc4df83ed07620c1c17d888510d607dc89981df00ca16bc047870310461d8c2dc89ce90cf0a2c142828902e21e84461827f137e156c1f683b102ee102c2048885139e07dc43588670ad6196c31680d7139602f429d486b910a271c0048997010605740368c3290cf0c1c17d913303be01942d792ec82e300d4205803a818f0fb41d88009051209fc145826318ba219c2d7886b038644cc587834f0816100c2048081073a334c2b5864f06a20dcc9b880c702da05c45af90511dfa091c7614b5f84260b2c1508bad1d863afc76090f100262d7c51740c780120e749b880c704263aa4794814d2089031e004839d018e00845f5888b11222fbc0828f29071a2272063c009073a233c06388cd020a097c71988d697df00241ce8beb111622445f7825f1c670e342d3953099a7102c145827f05120ec462e855b02ee002418082fb0cb62c4434f8213053a222c01080c6961f219c145827f05120ec462e855b02ee0c0417d8c210cb62c441098b0e984317542c44b0f9842009c58789ee984300240638b0f8d3e0a72435c867051609fc14483b118ba156c0bb800906020bec5fc85bb0cb62c4420684090d3e084c5e18b0e90cf0a2c13f8289076231740bb830705f6077c6108cd31622084c6b7886710d638ac45e88cb0b62009446c840d10dd38ae0138bc3133a10342d88a1690d7233c0138a0690cf) (q (ReplayFast.packedGroup 6 0x40634494e90b5210148f6831d063204048a583cc82030404a7491ed063e0ba429b86890b5217bc30b840506362a2c18c9231050a16342fd8665056a19dc18685dd0ba608341078381298e19242b080f709e6045c455890511fa239c48688f508261294158874a915720a45128a4d132a25c445583f5120300948324117930e29ac44d8117120104062f786890c2e16a48f6831b063e2a2c918810101b6035426082e30c5e4a0496685cf0d712a2e259862d23d50d7e285852d0ac1040691885ef0d12185c14294e90b5247b4080835f080a0c7418c934086bf002c9d582b505ba021c040820106190406a7486890b5210142f7861715160404a6a85cf0ca65304285856082031a242f7861724620a1454985ef0d12185ca7485a9080a47b418d8319070204041af4a938d124a3c2d44381897a0e021afc6890bde185c5e191ed0d120d7c0574a8ba9d21a242d484050bde185c91882852556177427393ab0d522ab2543c465049e278a413c82715262a1c0398a8a822f015408b51eda9d21a242d484050bde185c91882850ad2016c8f693ab05ba0ad418685dd0ba64aac2b0864929814aae2a792aaa3db17bc2b4805b23d920367b0880d201d47b62f794e90d1216a4202861724620a1429785610ca619248f686a70ba608cc18651eda3da17a296fce891d260f7c6cd52cf87e23a9a966c28505c61a8412d52c9804e4afe5478ca902de31ea564d3d1095a2b2295ec4e10ac10bfe00b82fea573338c0da8daca56f18bc9b052b1a3060754a978750a5531e4485582a4a54b17d421352059c9e432600b8cfe85bf07fc16f81dea07f4a9481f91769703545c330468b8d121a2c1e84b51808e4e9a3a0c3e7254e075c3a092050b692d0626590c896170c7c95f46e98dd2417c031833102224e92584c2b1055a0a9c5a04b0787fe1e12306c33f00d637ea286c33f1701122e245850d09fe1404584450d89162c1c2838b50891713f4281850516150a2630888bb0a1a0aec30683190c220c7c18d838105123e1495492b1256e00e405892871786122c05980f701b6095c14e52b78a1a0aec95892b70cc20bec14e52b7841e54a435592a8a5634aac954c60d0632158428d831f1f0a18440594f858c1e144c229450da55214342b0860d00163e1429b810e9f0b1834954850d0ac23e14955c6a10d4a198418385e88a1b1834005850d0a360432144c20d05114aa630888baa2b70c6418d866d24951836306861185821842306c60d018e016c45d86611bbe15848ad80b2a527282c6088982a2b70b1c00486a10a5e14dc356915a982305349254b7b81ba2dec608528f841a062a925ca8f170a0d641aa8ee6983307ac010924a951f319476b81751d552a3660c8c2702de306a544c14302822a345448a8f029a2f145ab835721ee2ee2572c4a509562b92944c60f28414a1e260828b0cc10a26144818aa4e33aac75983531d593d9e6d1816d186d2bee75c8c8902f63d9a336c65d1ade321a32ec16d02de333a306c65d0be6183232ec60d27c215a42f6931f0cba0c041638afb0cc5197698f93e10d32144c28d80b48cb735b40d88d168c1b196c32e860d0ad1196e18085690c1a196c2aa866d0d3119ce33993668c230a1430882348e3b1c748d3526f896212cca7252638aa2156c2485069808a41a292ac4050ac1493e1e483c70ac12ce62b5863902de196c0c68b38a46f0ef42b052318bde52fa884d10915ed10fe21f9520a45f013c274522788f610ec2b05213a57a48ba832c1f320c948362f88af6a3e7449c19c840307a147c620580808857158c1f3842aa3cb039c06951df880e49f23cdc6c50e0e030a1a3c4610f360d1c95786012425032690780c90e171c2c41a51d9898a487a2d9c0190b652d2e0018b4aa38700048e0c295047946fe20385aaa37b0f7c02492c9224d46e63ce906d02f101de02980768eeb0a84109877f0eea0a5a602c08d256e30128dbc269017a0382552c1f30a0e419238dc2b515490fbe35d83ef0e3546b625e865ea34b12e4a6e519f995e329400d8caaa32b0be418181dca30b0ee40da859ca307011ca5b46578bde18ee32b84490c7544d61118015035e44d2898c1ff226206228bbc1cf250d45be13c825b05f208d2402c20b0135181e31c8607100a15ea8b5c34b228a0d8c2448560a2cb031c12a8634a2bb467c8bb934ea2b30df401b5151807600d42058380a28350f4058513f82de091c8b587aca27b0ee40db9306a26f042416d810ca22b040ca924395848e0e52886c303060e08d287dc0e7015e02c408d80f5046a09e4069432d86aa05b419650e787ba4aac96950e582de1eb2815d02b04463c1286fd0df1d26120c7f550df8902121473e50c7888646aa85fc059230942de25a80aea14f0254040509d8ffa0b3c29480bb21374a4c3865079819604e283bc20d04f60c32833c2c7016541968e7805525ed414635d82cf24c5094e133815d04a5411e1ff8bfe83c70fc40f145438ade150c57f50458fee00942b8944e85c314cc1705037850e06223d0d3d700e60b543d0503187e648c21f5c3f30b624f5c87383ea9fb70b4c295812a9fb3008c13484ab01c53f3e17386b49f6f10ec8934fb38b4e4eb42d54fa9a14e4e5c144926721d13e1e25885609f0b0c7c18e8f838a5e13c27c0c6bf0d7629fa7bfd37b23822be27bbd0531e79) (ReplayFast.packedGroup 6 0x86ca7c861c84ff38d472e943904fd105e16985670cee109c3388a69051e091c71a8e5514763974111908513961d94a1c90ab018e105c2fe8a649477159c33b84271caa38d452f85250ce229a427c828f001219942fd8a2504360ab430e86830852213c20b914507421c943e58e511ca63ddc0954a25842e1d943b090ab209a105c84584290202396250dc9ff032626da509c1b913091db62fd860f0c26029c53489cb11fe0994156876d2701283e07580d49413002404349fd8fa23a4a3c3c7871d2527a600480a7020d277e1118640937b029c08449b5832624424d8c1ff031126b624e84f50d7e11aa4d4c49d094a28424cfc8bb0ac126561918252930f16940de497182da37124b3c92d124e247c3c1c49f067e0fc4a5987828b2b164c2ca8a7a92b7256c4d0496192c6285c4c58c11139d256e49e899712e622045f489ba92af220403589a292a7388467a83b91bcd243622980b2894b129424f8a4e8a0b140c282890a920b0ee45a48a8d1203009443f48fb8ce22daa441c66f0ce2043a42aca3512fa2a9447b47fd8d7e1af453b4285a24e094c58e850507ee0c8c4c18901112d094e925825302f605b479d42538ede32a208bcb37155e008c57141018bde1a2430b9231050a040415e811704a51dbe5cd8b8487e70ffc20083f5169d0e0629994a485eb07e42e642d980d63f6a129c5ef04a615a434485a70bde185c1c0865304a6535448692310202445c17a856b057a0a142c685fb001224142c484030ac2147c5da82d9263224ac041888307e6292453d88a713da26ec036843382ba16c46e243f38cca1dbc42b881f07e6224c3da8a4087e719943b78857103e215438887fd086607e41f94433920e298444f8a53027e0fd421947fd814a0a6c07b81e707e62364530893104e61ff21f9c3f30b991dbe9e5876f1ebe294407f88fa921b17bc02d856885eb17bc34486170702194c12982f50ad2241634485a700b6162447ec40317f50bd61c0856b04a617bc344858d0bf619942b4894f12b225b44aa896307e6149c219876f05ea215c40f85cc91eb04f40a18a9a9107116c16bc2d704b50b6616c8a8487031a242d392310bde185c14283810cc25474a788882832308140c848eb85d2021a473cc33187a05bc61848ab8a4e4b3a441c18f0e95140609b853a870348c42f786890c2e0a1408085a70c9214041c082bd0d460c3243ec1fb110514061df83c50a010e062f786890c2e19242d3838107920f1c280c6a10ac1136e6198c8707ce31f21c0c10103fa1a7c10382050bde1a2430b86490b4e094c918858d0bf619941c08679229614bc316862f079a1e242b490f707da0024041803909b6140453089ab142228f444c89590b6215c40368e188a030024041887d01ae029459a88a11052296c52489bb114e29ec24e85010a4e239a450c90716fe23cc47488f90b6215c47fc487d97864dcc458891f124e2e0c28644db8012048409e88a1020e036c29480a510fa223c2198a390a1a282a219c49d09b50e0608081fd0d3e081c10285ef0d12185c2d38253070210cc2b4805b079a46ac201950711430484004807f14c226ac5088a3d113225642d885710fb301a470c443387021a242d382530bde1a2430b858d0bf615a402d83cd2356100c21988290c5a24b407b88fe88671a24a838a6887030404103820503fa17bc34486170c92094c918858d0bf6199422a86770d4218bc2b4805b228a15841c083ed007222842198a5b149226ec4538a7314f6127429384f511cd10ce41488ab093a13fc3b7885510ae1f6440f8433082629b450a87f712b922ae49480f711f522860048455024204f4294810901b6029443e86bb111e228416981270e4e21449e5876f14a122864f289e1112b13d4304488f824211545c180bf118921f65108a4913da02fc286476f89fe19fa26dc6bb09fe136a3a5c5550ab60f321c0c3810806544a26dc78510a219fa166c143093e2c1a129c319063a48c408082bd0bde1a2430b8285022e169c16684db222e094c9f394d5079a153498c86b889b70b9c54242538bde1a2430b9231050a040415e81170b4e0b3418d8319063e2a2c18e85fb079a1554129869f0cc1094e18d8319070224ac01c8f8111560c6c18c838100161634332844b010621f41298a3b12a6290c27f87f724b619fa129c3f106320c742c6866527ce094c1e689ad0a32127c2938ea711d5094e1f8831900160c742c68665061a0f340f384f30a9a136c28c867f0d72223c89b884f0c4218bc4f48967016e1dbc1688252859b1a242f7861724620a1408082bd022e17ec2d38403080e156c1f68f81063e0af4142858d2a0e1d2c3bb8a85061a162401c85bb03ce198431788ab10fa0b344ef89a512a62254521888384ce057482242cd8cca0b3433b88a1111e26b44d489b111ea220a450ca571142298c53788f589fe050c304488f8b6217248ad881b12c221449e5487d9426283c504899f111e286c293849d11e90b36166895b12ce255c49f887d093e149c47ac4ff11cf16c473542cd86320c6c925915b16b60b344d689a9110626d424f852709fe15c45f342cd8b6227f44f48a5714c60a9c166826709fe48949d948ab944a29fc52689bd12e216c48ad474b850a1a8c5c041178d1217bc104829b061a19e435386a90d46136c08b855b0bb6198208bcc0f0bd1)))) (q (q (ReplayFast.packedGroup 6 0x1884350869f0ac2077c29c913b0b1514e624d85e90e5a074c89d803a83a71dc433681d30a7608860b6853883a72d6c3fe886703d6073c0e988bb017624cc48c89310ade3cb4110914891771ff446188db11b215bc57f8f2d108608849124867922e02ec45e47718e8e216c05d8933122e1dc4498485b91b6236445e87718ade3c3c0e78eb28e8f14ec71a81751c811cb648788b7017622dc4b48ac92276087a10bc2e300b6096412d80d50d422d62091c05b0246036c06a82e304fa096c3508217141e158210bc12301b60b8c06a827d04b61a7c10b892d05c6096c310862f14ca1c9c4d582d507da1af409e80090e8e0c340c4829f12b209d429286d5244a1b7442187610ee2298439693e30ef247c45084771aa524d5444c8a11004a2ffa3b0c58b0812161a3a3c9ab0e8e1d844ac87710ef217842c347798eca07340ea8d6e8ecb1d940ba817b1b3d1dc6004809700fd1db60e681d51ec91d966d5816d1b811d8618189ab125a002483b820b040a0634530889900fe261426b8069145616ac2c9805919e51d1e18189ab228a08dc49680090ec2059c83b820b031a226403f858500d20d3c619874718711d864d59145125a00244ac872d0bc2177c99a8405142228f404383370ede01cc61e472d92b2299453085870ade333c0e78c828e4f002433fc1e103be0804040427f84fe1c9c6db427f839a0754798425180121d9210bd5250245071633f81de824724b402d8567001207144fb825102461a84351869f04b2278c31a8217017223542608bc30ac209fc004872d1e621d840ef89ab03aa36dc3b2c09500fd1d867988009013219fc03f89ab03aa36da396c92d01722354004872d03be26ac0ae81cd039e25648e48dd88e5b002404c867f135601fc0e68727839e376233fc099001207840ff91f10071085e12881230d4609644f1869f125a07144fb82cf042e38dc7268e6d039e26ac0ef87c903fe0804101898512b2226453081b1035a099c0b790ee842f07144fb85670246094435182590c6a278c10989cb0c2229a433c91450d3e24b40048665042e08e4083813d057e08d418680ab0bf6079c52784ff20a1085e2628e511cb645d42778e55218a394a091c251038a27dc496813d001219940ec89e3042e29945b5866f14d219fc09182131396041c27782bf014a08d446a80ab0bf609a452781010f0e13fc0de824720a226140d38e34824719940e2821714ca2dac337867f13ee29a41539145125a399426282cf0cca0a5c27787791cce1cb490f81228cff27dc53482a703b2278c4968567017223545d385fb0cfe1db4527861d09fe029434192fd11fd19fe49681d913c602e446a89f7001209fe10989cb014a041a10bc251038a002413f82170cde043a10bc63703b2278c4fb856714d219fc4e58619042617fc10b467f8c6e0024268427f8c6e09440e2800916d619bc33f84d114d218dc2b3827f139519fe0ec89e313ee002410989cb09a3041c20bc567057e461c11a4251925a07144fb82cf027a0bec183830104c6031c532825111aa105c4e5827905022e0c4ac852509a20a8c509452583d607e44d5886714c1134625686bd2709105e12888d5018e299435e830705f624b40e289f7059e0a8420b81d904f6188434f895903be26ac0f591490ad615bc2b98a6126aa284220bc21b04a223540638a65038a27dc2b389e31706084c5b5866f14d209fe30c936484a3031c53281c513ee159c13e828313c618d44e5821316d619bc53486190bfe39bc10bcf33049e3ed20e2c67114d2071413f82511706235420b80c70506085a20bc1c50ce229a413f8251170623542fd8677001250e44e58603137a293a13fc1c5125a0b7433b8a5f0a4a19c453484f90cca09fc53280c704b2278c5c182d311aa0bb44e582ad04ca105a176c009014a042213fc1c5125a0b7433b8a5f0a4a19c453484f90cca09fc4f18b8305a609ac46a82ed082e0ab415989cb014a23fa20bc6bb027a1a0c427885b0e4a489409481e700ca071c3b242ed8d7604f41418287139625641568683109e216c3929225025207ac0f8806513564f744c2427f8ce229a435d82dd027a07649f5825904f6188434f871b03be098c13e8959139626ac46a82ad05aa07ac8a3937484a307649f5862f0e36085e53285ff13950716496867714be19c4534821704fe278c2fd81c505a6149427c8665024e1c9c39488510fc21dc4341867f09a20bb400d825084ff24b410b89e3038a19c45348677001239bc13f89cb2872031c53281090bfa02ac527427f9cde19dc726867114d20a3c4348009043617fc53288bb018e197c1d0869f1cce39b402594b0842f19dc52f867114d213e416e813d0ace19940ec93eb04b218bc34f871b03be098c53289cb0c3226ac2ff82ad05aa1d8472e41c585a608dc33b8a5f0ce229a427c8567084e0b7409e88690cca105c13f8239038a085c4e58ba9055a1a7c3b082230c062f8471f47618d761a0c74f885b039e48944d581e703bd085e2b39439018e0a0c140863514ca23544ac8e4902de2b220e2c52514d213e414785fb038a049c10b87270ec221443f0904d0d061344158804b034107162fd8a690d7604f42b3821b055a186434180c7109e216c39292250256079c0e280650ecb0c348ca89aa84ff159c33b84270ce20a3c72f8e351caa18d4063827f144a) (q (ReplayFast.packedGroup 6 0x18840ec812b228a048c00483b707e2246c10b832d08c2277424a8081010e101c2068fb316be06f44bb44959b2207340358999110e0b9c1b7c20103b90cb60ec8e7f0a3e246c00491f108160cb46ca421790ca246c09591450246002454384691dca3e2c2368fbb042e0cdc8f8840b1be20cb6443806b13b9085e1de83c71fc2006c7f8412b8246159c10b80db02560dbc87b832d098221dc25d863506720edc24a83f110ca137c54384691dca3eec2368f8a89bf159c43b83b707e2276425d83390982137c73f8e7706aa03bc62a44df93c2159c23084131ce62794217866f0c2e3a1a24ac567098218d443b90f7076e12ec19c84df1ce23a2473c851f01de10f40a3858b092a14ee1aa89468a3f276419f89dc89bf12ec19c856710ee137c7778ff51f7e3e4c18b94fb003209147f589d913c2012c191841320f5137e25d83390ace21dc18984631e123eac7e8846d803241fa1dbcb7d08da3d442318f60865b0dbc87b821701b6048c02d856700121584350852f0d521a9421383a10e4e021c1db8b7d065a11b623284691e8d0cb6196880c876f002402d85610d521a9439380870a5e0e842b384270d420dbc87b821701b6048c1db89fd0fa220342318fea876f159c02d85610a5e109c1b790f7042e036c09183f112360edc4ee43f1848e093c60043b78012016c2b086a90d4a1c9c043852f0742159c213836f21ee085c06d81231b9e091c4ec8999076e0cfc0398a871be10dbe095821701b6048c02d8009097e137c8a285610d4214bc35486a507421c9c043836f123627744cc80730e0a0edc1f88a8708d237c21f8c7d11c0d0dbe16c80bf124e373c12282490b320cb62318f5085b32df4601878682574514236821705b20dbc2b581230a72036c196858b07e2147c250812a8a3f0fc423682d9065a085c1b781230a72036c29d851f022a394229dc46d065a085c091853901b60454732451f848e0454744412b82ce188c1358e711cbe3a243218241106e1c9456488b1119614a419f812b111e011c0e68ada87e3085c462846d13d6048c19689d905b2162c0b3856b0a72036c4ee8277067e0fc47328e3b1002088c96a801115d10ede02d851f0ac10cb6236821705b20dbc2b581230a72036c02d866509be0cb433786770a5e158424d84b71cae0dfc1db88c513d627844f689d704ee0a9c27f85fd27750ede2b3861716fa14ec0a386270c9a29641db8a5b0c4605b42ff8e8915ae39e2326c53b261e10bc1238e788c4f39bc1238ea4865b048c10b853905b20dbc06d84df00120e845be87871802091c19689e48a773a641238e68865b2df402d89dd0a3e158425b8e5706fe27840588413043638fc7468e7f1cee31541c680190659147e4ee891b00121aa435287271332021c03984c7839e3662236c21705b20dbc2b581230a72036c02d8567001218dc063846d228a158428f852f0d521a9421383a116fa27f460082471236189c4ee89e5106a231486784c713b23a444f387a10cfe2662263c13d048e0fc424f833f173e39fc73e9041098e4b04425446d818e12e4329914086df016c2b386a10c9a18d216cc123042e016c2b382d9018e0dbc35085610c9246948a0436f818e14e406d8567223222bc33090f709722df419c94c5031a08841b78947175e31321b7c18d0442250c45b8947028e091c55583551cf10b6609182170a72036c2b3863506de0b640c68943121e25a445b82d30942188c1358c5f1cbe3924236870d01c111b629487250fb604ac2368047039a0c2a16cc567042e18d4091853901b60b6429d90f722ea2df216cc01d06de159c10b8635024614e406d87470ee239c416c90f7007600dc744820b0316098c140874d0946038c38a884110061cb44f589df137d200e49989df12311d36465833f119d1cb629484a30e590b662b382170c6a036c09185390ee23a74738836f0e8e007426f91451d323a2422b845d05b2250c48788b704721cb6401874c85b3117422b834f003a00c4396823905b224cc45880e30e2a210432085fb044622ec48c42d98472117422b892d0af6236c45188070e9a1e7438683430e4a0b62496c2390482200c3a6886f111e1ca441d86410bf6088c46188bb850244340c5488f825601ac46748038482426a396c91b118a27ac396827710051dc600e836f042e048c29c80db0ee2137c8a28c01048e246c46289eb128614a425182770e9a00c48eb872c89bf1ef442f84de8ee3085c1b78747024614e406d90f7007600dc105818b05021dc473284611cd21ef45ae84de8ee30024123891b118a27ac4ec89bf044620042b689e72a5216e44cc808713ba01cc5764747803a159c31a81230a72036c7248e371c82091c48d88c513d6250c29484a304ee1d3431c870d1c8e1c94396820b0062062c87b82812336186471f866f0f791cb648d8009110e4ddc4cc82e703fe02040ee436f8ace085c31a81230a72036c0048167044200d401d853b06de392471b8e41048e27ac2b789e7041e4dac2dc8999010e07346c4436f82ce036c29c82210076159c31a816f1d3a1d1c1b7885f0e5a3a023a3c22102ce159c8a291511d022bdc396c4611d2d14ee10b80db0246016c29d91450ac22df429787bc8a770dbc42f8b7c844314ec11087468a73223c5c188b0842f048c02d82e3042e0c1c13180c704f609e413e80d503b2) (ReplayFast.packedGroup 6 0x227a2a1cc4b18a2150c629465396f2209c6c5464d9cb639140b68c5a8c1b0784487887912c6253c49e85b100d636622bfc5890a0214a22a5c009080a10342048727073a13fc5e182f10a5204dc6258c5118a6316c2a1c3dd17dd14a65bd88b685e3031c17844ff881a031c0e991d3251d09c60ad862f0d3e1a8c0638111025645140918539178600740e2825104e200cc01682eb05e315fc94742eb85d6245c48f88751262249c2d8833f00da37da175c0bf1332279c4ec888700d2411c37d882b13ba16c40f1427184a200741f682eb03a607ac05f899913ce09c44ec849f0ae2277403d917927ad09c6004840b0806221c4ee839d00d216c47bf870502de36ba0f5c0091236245c0ae81eb0816100c43a8927073a34220f5c931123e16242b8876d1b81074e20684090071056e088821702564514091856704e20bc40f586a30d3e18d40f0825904f6098c13c827d0ec2219c0b8815b0176128c48781d3081a1024493813710ea247c16ac33f00da30e20adc1710ec222dc46d84a103a610142068409119e0cdc09b815b11960cfc5cd8cb483d70bc41388111042e04ac8a2855b0246076429c81eb050e440c00e8033005a0b5405f89d9110e18344ee42d589be246c499891f04d60b542c289310ada14a47b442d587da4a3c493856b067e45ea0f5c1d90ec20bac27f801d05aa246c499826b0942152c48b815d03d6150c7b489310ae6102448f454b84d60b9c0f081dd0b72079c498856f0a8614a61228fb085ab00743b080bf13d6128429482d513320b9c0f081dd0b5e16e410089dd13ce221c2b7806b1efd0b5613a801d0aa2070c0f582d5053e152c35c82fd26d6279c2b78543039a38722a5c6a7061a17642dd42d583d60b5413a86bd027a0fb436a92250dba210c5ff8aff110e10344f34529860e0c0414191330a5113fe0ec82eb0ec2156c881830706020a0c89984ff017e14a64cc89bf037225dc0a68ebb039a36ca27fc91b122e03940ae8ebb02f63da2178c271022204ac8a2855b0aa2048c00491f114120b9c176869f03b616e40ec80810b0a14e404a84072206063419b8fb3060206ec17584ff017e247c49382f1122113fe4ee89d912ee0bc619f8ad924950bae4a180bf121d09c6088821702561544004827123e2282417382ed0d3e16e40408585012a3a74110818d043d09c60888217025609c417381e103ba1a7c0ff82011c92397c6cd87611d3a05bc487894f00d621e2138c2710222085c8a2812300120bac0ec8e711c923a2472f8d9b065a011c4cc899b122e26dc169826b042614a4250830b132e049c0838729014a1c4407188bc85d709c4088812b0246159c351863504b209ec131827d0ec205c4110890f116e42744a242718222085c095856705ba0bac13882f1136e0cb431a825904f609f43b0896902e20882196ce5f039a366a178c2eb04e2002433b83a10222085c8a281e10d3e4b7c52242eb8256002433b83a105ba044410b91450aa247c450482ed0d3e0bac0408407066d0bb62b386b903be4fac31a42eba6e2392474994131cf109c600486770742044410b827103c21a7c3c342718246128413885210256159c16e86710222085c2a883ed05d60bb4201840509ae16ec19686b909f218d49f5825904f61c6c131827d02e2074c45b821f25b50bb625086bd0a4228d449189a109f204f416a87e300e6289a175c12309421af4138812b001219dc1d0856705ba044410b84f70f0e18d412c827b04fa1d840b88221121e253c87a893c84e319dc338821702560fb40918009125e29c4539813d0a521af42508271145a140c2a587e70dc220ec99489cd0212049c092841705aa0b4c032827922662662138c1230cee24bc2948a71025600241d082dd0222085c8a28403080a101c51f82f101021c9c34f92de8223085c09583ed0246199405b80db01aa0b8c13e825b0d3e18bc08888fb05d60bb435d864d125e29c44e6813d0a52128499482710bfe210442287ef120613fc0538a508c9b0fb4004852109f2193433f84a1093a137c32991f108161c640f088a30e4a4ddc4db467f827a13e429086bb0a961f9c23587231076194c99489c9014e23b415991a88ca713e452c89d1055a029c8d489088c9b24cc48c84a1055a4ca42ff91d08c4f0094546451f8b6201b470144df8942127c50e42f1925e28fc50a8a6d05e226ba268c8a111c50bae5398a810a421af425082eb08061014393832c85d724dc51a84f70e4e292487a89ba8223036c17180d504fa096c317869f016e085c095812300121994337867713d213441758111020d134626f855b0aa20fb43c48405080e1c9c24a87fd065a193409e862709a2296428f8a448c9b24a443a84ff0286259a268c13d0c4e1344529851f1481189e505899d140e223427f82d51799134609e856d09a2269c4d1851f89fe1e0a268c13d05aa1e8451c889309fe01a43f1432d926e2a045108a4914f626ec178c56d0f410bae26f80db01aa09f41f682eb126e296c4858a81146a04f429484fd082e1af43f389d310762dba175c4df092a036c06a827d016e0fb400484d1065a0bac09e82f1126624a448c93290bfa474226fc4a1093a296224ac5290a4e249a175c6bb065a152c3f387ef0dc220ec42c82eb12664ca448c42eb824e0bac1678b270d050cb627f85031451085e310885322ea))) (q (ReplayFast.packedGroup 6 0x50c1f781f90c120164341865b071a297a304c609130907e64ed8a2f13e207e44e24609931626244be89830d7e13dc304468396be196c1ef8cf908c233ba0d4c5510222531c08a82ef0bf60ba435181a88cbf17542c381ff17f10bbe2ea855b0cbe161c0e282c983fe16ea0d4c5d50b5645d408886a90ad616bc8a283ed0cca085c32981a9059223dc43988e5160a1a82164c71d27022c6442b91e1113d06a62ea856b0b5e156c33281e705de0c3414d81c50592197c309848b0d06215c42c881f0e421b548d38b19035221fa36ac90726f621ca354c64300fa16ea351c00904be19bc08646538b5629ec4538a350ca62642350cb5f00b2193233fc22d0a8f23bc09589ec845b0b2c116821324661da22a2c5450a8e056a26fc9d3138a25d499688ec87df277452089f3138e07e635f815b85961dd208ac11105d2096c2a894c70ab60024330815b26e6035c08a8405081a10242e885d9251e0c3414d811b021a19bc0de82c90152122c0fc8a651146291451889091502137c0a182858a4e0fba0fcc039228a0fb435e867f095207e43508285112107e64ac894f1296238c0fc89388cff284426f867e8d43009414288548cff281c50188f312f607e629392c2822b0444174825b02b64dcc06b91750ab619842a894c7228a0fb433287fd03f2190c08a89e714ee227c13586230942050c2dd81dd27ba29040ff898b0a4e258c33f8a17080628bc39b92c314da03e4483467f89420cfc012857322f511a62b98f68822b190c2ad866108d216ec45181dd27ba07fc4b4867f0806287408a80390ae2009465a467f931a228c51885ab0ca701642c98b5f0c9b36142308d748c870dbc2dd44698ab6198412d84690ade15b432186230c9a080410f464d880616ec0ee93dd03fe24e42d58879129601642c98d848c87250c5aa89d888d3096c2d783ed08d2221c9bd881d107616ec25081dd232a4f740ff8977128609d457f86450bf608d44df814d1e0211847734469894209ac3118e1d1ed2190c0e6883f103e4dec2e5888103ce07720fcc7fd02224dcc06b89e314ca07e44ac820181ce06320fcc26b14c216bc1f6856f03f2172c2dd881b10a2209408882e903ba4f741008985113211a44fb860d85964f3a234c1110cca19c407b8a6911fe16443f8415b82b60444174825b0aa2531c2d7832d03160c3423391a100fa11a21f4c6dd0f86207c04683e907664f1a2a5c241247d150e2b78f691e2605b47bf4525954213dc908446980ca156c3309145022245d409694f108d2149416c89428a4b0884329803908061e1c16c811b13b6118444388ef00ae341a234ca6512b2298444c82210ade00747bf44678012020c20685ba865b0024196415b8aa20444a6382e9228a156c00480b726e6056c3308293061a0cb60ed809701050a4e088917505d2096c3328303053e0a640c5829310d2278c4fb8a6512b209ac16586bd0a4a0cb4127824924bd0cb61758f511ed215cc89742eb848a3b340b78fb0852702dc1db824b223609c412289eb13ae250c35e84a104ea0a4c0b781690c862e948a342719f26118c7d5424b816e2a1c23483f11dca3fbc0b7894282b7019408880b722ea096c2d791450ab619942b585d517f201f40ed830d038a197c2fd89210d1a03e410b83b702b60fc4234846713ce221c4ee81fb2061085e530889914d24dec47f881b10a24e020e2c5d50b0e16141be818882b745d48a280b7076e0a7c14d85d50ad616bc2ad81110cca197c2fd89210d1a03e4091840306fa169c5e181bd0592184c245815b0d06213c42b90f9103e07144f3937b110d071605e824504960a5c463415b93da02f446e41238bf60a7c2b58589031200741198123025629ec7bf88a682574e0428392fc824723c447688ef16fe084c7c94111824604ac2ad9145042e04440ad80c7038a076433082710a722f0c00e84ff06fa162401682eb05ce07aa175ca0917f20baa138ce8904e228246cd832d122e150c20689568a8716ec4d183e71d4109c62a8800905ce1ae40f58c2108060e743c341eb801207fc0c490a703b907160ad80c7022204ac8a281230d461a7c31782710a9607ac0e244c783fe077a134c5030d7e163c951868483d71c9c50481eb124e268c52086bf03de09a44498069092b131c6c5426993ba268c168813d0112082c5f58189061a127c00e802d053e233c5ea8269270507ae3938a0907da07ac128840b041606240c5830d003a00b42b5829f092a01cc4cc899d117a127c03d871717a9125648d8917126222c416881ef0b62050413490f084a31a8448b806d10e907ae0048d911b16366419f83dd039e364c4ce84030739071609591450222056c351869f0c5e09c42a581230012150c0e28251092a00e4201837d0c1a0e740f586530c9a19fc3508d8902de365a350c07300d6220233fce5307be362a326c89313462fbc0348d8a892b04440ad812b0246451434f862f04e21a8c2a5854302e2071406382170ab6159c20584070132162424a830d0cc61a3411985fb0b4e18740de80a709a204fc326865322d219fc19f8b8917de053471a467f8ace288450287a312f5194e7288e3b02de3a02326c94712c6253c4a586bf0a0a1e0a2a1cbc30a86102c2038589066e08842bfc9470a1a253a2a1c0090afe47c420181e1073a183432686530a8600846ed88930b62) (q (ReplayFast.packedGroup 6 0x4ec1808307049606e44c6424b822a031c09d8a770c9a04441748551298e19142d7822b1462092c20184d726f628741dd8763043d08ae02c859327d104ee8ba81150c9a04ec411870306421b5403286e10aa20444a638467103e031c3fe82e90c8a08ac1808307228a0fb425383a30286016c7d981b90d3a194c28187e90a4e2604520805909f51b86180830714c213ec02c8a12894f128425684a714c2235452784fb00ae016405381b911c91b5608882e90aa2531c08a830728011aa6074885d01ad0c8609d864d022a04441748551298e1914180830704960c840dc897c8643208c38188191056031c2d783ed0806135c2dd913300ca0c841dd858f12b10c86180830703ee023c01281b912f5092e40d885110461c0c40c882b0c9a04441748551298e19141158115018e0c042d7914507da159c33281a503e60c8420184d70b7644cc032808d011e015400e818d0a8616a433784270d0204b41254681942200944ac424b83b20634125858f929e078c4a345438222016c2b3869d16be2dfc27cc0f901ee19e2190c1a500b628bc2d5869d146a164415887f10d0a23dc27c80f9145904ee326811105d21544a6386450456045418083070b5e016c09d8a6126f64f1c2b6858d142206ec34e8403130a1654515413b8c9a04441748551298e1914115811506020c1c2d784a1064204ec0dc898b12fa4dec201856d12f504ee18085af07da016c0f9813b26f64f1c993856d0b1a1a7451a8403144104ee06383ed145e100c26b85bb1482285c899833f00ca04ec4b183bb850e00dc0c643218c9a045406387fd02220ba42a894c70c8a08ac18083070b5e0fb402d866507460c842a181a503e601641dd85ab10ae1a7436e8595011a4f1c6998065039a07744d9454387460c04183805b0a864f1c2c7858d03761a744c8454386020c1c4c58a6d15fa06ea1ddc3a300b6069402c85ab0d3a16549e38d1d14f606b4281868486430e8c0a1914507da016c2b38009098a148427b842707421fa43dd8681034a01642d58b5f0d3a150c2ca832107751a0602d86810b1a06ec34e86839316163c4c84681a78e06e44c5464d822a04441748551298e19141158301060e199444c864d037221fa326c0c71146227c18085af07da016c0d281f50c9a229c34e858d0b56172420188190b76224c446882b226601940f1464d8b220ac4993881b10a21a043f885ff0bfa21cc44280ab112d191620686a88457045418085510222531c8a280090456101420491a10ba2171c1ce8337010645d4292860d130a28ac51e89ab0c8301640368b4919e51836004839d0c1a25ec4c08973171201b46fd8df5003637ba306c33700120e742b38b5f0a86281419f8a268a8701645a4864c8a4b226443f8893111a097e19f8b5e845717ec08a80c704c60c0418385510222531c2d7914507da159c00485430cde1a2421383a1037608ac44c889f114621fc25081f504be15bc43c827b050e221c06b886f093302f416c425fa5e61912115c11506020c1c2a18689037619bc088825f018e1ff42fd82630aa2531c2d784990ad6161c13d828705021b542928a6113ee26144f1822b139514962508645107e210440f871526f6279c8db88d8893304541808307037600241d08567084e031c2a88111298e16bc17491450d06126413c82830502035c0b8937300ca0baa24cc6650b5e0c0418381bb0d06050c06387fd04c6126436a84a10a4a18344f389fb1316273c31182a1059607cca57460d8d06098c06386d50942050c3fe83ed03f61b843118641107e210c40f85cb278e15b438689750c1a2702386c1fb02861c344bc82a105964892386c22b0b2627c420189ee8dc3031c3fe89e512860a1c0c6803708060fbc39b89da8dab1ff44f58a7713fe263411589d08a4b14944f389fb1316273c1098623029a3b3224cc301060e06ec00483a104f609f40b8849912c6262c4e788d9029a0084386449983b202dc13e827b06020c1c0dd80c704c616bc0fd84990a4a27444ff898d054205343704525894215bc36a86448933031c18383ed12d2257445b84a10a42149424c871780ca5002292c143018e1ff42d783ed0a491b8613d827d02e2050c00483a1018e1ff413185af07da1b844b4895d116e1284290870d0a4b008c2dd894f128e44cc20180650a4a252a386cc7518d2006c63746e18dc2236c251802123011b86250856f1c661b56978937a8d07050c06387fd04c60fb45328a6113ee26140fd82a30d06272c11589e304f609f44ac817111aa15bc0a6802118d908ae15181fb0286084c9ec877f103e1dac9e381b104551a0e0638a6504c609e414089e312b20b2c2b790f08a870454063856704621862175c0d7049625a44a188b70c4602f43c3424b876e088412582eb13d6150c4f3421781ae2264443887910de02f411041a99056078a091c8730e3a229a08ac5510222531c08a82ef0bf60ba42ea86a90ad6096c2d791450cca45d40d484030b7616240ff830d053624840ee829f0d1a03e4032812d042e0edc09183f10a8d06a62a88111298e045417782e90baa06a4341830d0d1a169c0de468383fa2fe20d4d48d22ea154408894c7022a0bbc33281a901f203dc4908551298e175417785fb05d21aa412d81e7065a4dcc06b80a5014e1a0c350c887110a222c116c2a104591a0e2d5914507da) (ReplayFast.packedGroup 6 0x206440f87df099e18244e444cf89ea26a432981430a82133c44c465387de148c3f44609912e27d44f0814327b113e606382e9058e0c3430891450ab60fb4108840b080e02642c485ab066e194c053866312c213e42fd86bf0c124a4c4e44609912a104c5ad8bc0875307dc2b381150c6a0c843378427058e031c08882e9061a025c340812d0c22156c0589103075217ec3044681818e156c02d860f1bbe3e1434e8373078e103a1d4c6650ace045431a80c702220ba419082c7061a025c0fb86710c221a84096806503ce156c1f69103014e007404786fd0f720ea4304c66306fa06142c443a98cca159c08a86350642184433886a10286002433783a103ee1a7c8a283ed020206f4340833900720f3c9b881670c1207e402c8b490cb6342c6a38d331a3a354c1d4804b276a18c2340c1bd028600241d0914507da100c1ba83ef0c1207e45af805916921a0227cd127145628444ca8a4e8643044419084578ace13e21fdcff706aa3332190c567022a18d40fb869f02220c8422b81bd07f51a0e38688908bcb059c01c858909fe16545a28627112116562ca868289ff34cc68e816d18510fee3328111022a1a7c0fb85670c6a0c842f2800908ae45141ce84ff08161b54370887311ca23e44858b5f00b20ac432d83df07f51b86004839d0daa1c343708009073a1b54332932d00120e7436a86650a0a21fa386cb1900be21fa27fc6650222159c08a8635018e1a7c0fb8321228a115c32686410ab6059c2c484fe82570acc09545e588ae059c06391450ab6100c20385890cc617ec0de85250c82193435d8507270221644288721239e0b364c282cd1301115e0b380c705d245142ad858d0b4e16a420184070f92162433188a10bf620a453d88a7144227b443e89ba8643159c08a8635018e07dc08882e90ab6199419084570b4e16a42018a910bc9115e00483210cee0e842b381150c6a031c0fb869f0c42044417491450cca115c20184070a86020c9b9829b016e079c342d14507da06f43208525027e193435d85070d0a26144c0897b0a4e1e0a342cb5f00aa1a1432d464d837a1934524468580aa469c38f87210dba216404687f107be164452044578ace109c063914507da06f43298685112228bc5158a3511ee28b49d186bf0b222c642908b5f1aea115c7534685818e194c34280c70012194c1d0840f0b06253c471893912ba0e3458c865a8b07031c00485830a3a062c01981ff01ae04ea329d1450816194c253937301ae00b44024321822a07dc34f811105d2451400486650642102c201839d0b4e1b542828879098e1aa2282c5a7037a141447288f916be165402c86808a0b169c0de8b190a0a1b864c88a4916be165434045058b4e06f4282806503c24cb44c0806d12e51b562d381bd112228bc5138a3511ee4e8c2c88b1916be1a0632d83dd1b0114160de8b190a0a0acc34083fb83e616541fd46a9837a2204445819310fd1a164538873265a21fa340c98b11ca2c6497c467f90aa2242190c567022a18d406381f70c42044419084070b4e194c9b980d7016e19fc4b189591296253c4a388e30d7e149c282813f0f0519fe105802d0311194e8a28097012a06240de84a686430444004914505d2045434f81f70a86020c9b980d701ce0c8203dc49f00f50b364bd8527059919064728b7f16bd150e0ef87c903fe16a425343218ace045431a80c703ee044417491450ab60fb43328321061a079c2f2818d040a15ac32385a9221a14940a183ef0c9a2c24320854311c91936534899104be2882320c50723521c7c39086dd103e216434294ff00da4f5c046805513151796063858911c625b427fc66309170acc1424321818e0c0c14f81890b12238c4b68663050b17ec09541f7822a1a7c08882e90ace0024202840d0812095404193730bc21294186829b064218d4178811b021a19bc0fb895910f2252c4a7894711c625b424f81430a0a0a120fbc0090222103417481150d3e095404185e126e6129414d830d0ace0c8431a84ff0236043433784c5080a0a7c2048337073a199424582bd037a176c0fb432180121034174869f04aa020c2a8862f20f20c820fbc4a5228a156c2b386350cc617ec2a386a103ee27bc33f89c283ef07dc0a1802504a6492c5cd8a8d16ca32fc4358ba1169912962b391648917045434f811105d209542f08009081a020c9b99175080a102419b855b00b6122ca7485ad08a61a44354830c89171014004840d02ce045434f811105d209542f0917508120cdc8a2855b07da016c33285e50a4a1d840a180c70c8e0c3414d845302360434337848b0c1a009425288550c8226144c08991050a2392320c409228a0fb45af906516fd18362b3897b140a23cc9968a208bc300242068083080a102419b839d228a159c10485df041a178429281d3094e171c4bd8a05140e19044ce45c7804a094c9258b9b151a19b465a8ccd190632fc0db83b9119113ee2b9924b03623332253c9591272253c12f8946864310342048037080a0c340c487610bca1a442d682bd058602b212ac20303bd092e1748009060e09540ef813b81064dca08ac11105d245142a88009298e045418080c70c8a04ec20284090baa46842e885c70776020c0e9852522ea18345328a2b142225644c286810ae60164613413b82220ba42a894c7022a0c1c38b8115018e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195e18080c7022214dc17d856704f618d435c83a529ca0eec06b9373031a24ac03e80cf00b6158424d914500ca16bc140917504c6050432e83b70cae27ac4ec8977133226fc4ee86bd03c60aa40f487c70396489232bc1110a6e45141db80cf00b615841f880bd0cae3a245d491688cbb050400e828104f6031c1318a6513c6272c4c289ab0d7a0aa416881e90dbd17964f589e513b61af439b89dc8933126446a8b79076d12668a281410932299452f8a3d0bca28aa24cc141076e2fbc24c89eb13ca276c2f2c6bd0e6d129e06b85e4874b129c180811100b60e9434e8456874b033c088805b0a6e0e922f2c8b7128625645c582d885d7035c9b98065228a16bc2b386350b0e16ec03e803505d6085a2f0ca650ade29821d2c6570ac10d262c383a517360d222a1c8d91172164446e44fb818e098c4b4894111c625b410f93031079129e2538279015913e64ba88ed1282273c4e9888500aa164427f44a7822214dc8888307019e016c2b084a7015e12dc29f44a7819e016c2b08567018e18d4888912506020c1c0dd80cf00b653c41e883a9228a031c088858b094e17ac35185e48407176410185e0899f03e4056425f84be233a263c66d022a3adc0ba8f0e89470be4a4b44a19a3e06c46c043a98752150c4be42ed948a15bc520427385ca131a125c24b14ee15c450e424b8ade15cc50b420184ee2b220fbc137022a04641ee8c7d196a05bc6334119997e2f6463f411598e2197464340cf82320454100862f03ee1a7c08882e9228a1544332917501f2115c16380cf025a096417693eb04f609e413e858704e603ec12588b71172216c0a688c2849709f413d81710c5e092c044c5870112102c2038beb066e16ac522894f1302009c27d427384fa09ec0b8862f0b0e09e43fe8621228a156c1f6805b0496102c20383370372258405885ab08a6129c2fd818304be050416f80271c5628742b792f484bf2354465825f1171033e08c811108ae0b1c07c81f7022a080431787fd0d3e1884174855107da19940f0937320f202dc252830d09f2081c4c382050d061a0406788d511b621bc46b88cd0942133a067c7fd028209cc5328a3114e2128c29380ce84e709cc2568ac901c215bc389889f13661b7460c4683948a233c520894f04ea15bc564468192d221e445b894b12ba12b426744f98232044422b82c705d204549b984a5061a1544100907901ee03e48ba862f03ee1a7c310855b00b6199434085ab27560f1c27c468180120e848a281e10ffa016c34e85fb0ca61854304856b02e208442058337043e0e94580816f02f60b7c26d88ce8ca7100c0c783ce8c1318542b5818d003a01d416f88d511b6233c46b860911990b7ea5c8a65148a0b7c5184615816e065a304c4a10e6d0b7e53884a30e6d0a164ff8801118d065e004819682330454100862f046e07dc34f914500121994142811909ae1d842c2837d04f60b7c1b9914d073a020c2d584d10daa14142ca8543051e147c4898d3289a30024268411983ee002408c8609037a0f1c26885a68c130464142820103ee045434f811105d245143048403077a0f1c1258259019600dc0c684a70306080408882e9022a1a7c142824b04b202dc0fb86210012199426886848c131a7c17480090cca0cdc2d583750496096430481df0536043433785048c130634108812d03c117364b18593127104661428115040207dc34f811105d245142ad805b0232100c1c1824b04b2032c0b8818b040a45d427c80ad0b0716ac004839d043602bc21486150daa16542a18d7b1a6634746a994051ac1150e1d4870d11c9147e7008de5075a33ca282c009073a1b5428286a8823345d4100811105d2156c02d811908a602cc13c82590196450208cc115040218bc2b3800902321864268c66f0a3d04662fd828503ee0454100862f0ffa1a7c08882e9228a0fb4332827904b2032c01b818d023208cc1868211015e18542d485430a4a19043268137154a141c9c0885105990466142820102220ba413c8259019600dc0c685fb022a18bc0fb869f228a00243e481bd0b1a1a2404184d1166a20a409b8119149226ec26d81cf0cd9122e2ff871c850b0454100862f050a19bc332811103ee122c203840b066e45d42e6448b880e169c8a2840b0b0a0ba413c82590c9a06f40658641298a04b404d848b22190a160fb8115040218bc2058407066e45142b38665084e160c2d38679037a190432682b30b9a1c6c142910c8b9b156c02d85670c3224322c1c0090a3f19c408644f988a64502190c1b11a31080600483210cde19c4100810c87530ea402a8682875321cc02c88f684030024190866f0742159c21381150c6a184433880c703ee1a7c08882e9228a1994163830d03ce0ea40f08bdb0a821afc10082070d020fbc6e7898709f2160c0a181f90e6e0e3428f89ab093a269a2c1c8870426222a27cc9cb110a27144e4849d099f050c39b4201a28a045434f81f7064219c42b386350c22002433783a107522f6c088937305d2035c0f080c7058e0c3421384f90416160c340840f067208042c683ce840319940fb83210ce2159c08a86350c22031c08882e9058e0c340f380090cde0e848a2869f0752109c0f0937301ae2f6c27c820b0d02160c2a083ed099e15ac10043ef9126050c1f745419482279c4fd89cf0426373a267c6bf0b9a) (ReplayFast.packedGroup 6 0x7e488380f908ae143434e80b10bf61a8422883f112ea25e40ad897687e301645a484fe85c30b7c18380f7220d0b7e03a853500b612c42b0840308120fb422a85670012199416f849709260dac1b4818d26e6020c17284ed07e20b8414c80f70536169c06381bb0752151c30c84f9091616546858d851b0613fc6bd941f1a65122e51888f7091628d22a3c3a9018e1ff42d3818d0506143427f85430b2a19fc01088908a1b1a044a7449991ba1c7445643f180ea14d424991ab09da06340688567001219e4086928905260c341dbc0a701560a3216fc0090d3e04ec16cc2e503bd034603a80d10c660762135cacd04460d547fd4217831206341068584822312e416f40f1915a22e402a886e819f050c0a0886e80eb033c02d82170ac203c40888075026609ac26084b905b20c340ed86b905bf19248a042d9819e016c10b856104d612e42608111015e0a4e163845684e3002410381fd010509ae138826b0bf6159c0888075026603c409682590c6a4514067805b042e158424d86650d72076c14d830d12420a7c34680f90c32185c25d84b70526062c2b5931d0b0a097c320864d2342141c253827727750a4e067821704d6159c0888075026603c409682590c6a1ae40ed830d0d1a185c222805b0ac212dc25d91450076162c14982210afe2562138c26b0ace044403a813301e204b412c8635042e1ae40ed830d058a0af430c426b8ace044403a813301e204b412c863529e245148ba8217019e016c33286b905be115c0ed830d053e126415e826b0b7616a403e83d1075209c41db82d90a1a27aa16cc3f11a1a09146a4427191fe29a44c2932d145509ae24c811100ea04cc07882170ace04b412c86350d72076c18682bd053e0a6c16f84572342129c35e827113c623fc53489f713562614135813f0a0e0b2c0f492fa84e345d48a2811100ea04b409980f104b2085c2b386350d72076c14d8499061a0af48d084a705be0a7c22b94f1019e19941db82d90526173c2868623048a09c2286c05b11de27b44bb8547265a17f44ed89e111820f2a16cc2d913ae26640c9897685b345142b3863505b1129e4db89ff0326263224cc075042e0444099856701e204b412c86350d720b7c22b80cf00b6158424c84bb0165126603a8111042e04cc2b380f1025a096431a86b905be1a120edc00903b61b2a16fc05b09a20b1c186869d03b6213203ac0cf00b6085c2b0811126e603ac088937305d253c4067821701e2035c12d869f093201d416f850d0ad6129a2f0ca810e3a2422286c0cf00b6085c2b085e309eb112408044a7819e03c410b94f102224dcc17480d704b61a7c317849900ea0b7c02d8561094e112426144a782224dcc06b80f105d2096c31780cf042e53c434f849900ea0b7c0f085fb00b615842b384b70202185c8be86710c290b7e02d8561221a08d488985e7193e4504460874b0b5901d624c80f102220ba49b980d704b61a7c0f0862f29e24514067805b042e15843328075221a08d4a1c9113057e0b048a088c10b5212dc1e585850a0a5314051407582224dcc06b80f105d2096c31787fd0d3e078431094f1228a033c02d82170ac2159c33285fb094e130c08086170cde19c434581bd224e182430a85870706007403a82df11b622dc2b788d8894f016c2248560893303c408882e926e6035c12d862f019e016c10b85610ace5434067805b042e158489d849888d713d4235449982224dcc06b80f105d2096c317869f0c4202dca789145019e016c10b85610936199426180ad11820f3407c845702360c3434e8499180e168483b85dd006a19744b4894f0d7a1a0224cc5850b56531410382050d4607dc34143a5897202ba10bc537022103c610b80cf0222016c29b80f10ac10d2609b88790caa22da16acbaf1622251a10bc2d5019e044402d8217096e0bae29b8560842f0d2413c80d70ace031c31a82d50cae45d41d2830705f6033c088805b0cca02bc07c84570a6e1ae49b985610b5e4fbc03294f1228a129c24c912706f2167c05182eb042e23542f08a6100423dfa24cc5670c6a129c02d85370ac2126c06b937307060f3401a807d09310d2616a80cf0222016c29b913b0ac10b5618083070372031c1d2834901ae09e4067805b022204c42b0849b060e195c09693b105f60774252858b007643dc286865d116e25644a3894f127a21e401182d48cbb19740888a89026e1aa434290f70ace19942cf866f066e1dbc5088a1d140a285450385270d7a1c02354d0f7196a2b348b4450d860e0bec0ee85bb0d710d2606386570b1600ec87b83a5060e033c088805b0a6e1584261850d046e09e40ec869f0bd2197446080a30d4604dc1a4870f184e31b489a8cd08d47162c01d88b71282251c10f887900462b32342c457015919762b385998d121862286c1110a6e159c06386350cae0a34067805b0ac2130c214849b22ea0e942c68665118202ac35185670c6a162c01d90f70cba166445b8959128e253c5c5850c8b3308840728b11049216641228f691e863aec7a892530f2919764f589d913c623bc4ee89ed0d7a22aa32bc281019e044402d85370ac244ec088853705f6159c063827b0c6a1ae406b9373228a01942d78281074a098c18094e5077601f4495865711aa236c46588b91186233c46288bd0d7a188c19f81e305520b440f48c090f51)) (q (ReplayFast.packedGroup 6 0x15c07182bf043600dc068807508aa1634080910d046a0a04a8180f908ae19ec08b8123026e092c3878cd118da32a4664842f0da5045e24d855b006e033c03a8455001219942cf85e90d3e16e41a585e501060b841ff84cf026e2b8408b806d10f1133e1a58037045e2c0c2558c7b1902322c64492e318f912ae123816f16ce14321ffc2d5191e324464a8c1d193a325c00b842f11690b8601b82e107fe0b5461a43ff848e36e46df8dbb1866367c6e38355215d0b8601b8e2f188a384c6f58dfb1b6604dc56b40e381c602c20bbc4b30c5a0d2c5c740e380ae0ba41ff82c7020a034403a853500b61524255869d01c6031c5b640e38b1a00dc0718585024604dc1258acd02ee2742071c5df0bb6038c1864177806e161409181370e1e05dc5668c8305c226fa142c2851002231411688c2895701d4004805701f20e8429a83ff0a9212bc07b8105006e034433285fb0d12183c0de90c7031e194c350834b0922123c05b812d0c421a7c0f084ab031a15ac0cb44ab869606f401b858b0afe12642e386bd1439126645b8ad312d10ffe22b805687fb10141ce40e3831a0a32048c07500b61a2408094e90b5212bc92a405780ae0b7c0564057820a00dc068866501c6015c0489111042d0b86122824704010abe63081af183507e663181af183903c612282472339024601b80cf12d2250c4a388b710f2238c35e827700460ffc048893901e206f2048c2af03e601540488c1b0a963072078c58d0b42168c4b6894b0a060acc3f287f080af038c08280370ace059c09b858b151a03c40fc857311e6223402b8055140a1f144bd41f99146242402b805514621f144c6415b93d615cc4ec40f1820a00dc0b3858b026e2a3407185bd01a231b40d780f1110e23bc4bb80570f8a276a078c105006e059c2c5813719061c3c03a8455160609140ae869f0a0204548b8812d196a1e6461e40e3820a00dc0688075024211542c280f10b1a048c09b824b0e1e2a346418c6d02d606bc170815b0fee038c40e88db118a20ec12393e282b7320c06889d912f62c0c0ae869f03f22672071c4ab0fee056c41188870e2a091407142e1990603444f3898b1606057434f89b303f30ba43e4415b89561fdc41187030e2a2be407181cd15cd048e01b8585031a250c4a388b710f2087c4b180230f6a320c64b8823048a1c547ec40f1806e16140c681bd01e2251c45b893910f2087c471802300aa309a078c1bd0b0a00dc09b81830e1e2a34078824b190633340da898d10c225ec4c5897707fa091c97a81b500864a32082c15b00ea041409180cd0159056e03a8123019a041405884cf0a6a016c2588561081215743fe80cf016e0024201839d01a21994097812d052603dc22b815b037a1a742fd91cb08a21a84170869f0b762e3c0ee81ff06d6079c286849903f20fc42f342e18ffa033c004839d0d72078424682e117b615042c181f907de1cdc25688c511861514463415b8ffa033c004839d0cca16ac7d981b90b76079c183820502b62a7c3b0850d02321de46ed44cf820a01d409180cd099d056e0fc83ef071a27944e6815b13f1160e0f781fb11011576063807500b614d425885610c5a2db43308351218e4de22a3c1bd19ea12843768d348a0b30a4616801b1845041603a81050246033416fc0c700ea151c5b6410580ea048c06680b700b614d4258856108061024097812d020a007454b837506fa2c8c1408777031616ac88681ff0bf6431c2dd8b8f0b06188407b82df05c252e445c88cd00b221ba170c5bb05c226da16fc2df05e61414a5c84a1131914161798197297216fc53b42df99e636046bd8d531ac20f9c956410580ea14d402d84b10ac2100c20482df221a04142d385ab058206e2082c0750a6a016c25885610812048c096812f05be44340ee85bb0ffa03340048403073a1994a1f83db08ae0ea405786b9090a123422985050daa0dcc0828595031a13fc28642df824604bc10d8075019a02dc004805b0a6a12c42b08403073a10242fd823104665344863830d037a0b7c9bc836106d2063424c85e10bce173445188790aba227a2f3c98d127215744c545e1946228bc2ae894a8b9b06340de83f10b9a01646c28d531a3a34cc6a3913f1af512660de88b9116e23341f8886e85bf06f4091812d00ea033405b800900b614d4258856108060e7420486210d3e0784108818d0ad62acc16f80f905c2080446788b911ae23344378059071a196a170c1bd148a263453b8a31114601642d884a085bf19941d484d10bc2080424c412380ea14d402d84b10ac2100c20483ed0012199416f82fd03ce0c0c183813900ca076c041827104e616ac17082350bf6431c931952d06c20dac31091030a8e1ff42bf80f90cde0ea409184990bc2023437f93748aff033c004839d0a1a179c2bf83f1114621bc44e8893095a1cda2bfc98d117215fc43f45e794622334448857f804252e22a3c6130c2213e622b80ae85c301d429a82df05fa04e40ed82e1091718b435c42e1801201d429a805b0962158420182df05fa04e413884090b56076c041827306060fb43b082e1003a2a5c1b584912356110c053869d075219fc2ca8d0b1b0635ec68e8d332122351a170c0750a6a016c258856108121ff4004840305be0bf409c82710b56076c0418273060e0c0c0f3839d01a2199488180cf05c2) (q (ReplayFast.packedGroup 6 0x504487815d1eb20f7c7a682ed869614cc1e5414180ae007c488806900ea082c14d8263018e0a1c140893311620edc35e8141095a0aa48d1883b070219c43109329126d00c60ea801f067601a4004808700ae01cc4c083ef14820fec14d80c705da00c4050818d08161612018c0c7148a00c40168187140e034c467856d01723a6a176c94f0b0e05741768f6487f70754034820b221a253c1db815d029a3ada1f7c01f081a0e1410785e90536031c0c3858b129e00bc0ae80d3119e02e472d43db923a01cc4f943cb8962102c2b043b7932e271c03989188677246c4ee807313310b7e6e7827f13450b0e0ea84c7129e01cc48742bd895e42da155c34b04de0a141498355039e36e2149c1cf1b750a1650b85b1140d09be0e78c32843f073461e42078496087a0fcc99d136e15cc49e41f7839e367a0bbc1cf1b8d04166e081cf1c3103fe61f8e1706b2379203fc0090102078426381050eca239a02bc01f001206f402b85a300fe03fc04085bb05ce4f7207fc207125607e407d82bd02ed01fe02b807f00ea03fc0fb844b285207e20fbc1f701ff06f402b85a50ace132488b80ff0cf107de004801f0102078402b81bd00fe168c03a858900be031c259862d0cc101fe03a84b103ed017e03f805e84a311d42b0407f8072161c004807f020a09ac49e89630b62253a0fec3d3079903fe03a81bd00ae082408b80fb05fa1ae4319848b003e0b0c49581fd040a079c2d1866501fe13bc54a805f0072161c004807f06960fbc2a082510b6224f4135c24b012d08262998074822f007c00481170cee04220fcc1bd00ae169402d8567040e101c1558bb50ac107de03a805b11f905de03a84af0165015e02b8209055603ec08bc01f167901a61288927112601a44d14115896a4502082c25103aa268a02bc1bd00ae169a068c9711881025e3b28c3c80bf162401c805f049619b4787405f8b12002403f890f10f224f410f87d880af007c0048882803f01d402d853500ae007c6038089080e017c03ec1bd022a169a02fc05700b601d429a801f0112101c205834b0ab6301c03e866509da03e4248848f019a04bc34f836f09a205dc02f40898ac212d4044407d803e015c03a853500b60024332809708ae44dc17480cd06de01f42b0840b080e1034322834b0b4e122c0de805f8b0a183402f8a972222531203ec01f012e01d4004853508ae44dc066807c812f00241d0805700ea14d402d8097080e15842a48b1f09620ce204bc01f00ae301c2688293003e4dcc05b805705d20dbc03a87f50ce200241d0853500b616eca63848b0c4211e42468561081604542d5869d0bf6025c10584990496065a04bc5fb003e01d43fa805701a21994082809b046200742a0809729720a142b688ca812f27ac4ff822d13a1024e3088bf28113027c04e820b152d01f625780ae803f01d404484af003e12d427c401f80ea14d404482e900ae12c41a5855b07a612d425984af001219bc1d08097003e01f408b830d0416024c0ed858b05aa326c0fc870f207e307208bc2c7015d0456162892a80fb016c58f8f291e4a349c754811f075a06bc137897d0d2224aa00fc09700ae01d404484b10a6a156c1e9805b001219bc1d08b1f0ce219ec1748b1b096a12cc257849b00fa0344332811504360b048a0830d125604b42fd93ab0416024c0ed820f2a5a162c31081f704d6091416f824b022e34c479d8eb31ec644f400f82f285bf162c10f8963129e24f42d88f6484d7088424c41f7918a05042f2411580ea5064044409780ae01d404485350ab6016c25a84af060e028c9a68a968113015c03a853500b61584205807d08ce0d2c04a8097025a015c03a853500b61584205840d05d2122c2c2818d01a212448d584ed020a0edc180892b081610342c2818d080e0cdc03a85670cca1344306805f2876137c30c808904962efc129826b249502264b484a909f5017e20684070b56102c2c2818d066e048c044811511c6252c02f8938822b161412583fb04a50226205840d0b0a0634203854326061654a7f8089004e04542d88a2e824716140c681230a864c0c0138a8c824716140c684ff043e35ea082c009061a0a6c149810c80af01d429a8009020a015c06684b502460d2c24b869f03ee020a117cd1d1a8e088c6c141f785b209cc18380392205048e03a8057019a4dca078c8852542273a071c62d092d015e02b80e301560b7c17480f0822f092c09b40f1a356041419c803701c60b840c68349043601d429a805b0012045c2b080f10696123c34f822f080a048c1ce81f7140d08be1258c6d194e51cc613412380ea14d402d8561020a00dc0c6834901a20024202839d0696123c3b7869f190607dc12a8bee81e30ce403a853500b61584091818d01a200244a3895515ca03c4202839d12960d2c4a78323091e3294651869f07ba32b2091c18d0e1e325c4a3834b1745045e0828339006e038c170818d0692086c2b381170246185c33d866f045e3264647870f18c606c400c894712aa0c8c98342e1aa065442117c49b0ab6038c10d8105006e033c068805b001219940c6813705c2178c34f834b074208bc1e585e50a0a12ac00a8c7b190a31fc19d916118f90b8612580f0826f31b46548ccd003244f461340f1831a22dc4a18969043e09dc0788c828247015c071805b07b6115a08bc1050672) (ReplayFast.packedGroup 6 0x1a7c0138533022a0382074c12509b217f44e840e180b6158407480e081cb03949a3856081d3176416440e58ab6532402d800901c20a1c06981230696125a070c2ef0315009e00f80e9004e08d4a1c82bf167902e635d86bd1501009e0748209070244340188057003e01d402d800905f6098c06382830d3e034c54b81232a06009c05c886512ee250c0ad88c5172a088464b8c8318da053c83f40b9827a015c16980e5128e24e44b488b709521af405c80e10e2a050417b82b1054625b43388944828307d40f489630b7224f2072c22101ca02e458888db119609241228468804f0a0c069890f004e246a091c4b10796158404084092801009e14188b12a06247c110802701c903a603a853300ea03a4258805b006216bc02b801f001215841e583ed080647c4204869f073a16ac2dd86a7232a44cc34e825b24ce048c0a0817f124625f44ed8a31145e28d44a5813d05a60aa42c88ade82ff159c2ca8af7045e28045898ad504460eb47eb4141923225d444289cf138e2714035822a8247015c004805b00ea03a41e584b10ac2100c20485ab073a00c434f93790c7a0dac0918975128222141f889c48247015c02d807501d20f2c2588561080600241ce84090b5600c434f93790c7a0dac229817f003e47c42dd91330d4e096c93387fd05de07740f391950d3a070c09181250282060c981816d15f5060e6c1901d1c46455c7eb417f9306255444b83f1145105060928d211dba3c646d8808b001e0ee42cb41258c061362091c0570b56329c5668505233e192c38781190fba01141d6816f13b62d5c114904e81d3048c074830700ea016c2998140824703a418382fd024600c42d78057003e01d422a856707da15442ad8c21051a1764196834b0cc6081c321869f0422123c0e18af7024a05fc0c189bf138622140128b0283070aa4566890112f505fe4a082a9127104964b08125128625044a3890f12d221e447a826505a6334a092c2070ffa05fa074c0e9024a01d425a803104120d2c34f848f003e13b45b540e981d20c0414d417f82fe099c13a89ea82ff25840c185cb104a0edc878817f07aa2c0c16a824104863da21eac977029a26fa0bfcec702fe0fd21dbcb5b17890a3601c81d3012a190a074c03101d20766353830c81d304940748075096a076403a41258246007c03a80d3024a450425781d98a6600c403a834b0d3e125a092c0c70519048e01886a700ea049457581230161049601d923d26b1048e03a84af0062007c02d800923320edc22984e907b6096c0ec8301016e11fc2b081250b76048c89984070101049603a83d5233200c41a5858b003e00242e8840d069202048cf913300d230f46188c33188630e462283531671048e02b807507aa0fb4018834b0b1608dc2d7801f08aa016c2d5840f040e16ec4b0869d0c86070c0328125128e24e4592894b162a048a092c1830b96206439283f507de271c48c852b02490fbe56683ef16210fd69258ee70aa63aca1f7c14d0446179c45c43db8c6601d21dbc0750696159c57b863323d601d2018c07526de00c21c0c0750c6645ba19dc1d5039e33920efc1ff03120bec0ef42ed839a3ada14cc973110201644d041418ac2045625781148063007c018807185ce1c9a02ac40d237d00c602b801f0012021c0188071028225cc48b89a31332220409e82d30a560fd40f981290e561c9436e808d00aa23a414c82ed132e0aa4132922917262e341118b868533034c0bbc1af06750506038803129e2002400f808700ae07dc1688141053205dca7689c7123225d4442852b03d20fd4a9c872b0dba06bc0464177851e002404381f702ee09fc16880d3076d0506004808703ee0b440bb810702820f6c17682f301a612541c080b913690f6e4e0819312e90bb615f94ec80e300c4a788009003e021c02b807500b601c40878107041213141e5834b05be0f6c17681f687b7016c1e589991336084c4cb910d057e08d41409503014a031c54b893d2a5209aa176c05b07960d2c168814105da1c146de804b20e10bb602d83cb02ba091424a80d3096a1584203833726e245fc84487ad0303073c6f3414192ee064c4eb40718012007c04394f100620a3c14c807104c6031c176818129da034c19d814104fe05dc1dbc38110ca4b5a1c0c009010e09fc24a82451b7a0c5484341418012007c04380d30676015c4b98917134626640a089b7117a14ac35e81ad24690cee6cf8da103ee2ca46c442ed851e002400f808729e200c41768da703ee415a176c071018e00c4004801f010e015c1688973122e268c4cc8141136e2e5c154852b0d7a0a1c91a88bc85a309fc11181768303002400f808700ae265c4e38919137e25d44e881f7027a0b4c29581e90d7a54e439281ad245101c60188009003e021c02b94390536082c1078071030205dc0fb8223139e271c4df8433128107de0fb8dae82ef05dc714418192e6245c4d18999132e24f44d9813d05a614ac13282a916ea1c9409440719b4209fc5cb8996806353c4004801f010e01d402d806900620bb416f4031803e0cec0348009010e00c41478213020e0edc88682bf29da08d41409469013500c601880708283015c4b981e703e207d414d893d13660e140c3952880e3007c48b89a300e20602018c01f067601a4a78805700ea016c0ea82d107b600c4493891103d2)))) (q (q (ReplayFast.packedGroup 6 0x49625c8f84822f011c0e440ff8972377a048c04f2645022615d867280eb00648b640678ffe1b5c0e44057839a0f7c0b090ff253500c63718160804f12cc2b0401f80b601d4018855b003e015c013854f012212cc2b384af0c36185c33d806701fe019404440ff80ea007c02b8031004e153c04884b30ace12bc30d86170cf61a3403384b10ab612d407f85850b16540c10681d929b503fe10d83d308aa016c07f8a970502531207fc34b0012063407f808703864d7c3fe8207022e33347b187591e19045e0c6834b022e24e44bd898304a6492c1918b16822f0d2c0d88ee718da3acc76b81b303560d5448f8a071196154c295923481ff06341c28097040e385c0d88daa80cf12c41a5854f0ab60f4c25a84b30012020401b82e1031a0d240338069012e30fc0d88c3080cf12c425982e1031a086c2a7855b07a64d7c10381368063009c02b801f0012019c07f8031022e0e74a748125081a074c204834b066e056c5af81df03ce2c5432d84ff07be253a0f3ca27124601ac44841df836a05020adc911130201ac43f414180120e745af8b490cb604a61ef8a26824b016c0a04117806201d402d81e680e32fd41bd860f0b1500c603a805b17f6154403881290d3e01d408b835100624de208bc1290aa201c434f80ff00ca007c0ad91330d4e096c01380750ace4464018849301a6049408b41298aa201c434f80ff00ca1a9c321802700ae024403a80090696103c24784e90f160f3a092c0a5014e186a07fc0750252077c299807181fe019c0138057003e01d402d80090ac202440388403080e00e42c4808100fe078449e4071801204940388086824b00241ce805b03c225cc4d189a11366164c092863d06960dac1e5811483bf04a407f8067004e015c00f805b001208242b08091081a074c204840501020cdc1ce81e1022904a603a805b0252077c0f3c40517f5077e09483a300ce009c00f807508aa016c00485330d3e15843538403080e0d2c14685890102123c0f5878b040e30f46f9915d1bc504a6033801f00ea016c00481290102077c299869f07960d2c2c4848f03ce07ac0fa866f03d107d601380750ace485433c41eb818e4cca0f4d1cb004d079e01386772395077e004801f025216e4043412980ce016c0a0802700ae53a42d7801f07da077c34f85bb0d4e44cc1b781dd04b6079c08f8911130221fc4c5897d12ee14ac1f482d30e5604a208fc11f2571077e0e984090baa0d2c19b81838306025c08fc1af036233ca04bc93912f6025c3b2876e822b24f44b989a107e2220207fc067004e015c00f807500b6159c00481c3022a021c08f85330b761584048869f03a6102420285d506960cdc1ce80fe823f016c08f81418412158208fc009003e070c043811503ee019c01380570aa2024408f84050806101c2c4803900fe24e44a78963035e1b6a08fc009073a07dc0e180e102820cdc1ba837304de073c1a78105047e370a07fc183023e147c07f8a04823f015c0d8811f127230ec0b68dbc8307368c95c8da518620d544bd411f80ae06c408f893919ca05b428241158386007c03a805b022a14cc2b0815b8b761034034411580ea14cc0e680e503aa009c02b801f01223db40d8891100e62602033c0750a660024986806681cb075417640e1838607dc0a0833b035e25f428f83b307723782033c067003e03940e1805b0ac2282401380570122038403a8115069e0f2c201806903ee050419d85b113022fac02c8a2682833884701811f0a8d0456033801f01ca070c02d85611412009c02b809101c201d422a834b022a0504092859302b6070c0348073080e248a0a0c07508aa007c02b802701c2039402d85610122019c08a81c3028201a40ea8407144e164c0e68f6c828301d422a801f00ae009c07080e500b615840488067022a070c5048141080e289c2c98dc3039e38820a0c34b00ea009c03385bd218e050208ac34b03862824488897b130201cc2d88e031c4237dc08a840710fe048c6f383390f1610a49fc8e0e82470d541a98f7e822b0cdc4be83ab1bcd019e00f80e50386016c2b08a09004e015c04880e102ce04540c181df0b02103419b834b00d207dc033897d1302254c0e7870480cf4dc40918927144e224c033895283bf070c50489311316290403981f702460d2c1b4836b0319060e0e18a09080a100c2038a4113160d2c034815b824607da08ac02700b6158403a800909d20454202815a822b00241ce40e5804e01d402d800901ca045427483a109c615840c183fd1365060e2de805b0ac200241ce815b8806101c1a58141891e12449df90550319045603a853300ae03944b980e1004e007c02d85610122282408a840b080e10344d089b313460d2c2c98125824a05047ff83e51fc905061f383df203504960918dac822b282448b8973022a100c4d180690696048c6d78da707ba3692091c123036237d2091c1b12866388208ac88110c625cc0b389a100b21284033833706ea0dcc0c6406780b22d246798d1d1a66354c03392a700324342072c0e1003e016c00481e103be0824853856081c3007c03a805b001214cc353869f1072158407081ff03ba07ac8f8834b050e034c24b40e180b601d429985610b762fe4204840d07764a3a018d0c7004f009c018801f00ea016c29986a70d3e0384183828705020392070c0750062) (q (ReplayFast.packedGroup 6 0x13441b084b101462fec18884d10a9a140c89343358146533a128c315062e0c4426880b5201e401c01a90090146404480693690cfa18e454186950a264e6a09bc317062a02d480790070622134401a90090146404409b900d26d2056633e863915061a542898334826f0c440c784d0816b0c44268831506260c5c7f080b50a1e0c5418b80b5200e0c442688167197a063c18884d1062a0c5c1898fe1090e0d3c1b0844504a2449c2f685170c2e187431b821b0af6202439d8158816b00d4051831506260c5c7f0848708ea509c1c4928f062a0c4c18b8fe10622134431e825108ea509c01a900901464044806867d016a29e454185170d2e28cc1628593131d02d618a8313062e3f8418884d10c7a094401a80a3090e11d4a13838920124044806867d200e3034605863f016a0e541b388c109e64e6c188831714fa297452589d50b8604dc4c984310b26447451b87851532148c53a4395862a0c4c18b834b1fc10cd628b8334816b0c5418983171fc2094401a90090146404433e821b0c0202d41ca856d14fa144c52a43959446144c50640b5862a0c4c18b8fe104a21234243831109a20d9c07988c1016a146c52e4389862a0c5c8049011201a19f418884d106263f8418082810d2e2754541860114ba18f446040a3a9e2028c18884d1083247bc18b831529e2028c2a9900f0832152c7aa831109a20e2480690070a663e541e9834f06ce0e5465e456f800653f22afc317062a073c7aa4553861e11a22a5d4f101461064188863d09a105ce0b98a79143e15c44b5417382e625242b6896482e715cc2b78a18814717dc05190bd083211bc23d85610902120ca788315062239d4188831529e23f2c20c838908aa157c2a5836b02e632922a5c34b08310946243825089ab0dd42b044198a66106426a8abb26f20c4c18b831106723eea26ac313062a124418890bd1f71106600f94f3062a0c4418b83131fc23ee42208313062a0c5c8d58fe087130c3c1b4c01f22590d7e1e09236806b154c01a80510e6a03261df835f0741031600f84188147135487640358afa0d2c188854b062a353401a857d09a2120c73a84811f96157c22181011ef23f3421a81af1da500d62be854b06220c5426884831cea12047e5855f069e11ec2a984551f92028c6528bfd06d63f14a8f85610c720324907805b148e031441680dd0fd615ec0b3803506d20194039927f13710da618a831109a249146f040a386220c542a5857d09a2120c73a84811f96157c22a80a302e70c4418a8fc9069e3f2c1b4840b1f8a547c31c920f018a2294416802128c5028e188854b062a353400e857d09a2120c73a84811f96157c23d85530ac20e2402d841901464e840b9455f86220c541278f3682e7152c18a831100b6134420c817301162b0c6f04173a64a2222051c0a30ef64c8418381728a97154c2a583c9078e2fea0acc1591de5152e89384510afa0cdc1b08365069e46ec2af8553062a0c5c18988c1090e152c23d86871ad23bcc65e9007201a05ec31c857b14664a44404877b0e7642fc4524597862a0c5c6b48cbd011637f22afc55f078618f4553839a8afb0c541888317062615f47dd8fe10b030144991457d902615f22bfc313062a0c442208fb88afb0c4418983151f72154c2998441249e449a2aec3c706ea0cda062c0c50e1618a22a9c4b1095e0ce4a95831106260c5c7dd881326e1152e807847b1fd515269fc92510c9d151698c85cf1f65150e9359061248515062fa8af68a1f0d9c0c7450d8032004c62444f9a57e2a3c27c817b1e7513a605984e9015d0656871917f032a412a282c01929350b5626e82d4878b0f141df85608a073f3c35a85bb05fa48aa280c29528c913ee1279249221618aa0f2c1e5002a003c63241e583ca344a27cc16d151d13be61a81cd18f113a614193fe89c7465c6904489869645142448bac851706d40d88d12824b34840d88d8281ff0a2c0928ac701fd09a61fc826889bf511c9288f9082a7054c84044d388c23cf2268c317062a3f0a267cf4509963ce2264c16f154512ce1058036895b0c5402490d2895701241ef94f481eb039c82a803b0416062c14080f5015912a60e692ee89430f9c90591828933091c249c2951225124602884e8891f0a54849448b88aa4762235c01906221cec3b3800728fa42ea234c01f0be50c26111830888af014454e4453824247921c9c4130725112e1d692dd248110ce49f893d001910ae143802d22050ffe1a59262810f013404343fd852a375a1fdce2720060f7c81043f584f626c21f8c4070139036602381cd01b10fbe0268ce487b70f940ea823a87ab18e494e43cba742041c087850f1f050eee3008628876f4fac9c543858022005460e4381862a46c4969433b800a1ffa184c1b12386501a17bc80f0b690bbe00a8ce8857f091c15f42ed809651fa0c0c2ed030236e2176c1cd03aa3cfa16ac4d30ac10b46323863505c64f4a164c01f063644b215fc01128bd0ac62eb8586855312dc554427599de06bc6d44265881215f4144415982f600440ac4263885e2ac2130c0430d25090e24e846a847f010c130420d862649d2104c047245907d616881f683d70c4c21541e98a462eea0ecc31511bd07260b38c5c838b154418440e9885203a20d9c65f038906ae02593a6810b01140424191863a46d209bc2810321) (ReplayFast.packedGroup 6 0xcc020936c80670c4418a802b039e3cda015c1c3062a0c44019802b014637840e68f3681470c4418a83131f720c5c7e19145273a028c08141c5836a3532081d3a1010d00ae01580338066040c020912700824db418b8313088237c40e68f4682e70c5c2208fe0820700cc081831506260c5c1904033a28a01048dd803280d74c7c0b94033800601ac128830f00820c5418b803308ae3d5465e8175129a257c4a881cd09ee2cb429187bf0fc21332019c1c500820d84019430f862a0c5c22b900684a3110408141c580820cda0dfc1bf2289040e0209126817730ec0e68c7e80d72f94020c04100d60d7c128404186be0c5418b831300d63f842378041000602ec2028407272e46bc8038cbd0b2e0cd443d406b80d611bc0818159038906de87b81598876100c1998363257a1082081c06b084a11ba05dc46f02b20d940db406b86be0c541898f8906be0c4c18a80bb01463fb401a8fe508de01ac21f8fe906be0c5418983091dc502ee237839f00d711bc05d806b0bea2f7a05dc46f152a107419c406b86be0c541898feb08de01ac148810309c20c3c3c4885f001901ae18a835f062611bca8d8fe909c201046f78377038a1e2421b84bd06f212fc7f1806b0c7202ea1bbc31506be0c4c73e846f09c20a441c48788838b0a4423740bb8176299a035c04111a222cc035807310e210c445f40bb817624d2020c31106be01042688315062e0c4c7f091ef06ee0d7c18a83170622134418981c51fc10dde1af804104a30c5c18a8313228a3f82020c46f088211bc19c804108de100c1288377083e0f242b0847389c20e7a20fc35f0082100c2378305a7520e7a128c35f06260c54239804104a23dbc7f4425188e611bc201825107920c141bc85610eba4912182c38710be4912128c40306be11cc020846f08ea4ea41af831506263f942fd841f060a17d47f6867d04a111d6201835f23c511ce02091448877142c288842080830c3c020847308fe10ec2b0805b22a510ee020848308de000c01a835f062a0c4c2ab8403080e00e4659920d087501062378041084b47bc0e2c63d02b1010623a81c5006a0d7c3298040838b11bc0db8159084a0dec0e24041806a0d7c18a83131fca028c7f68fe90cfa155c34a804088eb0d7c2bf4425952a12c421285f5092d11be1af846f006a0f3a237c31506220d7c1898445a28a3ee221dc313062a028c7f680031fca3fa434a867d1152288c012896e86bf204c1af406b916601ac4684431880e50b21e9c7a50f810d7e18883d3062e0d7c18991451f750f4e1af914507a5106670a867d1c210f4e02883c307290e7e2208420872b0c3c189800d16be06f44304389897e03521afc35f0057115c015435f877a06dc54a929882b306dc25881590a660d7a0acc1b7096205641c38315062e0c4c7f0854106260c541998a95062e3f840518035088a10fc128d39904a105660db833309621e9c0ac847b090611d42b0433582f63bca0acc457000600d40ac43218afe3f820dbc3390a2212bc5fd4159862a0c5c7799009200e3d546b4816f036e06f449d40038006204c0ac41bf8c7a11ec237835f244e449a0acc035037a0c5c0df8159000507060e786d0837f06fc6ba81af1e0506fe0da832082b3218496540b58c7a0e7c019caa7224d00ae1898311062e204c7dd400380064dc41888315016a12047e584831cea059c22a8486800702d4001846f09620e22001c003006602d40ac843b005611d405a8fb70065056605a80330a9a00ac2a084968067106401a91f2805702d4220802b0aae0c541898035016a120c7f280a31fda07040198fe90d2a19f4020c86d248900ce02080b4805702d423f81c10ac2016c92240038006070405a8035062a0c4c0158335006602dc241847f090a437c7f28d5d0ac210645fa8431088a06d47f194271fd2056431c8251037e263a19ac4b1095e0ce2019c1c1000600ac05a80330876489c2b0847d066900ce3d383d3066900ae1ba8095006d000e27480dd016a059c01a83150626000c2818fe51aba00cc6598395069e00ac3728733272a3b8a019c0b50a2612142748503083200cc0208bf502b1144e2748287096a02d4881844100660ce2281c287096a120c88184fb88821e9a274c287096a02d49b88483220600cc1a541c188aa070405a937109020c4418a84831cea0c4418a8fcb02ce121e27d8f36838302d422080b5038211ec241846f0f4e0ce41b08561224e11d628c84e8886317c4a518517158107061e980b502ce028c01a831506263fac20c843117ea3f8c22280411fd205641a7803304a2181c8f381c0808317c40204445862a0c4c01a8fe501463fb433d867d1fd217c4a51443188320c541898d5d1bde00d47f280a31fda02d46598805011610c4454867d241a3fa2218c0b5014600d4906939b0d29094618a83131fd23fac1bd951f04a1106622080b487a7150405a425184a23f8a19ac313062a3fac01a8fe501463fb405a839509620dec24b8fe30a9a14b48e5951f06690e5614880b4866b3fa434a833487130e2405a415986260c547f18feb006a3f941888fb901463fb49b481591fd10e26189831506220a447dc43358cfa094631c8a82826f0c44268831506260c5c8f78fe0816b0c5418b831109a20c4c7f091ef062213441288451062a0c5c05a803506263f8409b83350622))) (q (ReplayFast.packedGroup 6 0x153c15e84490872111c049916f01720bec1ae40b9a2de007c2b3823505f20d72049d10d096e126c2a78429043600bc05c801f00b6159c0048621234a0b8c38d82790d6e041c0868259046a444c27880b7025a0a7c8ca85bb012617ac2b580cf85e60804253409380120e741d185bb29ca53140c58c07019e0d2404981f908de024c0fc82f301be1c4410882af1436069c0e58277234508464bd8075259224e2049cc2718da32a40d78074805f007c02d8009005e024c06082110ac21ad412d810704ca02b48ee80ae84cb159c25a86f50c69096e02d809304221584017801f0ace0b1c34c825b0976029430d425b80b6024c1088561003e0b1c34c8449005e016c04982110ac2007c35a82c70d32479c24d86b70ace186c1328479096249bc138825b061909c600f809304221adc017830703b6174ca62818d013a0f5a132c6210ace18d413c8259061a02dc57a80d50ba616ec1b7840084b7159c31d42118a6e14bc10840c1803e0302108c01f0012042408782c70539024e02d82e9012615840dfc0090a5e0b74087409380b6007c17c869908920ba4049805b003e0be434c82fd05f600bc2b3861b037e130c108809f006e0624170834905ce4c9403488e70a510846174820e837f217c25881bf041f0b9c04341bf81aa451417e801f0ace002404f82e705c60b7403483130c6a043c6ce8d911b16366c6ca8d8d098a0a54856409385d200bc0df8009014e024a0dfc05b003e0be434c85670012186c052809385ba041a038c009014a041c084871b041d00be02d80c70c2212bc30784c7012612f42b0875d09a200bc03880b117860f2c098801f00120842038c093018e00bc88c8611095e183c263805b003e1a6c0df826500e2016c25e856109a2007c02d83cd09b23ecc17e85bb0d65084614e825b021e083e29680da805f1844257860f098e016c00f869b012606fc25e856104ca031ca4886470d560e1c3d585a5016200bc72181e104221ab418641bfa2c61472049c05b003e131c34d84af0c1e031c19c809309821584268820f0c8e0a240df818b040a4d0a0dfc05b0982158435584d106720d2c1e684d91f6616ac138892b00722f0c0df813105860aac21f420f80b6024c260856109a212bc307875d0672007c263869b018e4a1c26684e500721624107830d0797007c00483ca89cb4a1c02d84c10ac21344178818509b10f2e16e83ca89b3016c0dc934289a30024a7544cd895e183c02d80930982158400f92870672131c34d80c700122f0c09884cd206e0bc48a682fd0b560a741e684e5021d1336098805b003e1a6c2c485dd061a14cc17180da8127024c25744c7895e183c3089066895f184400f805b00121a6416382bb020e0434298899e874b0e942b04487985232ac1d68cc089033214637816f199911ee4bb897912fa084c5004059910a25d402c89c4886310c44ae443f8302131c21f8c4106b2251a0dfc3390012267421981bf04a510c64aa887912c625640a189ac81d303a421889c888eb09ec10b446f98620734630444595e6043a21fc4c7199e3f4c29d8ff888770bf4181829c88031ff406780af228203e42fd843b159e235446c88d711a61004437443b8ffa299452c8a7714e2228c200c40104850ad600f82b5053910c607484d90bfe2962212c00321c5051e00f85670d6e051c9ac835c828f016c2608bc3051a1582011c037137e270c46188850046051a20fd3730625107600184ef039a30bc618846d186d0e5600f8c3d19060e5464b43d7869200ec2c5801f0382081c61e8c83072b33542808c5687130eac666417f962a05fc4ba43778b561654a8a4363803e361c6a38cf31a6614046854361933a22f4011888086bf0bcc41884a6828f051c63c81470a7a312a1abc33316190cfe0638188866b06bc21a4333803e0bec180829c86430f5c058431788163082051c00901450c5600f80090d6e50ac4754111818e0442189cb830a722352188c3211c050c3e99280d284a3007c14a8ea2838b0d2461741c18b0a00dc0c682070692325a0dfc9a1134e0c8c4ce4173934626ac19f899c828b13048a0413780b60ce489384b11759040e10d86e8816b0d5c9c692ee80d7000c32c908c8083000ca4a4035835e0512002d0432432488a001c311008202d418a8003000a00d40e28fc68007000c002c3150622010418980b50889000e0028003033e1d4481e83150622010418980b51f7201ac24084831f9639d433a8f36816b0944035c041062a0c5c1898fe100d600d48a2406b80820c5418b806b200e40240018ef30ade3d52035c13700830144020839c80670b7435b402b898a527a001c1bf00060c5c18981730055000e019802b062e000c0df830f01220702001c003228a0104019907500560c5c0e0804f0169000e020803320ea040c0019397062a0c5c199900706ce46cc287806a866700cc0818003272e00ac18a83170666401c65e833512c90cce18a8317200e16fc804432183aa073c6de41c18b5e0702001c00322890c3e019804120ea0c3a0dfc2510065040e0198041066e00cc01585af0082449c0818365266a06fc220830f8abe00aa0dfc033005616bc18b81bf01220702081c0410066449c081802b06260c3c02781d505250c3e0199323072905ce0e78f4682070c5418981730065028e2068082806700ac2d783110302) (q (ReplayFast.packedGroup 6 0x100c204839d012616ec95b938b036600ec1c1810f15ee13c2049c0230812100c205800923e2154400f8093206e028617e86b6812707840118551003e024c03f92b70b0d024e034802307da0024219894b10f2258c4a7890f12b207b42d8852707d21caca9c408980e2036c044914500460024101840d080a40dc040839d066e4e2c034809301a6028449e888102e626740128c38814345140c08311013a2f1c068826f07ba0d54503409d852637da049d38b0046101419b8bf90ba206f40c1408980e2036c13e8237004645142a8801f00b6159c004809301da16ec12b92b707ea06cc1038089271646549ee836f012e00ec207815b021e041c05280a70846186c19c84f10d3225841df864d01d2164481740898b76070c0118009065a488c186840702363ecc08381090faa022414783771e1a33346bd823f1ec5025e103914504d62f1c6f9409380e2036c0118551003e024c12b86b68127008c2a8801f26c101c605b8023003e04b4065812f019a039c03883030076080c9d080230aa2007c02d85670c4218d435b86450b76070c89893dd0126100c2d5869b06ee025c713811f07fa25e204bc5ab00120e748a2801f012e04341d484c51ada358459583df0475025e2d58009073a451401183ed014a029c07c9127086213fc02c847b029a2d7c58a81291ded024e8a2802307da162498f85fb1ede063c04980a5014e03e44b084310d7e02740a180971312260c44a8984813b22344458887110a2efc14a822c812f45140a18097004a492c0d78a8c812f008c1f68a11142a090c50540938046103c2c491450aa2007c02d8009021a13c41df869b0c82149432682b30d7620a42839303235243cc16681b10b22492c50b407181ce03348a2812f019604b4011855107da007c2b38009206e07740388635094a1adc18686450b762fe414f811b08121744202931f031e0e742fd8f6f046606f429280b30c820ea408a81ed01fe044c326871f21e61aec41485070dba0b340a0808c80e3007c9d0402f837a07543a08b5f12e5009e0118099030a2d1a011c05b004e008c0778561001201c4017805b004e008c07782ea80e3016c013802301de158408d8537003e00240df8b0e804f02740118567004e01c45e1863505c64d62038c05b001201c404b856101262dca04bc0eb004501c6011805b16b200ec04b809d004e1294011809301b601c489c80b2812f008c02d8009097615840538093005f14bc0844027813a008c02d802709761584017813101b609f416b80a7017100be25d80a722060ccc05c4027813a45140138023005e007c2b381111786185c06f910301e6153c21e8339028e162c9d08fcf05f20bf411a80a1037203a4034809719ee06bc6d840df85f60ccc06f4111813a214c00f8131025e1ad2076c01f0b764e84410409d8046016c25a8bfa810f00244de40278046007c02d8009004e12d42b085350a5a2da404340278046016c0048027013a13042b0813516e50276013802300b6159c088863504fa0b8c12c86d9025a488c297856101da0272088c009022223ac1738111804e037e00f800927422dcc35a4027804e159c06f83570c6a007c9d0936316c2021a06fc023003e016c096904316c214bc5ac40278046016c26080270ac100ee00f843a804f007c01340238046007c01d829d056a0ae4056403b85ba008a013c135010e14bc5b040238012009c087805b05d60024013810f0046031c00f84b9228219249d040278046016c01380f90a620e92013c52f00b6008c013801f0ac2044435a4027841e0bf402d8023004e035400f852f05c60b9c2b08313097a044435885bb05e24ec401d80690389009e296802681a736bc0fb8da71b4a0f744d140cf82362cca049c131026a4dca011c02f003e016c2b380cf0046024c30b80b1228209e417d80d30c6a4d22069c52d1f0d024e01182a9019d008e04980cf01f200bc2b38009004600ec2c5809d01020d2404f80692266105c0588619154e03541db86350345027e00f8c15186a30c46238c33187a00540d7804302de0a5455f409d813a49b404340238126033c07c802f0ace008c105809f010e034c553861701620a048a040d3803e159c06a882f0c6a14bc7e740238126033c07c81a70236159c0048081006e11d48988217031a034c0348307050215ac0dc80b1154e0c4c31a8d8d1b12065c1118022819f069c049811b005e007c02d85670012043c9d0853705d215840ed813908f2462406b84a5061a450425b80cf096611d2067c1a70012043c00f93a105d214dc0ed813922e2016c2b084790ace00bc0499189094a450425b811b074223041e683b50b5a193412f8429061a105c05b849b0d6e1884158803b013a14941a480df0e26207c0fc935f12b60d7c06781fd0cfa311c0e68c8c83fb32ac637940b196d07e6325820712c20ddc1f982f483b7007c0d38009021e14dc17486b700b615849d083a10126046c017856703b60c340dc81f90c6a469425880b103fa540c14085ad152e14fc1a485eb040e0ddc66641f98126046c00f81a70012043c29b82e90d6e076c0dc830d00ca16bc02d8561074200bc992827b04f2451405888c1096e0f3401d858b0a7e0d242d685eb0a4a081c7bf8960834f024c08d801f1665024e02d80ad0126158405c82dd056902e60049500812702bc056801f0ace) (ReplayFast.packedGroup 6 0xc52016c1c30062008c2a8801f005a2fe413f807301360274044809f00760394052840b012601a40b682db1eea0a5403640a5813600c40118551014a029c034808b0271029e011840d04160cfc2c240a5804616242068348812700c401185510012102c2018069073a04e40458092807700b404e80730386008c5fc81f701a200ea04fc3510045027601680730136070c0118bf90062154400f81d5092a4dcc35886b705f60bf41718189062618b43b0409b8062008c2ad910317860a1c3b040738386008c0168bf900120df404d840d080a074c2ed8037073a1d6c0b381bd01ba01cc0ea80e0813700b45fe802306fa070c5fc80310ab6154400f85890b0a059c04d84070856038c95b807d083e015424a81d5013d026e016802306fa16240b3858517fa070c5fc80310ab6154400f803701ba01cc0ea82930d621adc071864705f253b40fa916880e7070c011802d17f209fc0188551003e00ec034812105b601b41288073052a3dd2036c9f300da222a039c1c3004600b45fc827f048a1b3a01dc1c3004600b45fc827f0062007c24a8dc51c5a091414a86c702c500b60e1803b00be16ec016405f8046102420681d3006e0a1c947402d8076008c2a8801f005a100c203803700720a1c050818a805b00ec0118551003e01cc02f802d08160294a62402d8076008c02f840b066e00b202fc009073a09fc01d81c30062008c2078069069e0dd41b581f7062212540c0809d21ce000c2368dc48077000c0e18031004600240c6803b0136029c02f840b08060e74039806900fe07dc18884951296258c4a78011071e16c46e2863104fd01ce018937280bf070c01d80a70136063401880230ab6154403984070692440c5e182fb0272017a039c1c30076029c04d818d006200241ce833726e601ca053c09b031a00c4011855b0aa2007c204840d0692440c052c2fb0d6d026e0c680310046156c2dd85d10bb21024206840526e60d2419b80692206450c04d403b8386008c27780a5011216ec204840500750226018801f1882321c66d850118b500ee1a58031072a00241ce83370176107463d8c6118fa30cc00c8353095500c6011803b00621024206840506960cdc01b9223011217540c68349015a029c05980b7128e21e44a7806d18720d4c61b40b78166008c018840d0076102401b9223001210141ce80890baa06341a480ad014e02ec2e88337069613e43b78a07111a280c0369440816702b405380230062103401d8409006e02242ea818d0692488c10f8c82815b02242dc8030814f008c018840d0076102401b80890baa06341a485d1001210141ce8337069622f449e89a1133a4b2408c876f071102960ea826e8127024c43c409f803e07842a3809f06ee18448f380ac813f3c5c01a8f6c80fb008c203807c806300c404440938126268c49e8ddb19720f7c661409380da233c4a78021039a321a045c02305f60bf40c49159031502260118551003e1adc1748088806300ec05b80230aa2007c02d80090b76070c7e782e70c4245c40448093025a19141ce9133232a07749ee840f053a07fc2d5834f02e21a6c1bb803101ae18b4242876109e20e0c0868137082e114434183fb0116027c240864a813f025c5af83df1eae3e6477b8ad50a11025e45c887f004224e2045c09f023e0ff43b28b308063008c2a8801f046e4adc3b08031013e047c3b28938806300c465b8ff71dd23d2c5af8b908063000c00f803101163cbc7b88aef25d1022e0b290db0e7a0f7c8448ef7256a35b2018cccd1af63d8c7868011011605b40184093803e008c2a885bb0076100c2039223006e44c42c483490126035c11b92b7040e070404b8c8309263352049c0030046101c01d8403244616ec01b913106921624173801f232a0a749ee85511f9e18b410381c1187a31b46418cd5052a43540a98978811300ec00f830f01a900ee073803a805b00241ce8023081e025401680730b760b9c14640738b12021c0c080731482281c4a785710eda0412039c0870b120d2c0388089128e243c1a98073013902260f0834b0112247c14280731b8a05bc069408986a615c404e80731261021e0f085890696268c4d9899d127a15c4038d3d500e240541ef8ff880e30f9c1f28fe2807701c40118551003e016c0048089007610141ce8087090a13c408780cf0211021e0048023080a0e74043840d0102102419b834b0aa2007c02d8567012617442ea8b770d6a4a1c17c84a30d36528ca7680e90136056c0f381df162a049204dc34b0305024e00f94ce810f008c2a8801f00b64acc043403b80e2008c004803b0806024c19c83bd016626f2049c093014a078403880230076101c034855b00b6122420180890012026c08780b3019206f408f897312f621fc4c582ab013a048c0c0409b8046154400f80328077024c05281e100e200241ce80b3021e042401d9037014e026c07d912700d216ac07081148167024c01180890aa2007c02d84f1090a533a052c0230aa20c52049c08900e2008c2a8801f00b600242dd82e70d6a12140499223080e0e742788b688127007c2dd82e70046154435a862d0ab6016c2b3800906de44cc0ee913127ba06cc01d810f020e13c405280a7073a032430d840323ce081c0748d7d1c363c440d7815a811301c40118551003e016c2b38009228a036c13e808923e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe740128021005a00c4011837d0eb6103c04a807d00aa0d8c0f089731692268201dc009073a0094010802d0062008c204805f0baa176c0398337037a028c4d0802792e62d241b14025805a008c02c8027004a10342ea85db00e606f414c40278042008c02c837d004e027c2b5801d0062156c2a883ed0012101420384d700760194041808105b216bc07180891efe2234449807b11310226010802306fa15ac00e83ed142e2904530807b83c60f4c03d403b80420164013803b0042008c02c840709ae1014013802d0062154400f85bb010e0be40dc897300da4adc0348176810f008c20285bb0aa2007c35b40598042008c2a8801f00be00942018407006e00e4143818b05fa07fc2dd86b6804b0164010802d004600944d08fb3010e026404a803a810f4e8c0de801f00120ea48f38a35010e020407b80f913e228b43338b42810f4e8c01689a10062008c2a8943103ce047a02cc0230aa2007c1d18059037a169c7d982c50b7601fe05081b880b30e8c0128009073a008400e8023003e16ac02c840f07520dd48f38b151322260443f898b00fe01940408af901ee03e437d897913121f7c0f4407f805a25cc00483a3073a00c401185510a3e50c40ad4059874616ac0128009073a008401680230816026404a8337162a25cc01dc2e703b9009601080310046154400f805b001216340de83770d36479c15d82f90752041c04a81388043000c0118009004a008420484050baa17441ce83370076016403f83b3077254c476981e51f8a0a2c021875280ff016401d80230042101401285d1037a06d44be4059804600842068405004a17540c684090ace0164448894b0c4e281202cc03b004600842068009080a00942e881bd0baa06342048337073a0d2c5a4897b12722414129403b804600840048405004a17440de839d0baa06342048337069601fa010c0250b5e00c40118551003e16ec7e78021031a44c441781ff013601940c48301018e0ccc140809f0062008c2b3863524c616141b9840b0012135c1ce856b0c420fb400f805b03723ecc34d8377271200ec02c817f08f623345178891146207cc97a403b845e03c2010c0250b760b9c0118009004219142058407062e0d2c1ce833700fa3ecc01d837700ff01fc4a3894b1272121c58a8b5f06aa354a03fc003005a007c03f84f90b6613fc0218261219a0a5478e403b803e00248f380c1020d008600f80230aa200942dd8fcf0062156c2b38009004203748818bc301360c1c1808333050609f4899863500ca020422a81210076088403f80870372022c20183ff10260222045c01f00b616ac34d837709fd022600180310042026c0128bc30046156c8818333050609f42dd913300ca00ec110807f0012020409080dd003e15447e785670c6a11540438a8d018643749ce8af709f20e0c00982070d9a012c6b540878086000c043801f0186437438386cd0ebe00545cc945518c1021e001800f0f3501fe588870e8077000c3fe802307da258c43c8943128a25040a181fb27b208a436e92850119008601285bb05ce00c40118551004250c41db93dd00fe00ec45b8b7b0806192a03fc5bb0062008c2a8943100120b9c00f9195053a043c9ee805b0ace0d2404b8403073a16ac278811f0d362bdc0f38377162a0d8a01dc0250b760b9c01093dd232a00c4011801f00b601fc20185ab0d360ddc61f8c9918b2335c2808c848043008c004803b00420e74201834900fd008601d80090102008c012832d003e15442dd8fcf05ce016c0438349080600849de8587018e0c342a281bd0d2a0ddc27f811b0751008601285bb05ce00c400f822116220224122808b052a008407b829d01820adc1d485a706ee34ca045c01f0115022658880310046007c0e483570112008414a808b9ed605ec75e4021911600844634089962200b400f816d02ea123c78a40878076008c03f84030112046402580030e1e00c4110802d003e021c04582451766413a045c02d003e022c5d9921c811700b400f816f1732424a044c023004a007c2a885bb1f9e00c402d93bd0a8a06f434a83771932316466b8c8518de13fc1228334810f00b4018801f0442021c387407f805a00c400f858904421c3c03f808799aa47d4641407f869600c4011855b0aa2007c125807f01c64adc46c89e7017a298203fc34b0062008c2ad8551003e092c2b880e3256e232c4ec80bd142100ee011802500ca16ec2d780310ab615441f6896310f207ec01d8f7f011e1bec381882b104617242c6807f08060d2c103858f01c6256203fc1bd0c9500ee43c896300460d24201894b0456025c017cfb3037900960118551003e50ac0048023004a00bc01d858908161d8404d809f005a00c42ad8551003e24f40418ddb00da038c95b8069083e30ba01dc0250136008c01d840b014d00ee0118551003e022c35b402f804a026c04f802d004600242de8409081a10142ed8073066e0e744d1808306c20b7c04484db037a04544b98167005e047a012c02d004600240c6803b08121034202834b066e0e7403989a3110224f44ce8083004a1dbc03840738046103400481e104aa04cc040403b831a00b40118551003e002401d942b086500ee01d80230aa2007c03f942b00db00c4004813a8077063401680230aa200242058407073a0c54043402d804615440e1802d08ce) (ReplayFast.packedGroup 6 0x1bac0b2816100c609340b492fa83af043c0eb81191a8109468dc8744842f17dc56841ad842e10920b5c011002a309c60b9091185501ce039800c820746e406940ff87ce075c03e40fb8096042a06ec10301b903ce612822b1995036e00a80f281b305b40088003018500e607f83e70362073c02380ff01b603ac06c80df01f600e40d682d3102e05ac37893b721de4b420a8c043045900ee01d815100e1076e1238346809f013c006419b8086076a079c043035e04440e687450eae05940cd821301e5092e028813081b7011c0e6945901b5090e1f381d721b6440411b8452847f368c00b8ce284773b7c00b8d22846b519c855846124c908ce0078d22845f003c061422d802e030a090c45502425492115c1cf023100a62bc85150051020e0e1808281031f4c3cf808129b108a61f381d7167d08860a780328207040c079421f9c164ad46774217829e0802108cd51040e378a107c1b10401082e11180f28413073c21240f5835e03d2103c015035e03fa09dc1cf027508160b780d8840705bc0a4420182e62f720fec22301e10186030810083f7110c0804041848e0102086c04b039e04320e0c3dd038107de02483df03ed07d61ef804903e907e614a814083ef11440c79127069e0e8c3cb41f58d8641c20f9c3dd255e07b62148bd6834f012c0d341e9852a012c0a04153844610a40a941e7885a519a0f1c04b01c5077e0d790b883b7005406141d388c24f220e4c3ad20d107161d68bca8283021c06186d7028206820e0d1f9243606320dfc0eb010d06ee14a8124837300fc00641b3a21e03420d4c4cb0835069e1ee8ab8834700440614197839e06561ee87308323414c068418d87321ec406d418ba3b6449a0c4c1b1030b4bac0434183863203320bfc011082905de1ee921682e71b5c0434171819e1d120b1c3dd039e01f4068415b839e0492001c0030329054e00192128293000c9424147800651c20a1c003099105060018152801300248b340d98006036209fc00307a904ee001924c8273000c85041378006524a099c003224104c6004910480cf000c033412f80122c2a094c00922510496001904e8247000c7b9411b8006212208cc00304c104560048190822700240a4411180064c2a087c009259504360019202820b0024941406f800601ba07fc00328b503ee001949881f3000c86a40f78006082207ac0030ea503ce001905881e3000ca3940ef80064e1a076c003175503ae001933a81d3000c93c40e580124912071c00323610386004915281bf000c36240dd80061b0206dc0030d91035e001917e81ab000c82440d38006158a068c00321c1033e00190d2800f000c00340cd801246d2065c009224503260019094818f073c1ee807c8187000c8ff407d901e530a039c07d00e50306334923b281102f619c94e52996111c1d340bba99645cca7240b984460afa05bc00924ad02ce00181b10ca22eaa056c0e724fa4152053c3dd014b000c0e78810801b002400640a3852a02860019086813f148c1f5409d8096518204dc3ad20d2496494a4099875a011417f4097885e0e42046c3a3011902560b6824700e1024e2288100811f11842a4408d834a4c42045c003270e19f41d192390c150226001907e810f000c3ff407b86ce01ea040d251176d01fe232824f249251743a28743215620cc1dd925c80fb415403e923c80f7415491e807b00fb082c13d818a80f70024891807381ea479202ac63700a901c600191c480db00242b44069800611b202fc2230075016e2208bf480b3000c8654055a0a640f41a2938f02c500ee00192d68073000c84c403780064b12019c003251900c692183dd240100bea7286370c4900b6a128560804f000c846402586f21352011c1cd260900861d1834f1589007e1ee81cf01690026004802307da15442ad8031004200740138403080a101c1a5803700720a1c00f802500ca020c040802f03fe09cc0c585af29ca15ac07180891efe17144468893113206a440c40258042008c0138403080e00e4202802503fe16ec01940258046009c012803b0042100c203803700720a1c202818b061a4c6c0f08032804b007c018802506c5007e0108023004e100c2038039080a00b400f805b0b1a00bc01d869b00aa07fc10294fe80ab016c2c6801f005e00ec34d80210046009c2018407006e00e41438405005a0c340dd82e729fd00ee01382f9232a021a017c0210046009c2018407006e00c42ad8039050e0d2c2028025003a154400f805b00120194041808103fe0b94139818b061a16bc2b584d7053e046c7e780e30c8e022434a86bf1efe223444988a710e62264283813f02261c8c9d940278046154400f805b00120e7401d80270b1a06f41bb869b0582479c34a82bb021a1f5c27840278076009c2dd802f007600940168031003e16ac6a38d0b1656455469940278076009401080310046007c02d8009004e078404a808105ca0b643e483030b561a6c1bb8d471a1634cc6c394811b0100ce01689b30b0622044d18025004615441f6801f00da00cc48b8069133614ac602402780aa009c011803b0aa2007c0de85a7058a01fa013c023004200ec20783750012020c01689a1073a009401885ab004d015601689a3007626cc02c8009073a009401080310046102c04a807d00aa0d2c2a383630b7e01c202cc03b0012)) (q (ReplayFast.packedGroup 6 0xda49fe8d3684d309a4156c017082909a669c82c904d2529c69b426981a21fcc01387fb01a62dc4332831b06d234dc21792a927fa18e485a939f064a148422c86050aea0ab4134413382b206dc697411d82660c6c234948502b23ce42678f45052a00b6a48802d023a0af43e6413382663aaa0c2c1af034104ce025831b1a5206bc09983691e8a054e14a81848267032c7a18f4102662ff487d81531e750af6875866a857704dc1f2806700ba418a02ac05500723c0215cc01726b50ade28280c2856b3f3c98c42b3836a00ca158c04b25c9081600b8204838b079406141b7809606da0acc0e502b106de00b81c482eb16cc0614159836e05640ba427384e63aaa0dbc10f0636003401f81b701860abea3c8d4d002a3b4a155cdbd0072369a154ce3d0072394a14fcefd00823aba14eceaf00323cda14ccedb002631c210bcda1003237320dbc217273a41740db4293852600640098c6285272e7475f427fa4a609fa0dbc29309f606dc20a823f847e00641774293836e0a22146c28d1862006461b428d8022004c6d14289882a0a1e1438011002a3052143cc31001e338a142c50d1a02003c62742839896003c67f41b7882a06dc1418e370032004473184fb18990a0e14182851c961264724428580220a1c142803b848e00ea143c019008239e2141c2831c690a1627d8c5e85070a0c27d801118950a0e00a80191a0104e609c948285033b8400b8d2484ff40ec755427d9a4a003c63b41b782ea105413c81b704fa06b475f427d8a0201047ef41b784f2105400c80171a22006402081b684f309e420a827b9d5600546944279882a09de00c8273802e343a138c29502b509be14a80c8814b0f9405241b79c921404791417597c6110483a817524f618f43a781b684d747f406942659b66006c6d64217842e032a12fc29507b505d62aa8174817b063c05e425980020992128c3c11f6d07962d981e480130c7c0044123875a048a033c04700cd0566241815921ed06469588eda82b3120c0ac907482eb047498a41339e86393c7a08d29049244d2059c0d5209a012c1d580b320d500a60ba8359167600a497740f5848e04fa03dc31b08d1015601c80550636451422a807b08d23c2203dc0391d8a0154123813305923c1a02ac03900aa3b54282841480e30f743a2881529c62d2a02ac0391d8a3b940898f09007202c46d4825129cd00e60388039002a006403d805501ea42f46a840f5802a35ca038c03900e2064201cc0f500f6015401c810f082a039480340f584b2043c03d841501ea35a212cc31f04b1096e1018fa280f7096c12f819100aa01ea038c16f000201c203dc00100f6453a12fc41504be042c132c16f0005097e0a3825e8323096c0c84263807e04c20c8c191082a01540878f791f2e00646a080f5808603d2130c01500862b2c95a425f80aa043c6b5425b86320966070803884ab0c6c070424d848a00ea02ac03901ca015203ac1af075a01d20c9c0110215015601c80550163013409840558162005400c8d4f0162093412a8015003200040c980551aaa1a7c6ac4255807202c402680cb049f005400c8d4a849b0644058c10f0162093c12680c2849f093c0a38c1e849f503c1274253828e3092127ccbd0216010c611424d82da000a058c4150161088622a823703bb0f740e7906e829704b4073832123c904d622a810981ce2bd2058c039009a0034058814721f9037602684e7026a0422058c221021e07740588d69035e010c07880dd019e088c1dc8757201a40248bb814b201502c601c810f00d2051c085820b0436000c0b38d05025a039c91e952501620d3c22a920683bb3e546a081af00864fdc06787930e721d5c0ee91771f35088601c804d0196043c0a38d5c841711ac19d4057a4d62b142a187af069e115481e80568297173c08086890852052c2d34205800e1edc1d6839724b217020eec1af01ba44ac1dc81671f32532c2e7834f02d24b647ce41938442082203dc16f00e3050421280d700e2084c0c9908902a900e610281dd0022005400c803919d2305403d820b19e205bc038824719f21a7c1048cf4841733ac85e8cef00aa044c67c407b97fa143c678807b19ee4244670420583ba06b60e681ac836706e4a30405588c2091c0688055036507fea218149182905c60b894e683bb043c01c81bf082a07746f7946b19d90776676831b008606bc1b4820b1c09057e2d783e703c226920a7c3df00920e4400384ab26fe1edc191839280af48f482d918c807300e400a8ce7021e00e40c880151a82005402b81431a89015e1c281cd002a1d6c5fe83a31a7e015c1ef814f02bd064600a80191a7900e601c81911baa05bc0a48ce683af53a4a3d83a30b7a211a0c8c039040a081c6a2408d87be01242e781cd24e61d443d7819f011a4a6a0b4c1010d121e042d341618b7a4eda01cc415007101fe230826280df06442694039818a043c6e8806f021e00e41078f990d3e4c6498d85cf27ba0774a3d81ff060e0ac48d694ca807300e47cd406f821e37440878f95021e075c7c48f9b063611a41b48f9f1f3a0584733806f049e119403f88350c52059c0b6863706e2324a0b0cf8906360da47ce84691f3e2fc45f6836d06a2011c0e6820f1f32173c3528fa90ac23de4279868f085e169c2d483a3034a0cc403a8d410f1a1e3c1128227207a) (q (ReplayFast.packedGroup 6 0x3ee17b80d081bf012c15240c79dde006c77440a782023bb203ed2691df5015e0958ef28063098c75a4005800a015a010c0d120a60d14923918e800b01f406380df000a008405381d509da1ef422a8030814f012c11f81c080fb031c03e80df004210540af80a703aa012c0dd828080fb001406280df018e001401083dd02c601f402c84c525161ebc8298343082a0c94831407d82ea105400b807d01f62cbc7678f2300823af20bac3dd02ea0164262928b0f5e414ca268c3118ee097c6314175882a0a4c13f828d002631dc24c8c7482c73afc7708da3052a0642053c0a71d51057e6c48db5042e52046cf41218242030a063c0e5000902b60e7908e809f0c7c0274005800a015e0108edb28da347a002c021000a3b54282946b1a3100160028021015a031c20a817700ae058c86440c7815a031c7618e37063a118c0f5804f1b41031e06380c324c2043c71e40c7808633f468b94fb1a1d02b671c8ebf1d56118c12281dd003d015e1ee8177255a3902002c0051a32010c01082b71da90016010800501be031c056804b02ea069c0be815f013a015c00b83250486338a0afcd9f03aa057c234417d80963af46da809d00ae0c94121417581ce04b457a936f23c9031e75581cf02ea368c0af80c682eb039c0968af504424792056c0df004202b40e9823b013902b675f80ad1dbe3aac12381dc8243011c0218ce281f70f9c0ea817d0242128206fc0df01f6005c0878d1681f7043c152943481bf008400fc10f1da5001601080051e0a0a6407d80051df2001401082991d9653c478f8eb701f204146d74005800a007c0258174818f3b541ee8ebf257652d476f84691dc1007e010800518ca3aac00f81e51dae012c06380de800b00840878ed31de631a40098355047a369c0028e3d054a47da002c021021e3b4c779800518d20d540098196800b115423091fb1dfa095c0024197854a087205ac42f231d02b676a84611dbd0086010810f1df202c40818dae80fb029c6cf4059890a4a92010c05900420c640708d1105763682039c23318e9016601081a280a7003c68b402180b2014c0258441224e008419c4053821e014c02c40719dfe126477e405381ca369c0298d1680b30164758810f1de602c46d481cf07ba065a02cc31900e201cc1ee805902ee38d413681cf1c9252d42348e4a80b3012c05882bd03e611548c6823700b101ce0878eaf00e638f4231824527da0682039c10f00e201f42ae80b11d5e01cc1bd80ac80fb043c75783191dee038468b81bd1b4e07840da822880e301f402583dd063202d4058858d03c207b415e81cf296a076413e82bf054246e42de87450eae01c482090a52306090411c81a5054643bc2d583f115790afe2348db2857b040c6cf40b5816202d41ee81d5032f46e440a85b6816b367c0cb8dac80fb043c757810f18d2073c18c82bd016a4aec77a8efd00fa1d440588da723060a542348efe857b0f9c0d041d9809607643a494f4856719643d942a58086345a150c3dd237220549db429d82e6098a136c04b03db11840f6847684d30f0c83a421188c20f0c1084263808651d2029c0d30dee010c1f381d500ce53dc02992d0845f010c117426181ae19f41ad4251852210dc1b982510ac20b5423f839e84bb021c14a930884a7010c159423d87ce011ca7a421195ba449c1a7842921860d120e8c3c50739071e0878ee28347043c761407380e606860588da680e70f9c02392171c7a0c64039834f0485052e0878eae828f1154874402d8342052c0a3812b04c6068c01c802d0352337a0d0c14704c600ec0a54153835e08f20a5c14704c60e0402580c3002a00b460d4147882a00b40f2412b82b20444025802d18d6346400783e0822305fc016811102b2094a088c159002a309203dc07b010a3b0c0cd8d40810b2f8c03d808517fa012c088812b045a34446a2814304aa339a095cf7d1d7e098469e411182b23dec7628d4304222ff47d1408597c60954025811100f63c945e98bd11b6e3aa469381af08960eb485187390eae42ec04281a104da071c0e882a1245243e43348296823b515c673411180f602260ac8f2a80f72f8c016811d1da601ec08882af01120c6c07580f90fa61e4c77f8369054a3bea08ec02d00f6047400c812b063603840a38cec825700e406d80f91ae1047603d802d00723f3418d82af01c203e46f0411182b23bcc01c90111ad20a5412e816f17fa401a044c2551b4d01ee03d802d1e6e0a74757831b1a5a06bc57780891eb60da40a98f5c81134aa4a2440638256018a03dc02d02b23d5201dc03b018500b65f1811d00f600b415f8269002e503c1d6804b0246034c04380890cd210a408887671c96052c6da426980f609a4a078bfd1a3509a615f802d009609a415e81f904aa33ea134c087028609a215fc02d00f60ab401c82bd810e09a412a8ce284d3433c02090411a4608dc1228cfd091a4632099c1cd03750476025807b005a04740db8132842305bc225413382b234640fc8d78823b05645fe805480f700b403d811d063603845fe82111dad047612a804b023a0a540a08da301f21264280823b22e238e208ecee1028637b203dc02d063611a401c8edf008209546d1402d823a09a40db813300f634ec14a84cb290a00b2134c13304d206dc69d84cb052a046a134c269036e0c6c698941708aa) (ReplayFast.packedGroup 6 0x3ab4164803100463ab402e84571d5d01760188eb900ba3aac2178eab0246343a02ec03100463ab409b8d0f001e2f8c6304041806201040a54049852a01aa020c02300623ab40d48ebc80630104018802300ba0124775810f1dc6045c93b8ee88093008c020803100ba01240878ee3024a024c0c180c68093043c77180491d8205c434f8eee80bb3b047788bb9177a17ec0e680f9052a126486c8eef0eae41b4855805d1dc6060c030405d899652d48399357253e0f8c1ec84fd093a0ca488f404188ae01ec0188041037e04a40f240418082115c77f8ec300f6014c07c4041806206fc22b807b0472079413e82950932436422884cb00e6534c3aa4031804601740188ec1011a0104092c2211da1010608980411ddd023608781371dc50176087808d00ba3b4c023807b02c50236087807b00ba079409b405d80ba00c408780471d8601ec029811302e23bf202ed1ef009200c4087807b00ba044c04380c3219e539c039405d9d8e318c04390cf095100c6018808d024a012433482012812030c02e84e2824b3b84024822d1a490236046812517c631dc04390cf09523c541b281470ab1049601881a9011902de1e491cc811b00c40118ef10092030203fc37b017900c601881a280c3115c7788ed1044203e2018c061006200fc0f38281018500c601180cb0061018612581f08063079c77840238036008c0188eb100c217bc0878ef307be012405b812680c33ac4762800500fe3b540308ef307be012484192ad1e060234780406180c23c2a03fcf0b00c23bcc8dc875700df07341764061822a1264784403180fe01241ef81250062008c0378eab02663aec841846100c23ad2099c079024901be0c1806f1d750496018807f16823af203fc031004601fc75d808f0315020613980c280ff04547574031804600c403f808107be07dc092810108524abc23083df000a3b7c956808d1e25049602483df00de3b7c8418f1a8103008c018807900ff02040fb81328063043c761810f00623bf412394e70e8620cc0cb403180f200c4092807e829f537c9f740318062008c09981151d8504e6069879d064d00c60118183006201fe76182351d9900c601181830249008e002801b004600c403f8eb11daa043c77983df00920154841808d1e05049e76a8ab5000a043c779808d00a901fe03f803102963aac139814e80ff00c4011812700f201fc09c800480ff01241ef807f00de420c76f4139811a04e203fcf1b1db201fc78c413987be01bc1368ede824f043c7618023021e00c477d8ed3085e01e477e94d92182539a03cc69f000900c600d8127006201e40478eba8063043c018813880f3044c01140318046011c03c83df022600c408583df010e0ebc36b805d17b901e6087811300f100c669081db1a45008e00d81650062008c0b0818b9d56011c139943482c3008c0b28133808e04cc140810a8047059400d802300633ac40f38f0a8047059401180311d7a3ae4757829507be132c159928a8063011c0998256804705940118d0f1d7a0a54069808721561b5c0b08030804705942c080870dae079c69280231e3905960b2801b1d8905960d1808196823b3a038c8c11cae158200dc01b217a01c40ac8ef101023ab2038c0712212006a09ec3c3031501c600d831f027a01c4234807102ca3abc0f8ceff03cf011c09941658bea07d2038c29f04820594081807082cb040c757413d803604e60818ec2804310841bf84b929c9006e0ac8411003600147758ead027a3bc40108eef1d8213b402c813903d500860028159004104f60ac8081839a011c0dd8ec0803704bc0ac801b1d5a3bbc010c0411d81006e010813d0036043c04080791d85006e75d8eb500361244757413d804204f40928ec9040206d4688413d80423af47548eb5052a035482682631a1d008618f8021017f17dc036407980823bf2010c0790042011c05f812510263b0a010c07902b2068c02380d70fd6049475e8ebb24e23acc01081bb0be2070c2dd8eb90b7a2f22092c047039a01040dd8f2280430564755927104ee008203cc04700f2023405fcebd1d520a5409281c3263101e61ef804702b210440f383af01aa021c06990710a4213dc379904d219e1e74492927107ee127c0e68425040243640b2807904ce07c415182cb027a02fc3b9872f179e12645d8428d8cfa035c4058f4919c507ae71f81591c75049e12581031de5048611f812081f707541f3804701a607ac04380fb0dee117436b92d100f22d443da82cf2326049a136d2ad1e25095e0818efe810317dc12b4007800e020212fc1af0cb505861e191270852058211ac0510469095e1ef804903ce4fc48384243852a0622120c4410bee0d342458708847b0c74036423998c6003c6884233821e01ea118c12b035e42c20ecc1d9018508a625f838683af012ca5d4161a16613141cd411787ca075402381d7034a045c96387510746203c0b094d08443005c68a421d87865232029c05318d1085e00c80151ab5041e096810683e70a5484241ed800a3b8a0eec0150022308a0ecc0150681074e1188598838318ac4198026834f06c42ce40ed836203b20d0c1af1af5065e230862a8323012c0604185852a05ca095c295025505ce0b9812a82fb10547e6417780ae3b120bac0051dc9058e1358c6882bf001477541538086054a095c0430309)))) (q (q (ReplayFast.packedGroup 6 0x3e6480e8cc10172407a029cd3f1abe358c8488d02806b3fec7c682151d0100ce021804b1a09008e03f8033004603cc01180330786462c22b8091264600fc03f813d0eb6014c046803504e201ca029c05300ba0a540c98173014230aa02ec05d0215014e08a9461035a0a1a011c07f00a6008c04280a503d2401c1018d68814b096c6a14085a04e080c6bc40238632038401140739aee40ac03940359f4e04ec64a4023810a014c03f80231f2a40446fe900b052a460c8f7875101fe3f82011c08d014a044414a8023006a056c7f940a59f4e02946e9408da05a08ac6bc4085806603d405b807101f61abc29b852f009a1112029c0b100a601fc042918b0746021c05f80ee810b014c03f80330046021406d81f91f2e080c6a04085810a03040818e1f040633ea042c0b7018202146b382031ff9021600d808d010e02140b580c2810b01740758ddc80a701fc8f780bd023611440c18bf5024a014c09080851fce073c0914125810a012c8f781d8823702f48f7807f023602147f48f8901463fb208dc07f017a021403f91ef0322046a08ad005027632ea05ed1ef006603d405b807100fe0c64036931903861aac2fc80bd23160d3c1bd83a30229048e6ae8f891fd606bc8f441219ae251ac7f6411582420454091864f084a05b466241239aba3e2402181ba8243012c334811b0c9e10940b68cde8237066c6b340db9f42382406d8d7081f703d405b8071063201b407d845117ea173c98d931927ba44c40a740fb863201b435585f881e70f0c893839b098a10a4048909f024606bc13a81431ae503be01180ef040633b43348cfa81df37fc3348e1e817f06b4075403581aa1ec401180350eb60e8c05f822b24d635a205fd00b0206383a042c08501de0dec3ad83a3016203543d88023017e059c91e80f3045649ac68240f39d1e040c6cc40ef8ad60c640708085004602fc0b680ef0456056c07d8c1481df330c0818c40817f021c86782090292238467a4035806a05b407940358412383c01a8d768067092c019409f808e046a037c22300e500ce019807f00de027c8c583a3017e3e9480481e9205102fe069906d01de09641018d8703f202fc7cc40efa02602fc819409f80fe00cc03780870ece027c12c82031b0e07e46a3409fa0663ebc0f9902e80df03bc8c583a3031e0d3c22881b101ae03b484487eb0cf601bc0b781550af6086c31b861e80df083c04f806e81df06c418c80d7010e083c84490cf01de425c0aa82590406062410980e119cd03be04f9019202e0c247cb409f841e0c64025818901c2387c14a8dd480df02c46ff4033806601fc04386d700de3e94814812b1ae901be18c80e1006601bc3ad83a3024204a403f403380de0dec0c7875b074601fc18c80d7101600cc070812680670c64070807f00de0dec0c781210ad61d6c1d1820f013e02145fa844d23aa0f4401184f107da101c0c4803320aa2c8204fc1b101ae202c2cd80d320da021c36b80ef00960ebc0d5809f20e503be7c48fed06123fa2037c07f024203bc0c1818f069e462c1d180b1010e034436b9053026e04cc1a183fb024a38347d2806f201104960689053024a2edc80f413781ae42240d8820f0aee30d4623826f188903be090807f016203bc04580c7026604dc0c98cc0826f034c83680d120a605e40608e2682673e3c6fa81e7200500ce011875b074606f40198129810e049436b8e0104be2f72019c75b074600742b581b1041e021c0c480ed01ae00cc36b82a71016067c2cd81cb27b63dfc40c8ab721f2199c14b4127841e10640d34125818e034c83680bf07f60eba077c08b201238340818ff08117035c84481b1041e022c2bb81cf1872065461d408b810e1b5c06b87ed211215ac0d8820f0aee310c6238b5318760984077808b03560fe40f78227044a471a091c0d70402422410f412197c601fc8f7831901c2047e08f81212886052467941218402050c0d0411f81ae42240d8820f0aee07fa08dc1ad018504566b8822f198d03d61e38ac6818f012c0238e00817f132c839408d8c7a45aa042c0d1004e42a482984de80ff02c40034073802a08c2035c5ef03a501862f682d080bb0e1411c405383ba014a02bc15900ad01260ac81768083085c140403184ee09ea011c04703ad006e1c580848007000400140078036001c6d4831f017e006c0118007001236a2011c01b0062006c6da801b1b62008c00d80071b5205646d28005025e36cc6cf8da1048e0ac40e19319027e36aa011c01b1b6236b433e80d71016008c0208da3230a338a020c01b0091008e00d8db1051a36b2003c01b0046043c155804b000e368c1168ce28047006c00380411b4e0c7411f81b90036008ca308da48083006c6da80410996046a020c01b052a3682003c01b0082043c15580070306024c1324007803636c46cf8041021e0aac0258319004636940028da100ba11a46d980f5000e36ac03f828680bb006c020810f0556044c13240418036367c0118da51b6a010402e8da7022a36cc6d08211048e338c08f843480bb012c00d80c11b69010600d80410093092c6d34041803636c46da84cb00923682011c01b0046043c03d82890555008e011801b024100c60878da68047006c6da84570322369a00dc01b0062008c772804108ae3bca020c01b0062008c772838b02ed00c602080230062) (q (ReplayFast.packedGroup 6 0x95409140138072043ca068013008a015477181ed06aa02d4080869f085200bc77e40558072043c164807c808b015412a804480ab048c022833d008e00b4792800f28ae001a022c02d00aa1244039809b00163c9402580451a4d01ce02a80e502450156016866500e60144087803901e6015477180d720be345400b83ad066210a421780a680a30144793407380e601d403fc10f001501d6a78802d1e4a3cb404d80991a4d01ce016802900aa01cc01c80051dae044434f80da80ab043c02a812080e700e4087807306a64ab45b18087006a345c06b905f009652f4209838d065501ce01c810f1dea0ab468d40458bee0812005c02d0062002c0478d288017026c03a800b03fa03aa005c02d0062020403f81fb020210a43448045008e00b479c87cf1c9e02bc234869f2712002c10d80ab00e602f40a940af805a011c080842903f63ce423b8f42810304042148045008e00b403f8f3b01023cfc1ee8117041a003c63d80af00123ce2057c7cf27f204d47274081820210a4023802d03f63ce423b869f1e8501fe0808429022501d604d8045005a0202023c051005a08cc03a832f001e011c13f80c280eb01440168233013609fc0698255095a003a028cead005a3cd40288f47092246ac04d842900ea088c0fd80ea80a300b479a866500fe026c02880b327f501fe0168f350cca01fc05784291a56044e1d6929480ff00b479a8223085e01d603a8d2a805b087408981370046026c03f813d005a04ec11180f11a5504ee011813a827b01fc10e8023013604dc793807b02fe31e209bc023026d04ee04980ea826f08740934133808a50d2095c103013504a60148f26824f026c08dc0b102350496082808c8237040c00740eb9d72066c69b40e7821e026a071c0e5001d030608280068137026c79b8eaf0162021c007811b01d5026e04d8eae817f088c0ef409b8032023e5779434811b06fc007407383c20c6c18e800f06323cdc0c08073134901c68c6953d2a49003e0078db919ca043c1568dbc801f001c0078c33021e026c6de400f818236ec087813107de003c0d78006801f00fc0388085011a36f40078dbf017e449c04783a30cd2372a05fc07108a20212047d12702020e8c6e18025017d01c66de808f1b96003c6df84cb004e01c46db408f867a044c047409b8022026a060d1ef01822f8c61940c181ce37040698ce5010e1cec00380c101c64e5401f93231b85039e6de800701a62f8c0f18c32818305ec003408f9b9236ec007808f1b7d02360078dbf17ea2ff4046875b06f610a46dd90ab1f22362c82a80e723bd02365fe94671b7502166e3802319ee02146fc8de9036e043c70240859b8e021c36b8007024638c4042812b19ed01a60348028801f204c672808d1866003c6de809ba956030a046c08d1b72026c09781591b761104a33879d05220d3c06090fb026102366de81591b76034c67294ab0119026e6de85f1024a001c04d8ce4824b48346dc41238072001a090cf5500723bca08fc023055d04760118d5a82370054696402180a213ac0e8926f00410456097845f09ba0ad205dd4cb29ca02ec0c384b9028904461238461038103fe2b585cf014a298c7bf889a81fb008c6f640fb804639ea07ac05129d5036e76f803901b503ce76880391f8103be137802881d3538406140db9fbe035612c81f90051034672880d501a2394a06ac0db0b02396406a94f11cc1036e06d810f1ca5036e902841481ab0a5414e8cfe81a30e2c03d80d304aa362c14184ac818337249f28d8a817f37146e180e91b8102ce214842f015f3d3c0808f5281170d3c15c4029811600a405f811d015d00a605b832f0051022e0cd80be805302fc0578029007202dc060807b1942324c0258669075a3072014c0b702b200a422b8f94805302fc05780d70fd6021c86780d30f221b9c01c80b702b23eb419e808b016605b409d8fa5029210947d3802903864c647d140c182da000c13540bf80463afc0a88d10816b02d477d40b7810a34fc0cd80b6817b0a3c08340b79d82021605780bd016e041404240b7803206fc05b4085810a51da05ec0af010e00d4688402f88c253649f987cb069e464401740b981ca001a05bc19b19cd02be0578023033634f2057c0231d7d029693791ea812b039c0f2409180964702046c01729ed022e7c5801b19290216025948a80c312142f88061084d016618f800d00b2121488a407387be0f947de4071852a1962014c01300510176023804319c1014e023804319d100d6021801727ed008e011803900fd009604386d7260a070c06a87f9036a0ecc3be40238046039402e80250046110419c9075078e05640988035010a0e1c05784b101fa0e7a01ac07100450096011844100ba0ce41a780b7000e48340ac8bf5004a1384210845508fe034406b802720a6422483e834500a64ad401a405d80e6017408f800680e7008c220807306ea0ce2039c02300e611040ac808b011a41d48ea83d10aaa146486b8496811b0c1483a408b888217d4211870908e211f4578408582b208a41484073a212008a02ec00700461104906854117ea01cc128805d02b2022a039c29106e611045fa9127086e4424609931280e30a441b980b700e214cc239405d800e056402e80731f1e040c6eb4073800e01cc8de8cb7012a4002039c0071c4a388c05c8c3e80bb) (ReplayFast.packedGroup 6 0x1bbc0314001801e000405c80e5005206c400c80090042482402340098012003c05c80e5013e0212000c0e50002003c09180b90042375c71383fd014202142f8823d018e0502010c0b9013e003e01580e5001e009c0818020804f00c4013402b8172009c00a81591a55009e072808c8043442404d4019836200a414a8243006e021c00186d7001b05740ce4005830a00a2000c12f00020564035800b000a3ab4778826f1ddd00160ac800b000201ac0028f53030a34aa002c00100d6002c0ac819b1ace09bc6b2400180320004002800d0016043c04386d70036009c76980211dc1009e06f8087006a0004a3081e51a4a016414a80c91a45006e13c809a803300140ac80b71d51001600c8029000a006400d8027005600b60439489219e11ac0cc8914805700340058041037e37b4027817c804f0324050801b00160c7c036812f0be240e200dc00b063e0a5401380a1025e006c015806d022a17c406481410096408a015c29501aa05cc0648d7e8037002404240058032003400280d500320034002800b01ca055c04f8dec800b0014072800b00363f54a2b8e1e8037002c07280050036073c08c8cf1004f06b4017401b9c32011481a4019801a006c79280191026027404d401b8016012414a80a101d617c400d8026801b0034906800b02b200b4015802301d601240378d2a805b0394035802304d204ac007400d801a00ae0118269024d0086003922105d9003620880230019006e221802b2395001618f801b000a00640d9401b800a006c010802d006631ec9068bf701e2306a019c011006603ac90685f11e7e00ec027809a8077012c02840338022088c20a825d00e900b601180050072008400d802d1fba32c40e7830b0096013c7e6402d8002006c0028039052a02840b9802d00c2355a016c2950142036465680ad0059008600d8005004200cc0118c3703023d9c001830a8067001404f8021800a00040198251004100ce007801b000a026c08192530829006e02d80e500360014010c181023234a200dc0e500460014029803b000201646f582071ab1000608781590036008475680210036056439f80210036056469581af00023d3407b80e28003056400d80211a5606bc04d800100d203ac1119135012209247a9869f1ea1008601080008037000400d802180d202e4122805f007200dc812824d0829006e04d804b0186049c01840018002019400d8c53045e341200dc04f000e006c027805c803700048848285009e01c2000c06502b2006c73e91090012006c0ac8e731d0e0004740801b0822021c39d81eb0446439406840018036056474380011d06056400d8411018a3a2c18481ea800300040ac806500363a140108e7c8037006c906806500660aa466c825d1d2900ce884801b80ca006c04d92050249006e00d80070246017473d80451b1d006e0328087020a00cc15793f68003000400d8001082207ac0ac822b1a050006087806500e6000418f80870df203846c98d0503aa0f9c03b806680eb026c917804880e703942d7800500ba01c40df80652212364a02ec05d291101c60df8d8e80cb012c032940f0186005c67e406580ca38d4727920d217a03ac0518e6080cb012c032803903f203ea034c0690096483405c8415003200c4038803903f20102038c0291e4901a6906809b005201c4122803700e6431c0348efe80e73b4c01c8fcc80e3026c18f82a91d2a03bc0668e9280d705640944065804638e202ac0231da101461ee818d27e247e2024cebd033634ea010c0f50041011e09180fc808b079c014403d801606f2017c0f9005100b666e920d195d006e0688e4c8027522479a400d9d620564756400b801a01fc005800d005a3c94693801700260c74a4683a3252e0da47994013805a00347928d27002e04cc04d400b801a00b4009801b00161244018946b1a5d006e00680c51e55004e0068051008e0222006c10f0072048c00680490026048c00d8039021e00340268045005a03142e7869f02423b1476a8f09048e00bc783810128f653440d28511163e020c1d8402f8bf6035c82f8d19011602ea00dc039021e003401680c502423b54a068c6a802703940ba400d8072043c009800d00360c6c03d846918e9006e00680130072006c633807918e9006e017803900360154087803d1dc6345477683ad252d00f600d800d00aa00e408780050d3e3bf404b8f208037006c017c00d00aa00e40168017047601e468a401b820210a401e80130072043c017801a807b01540068039021e001434f83911df900be3448101001a048c0268039021e01147718eef0d3e191c9c4815f00d602a4055810d089e13d406e8e3b0ac2041c01e829a801b01540098123009a00e4087862100e600bc00d824700ca3b8c6338d1502be012c00b83ad039e04340069297243a38ec2b28eed051e04b4344845b23c9019608780390026015401682c900f607949348c7280373b0c631801b1d8100be02285cf0b5e01cc310805500261044091804d00ca00e4087802d005e3b8c63380a51a2a005c1d6800d252e3bb408094d102d2144458f94cb01fe01c48cd407380aa00e408780df01d101560098039021e00b43328ed31d7e319400d80f3000a1a7c0888ede802700e40168665002600bc079800500aa1a7c76f40558072004c01686651d7e00bc08880f2805f))) (q (ReplayFast.packedGroup 4 0x14005804b281e003c14a811c801f001c0a080008017066c0004009800a00e40004007805200160048001800e02c400080c100350006000800b1daa00040878d190052015ca3680048017003c005801e801f0304003804d0016003c0658004801f021c01a8d168017002c0258007009a003c08580cb02720012007c00b000e11548a2800508c6003c00b81e5021233f2007c455228a0274002400b882a0e2c0078c6500f600140038d130052038400880131c7209140054013800e0384689838b025a479411b800ba2be0104005803d1db20f3c1d9828b12fd0046003845508c638e404a8af4801f012c00e81c48013003c002801100f6026c02580c3002a0022008c00f08ae0012007c33d01ce066c002804b2912046c69440098022306a002c00f000a3ab40218013000200640028ead0012012400780431e8e462c79381910486026c1e18f4a8033001475680090092003c075806f02510026002800901d60014756800f01ae422405f8128801319940028ead001e06bc02180150bf6024c8c58f4b0746021c00480ec800b001400c800f00423ba4012825302bd0086002802100163bc2010c001000a003c00c8ee50996072402a4019838e0016007804300460014a4480f2800b0014007c00f021e3572007cd2b0046345412784148013) (q (ReplayFast.packedGroup 1 0x21c36b8767001a06fc061800f005a082c0058218801f00fc87e800f02623532007c0e1049633a2006c005021e047a005c14d0019002600080070012) (ReplayFast.packedGroup 0 0x120004002800701a6000c00680ce800f001c00080050336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39098 : (runProg 6 (evenMask 217) (s39098,get4 s39098 0) p39098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h103 h114 h115 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,Z7789,(R u1 Z4 1)⟩,⟨(R u96 Z1235 96),Z4546,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6566,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7147,Z2962,Z2962⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3994,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R u96 Z1450 96),Z4722,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z6811 u83 83),Z2229,Z2229⟩,⟨Z3180,Z7364,Z3180,Z3180⟩⟩,⟨⟨(R u77 Z658 77),Z4168,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1648 96),Z5106,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R Z6922 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,(R Z7546 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z1014,(R Z4338 u103 103),Z1014,Z1014⟩,⟨Z1865,Z6106,Z1865,Z1865⟩,⟨Z2673,(R Z7027 u70 70),Z2673,Z2673⟩,⟨Z3616,(R Z7693 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z7811,Z158⟩,⟨Z1312,Z4582,Z1312,Z1312⟩,⟨(R Z2131 u73 73),(R Z6722 u70 70),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2999,Z7163,Z2999,Z2999⟩⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,⟨(R u32 Z1520 32),Z4771,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),(R Z6838 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3249 127),Z7393,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R (R Z6956 u70 70) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,(R Z7564 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4386,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6262,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2775,(R (R Z7084 u82 82) u89 89),Z2775,Z2775⟩,⟨Z3652,(R Z7711 u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,(R Z4634 u103 103),Z1371,Z1371⟩,⟨(R u74 Z2171 74),Z6744,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3075,(R Z7314 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4068,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z4868 u103 103),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6858,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,(R (R Z7513 u82 82) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4262,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1787 u3 3),Z5432,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2460 48),(R (R Z6984 u70 70) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R Z7594 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4426,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1955,(R Z6373 u82 82),Z1955,Z1955⟩,⟨Z2843,(R Z7101 u83 83),Z2843,Z2843⟩,⟨Z3683,Z7740,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z270,Z3915,Z270,Z270⟩,⟨(R (R Z1412 u83 83) u89 89),Z4678,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2203,(R (R Z6793 u82 82) u83 83),Z2203,Z2203⟩,⟨(R Z3103 u128 128),(R Z7331 u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z588 u10 10),Z4124,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z4938,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2334 77),(R Z6885 u70 70),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3339,(R Z7530 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4296,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6002,Z1845,Z1845⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7004 u70 70),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3557,(R Z7616 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4486,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1991,(R Z6427 u83 83),Z1991,Z1991⟩,⟨Z2885,Z7129,Z2885,Z2885⟩,⟨Z3735,Z7769,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,Z7798,(R u65 Z29 65)⟩,⟨(R u96 Z1242 96),(R Z4560 u103 103),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z6593,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7151,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4003,Z353,Z353⟩,⟨(R u96 Z1457 96),Z4736,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,(R Z6815 u83 83),Z2233,Z2233⟩,⟨Z3189,Z7368,Z3189,Z3189⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4178,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1653 96),Z5163,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),(R Z6926 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3427,(R Z7550 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4350,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1870,(R Z6118 u83 83),Z1870,Z1870⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7054 u82 82),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3620,(R Z7697 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3847,Z7826,(R Z164 u3 3)⟩,⟨(R Z1328 u10 10),Z4594,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2136,(R Z6726 u70 70),Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z7167,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4043,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1530 32),Z4779,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6842,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3253 127),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z748 u13 13),Z4226,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1730,Z5259,Z1730,Z1730⟩,⟨(R u48 Z2408 48),(R (R Z6961 u70 70) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R (R Z7580 u83 83) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u21 Z1098 21),Z4396,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1929,(R (R Z6350 u82 82) u83 83),Z1929,Z1929⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7088 u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3658,(R Z7715 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3869,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1376,(R Z4642 u103 103),Z1376,Z1376⟩,⟨(R u74 Z2178 74),(R Z6765 u82 82),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3081,(R Z7318 u82 82),Z3081,Z3081⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4080,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1570,Z4910,Z1570,Z1570⟩,⟨Z2306,Z6863,Z2306,Z2306⟩,⟨Z3321,(R (R Z7517 u82 82) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4275,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5666,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u48 Z2469 48),(R (R Z6990 u70 70) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R Z7599 u83 83),Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1152 21),Z4442,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1967,(R Z6379 u82 82),Z1967,Z1967⟩,⟨Z2864,(R Z7105 u83 83),Z2864,Z2864⟩,⟨Z3697,Z7745,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z308,Z3951,Z308,Z308⟩,⟨(R u32 Z1419 32),Z4686,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,(R Z6798 u82 82),Z2209,Z2209⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7346 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4134,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z4971 u103 103),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2338,(R Z6891 u70 70),Z2338,Z2338⟩,⟨Z3372,(R Z7534 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z990,Z4302,Z990,Z990⟩,⟨Z1850,(R Z6030 u70 70),Z1850,Z1850⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7009 u70 70),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3563,(R Z7621 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R u32 Z1203 32),Z4500,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,(R Z6494 u89 89),Z2001,Z2001⟩,⟨(R Z2891 u128 128),Z7134,(R Z2891 u128 128),(R Z2891 u128 128)⟩,⟨Z3759,Z7773,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,Z7802,(R u1 Z38 1)⟩,⟨Z1250,Z4566,Z1250,Z1250⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨Z2985,Z7155,Z2985,Z2985⟩⟩,⟨⟨Z379,Z4014,Z379,Z379⟩,⟨(R u21 Z1471 21),Z4742,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2237,(R Z6830 u89 89),Z2237,Z2237⟩,⟨Z3193,Z7374,Z3193,Z3193⟩⟩,⟨⟨Z671,Z4194,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2385 112),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R Z7554 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z1041 u82 82),Z4362,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1880,Z6138,Z1880,Z1880⟩,⟨Z2749,Z7059,Z2749,Z2749⟩,⟨Z3639,(R Z7701 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z186,Z3854,Z7835,Z186⟩,⟨(R u74 Z1349 74),Z4610,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2158 u10 10),(R Z6734 u82 82),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3035,Z7171,Z3035,Z3035⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4054,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z4799,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6847,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R u127 Z3258 127) u128 128),(R (R Z7494 u82 82) u83 83),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨(R u77 Z763 77),Z4238,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R Z1737 u50 50),Z5316,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6965 u70 70) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,(R (R Z7584 u83 83) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1102 21),Z4404,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1933,(R (R Z6359 u82 82) u89 89),Z1933,Z1933⟩,⟨Z2797,(R Z7092 u82 82),Z2797,Z2797⟩,⟨Z3665,(R Z7721 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3874,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1383,Z4654,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z6770,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3088,(R Z7323 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z557,(R Z4091 u103 103),Z557,Z557⟩,⟨(R u32 Z1577 32),Z4915,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2319 u13 13),Z6871,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3325,(R Z7522 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z897,(R Z4283 u103 103),Z897,Z897⟩,⟨Z1820,Z5800,Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R Z6995 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3519,(R Z7603 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R u21 Z1162 21),Z4458,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1974 u70 70),(R (R Z6405 u83 83) u89 89),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2869,(R Z7120 u89 89),Z2869,Z2869⟩,⟨Z3704,Z7752,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z315,Z3975,Z315,Z315⟩,⟨(R u32 Z1426 32),Z4698,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z6802 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3135 127),(R Z7351 u89 89),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨(R u74 Z607 74),Z4146,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1634 32),Z5058,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2342,(R Z6895 u70 70),Z2342,Z2342⟩,⟨Z3384,(R Z7538 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z995,Z4308,Z995,Z995⟩,⟨Z1854,(R (R Z6049 u70 70) u83 83),Z1854,Z1854⟩,⟨Z2647,(R Z7015 u70 70),Z2647,Z2647⟩,⟨Z3575,(R Z7626 u83 83),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1212 32),Z4518,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),(R Z6503 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),Z7138,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3763,Z7777,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3826,Z7807,(R u1 Z45 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4575,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6717 u70 70) u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2994 u114 114),Z7159,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z398,Z4026,Z398,Z398⟩,⟨(R u77 Z1502 77),(R Z4760 u103 103),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2241,(R Z6834 u89 89),Z2241,Z2241⟩,⟨(R Z3207 u128 128),Z7381,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z697 u10 10),Z4202,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5218,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),(R (R Z6952 u70 70) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7558 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1056 21),Z4374,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1897 u53 53),(R Z6238 u82 82),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7064,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3645,(R Z7707 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3859,Z7852,(R (R Z190 u66 66) u67 67)⟩,⟨Z1362,(R Z4622 u103 103),Z1362,Z1362⟩,⟨(R u74 Z2166 74),Z6739,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3054,(R Z7310 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,⟨(R u96 Z1548 96),Z4816,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6852,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R u127 Z3262 127) u128 128),(R (R Z7498 u82 82) u83 83),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z775,Z4254,Z775,Z775⟩,⟨(R (R Z1762 u66 66) u114 114),Z5379,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),(R (R Z6969 u70 70) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,(R Z7590 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4411,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1943,(R Z6365 u82 82),Z1943,Z1943⟩,⟨(R u127 Z2822 127),(R Z7097 u83 83),(R u127 Z2822 127),(R u127 Z2822 127)⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R (R Z1407 u83 83) u89 89),Z4662,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2192,Z6774,Z2192,Z2192⟩,⟨Z3098,(R Z7327 u83 83),Z3098,Z3098⟩⟩,⟨⟨(R Z563 u67 67),Z4106,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1600 96),Z4924,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2330 77),Z6878,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3329,(R Z7526 u82 82),Z3329,Z3329⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4290,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1834,(R Z5974 u82 82),Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R Z6999 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R Z7608 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z1173,Z4474,Z1173,Z1173⟩,⟨Z1981,(R Z6418 u83 83),Z1981,Z1981⟩,⟨Z2876,(R Z7124 u89 89),Z2876,Z2876⟩,⟨Z3710,Z7762,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3986,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),Z4711,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,(R (R Z6807 u83 83) u89 89),Z2225,Z2225⟩,⟨(R Z3156 u117 117),Z7360,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u77 Z648 77),(R Z4158 u103 103),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1643 96),(R Z5065 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z6899 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3390,(R Z7542 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z1002,Z4326,Z1002,Z1002⟩,⟨Z1859,(R Z6062 u70 70),Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7021 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3595,(R Z7689 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1219 32),Z4534,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6542,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2942 u89 89),Z7142,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3769,Z7783,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,Z7790,(R u1 Z7 1)⟩,⟨(R u96 Z1236 96),Z4554,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6569,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7148,Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z3996,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u96 Z1451 96),Z4723,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,(R Z6812 u83 83),Z2230,Z2230⟩,⟨Z3181,Z7365,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z659 77),Z4170,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1649 96),(R Z5107 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),(R Z6923 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,(R Z7547 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z1015,Z4342,Z1015,Z1015⟩,⟨Z1867,(R Z6113 u82 82),Z1867,Z1867⟩,⟨Z2674,(R Z7028 u70 70),Z2674,Z2674⟩,⟨Z3617,(R Z7694 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z7815,Z159⟩,⟨Z1316,Z4583,Z1316,Z1316⟩,⟨(R Z2133 u73 73),(R Z6723 u70 70),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3009,Z7164,Z3009,Z3009⟩⟩,⟨⟨(R Z405 u70 70),Z4038,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1521 32),Z4773,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z6839,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3250 127),Z7394,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z745 u13 13),Z4218,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1723,Z5241,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R (R Z6957 u70 70) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,(R Z7566 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z4390 u103 103),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1924,Z6266,Z1924,Z1924⟩,⟨Z2776,(R Z7085 u82 82),Z2776,Z2776⟩,⟨Z3653,(R Z7712 u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3864,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1373,(R Z4636 u103 103),Z1373,Z1373⟩,⟨(R u74 Z2172 74),Z6745,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3077,(R Z7315 u82 82),Z3077,Z3077⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4070,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z4904,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z6859,Z2292,Z2292⟩,⟨Z3318,(R (R Z7514 u82 82) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4266,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5455,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2464 48),(R (R Z6985 u70 70) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,(R Z7595 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z1148,Z4430,Z1148,Z1148⟩,⟨Z1956,(R Z6374 u82 82),Z1956,Z1956⟩,⟨Z2852,(R Z7102 u83 83),Z2852,Z2852⟩,⟨Z3684,Z7741,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z272,Z3919,Z272,Z272⟩,⟨Z1413,Z4680,Z1413,Z1413⟩,⟨Z2204,(R (R Z6795 u82 82) u89 89),Z2204,Z2204⟩,⟨(R Z3104 u128 128),(R Z7343 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z4944 u103 103),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2335,(R (R Z6887 u70 70) u82 82),Z2335,Z2335⟩,⟨Z3351,(R Z7531 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4298,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z6005,Z1846,Z1846⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7006 u70 70),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3559,(R Z7618 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R Z1198 u85 85),Z4490,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1992,(R Z6433 u83 83),Z1992,Z1992⟩,⟨(R Z2887 u128 128),Z7131,(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨Z3741,Z7770,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,Z7799,(R u65 Z30 65)⟩,⟨(R u96 Z1244 96),Z4562,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z6601,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7152,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨(R u96 Z1458 96),Z4737,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,(R Z6816 u83 83),Z2234,Z2234⟩,⟨Z3190,Z7369,Z3190,Z3190⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4182,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1655 96),Z5176,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),(R Z6927 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,(R Z7551 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4354,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1871,(R Z6126 u89 89),Z1871,Z1871⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7055 u83 83),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3632,(R Z7698 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3848,Z7827,(R Z165 u3 3)⟩,⟨Z1329,Z4598,Z1329,Z1329⟩,⟨Z2138,(R Z6728 u70 70),Z2138,Z2138⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),Z7168,(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z504 74),Z4044,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1531 32),Z4782,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6843,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3254 127),(R (R Z7491 u82 82) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z749,Z4228,Z749,Z749⟩,⟨(R Z1733 u50 50),Z5261,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6962 u70 70) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3464,(R (R Z7581 u83 83) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R u21 Z1099 21),Z4398,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1930,(R (R Z6351 u82 82) u83 83),Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7089 u82 82),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3660,(R Z7716 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3870,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1377,(R Z4643 u103 103),Z1377,Z1377⟩,⟨Z2179,(R Z6766 u83 83),Z2179,Z2179⟩,⟨Z3082,(R Z7319 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z544,Z4082,Z544,Z544⟩,⟨(R u32 Z1573 32),Z4911,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z6865,Z2312,Z2312⟩,⟨Z3322,(R (R Z7518 u82 82) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4278,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z5757,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6992 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R Z7600 u83 83),Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1159 21),Z4446,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1971,(R Z6385 u82 82),Z1971,Z1971⟩,⟨Z2865,(R Z7106 u83 83),Z2865,Z2865⟩,⟨Z3699,Z7746,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z309,Z3959,Z309,Z309⟩,⟨(R u32 Z1420 32),Z4688,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R Z6799 u82 82),Z2212,Z2212⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R Z7348 u89 89),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z595 74),Z4136,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1627 32),Z4979,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u77 Z2339 77),(R Z6892 u70 70),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3375,(R Z7535 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z991,Z4303,Z991,Z991⟩,⟨Z1851,(R Z6038 u70 70),Z1851,Z1851⟩,⟨Z2628,(R Z7010 u70 70),Z2628,Z2628⟩,⟨Z3564,(R Z7622 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1206 32),Z4502,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,(R Z6498 u89 89),Z2002,Z2002⟩,⟨(R Z2892 u128 128),Z7135,(R Z2892 u128 128),(R Z2892 u128 128)⟩,⟨Z3760,Z7774,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,Z7803,(R u1 Z39 1)⟩,⟨Z1255,Z4568,Z1255,Z1255⟩,⟨Z2084,Z6629,Z2084,Z2084⟩,⟨Z2988,Z7156,Z2988,Z2988⟩⟩,⟨⟨Z385,(R Z4018 u103 103),Z385,Z385⟩,⟨(R u21 Z1477 21),(R Z4743 u103 103),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2238,(R Z6831 u89 89),Z2238,Z2238⟩,⟨Z3201,Z7375,Z3201,Z3201⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4195,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5213,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2386 112),(R (R Z6949 u70 70) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R Z7555 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1044 21),Z4363,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1893,Z6159,Z1893,Z1893⟩,⟨Z2750,Z7060,Z2750,Z2750⟩,⟨Z3641,(R Z7703 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z187,Z3855,Z7836,Z187⟩,⟨(R u74 Z1352 74),Z4611,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2159 u10 10),(R Z6735 u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3044 127),Z7172,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4055,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),Z4804,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6848,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R u127 Z3259 127) u128 128),(R (R Z7495 u82 82) u83 83),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨(R u77 Z764 77),Z4242,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1749,Z5318,Z1749,Z1749⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z6966 u70 70) u83 83),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3489,(R (R Z7585 u83 83) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1104 21),Z4406,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1934,(R Z6361 u82 82),Z1934,Z1934⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),(R Z7093 u82 82),(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩,⟨Z3666,(R Z7726 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z259,Z3875,Z259,Z259⟩,⟨Z1385,Z4658,Z1385,Z1385⟩,⟨Z2183,Z6771,Z2183,Z2183⟩,⟨Z3092,(R Z7324 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4094,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z4916,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z6872,Z2326,Z2326⟩,⟨Z3326,(R Z7523 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z900,(R Z4284 u103 103),Z900,Z900⟩,⟨Z1821,Z5957,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R Z6996 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3521,(R Z7604 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u21 Z1163 21),Z4462,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1975 u70 70),(R (R Z6407 u83 83) u89 89),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2870,(R Z7121 u89 89),Z2870,Z2870⟩,⟨Z3706,Z7755,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z320,Z3978,Z320,Z320⟩,⟨(R u32 Z1430 32),Z4702,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,(R Z6803 u82 82),Z2219,Z2219⟩,⟨Z3141,Z7353,Z3141,Z3141⟩⟩,⟨⟨Z616,Z4150,Z616,Z616⟩,⟨(R u32 Z1637 32),Z5059,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2348,(R Z6896 u70 70),Z2348,Z2348⟩,⟨Z3385,(R Z7539 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z997,Z4314,Z997,Z997⟩,⟨Z1856,(R (R Z6050 u70 70) u83 83),Z1856,Z1856⟩,⟨Z2648,(R Z7016 u70 70),Z2648,Z2648⟩,⟨Z3589,(R Z7627 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1215 32),(R Z4522 u103 103),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z6514 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z7139,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3764,Z7778,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3827,Z7808,(R Z61 u10 10)⟩,⟨Z1307,Z4576,Z1307,Z1307⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6718 u70 70) u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2996 u114 114),Z7160,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z400 u70 70),Z4028,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u77 Z1508 77),Z4768,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2242,(R Z6835 u89 89),Z2242,Z2242⟩,⟨(R Z3208 u128 128),Z7384,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4206,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5225,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z6953 u70 70) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z7559 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4378,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1918 u103 103) u117 117),Z6254,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7066,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3647,(R Z7708 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3860,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1364,(R Z4624 u103 103),Z1364,Z1364⟩,⟨Z2167,Z6740,Z2167,Z2167⟩,⟨Z3060,(R Z7311 u82 82),Z3060,Z3060⟩⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,⟨(R u96 Z1549 96),Z4817,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6855,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7499 u82 82) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4255,Z777,Z777⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5391 u103 103),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6970 u70 70) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R Z7591 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4414,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1950,(R Z6366 u82 82),Z1950,Z1950⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R Z7098 u83 83),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3675,Z7734,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R (R Z1408 u83 83) u89 89),Z4666,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2197,Z6775,Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R Z7328 u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4110,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),Z4926,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2331 77),Z6880,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3333,(R Z7527 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4292,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1840,(R Z5977 u83 83),Z1840,Z1840⟩,⟨(R u112 Z2481 112),(R Z7000 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R Z7609 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1184,Z4478,Z1184,Z1184⟩,⟨Z1988,(R Z6422 u83 83),Z1988,Z1988⟩,⟨Z2878,(R Z7126 u89 89),Z2878,Z2878⟩,⟨Z3716,Z7763,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z328,Z3987,Z328,Z328⟩,⟨(R u96 Z1444 96),Z4714,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R Z6808 u83 83),Z2226,Z2226⟩,⟨Z3158,Z7361,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z652 77),Z4162,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1644 96),Z5067,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z6900 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R Z7543 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z1005,Z4330,Z1005,Z1005⟩,⟨Z1860,(R Z6070 u70 70),Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7022 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3613,(R Z7690 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1221 32),Z4538,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z6550,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7143,Z2946,Z2946⟩,⟨Z3771,Z7784,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3797,Z7793,(R u1 Z14 1)⟩,⟨(R u96 Z1238 96),Z4556,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6574,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7149,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z3998,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u96 Z1452 96),Z4733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,(R Z6813 u83 83),Z2231,Z2231⟩,⟨Z3182,Z7366,Z3182,Z3182⟩⟩,⟨⟨(R u77 Z660 77),Z4172,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1650 96),Z5139,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),(R Z6924 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,(R Z7548 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z1034,Z4346,Z1034,Z1034⟩,⟨Z1868,(R Z6114 u82 82),Z1868,Z1868⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7029 u70 70),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3618,(R Z7695 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7816,Z160⟩,⟨Z1322,Z4584,Z1322,Z1322⟩,⟨(R Z2134 u73 73),(R Z6724 u70 70),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),Z7165,(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z497 74),Z4039,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),Z4775,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z6840,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3251 127),Z7395,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z746 u13 13),Z4220,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1725,Z5248,Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R (R Z6958 u70 70) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R (R Z7578 u83 83) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1095,(R Z4392 u103 103),Z1095,Z1095⟩,⟨Z1925,Z6269,Z1925,Z1925⟩,⟨Z2780,(R Z7086 u82 82),Z2780,Z2780⟩,⟨Z3654,(R Z7713 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1374,(R Z4638 u103 103),Z1374,Z1374⟩,⟨Z2176,Z6746,Z2176,Z2176⟩,⟨Z3078,(R Z7316 u82 82),Z3078,Z3078⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4074,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z4906,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6861,Z2295,Z2295⟩,⟨Z3319,(R (R Z7515 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4270,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5464,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),(R (R Z6986 u70 70) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,(R Z7596 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1149 21),Z4434,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1958,(R Z6377 u82 82),Z1958,Z1958⟩,⟨Z2861,(R Z7103 u83 83),Z2861,Z2861⟩,⟨Z3686,Z7742,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z300,Z3927,Z300,Z300⟩,⟨(R u32 Z1414 32),Z4682,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,(R Z6796 u82 82),Z2205,Z2205⟩,⟨Z3105,(R Z7344 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u10 10),Z4130,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z4945,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2336 77),(R (R Z6888 u70 70) u83 83),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3352,(R Z7532 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4299,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z6007,Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R Z7007 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,(R Z7619 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4494,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1993,(R Z6435 u83 83),Z1993,Z1993⟩,⟨(R Z2888 u128 128),Z7132,(R Z2888 u128 128),(R Z2888 u128 128)⟩,⟨Z3756,Z7771,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3813,Z7800,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1245 96),Z4563,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z6603,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,Z7153,Z2973,Z2973⟩⟩,⟨⟨Z377,Z4010,Z377,Z377⟩,⟨Z1463,Z4738,Z1463,Z1463⟩,⟨Z2235,(R Z6817 u83 83),Z2235,Z2235⟩,⟨Z3191,Z7370,Z3191,Z3191⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4184,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5193,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2377 112),(R Z6930 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R Z7552 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4358,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1873,(R Z6127 u89 89),Z1873,Z1873⟩,⟨Z2734,(R Z7057 u89 89),Z2734,Z2734⟩,⟨Z3633,(R Z7699 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z184,Z3850,Z7829,Z184⟩,⟨(R Z1330 u10 10),Z4602,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2141,(R Z6729 u70 70),Z2141,Z2141⟩,⟨(R u127 Z3031 127),Z7169,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4050,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z4785,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6844,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3256 127),(R (R Z7492 u82 82) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u77 Z761 77),Z4230,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z1735 u50 50),Z5271,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6963 u70 70) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,(R (R Z7582 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1100 21),Z4400,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1931,(R (R Z6357 u82 82) u89 89),Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7090 u82 82),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3661,(R Z7717 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3872,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1378,(R Z4644 u103 103),Z1378,Z1378⟩,⟨(R u74 Z2180 74),(R Z6768 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3086,(R (R Z7321 u83 83) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,⟨(R u32 Z1574 32),Z4912,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2317 u13 13),Z6869,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3323,(R (R Z7520 u82 82) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z894,Z4279,Z894,Z894⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5759,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6993 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,(R Z7601 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1160 21),Z4450,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1972 u70 70),(R Z6387 u82 82),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2866,(R Z7118 u89 89),Z2866,Z2866⟩,⟨Z3701,Z7747,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z310,Z3967,Z310,Z310⟩,⟨(R u32 Z1424 32),Z4694,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,(R Z6800 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3132 127),(R Z7349 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z600,Z4138,Z600,Z600⟩,⟨(R u32 Z1632 32),Z4985,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u77 Z2340 77),(R Z6893 u70 70),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3378,(R Z7536 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z992,Z4306,Z992,Z992⟩,⟨Z1852,(R (R Z6045 u70 70) u82 82),Z1852,Z1852⟩,⟨Z2645,(R Z7011 u70 70),Z2645,Z2645⟩,⟨Z3566,(R Z7623 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1209 32),Z4506,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,(R Z6501 u89 89),Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7136,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3761,Z7775,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3824,Z7804,(R u1 Z41 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4570,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2105 u9 9),(R Z6713 u70 70),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2991,Z7157,Z2991,Z2991⟩⟩,⟨⟨Z386,(R Z4020 u103 103),Z386,Z386⟩,⟨(R u21 Z1484 21),Z4751,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2239,(R Z6832 u89 89),Z2239,Z2239⟩,⟨(R Z3205 u128 128),Z7376,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4196,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5214 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2387 112),(R (R Z6950 u70 70) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R Z7556 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1045 21),Z4364,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1894 u53 53),Z6166,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2754,Z7061,Z2754,Z2754⟩,⟨Z3642,(R Z7705 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3857,Z7839,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4614,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2162 u10 10),(R Z6737 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3049 u115 115),(R (R Z7307 u82 82) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4056,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1546 96),(R Z4805 u103 103),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6850,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u127 Z3260 127) u128 128),(R (R Z7496 u82 82) u83 83),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R u77 Z765 77),Z4243,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1759 u114 114),Z5330,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2434 112),(R (R Z6967 u70 70) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,(R Z7588 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1105 21),Z4408,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1936,(R Z6362 u82 82),Z1936,Z1936⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7094 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3668,(R Z7730 u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1396,Z4659,Z1396,Z1396⟩,⟨Z2189,Z6772,Z2189,Z2189⟩,⟨Z3093,(R Z7325 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4098,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z4922,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6873,Z2327,Z2327⟩,⟨Z3327,(R Z7524 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4286,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u112 Z2477 112),(R Z6997 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3522,(R Z7605 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u21 Z1164 21),Z4463,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,(R Z6409 u83 83),Z1978,Z1978⟩,⟨Z2872,(R Z7122 u89 89),Z2872,Z2872⟩,⟨Z3707,Z7758,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3982,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1431 32),Z4703,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,(R Z6804 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3143 127),Z7354,(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨(R u77 Z646 77),Z4152,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1639 32),Z5063,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),(R Z6897 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3386,(R Z7540 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z999,Z4318,Z999,Z999⟩,⟨Z1857,(R (R Z6058 u70 70) u89 89),Z1857,Z1857⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7017 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3591,(R Z7629 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1216 32),Z4526,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z6533,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),Z7140,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3765,Z7780,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3828,Z7809,Z141⟩,⟨Z1309,Z4578,Z1309,Z1309⟩,⟨Z2110,(R (R Z6720 u70 70) u89 89),Z2110,Z2110⟩,⟨(R Z2997 u114 114),Z7161,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z401 u70 70),Z4030,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4769,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6836 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3210 u128 128),Z7386,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4210,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2399,(R (R Z6954 u70 70) u82 82),Z2399,Z2399⟩,⟨Z3454,(R Z7560 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4382,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6258,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7067,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3649,(R Z7709 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3861,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1369,(R Z4626 u103 103),Z1369,Z1369⟩,⟨(R u74 Z2169 74),Z6742,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3061,(R Z7312 u82 82),Z3061,Z3061⟩⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,⟨(R u96 Z1556 96),(R Z4818 u103 103),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6856,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7500 u82 82) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4258,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R (R Z6982 u70 70) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R Z7592 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4416,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1951,(R Z6367 u82 82),Z1951,Z1951⟩,⟨Z2840,(R Z7099 u83 83),Z2840,Z2840⟩,⟨Z3680,Z7737,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z266,Z3881,Z266,Z266⟩,⟨(R (R Z1410 u83 83) u89 89),Z4667,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2200,Z6776,Z2200,Z2200⟩,⟨(R Z3100 u128 128),(R Z7329 u83 83),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R u127 (R u96 Z1602 96) 127),Z4927,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2332,Z6881,Z2332,Z2332⟩,⟨Z3335,(R Z7528 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z941,Z4294,Z941,Z941⟩,⟨Z1843,(R Z5978 u83 83),Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R Z7001 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,(R Z7611 u83 83),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4482 u103 103),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1989,(R Z6425 u83 83),Z1989,Z1989⟩,⟨Z2879,(R Z7127 u89 89),Z2879,Z2879⟩,⟨Z3719,Z7765,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z334,Z3988,Z334,Z334⟩,⟨(R u96 Z1445 96),Z4715,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R Z6809 u83 83),Z2227,Z2227⟩,⟨Z3163,Z7362,Z3163,Z3163⟩⟩,⟨⟨(R u77 Z653 77),Z4164,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1645 96),Z5069,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R (R Z6918 u70 70) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R Z7544 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z1009,Z4334,Z1009,Z1009⟩,⟨Z1863,(R Z6083 u70 70),Z1863,Z1863⟩,⟨Z2671,(R Z7024 u70 70),Z2671,Z2671⟩,⟨Z3614,(R Z7691 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1229 96),Z4540,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6553,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7145,Z2958,Z2958⟩,⟨Z3773,Z7786,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3799,Z7797,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1241 96),(R Z4558 u103 103),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z6577,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7150,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z4002,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u96 Z1456 96),Z4734,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R Z6814 u83 83),Z2232,Z2232⟩,⟨Z3184,Z7367,Z3184,Z3184⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4174,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1652 96),Z5158,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),(R Z6925 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3424,(R Z7549 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z1035,Z4348,Z1035,Z1035⟩,⟨Z1869,(R Z6115 u82 82),Z1869,Z1869⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7030 u70 70),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3619,(R Z7696 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z7822,Z161⟩,⟨Z1325,(R Z4590 u103 103),Z1325,Z1325⟩,⟨(R Z2135 u73 73),(R Z6725 u70 70),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),Z7166,(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z498 74),Z4042,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),Z4777,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z6841,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3252 127),Z7397,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z747 u13 13),(R Z4222 u103 103),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1727,Z5258,Z1727,Z1727⟩,⟨(R u48 Z2406 48),(R (R (R Z6960 u70 70) u83 83) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,(R (R Z7579 u83 83) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1096 21),Z4394,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1927,(R (R Z6349 u82 82) u83 83),Z1927,Z1927⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7087 u82 82),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3656,(R Z7714 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3868,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1375,(R Z4639 u103 103),Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z6747,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3080,(R Z7317 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z537 u3 3),Z4078,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1561 96),Z4907,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,Z6862,Z2300,Z2300⟩,⟨Z3320,(R (R Z7516 u82 82) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4274,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5592,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R (R Z6987 u70 70) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,(R Z7598 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1151 21),(R Z4438 u103 103),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1962,(R Z6378 u82 82),Z1962,Z1962⟩,⟨Z2862,(R Z7104 u83 83),Z2862,Z2862⟩,⟨Z3688,Z7743,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z302,(R Z3943 u103 103),Z302,Z302⟩,⟨(R u32 Z1418 32),Z4683,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,(R Z6797 u82 82),Z2208,Z2208⟩,⟨Z3115,(R Z7345 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z593 74),Z4132,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z4957,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u77 Z2337 77),(R (R Z6890 u70 70) u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3357,(R Z7533 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z989,Z4300,Z989,Z989⟩,⟨Z1848,Z6023,Z1848,Z1848⟩,⟨(R u113 Z2519 113),(R Z7008 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,(R Z7620 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z1201,Z4498,Z1201,Z1201⟩,⟨Z1996,(R Z6437 u83 83),Z1996,Z1996⟩,⟨(R Z2890 u128 128),Z7133,(R Z2890 u128 128),(R Z2890 u128 128)⟩,⟨Z3758,Z7772,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,Z7801,(R u1 Z36 1)⟩,⟨(R u96 Z1247 96),Z4564,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2079 u103 103),Z6606,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2984,Z7154,Z2984,Z2984⟩⟩,⟨⟨Z378,Z4012,Z378,Z378⟩,⟨Z1466,Z4741,Z1466,Z1466⟩,⟨Z2236,(R Z6829 u89 89),Z2236,Z2236⟩,⟨Z3192,Z7373,Z3192,Z3192⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4190,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1659,Z5208,Z1659,Z1659⟩,⟨(R u112 Z2378 112),(R (R (R Z6946 u70 70) u82 82) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,(R Z7553 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4359,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1875,Z6130,Z1875,Z1875⟩,⟨Z2748,Z7058,Z2748,Z2748⟩,⟨Z3635,(R Z7700 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z185,Z3852,Z7834,Z185⟩,⟨(R Z1333 u10 10),Z4606,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2144,Z6732,Z2144,Z2144⟩,⟨(R u127 Z3032 127),Z7170,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4052,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),(R Z4791 u103 103),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6846,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3257 127),(R (R Z7493 u82 82) u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u77 Z762 77),Z4234,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R Z1736 u50 50),(R Z5277 u103 103),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z6964 u70 70) u83 83),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3467,(R (R Z7583 u83 83) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1101 21),Z4402,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1932,(R (R Z6358 u82 82) u89 89),Z1932,Z1932⟩,⟨Z2787,(R Z7091 u82 82),Z2787,Z2787⟩,⟨Z3663,(R Z7718 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z4650,Z1380,Z1380⟩,⟨(R u74 Z2181 74),Z6769,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3087,(R Z7322 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z548,(R Z4090 u103 103),Z548,Z548⟩,⟨(R u32 Z1575 32),(R Z4913 u103 103),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),Z6870,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3324,(R (R Z7521 u82 82) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z895,(R Z4282 u103 103),Z895,Z895⟩,⟨Z1818,(R Z5764 u103 103),Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z6994 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3517,(R Z7602 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R u21 Z1161 21),Z4454,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1973 u70 70),(R Z6395 u82 82),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2867,(R Z7119 u89 89),Z2867,Z2867⟩,⟨Z3703,Z7748,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z314,Z3974,Z314,Z314⟩,⟨(R u32 Z1425 32),Z4696,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6801 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3134 127),(R Z7350 u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R u74 Z606 74),Z4142,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1633 32),Z5057,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u77 Z2341 77),(R Z6894 u70 70),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3380,(R Z7537 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z993,Z4307,Z993,Z993⟩,⟨Z1853,(R (R Z6046 u70 70) u82 82),Z1853,Z1853⟩,⟨Z2646,(R Z7013 u70 70),Z2646,Z2646⟩,⟨Z3572,(R Z7624 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1210 32),Z4514,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),(R Z6502 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),Z7137,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3762,Z7776,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3825,Z7805,(R u1 Z42 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4574,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6715 u70 70),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2993 u114 114),Z7158,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z389,Z4022,Z389,Z389⟩,⟨(R Z1489 u13 13),Z4754,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2240,(R Z6833 u89 89),Z2240,Z2240⟩,⟨(R Z3206 u128 128),Z7377,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z695 u13 13),Z4198,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5215,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2388 112),(R (R Z6951 u70 70) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R Z7557 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1050 21),Z4370,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1896 u53 53),(R Z6237 u82 82),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7062,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3644,(R Z7706 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3858,Z7847,(R (R Z189 u66 66) u67 67)⟩,⟨Z1360,Z4615,Z1360,Z1360⟩,⟨Z2164,Z6738,Z2164,Z2164⟩,⟨Z3052,(R (R Z7309 u82 82) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,⟨(R u96 Z1547 96),Z4808,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6851,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R u127 Z3261 127) u128 128),(R (R Z7497 u82 82) u83 83),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z768,Z4246,Z768,Z768⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5374 u103 103),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z6968 u70 70) u83 83),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3493,(R Z7589 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z1114,Z4410,Z1114,Z1114⟩,⟨Z1937,(R Z6363 u82 82),Z1937,Z1937⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R Z7096 u83 83) u89 89),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,⟨Z3670,(R Z7731 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1405,Z4660,Z1405,Z1405⟩,⟨Z2191,Z6773,Z2191,Z2191⟩,⟨Z3094,(R Z7326 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4102,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z4923,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2328 77),Z6877,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3328,(R Z7525 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4288,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1828,(R Z5973 u82 82),Z1828,Z1828⟩,⟨(R u112 Z2478 112),(R Z6998 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R Z7607 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z1167,Z4470,Z1167,Z1167⟩,⟨Z1980,(R Z6413 u83 83),Z1980,Z1980⟩,⟨Z2873,(R Z7123 u89 89),Z2873,Z2873⟩,⟨Z3708,Z7760,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3984,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1432 32),Z4710,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,(R Z6805 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3147 127),Z7355,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u77 Z647 77),Z4154,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1642 32),Z5064,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z6898 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,(R Z7541 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z1001,Z4322,Z1001,Z1001⟩,⟨Z1858,(R Z6061 u70 70),Z1858,Z1858⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7018 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3593,(R Z7688 u89 89),Z3593,Z3593⟩⟩,⟨⟨(R u32 Z1218 32),Z4530,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z6538,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),Z7141,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3767,Z7782,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3829,Z7810,Z155⟩,⟨Z1311,Z4579,Z1311,Z1311⟩,⟨Z2130,(R Z6721 u70 70),Z2130,Z2130⟩,⟨(R Z2998 u114 114),Z7162,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z403 u70 70),Z4034,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1519,Z4770,Z1519,Z1519⟩,⟨(R u48 Z2247 48),(R Z6837 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3248 127),Z7392,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u74 Z716 74),Z4214,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,(R (R Z6955 u70 70) u82 82),Z2401,Z2401⟩,⟨Z3455,(R Z7563 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4384,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1922 u117 117),Z6259,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2774,(R (R Z7082 u82 82) u83 83),Z2774,Z2774⟩,⟨Z3651,(R Z7710 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1370,(R Z4630 u103 103),Z1370,Z1370⟩,⟨Z2170,Z6743,Z2170,Z2170⟩,⟨Z3066,(R Z7313 u82 82),Z3066,Z3066⟩⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,⟨(R u96 Z1557 96),Z4850,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6857,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7512 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4260,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,(R Z5423 u103 103),Z1770,Z1770⟩,⟨(R u48 Z2459 48),(R (R Z6983 u70 70) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R Z7593 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4422,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1953,(R Z6370 u82 82),Z1953,Z1953⟩,⟨Z2841,(R Z7100 u83 83),Z2841,Z2841⟩,⟨Z3682,Z7739,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z267,Z3903,Z267,Z267⟩,⟨(R Z1411 u83 83),Z4674,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2201,Z6777,Z2201,Z2201⟩,⟨(R Z3101 u128 128),(R Z7330 u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z587 u10 10),Z4122,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1603 96),(R Z4929 u103 103),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,Z6883,Z2333,Z2333⟩,⟨Z3337,(R Z7529 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4295,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1844,Z5998,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z7003 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3555,(R Z7614 u83 83),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z4484 u103 103),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1990,(R Z6426 u83 83),Z1990,Z1990⟩,⟨Z2882,Z7128,Z2882,Z2882⟩,⟨Z3733,Z7768,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3990,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z4716,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,(R Z6810 u83 83),Z2228,Z2228⟩,⟨Z3179,Z7363,Z3179,Z3179⟩⟩,⟨⟨(R u77 Z654 77),Z4166,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1646 96),Z5088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R (R Z6919 u70 70) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R Z7545 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z1011,Z4336,Z1011,Z1011⟩,⟨Z1864,(R Z6098 u70 70),Z1864,Z1864⟩,⟨Z2672,(R Z7025 u70 70),Z2672,Z2672⟩,⟨Z3615,(R Z7692 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1232 96),Z4542,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6558,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7146,Z2959,Z2959⟩,⟨Z3774,Z7787,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39098 ok39098)
