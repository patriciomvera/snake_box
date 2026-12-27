import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s28069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342675) (lf 90117) (lf 90117)) (node (lf 11289668611578937106466) (lf 7600977378459460927516) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436416017) (lf 130852689133590) (lf 5436416017) (lf 5436416017)) (lf 9372026984762365821102)) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622825) (lf 9150368779262130241576) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 945864784204152902) (lf 14564384969) (lf 14564384969)) (lf 66528306077785)) (node (node (lf 121506572230797) (lf 1080977167783411747) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 8043618181331607306286) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 8560235084195285319694) (lf 14832738461) (lf 14832738461)) (lf 17114718431)) (node (node (lf 128104984289445) (lf 6198817661073102192664) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291179273090748661770) (lf 8855365009061525962828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 130853024677926) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 4899282969) (lf 3539297) (lf 4899282969) (lf 4899282969)) (node (lf 101716973740197) (lf 8855193846986918133790) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157712302146) (lf 11140382753) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2007283)) (node (node (lf 12147990681) (lf 1134986279256350736) (lf 12147990681) (lf 12147990681)) (node (lf 138001528610995) (lf 9150512894450206359592) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232909840411) (lf 141303619682412) (lf 52232909840411) (lf 52232909840411)) (lf 69827243499579)) (node (node (lf 999903581619609754) (lf 5756068777307456864272) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548449) (lf 9298140893534214635566) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 15972810774) (lf 14967070879) (lf 14967070879)) (lf 3252619)) (node (node (lf 103915460010125) (lf 9371765728147973521432) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493458444) (lf 9298239996915272777818) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992019110232232) (lf 130853829984306) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3326247))) (node (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 8043600158137004769310) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 13288611910) (lf 16443416787) (lf 16443416787)) (lf 1675407239156768820)) (node (node (lf 1252047979033116695) (lf 1134993975838007326) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 7600869300864496861228) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 115458116829196) (lf 138003676356811) (lf 138003676356811)) (lf 9372081034555501002938)) (node (node (lf 10773096719422698307588) (lf 6862900443329807499280) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1736904) (lf 8855364996966898057270) (lf 1736904) (lf 1736904)) (node (lf 729121) (lf 108861986488346) (lf 729121) (lf 729121)) (lf 3260681)) (node (node (lf 131404458746023) (lf 7895918118056491204636) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 17248124940) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722712109) (lf 127557442535506) (lf 62129722712109) (lf 62129722712109)) (lf 3359035))) (node (node (node (lf 25839664226315) (lf 3506553) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825655849) (lf 7896134291938117009438) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 15972810785) (lf 122609976631495) (lf 122609976631495)) (lf 17114800343)) (node (node (lf 10404368998033204142090) (lf 927837185984806947) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 8855337969871575646252) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 91268994875406) (lf 8389369947) (lf 8389369947)) (lf 1153060609606975708)) (node (node (lf 12282306727) (lf 9371765723749927010320) (lf 12282306727) (lf 12282306727)) (node (lf 14027399367) (lf 9298122885732774887482) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 11006738468) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277079)) (node (node (lf 3288670225) (lf 6862999529118679597084) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491847) (lf 1044923633766301710) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503584176538449985582) (lf 8781541989675883348018) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342663)))) (node (node (node (node (lf 1161964990027087876) (lf 3359063) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 102816619602099) (lf 8043735265026314502172) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 1157516374034399258) (lf 16174948559) (lf 16174948559)) (lf 62129856946281)) (node (node (lf 927837191354318991) (lf 711647908310794256) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67624059232307) (lf 8855256902879259574312) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 1126008769299300422) (lf 16711885013) (lf 16711885013)) (lf 13872528070709319761976)) (node (node (lf 17044242358287) (lf 1144027563506122819) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 8855337970971087274030) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 1071934784022609934) (lf 6376087631) (lf 6376087631)) (lf 1056895)) (node (node (lf 1044931881915957412) (lf 7600770210677578252312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129206509478091) (lf 9372062994310682837068) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500509225) (lf 9224173768856100552742) (lf 66527500509225) (lf 66527500509225)) (lf 3490079))) (node (node (node (lf 1188989886728962052) (lf 3260771) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 134702322573477) (lf 6862963501421172195358) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055269994707) (lf 1157540564095877158) (lf 133055269994707) (lf 133055269994707)) (lf 2056435)) (node (node (lf 12080873624) (lf 783709902542848024) (lf 12080873624) (lf 12080873624)) (node (lf 1126004373065261234) (lf 9298239969427482083368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 6051171644292049518604) (lf 67626072694811) (lf 67626072694811)) (lf 140204713140467)) (node (node (lf 270367) (lf 7526956208386795044880) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 9371765743541136310324) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 945864778902454294) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 103365905588364) (lf 9372026936926361485336) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738507) (lf 9298276037806919712880) (lf 14832738507) (lf 14832738507)) (node (lf 7449976939) (lf 115462009143366) (lf 7449976939) (lf 7449976939)) (lf 3457327))) (node (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437260579666835947558) (lf 7600896314765679738910) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1777877) (lf 13557047370) (lf 1777877) (lf 1777877)) (lf 139104933028053)) (node (node (lf 14564139161) (lf 1134999473395925027) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 8855247897879028072492) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 134149814779916) (lf 120410684874907) (lf 120410684874907)) (lf 2072701)) (node (node (lf 98967590600869) (lf 6641602564839673528336) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027664488512367419458) (lf 9150666024534118629430) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827025) (lf 10335649818) (lf 1827025) (lf 1827025)) (lf 3244301)) (node (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 1071945231396356108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 137453047332946) (lf 68726792233005) (lf 68726792233005)) (lf 3375425))) (node (node (node (lf 43433863553039) (lf 3244411) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 16375881844) (lf 1777753) (lf 1777753)) (lf 16309215415)) (node (node (lf 102265185861787) (lf 1080959575597277230) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228309023) (lf 8043708252224643252268) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 111060204470286) (lf 6241820701) (lf 6241820701)) (lf 1153060609204125884)) (node (node (lf 1384489) (lf 7600977371862391160848) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 9371927876426256826426) (lf 15638143177) (lf 15638143177)) (node (lf 1990887) (lf 7748542328248197529636) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 1157559254183215118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735783) (lf 1125997771565662258) (lf 140203907735783) (lf 140203907735783)) (lf 3260747)))) (node (node (node (node (lf 1368207) (lf 3490139) (lf 1368207) (lf 1368207)) (node (lf 133053390684339) (lf 9298140883638609985564) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432081) (lf 1157559254988521498) (lf 14027432081) (lf 14027432081)) (lf 111225898279994892218925104)) (node (node (lf 82209907429036952849072140) (lf 783705503086960656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 8043618178033072422952) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 1157552661676752978) (lf 16711884953) (lf 16711884953)) (lf 16712016089)) (node (node (lf 52228882915343) (lf 1135026961187029059) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 8855364992568851546158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1125990074983677974) (lf 8523604055) (lf 8523604055)) (lf 2105599)) (node (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 9298239990318203011150) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803303) (lf 945847188461338662) (lf 136905372803303) (lf 136905372803303)) (lf 3227941))) (node (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 12685058213) (lf 6715398556030482104350) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610195) (lf 1157559255793827878) (lf 64327403610195) (lf 64327403610195)) (lf 16846315699)) (node (node (lf 116560313417880) (lf 837755297094647836) (lf 116560313417880) (lf 116560313417880)) (node (lf 1126004372998078618) (lf 6641611587432091074604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357895706) (lf 84671790792716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067032763)) (node (node (lf 1319071) (lf 9371630615761105649680) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 8855364995867386429492) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 945866977925742614) (lf 778333) (lf 778333)) (lf 3449251)) (node (node (lf 26941189316623) (lf 6420178592157042720796) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 2105377) (lf 14832738445) (lf 14832738445)) (node (lf 7449960523) (lf 134153707094086) (lf 7449960523) (lf 7449960523)) (lf 3277107))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639155) (lf 8855274911780210950174) (lf 12416639155) (lf 12416639155)) (node (lf 2007253) (lf 17248698450) (lf 2007253) (lf 2007253)) (lf 1135043461982863572)) (node (node (lf 32437673631771) (lf 918828887084392492) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 8560235083095773691916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727732019261)) (node (node (lf 1368103) (lf 7895981161854204739600) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8043681238323460374586) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 909811794372542490) (lf 1810641) (lf 1810641)) (lf 3293455)) (node (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 9529729038) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845393964) (lf 137454523727976) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506497))) (node (node (node (lf 9961593105863934074890) (lf 3391869) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639157) (lf 9372026940224896368670) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 16778272890) (lf 5973401625) (lf 5973401625)) (lf 15503909047)) (node (node (lf 119859250970779) (lf 981886979388497978) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341855) (lf 9298140892434703007788) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 130851414065166) (lf 14832853205) (lf 14832853205)) (lf 14093889002893577404478)) (node (node (lf 57727112241189) (lf 9372080975723843518480) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 9372062984415078187066) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908967) (lf 1125990074984267812) (lf 1908967) (lf 1908967)) (lf 3277083)) (node (node (lf 11879686289) (lf 7822257242551085383708) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 270358) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 9002956974950468698186) (lf 140203773485263) (lf 140203773485263)) (lf 3457357)))) (node (node (node (node (lf 1677860869) (lf 3440993) (lf 1677860869) (lf 1677860869)) (node (lf 33538661834789) (lf 6420223629252828135454) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 17248321572) (lf 1728595) (lf 1728595)) (lf 1153054011731804336)) (node (node (lf 936836693155233932) (lf 927820693310300176) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648923) (lf 7896107275837910876200) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398212635) (lf 1157555961688080488) (lf 51133398212635) (lf 51133398212635)) (lf 2056315)) (node (node (lf 86441664369572614550798350) (lf 1144046255204073507) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 8855401021365870575662) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 13556596758) (lf 8523603999) (lf 8523603999)) (lf 3162371)) (node (node (lf 59926403915789) (lf 7527046284777389129752) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9372026969911710318676) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 111062620389426) (lf 132506789159081) (lf 132506789159081)) (lf 3211559))) (node (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 6862999530218191224862) (lf 1499191) (lf 1499191)) (node (lf 1531287651155116117) (lf 11946434610) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 68727597867061)) (node (node (lf 47832447049751) (lf 900806791724818462) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 6715425585324827770924) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 7748380185467472363532) (lf 138003542139083) (lf 138003542139083)) (lf 138005018534075)) (node (node (lf 303139) (lf 7895909104260166680592) (lf 303139) (lf 303139)) (node (lf 14295867593) (lf 8855337975369133785142) (lf 14295867593) (lf 14295867593)) (node (lf 761945) (lf 137447141638166) (lf 761945) (lf 761945)) (lf 3383707)) (node (node (lf 11142328850567662002190) (lf 7379409283991684235292) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 44535523106831) (lf 1157509776025010188) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250187) (lf 13556875338) (lf 16846250187) (lf 16846250187)) (lf 3424565))) (node (node (node (lf 112161729937549) (lf 3408249) (lf 112161729937549) (lf 112161729937549)) (node (lf 12282388647) (lf 7600959365160463040542) (lf 12282388647) (lf 12282388647)) (node (lf 12617996333166656798742) (lf 17248878696) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 1135043461982617780)) (node (node (lf 32437673615371) (lf 819750793317302307) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091053) (lf 9297996777246626889772) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1125977980355657742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672121417788)) (node (node (lf 1324087979945549858) (lf 9297933711458680799248) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035945575865450695) (lf 8043708259921224646714) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105561) (lf 108862657576996) (lf 2105561) (lf 2105561)) (lf 3490065)) (node (node (lf 7583703087) (lf 9297933718055750565916) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 1157522970298957838) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 134156391448686) (lf 69826572574767) (lf 69826572574767)) (lf 3211591))) (node (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 12416622761) (lf 7600842277067709333544) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157552659529269298) (lf 8120901705) (lf 8120901705)) (lf 1117025763931635894)) (node (node (lf 10478164998020239958042) (lf 963880277192015907) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 801718806245687310) (lf 14832804045) (lf 14832804045)) (lf 17114816751)) (node (node (lf 101716168335525) (lf 6420169582758764707864) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174300683) (lf 9298239987019668127816) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911047) (lf 111061815083046) (lf 16040911047) (lf 16040911047)) (lf 3440925)) (node (node (lf 16174686353) (lf 9150422815860589019164) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 127554154201110) (lf 5436448841) (lf 5436448841)) (lf 140203773255855) (lf 3195219))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 1378131176279400482) (lf 8043699236229295472668) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7583965201) (lf 134151224066070) (lf 7583965201) (lf 7583965201)) (lf 9372026984762097385646)) (node (node (lf 13892837519) (lf 3506559) (lf 13892837519) (lf 13892837519)) (node (lf 16711622809) (lf 9297942731852075089960) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1157552660871446598) (lf 16711885015) (lf 16711885015)) (lf 66528306077753)) (node (node (lf 12684861581) (lf 1080977167783411779) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 9297996778346138517550) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 945833994321805326) (lf 16980353181) (lf 16980353181)) (lf 17114587327)) (node (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233316286277107722) (lf 9298086866831360507980) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642313) (lf 134151559610406) (lf 66528037642313) (lf 66528037642313)) (lf 3408159))) (node (node (node (lf 1188972293469110276) (lf 3162467) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 12416622771) (lf 9371702681051725103134) (lf 12416622771) (lf 12416622771)) (node (lf 1522266157846519874) (lf 11141390374) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 16846332147)) (node (node (lf 14295474329) (lf 1134986279256612880) (lf 14295474329) (lf 14295474329)) (node (lf 138001528610971) (lf 8855401018067335692328) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195803) (lf 137449758998636) (lf 67626341195803) (lf 67626341195803)) (lf 13946306041455445885018)) (node (node (lf 8191210140627843104910) (lf 6198790635077291409424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 9150666020136072118318) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 16375513110) (lf 14967038159) (lf 14967038159)) (lf 3260675)) (node (node (lf 846773498580074636) (lf 8043618169236979400728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249124504285802504204) (lf 9372026973210245202010) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1117020816129196200) (lf 134152364916786) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680279) (lf 9371765731446508404766) (lf 34638307680279) (lf 34638307680279)) (node (lf 1745107) (lf 17248600134) (lf 1745107) (lf 1745107)) (lf 1675407238955171892)) (node (node (lf 1253401) (lf 1144001175226703902) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 127552744914956) (lf 122610245001371) (lf 122610245001371)) (lf 9372081034554964132026)) (node (node (lf 10773132748219717271556) (lf 7379409277394614468624) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1736908) (lf 9371873831031705026614) (lf 1736908) (lf 1736908)) (node (lf 106390194915959185433296928) (lf 111061009776666) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293449)) (node (node (lf 131403384938639) (lf 8043492070646436053020) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 891801246301208588) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 14093746258) (lf 68727060930637) (lf 68727060930637)) (lf 3391803))) (node (node (node (lf 43431850270731) (lf 3539321) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825655833) (lf 8043708244528061857822) (lf 3825655833) (lf 3825655833)) (node (lf 14430134471) (lf 15973228654) (lf 14430134471) (lf 14430134471)) (lf 17114800311)) (node (node (lf 10404369013426366930954) (lf 927837185984978990) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 9150485875051465343020) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 7748380186566983991310) (lf 6241869853) (lf 6241869853)) (lf 1153060609606975676)) (node (node (lf 127005875314855) (lf 8043618164838932889616) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 876579) (lf 130852890460196) (lf 876579) (lf 876579)) (lf 3293463)) (node (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 88520216379406) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735787) (lf 7748542335944778924082) (lf 140203907735787) (lf 140203907735787)) (lf 3424585)))) (node (node (node (node (lf 106501) (lf 3424599) (lf 106501) (lf 106501)) (node (lf 133603213615283) (lf 8043744272225569259548) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448465) (lf 10805788698) (lf 14027448465) (lf 14027448465)) (lf 62129722695729)) (node (node (lf 1140973581) (lf 756683904920084496) (lf 1140973581) (lf 1140973581)) (node (lf 67624059232283) (lf 9150404808059149271080) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 945866983227408458) (lf 14564368537) (lf 14564368537)) (lf 113643749955257345633878072)) (node (node (lf 34636696870935) (lf 1144030862041055299) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 9150485876150976970798) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 10334978070) (lf 8523604059) (lf 8523604059)) (lf 1056893)) (node (node (lf 1044936279962468516) (lf 8043492068447412797464) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 129207314784459) (lf 9372081008709192351820) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098088) (lf 7453376409769309945894) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522847))) (node (node (node (lf 1188989886728962064) (lf 3309923) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 16443154611) (lf 7527046288075924013086) (lf 16443154611) (lf 16443154611)) (node (lf 133055538430163) (lf 1044926383820439590) (lf 133055538430163) (lf 133055538430163)) (lf 1990867)) (node (node (lf 14228357272) (lf 1134990677302861848) (lf 14228357272) (lf 14228357272)) (node (lf 9224227824150620029082) (lf 9372026945722454507560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 78074720927756) (lf 67626072629275) (lf 67626072629275)) (lf 140204713140459)) (node (node (lf 270365) (lf 8043465042451602014224) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 8043618184630142189620) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1044943972181000214) (lf 14966972575) (lf 14966972575)) (lf 3326211)) (node (node (lf 103365704188044) (lf 9372080980121890029592) (lf 103365704188044) (lf 103365704188044)) (node (lf 13758980237) (lf 9372063014101892137072) (lf 13758980237) (lf 13758980237)) (node (lf 8255283307) (lf 127556637229126) (lf 8255283307) (lf 8255283307)) (lf 3506479))) (node (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437260579666835947542) (lf 7822257243650597011486) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 16443449557) (lf 17248632906) (lf 16443449557) (lf 16443449557)) (lf 139104933028021)) (node (node (lf 118759605141657) (lf 783720897659125804) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107373) (lf 9150395803058917769260) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 137448349712396) (lf 138003407855771) (lf 138003407855771)) (lf 68727732084845)) (node (node (lf 11544101029) (lf 6862963493724590800912) (lf 11544101029) (lf 11544101029)) (node (lf 1468216364308684866) (lf 9372026953419035902006) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105567) (lf 130852219371546) (lf 2105567) (lf 2105567)) (lf 3293453)) (node (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 1157559254048997388) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408012) (lf 15570141288) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408193))) (node (node (node (lf 43433863667727) (lf 3277179) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 17248977012) (lf 5973401685) (lf 5973401685)) (lf 17114652887)) (node (node (lf 119857371906203) (lf 1135002771931029550) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341879) (lf 8855364991469339918380) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 115458251046926) (lf 8389369933) (lf 8389369933)) (lf 2089087)) (node (node (lf 26940786663461) (lf 7896125277042280857616) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045382) (lf 9150666026733141884986) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990891) (lf 8781596025174830497828) (lf 1990891) (lf 1990891)) (lf 3490073)) (node (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 1125988427059118094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 7748542346939895201862) (lf 140203907735759) (lf 140203907735759)) (lf 3293515)))) (node (node (node (node (lf 1630351) (lf 3318163) (lf 1630351) (lf 1630351)) (node (lf 133053390700723) (lf 9371927859933582409756) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948553) (lf 747687708901818404) (lf 16174948553) (lf 16174948553)) (lf 132507192074449)) (node (node (lf 97316511015053) (lf 783705504496336912) (lf 97316511015053) (lf 97316511015053)) (node (lf 67623924949019) (lf 8855274917277769089064) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 1071972170840522834) (lf 1794139) (lf 1794139)) (lf 16712016057)) (node (node (lf 52231030431771) (lf 1144034160575987779) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9150512897748741242926) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 11140382742) (lf 6376054815) (lf 6376054815)) (lf 2105597)) (node (node (lf 26941055082509) (lf 6420223625954293252120) (lf 26941055082509) (lf 26941055082509)) (node (lf 128656686547147) (lf 9372026966613175435342) (lf 128656686547147) (lf 128656686547147)) (node (lf 132506789404873) (lf 8781596026274342125606) (lf 132506789404873) (lf 132506789404873)) (lf 3260709))) (node (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (node (lf 16443220149) (lf 6862972508620426952734) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 1125991177113255974) (lf 64327672045651) (lf 64327672045651)) (lf 16309182643)) (node (node (lf 30238650343447) (lf 783713199668355102) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 7600842279266732589100) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 90169349013516) (lf 121510733439179) (lf 121510733439179)) (lf 140204578791643)) (node (node (lf 1319069) (lf 5829873768000938803216) (lf 1319069) (lf 1319069)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 778329) (lf 1071972167417741334) (lf 778329) (lf 778329)) (lf 3482023)) (node (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769868) (lf 137449759055994) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255266891) (lf 137452242026566) (lf 8255266891) (lf 8255266891)) (lf 3309875))) (node (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639143) (lf 9150422816960100646942) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 15570108449) (lf 1761367) (lf 1761367)) (lf 1135043461982863540)) (node (node (lf 50029859676187) (lf 927836086473162787) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 7379535393577343860780) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 945832894810177548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366077)) (node (node (lf 30239724216359) (lf 8043555114444149587984) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893181639) (lf 8855337977568157040698) (lf 13893181639) (lf 13893181639)) (node (lf 2105565) (lf 91270471270436) (lf 2105565) (lf 2105565)) (lf 3408145)) (node (node (lf 3288719405) (lf 6862963500321660567580) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 10805690382) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 15972810860) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 9961593105864873607183) (lf 3416479) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12416639145) (lf 9372080983420424912926) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 17249026170) (lf 5973385289) (lf 5973385289)) (lf 1144050661036179670)) (node (node (lf 1286173) (lf 1135009369000796218) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 9150666019036560490540) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 134149948997646) (lf 14832853197) (lf 14832853197)) (lf 14093889002893577273406)) (node (node (lf 7046766631) (lf 5829873772398985314328) (lf 7046766631) (lf 7046766631)) (node (lf 58829040082955) (lf 8855365006862502707272) (lf 58829040082955) (lf 58829040082955)) (node (lf 15638257863) (lf 9224443983734231646244) (lf 15638257863) (lf 15638257863)) (lf 3293467)) (node (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 1318934) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 9224317903835385970762) (lf 140203773485231) (lf 140203773485231)) (lf 3490125)))) (node (node (node (node (lf 2751668241) (lf 3473761) (lf 2751668241) (lf 2751668241)) (node (lf 64324987412517) (lf 6862945487022662680606) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 1157522971775352868) (lf 50033618231379) (lf 50033618231379)) (lf 1153054011731607728)) (node (node (lf 7674638256168252850316) (lf 963849490866135056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393267) (lf 9371846801737359360040) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 1126027460996972648) (lf 67626206978075) (lf 67626206978075)) (lf 69827377979483)) (node (node (lf 86441664369572614550765582) (lf 1144046255204073539) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 9150548926545760272430) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 14093533206) (lf 14967070935) (lf 14967070935)) (lf 3195139)) (node (node (lf 11068532865974057410572) (lf 8043555118842196099096) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928820162635) (lf 9150666042126304673878) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835670185) (lf 115460666966066) (lf 136904835670185) (lf 136904835670185)) (lf 3227943))) (node (node (node (lf 42332338626571) (lf 3211631) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339772796967) (lf 8043591150937750011934) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 17248436274) (lf 14564368595) (lf 14564368595)) (lf 66528305913909)) (node (node (lf 1252030385236410391) (lf 927828389891694622) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 6862999537914772619308) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 97865930522636) (lf 121510733373595) (lf 121510733373595)) (lf 138004481663163)) (node (node (lf 319523) (lf 8043483056850111528976) (lf 319523) (lf 319523)) (node (lf 14228750536) (lf 9150485880549023481910) (lf 14228750536) (lf 14228750536)) (node (lf 761937) (lf 90170288537626) (lf 761937) (lf 761937)) (lf 3178761)) (node (node (lf 91277957943850287122137102) (lf 7526983236581629083676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 9395511308) (lf 61028197556295) (lf 61028197556295)) (node (lf 137454927306954) (lf 130855440597066) (lf 137454927306954) (lf 137454927306954)) (lf 3359031))) (node (node (node (lf 112161730035853) (lf 3424633) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819292327) (lf 8043681222930297585694) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 884769) (lf 119311441748167) (lf 119311441748167)) (lf 17114800371)) (node (node (lf 50029859659787) (lf 819750794189783086) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091037) (lf 9371783753541599313964) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 84671925010446) (lf 1810525) (lf 1810525)) (lf 114852675792886373586534460)) (node (node (lf 1324087980348203042) (lf 6715398548333900709904) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 111061680865316) (lf 1777825) (lf 1777825)) (lf 3522833)) (node (node (lf 3288703017) (lf 6715398554930970476572) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491851) (lf 891801246435426318) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 137454926381166) (lf 62129856700463) (lf 62129856700463)) (lf 3227975))) (node (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 12416622745) (lf 7895990182247599030312) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1071954578654478386) (lf 5973286937) (lf 5973286937)) (lf 1144050660230742198)) (node (node (lf 85837127663781805736280076) (lf 1080973869248479267) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 8043591159733843034158) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 8781451897892126474254) (lf 16980353237) (lf 16980353237)) (lf 17114816735)) (node (node (lf 128104447402149) (lf 6862891440528599253016) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979607051) (lf 9372026963314640552008) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911015) (lf 115459861659686) (lf 16040911015) (lf 16040911015)) (lf 3473693)) (node (node (lf 8855234388183685070992) (lf 9297996768450533867548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 141302814277654) (lf 7583965261) (lf 7583965261)) (lf 9372026984762366017742) (lf 3227987))))) (node (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 1378133375302656034) (lf 9371864809538799108124) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448525) (lf 141303619682326) (lf 14027448525) (lf 14027448525)) (lf 9372022478413690945710)) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 9371729708147047514152) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1071965573770756166) (lf 14564384921) (lf 14564384921)) (lf 13872528070710125199448)) (node (node (lf 8117414157133615939724) (lf 1135020364117164067) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 9371783754641110941742) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 8781596013080202592270) (lf 1826911) (lf 1826911)) (lf 9445881521099197104318)) (node (node (lf 828759099802173604) (lf 6420178589958019465240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 99740291233317385788735498) (lf 9371900864724097204300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 137450094542886) (lf 66528037642281) (lf 66528037642281)) (lf 3440927))) (node (node (node (lf 1188989885655154692) (lf 3195235) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 12685058227) (lf 6420241643651337650206) (lf 12685058227) (lf 12685058227)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (lf 16443662547)) (node (node (lf 14295670937) (lf 1143993478645571600) (lf 14295670937) (lf 14295670937)) (node (lf 138001260109979) (lf 8855419032465845207080) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 1126030759531855982) (lf 67626072694859) (lf 67626072694859)) (lf 13946306041455445884986)) (node (node (lf 999903581619609742) (lf 6346364587667236257808) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515697) (lf 9298239972726016966702) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 16778215446) (lf 17114587351) (lf 17114587351)) (lf 3285391)) (node (node (lf 103365905588388) (lf 7896107267041817853976) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432139) (lf 9298276025712291807322) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621220008) (lf 137450899849266) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506477))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 7379535385880762466334) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 13556596769) (lf 16443416787) (lf 16443416787)) (lf 139104664576213)) (node (node (lf 3825410071) (lf 783718698635870248) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 9396125708) (lf 138003676356763) (lf 138003676356763)) (lf 9298289549712696230074)) (node (node (lf 10773132750418740527108) (lf 7526983229984559317008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 115459056353306) (lf 1827037) (lf 1827037)) (lf 3178765)) (node (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929465414) (lf 945844441829752844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 130855977467986) (lf 68727060930605) (lf 68727060930605)) (lf 3473723))) (node (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 8043735266125826129950) (lf 8120639543) (lf 8120639543)) (node (lf 14967038151) (lf 15972966510) (lf 14967038151) (lf 14967038151)) (lf 16711868599)) (node (node (lf 10404369013426501148682) (lf 963865983540813870) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 7600977387255553949740) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 97866064740366) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345000124)) (node (node (lf 12282355879) (lf 7600959357463881646096) (lf 12282355879) (lf 12282355879)) (node (lf 15638012103) (lf 9150566947541339553850) (lf 15638012103) (lf 15638012103)) (node (lf 194620672196642) (lf 134151425392676) (lf 194620672196642) (lf 194620672196642)) (lf 3326231)) (node (node (lf 7583703057) (lf 6863008536317934354460) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1071945231530573838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 8781560004074392862770) (lf 132507192090831) (lf 132507192090831)) (lf 3195211)))) (node (node (node (node (lf 303109) (lf 3359067) (lf 303109) (lf 303109)) (node (lf 102266796671155) (lf 8855419025868775440412) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 17248239642) (lf 14027432137) (lf 14027432137)) (lf 111225898279995991998988336)) (node (node (lf 5435957261) (lf 756683906732064784) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115739) (lf 9371765736944066543656) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 1157540566511796298) (lf 16711885001) (lf 16711885001)) (lf 16712114409)) (node (node (lf 52228882915351) (lf 1144031961552699459) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056831) (lf 9371846805035894243374) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 891797393312530454) (lf 6376087583) (lf 6376087583)) (lf 1056889)) (node (node (lf 1044936280432255142) (lf 8855148807692109463576) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 129207314800843) (lf 8855392031758801862734) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551554600) (lf 8781541983078813581350) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178789))) (node (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 12416622757) (lf 7600833264370896437278) (lf 12416622757) (lf 12416622757)) (node (lf 133055538446547) (lf 1071947981584711718) (lf 133055538446547) (lf 133055538446547)) (lf 1990835)) (node (node (lf 14228553880) (lf 1134990677303123992) (lf 14228553880) (lf 14228553880)) (node (lf 1126004373065261210) (lf 9372062974519473537064) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961290) (lf 6567680478356856487948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204713140443)) (node (node (lf 270361) (lf 8855121781696298680336) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9298077846437966217268) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 108858899480598) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 846773498580074636) (lf 6198817663272125448220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742795) (lf 13288439878) (lf 7315742795) (lf 7315742795)) (lf 3162419))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437260579666835849238) (lf 7896044219945569435678) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16443482325) (lf 14093533217) (lf 16443482325) (lf 16443482325)) (lf 136905641074869)) (node (node (lf 1269787) (lf 837764093187670060) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9297969755648862617644) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 7453376395475658784780) (lf 138003407790235) (lf 138003407790235)) (lf 68727732084797)) (node (node (lf 12080971941) (lf 7379472327789397770256) (lf 12080971941) (lf 12080971941)) (node (lf 1468220762355195970) (lf 9372062982216054931510) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1826977) (lf 134150754304026) (lf 1826977) (lf 1826977)) (lf 3211535)) (node (node (lf 8781505959783715618958) (lf 6862945485923151052828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 141296773808142) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314407980) (lf 130857453863016) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440961))) (node (node (node (lf 9961448981879765196810) (lf 3342715) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 16778215457) (lf 5973401673) (lf 5973401673)) (lf 17114652855)) (node (node (lf 981886983952629915) (lf 1144009971319988270) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 8855419034664868462636) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 127552879132686) (lf 6241755165) (lf 6241755165)) (lf 69827243663423)) (node (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 16242262246) (lf 9224317882944665042980) (lf 16242262246) (lf 16242262246)) (lf 3522841)) (node (node (lf 16174686383) (lf 7527109337371195686940) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 141297579147286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 8560235117180634153034) (lf 140203907735727) (lf 140203907735727)) (lf 3342667)))) (node (node (node (node (lf 1630375) (lf 3375457) (lf 1630375) (lf 1630375)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 11006148641) (lf 14027399313) (lf 14027399313)) (lf 132507192074417)) (node (node (lf 114908697059469) (lf 819734300642795536) (lf 114908697059469) (lf 114908697059469)) (node (lf 11584834534455804051482) (lf 9150422822457658785832) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626206978131) (lf 1157559258746617938) (lf 67626206978131) (lf 67626206978131)) (lf 136905641238745)) (node (node (lf 34636696838159) (lf 1135039055815114787) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 9298086850338686091310) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 11945787414) (lf 8523604047) (lf 8523604047)) (lf 2105593)) (node (node (lf 59926672416805) (lf 6420241640352802766872) (lf 59926672416805) (lf 59926672416805)) (node (lf 128657491853515) (lf 9372062995410194464846) (lf 128657491853515) (lf 128657491853515)) (node (lf 136905372803273) (lf 8781695105466144456742) (lf 136905372803273) (lf 136905372803273)) (lf 3309861))) (node (node (node (lf 5033287691) (lf 3342697) (lf 5033287691) (lf 5033287691)) (node (lf 16443154597) (lf 7379481342685233922078) (lf 16443154597) (lf 16443154597)) (node (lf 1531274456747122770) (lf 11945787425) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 2007157)) (node (node (lf 47830836387863) (lf 819741997224189982) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 8855220876281263800364) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 7748371178268217606156) (lf 138003542139091) (lf 138003542139091)) (lf 140204578791611)) (node (node (lf 1319065) (lf 6862891436130552741904) (lf 1319065) (lf 1319065)) (node (lf 614467) (lf 9372026952319524274228) (lf 614467) (lf 614467)) (node (lf 778321) (lf 1126015363751493654) (lf 778321) (lf 778321)) (lf 3514795)) (node (node (lf 11142112670088899641358) (lf 6715326497336932417564) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 725157614727577612) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 115462277578826) (lf 16846282987) (lf 16846282987)) (lf 3326259))) (node (node (node (lf 94568470151309) (lf 3252619) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015642841255) (lf 9297996769550045495326) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 15570575464) (lf 47834326425623) (lf 47834326425623)) (lf 1117027414004367540)) (node (node (lf 50029725442059) (lf 1080958476085649452) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 8781596011980690964492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672658419772)) (node (node (lf 10846928735012546469922) (lf 8855211853688846254096) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14430052551) (lf 8043699252721969889338) (lf 14430052551) (lf 14430052551)) (node (lf 1810593) (lf 8781397866791225835556) (lf 1810593) (lf 1810593)) (lf 3440913)) (node (node (lf 3288719401) (lf 7600833263271384809500) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 9530515470) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574827) (lf 16375513196) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 9961593105864873598986) (lf 3506557) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 6641602578033813061672) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 891810593559330866) (lf 8120901717) (lf 8120901717)) (lf 1144050661036179638)) (node (node (lf 51129237069837) (lf 918844280247222307) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9372026947921477763116) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 137448483930126) (lf 16980353243) (lf 16980353243)) (lf 115457138711704186097745982)) (node (node (lf 7046766629) (lf 6198808653873847435288) (lf 7046766629) (lf 7046766629)) (node (lf 58829979639883) (lf 9150512912042392404040) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 97867675353126) (lf 15638257831) (lf 15638257831)) (lf 3375389)) (node (node (lf 11879653521) (lf 8043618171436002656284) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 2105366) (lf 5436465225) (lf 5436465225)) (lf 140203773452495) (lf 3359055)))) (node (node (node (node (lf 4899151889) (lf 3490145) (lf 4899151889) (lf 4899151889)) (node (lf 11363716799950966136882) (lf 7379454321087469649950) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12470404365078758056002) (lf 1044925284308811812) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9445818464106941382832)) (node (node (lf 936845490254913678) (lf 1080943082922598416) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001394393243) (lf 9371864816135868874792) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905995) (lf 130852689133676) (lf 52232909905995) (lf 52232909905995)) (lf 69827377979451)) (node (node (lf 105014032031887) (lf 1135043453861691427) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 9371909855430677545006) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 15570108438) (lf 14967070927) (lf 14967070927)) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 7600842268271616311320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625469003) (lf 9372026971011221946454) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465800) (lf 127555295051826) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260711))) (node (node (node (lf 15944059559941) (lf 3244399) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772796951) (lf 6863008537417445982238) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804051) (lf 13288128545) (lf 14832804051) (lf 14832804051)) (lf 68727329169461)) (node (node (lf 1252047977422454807) (lf 1080950779503992862) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 108861046964236) (lf 122610245066955) (lf 122610245066955)) (lf 9372081034555501134042)) (node (node (lf 417827) (lf 6198817656675055681552) (lf 417827) (lf 417827)) (node (lf 14228750536) (lf 9371846809433940754486) (lf 14228750536) (lf 14228750536)) (node (lf 1056861) (lf 91269800181786) (lf 1056861) (lf 1056861)) (lf 3211529)) (node (node (lf 97318524477583) (lf 7600770212876601507868) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 10805673996) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 134153975529546) (lf 68727060930667) (lf 68727060930667)) (lf 3473719))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855785096552530086) (lf 8043699237328807100446) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384979) (lf 1319020) (lf 14564384979) (lf 14564384979)) (lf 16712098007)) (node (node (lf 50031738740763) (lf 900815587818102830) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 7896107278036934131756) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 90169483231246) (lf 6241869909) (lf 6241869909)) (lf 139105067049149)) (node (node (lf 100617059377319) (lf 7379481334988652527632) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028807) (lf 8043735281518988918842) (lf 7047028807) (lf 7047028807)) (node (lf 2105553) (lf 115459727441956) (lf 2105553) (lf 2105553)) (lf 3162391)) (node (node (lf 3288702993) (lf 6862972507520915324956) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826438094895) (lf 137455329034356) (lf 69826438094895) (lf 69826438094895)) (lf 3260743))) (node (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622837) (lf 8043564134837543878696) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157559256599134258) (lf 8120901657) (lf 8120901657)) (lf 1144047361695858870)) (node (node (lf 10478164998020239958028) (lf 1080976068271767619) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 7600878309163263246382) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9224173755661961019406) (lf 14832803997) (lf 14832803997)) (lf 17114816703)) (node (node (lf 128104984289447) (lf 7526974227183351070744) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855918146) (lf 9372062992111659581512) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892551) (lf 127554489745446) (lf 1892551) (lf 1892551)) (lf 3490077)) (node (node (lf 1466419) (lf 9371783744745506291740) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 10805411862) (lf 5436448785) (lf 5436448785)) (lf 9372026984762366017710) (lf 3277139))))) (node (node (node (node (node (lf 548875) (lf 3539285) (lf 548875) (lf 548875)) (node (lf 1378133375436873762) (lf 8043708243428550230044) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448521) (lf 137449758998550) (lf 14027448521) (lf 14027448521)) (lf 1974385)) (node (node (lf 113811198828687) (lf 684626310546522128) (lf 113811198828687) (lf 113811198828687)) (node (lf 33539064487963) (lf 7379517376979811090472) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368585) (lf 1157559257941311558) (lf 14564368585) (lf 14564368585)) (lf 13872528070710125068344)) (node (node (lf 1302559) (lf 1135020364117164099) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 7600959373956556062766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 1044913186124136462) (lf 6376087639) (lf 6376087639)) (lf 2105473)) (node (node (lf 8560118009301034123428) (lf 6862900447727854010392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 801732000385220646) (lf 62129453998121) (lf 62129453998121)) (lf 3473695))) (node (node (node (lf 1188989886728896516) (lf 3228003) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12148170917) (lf 6641602572536254922782) (lf 12148170917) (lf 12148170917)) (node (lf 119861130461395) (lf 891803996489564198) (lf 119861130461395) (lf 119861130461395)) (lf 16443662515)) (node (node (lf 14295670941) (lf 711652306357305368) (lf 14295670941) (lf 14295670941)) (node (lf 855787295844221082) (lf 9150666016837537234984) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 1126034058066739316) (lf 50033349713947) (lf 50033349713947)) (lf 13946297033705294348346)) (node (node (lf 1318945) (lf 6420151563962208682000) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9372080992216517935150) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 909824986230177814) (lf 14967038111) (lf 14967038111)) (lf 3293443)) (node (node (lf 96768634421388) (lf 9371864807339775852568) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 9372063002007264231514) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 111063962566726) (lf 1925227) (lf 1925227)) (lf 3359023))) (node (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 7527109338470707314718) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449557) (lf 13557309514) (lf 16443449557) (lf 16443449557)) (lf 139104664576181)) (node (node (lf 10330573028833030774806) (lf 1080956277062393896) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107741) (lf 8043591158634331406380) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 130851279847436) (lf 138003407855819) (lf 138003407855819)) (lf 9372076526007534436538)) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 9371909859828724056118) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 127553684439066) (lf 1827033) (lf 1827033)) (lf 3195149)) (node (node (lf 1071961176731410598) (lf 9150296715071022415900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100948774286038799349235726) (lf 141296640294924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 134154512400466) (lf 62129722466349) (lf 62129722466349)) (lf 3350935))) (node (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 8043744273325080887326) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176198) (lf 17248927854) (lf 999917878962176198) (lf 999917878962176198)) (lf 17114751191)) (node (node (lf 120409073885339) (lf 1080959575597105187) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 108861181181966) (lf 8389369941) (lf 8389369941)) (lf 1153060609606779068)) (node (node (lf 1035927981531660455) (lf 7896107262643771342864) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15638077641) (lf 9298140900131284402234) (lf 15638077641) (lf 15638077641)) (node (lf 1925351) (lf 137449960325156) (lf 1925351) (lf 1925351)) (lf 3408153)) (node (node (lf 11879702701) (lf 8043600157037493141532) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 1157555955648282638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090799) (lf 9224317890641246437426) (lf 132507192090799) (lf 132507192090799)) (lf 3244363)))) (node (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 133053122248883) (lf 9150566931048665137180) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948557) (lf 891797397272313882) (lf 16174948557) (lf 16174948557)) (lf 111225898279995991730552880)) (node (node (lf 5436219409) (lf 774698303698001936) (lf 5436219409) (lf 5436219409)) (node (lf 67624193450035) (lf 7379535391378320605224) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 1157559258209747018) (lf 14564270233) (lf 14564270233)) (lf 16712114393)) (node (node (lf 34636696870927) (lf 1080983764853276707) (lf 34636696870927) (lf 34636696870927)) (node (lf 466993) (lf 9298077843139431333934) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 11006148630) (lf 6376054863) (lf 6376054863)) (lf 1056881)) (node (node (lf 1044936280432255140) (lf 9371657641756916432920) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1053962173398221003) (lf 9150666037728258162766) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361843598065704) (lf 8781559997477323096102) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195173))) (node (node (node (lf 1812045835) (lf 3178857) (lf 1812045835) (lf 1812045835)) (node (lf 16443187381) (lf 8043555122140730982430) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1157555957258895398) (lf 1744981) (lf 1744981)) (lf 16846315731)) (node (node (lf 14228553884) (lf 711654507528044572) (lf 14228553884) (lf 14228553884)) (node (lf 1126003273486450842) (lf 9372080988917983051816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961242) (lf 9395421196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067163867)) (node (node (lf 270353) (lf 9297843639466133225488) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9371864822732938641460) (lf 2105505) (lf 2105505)) (node (lf 9371950412022486253726) (lf 1071965570347876374) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3416479)) (node (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 9372081032898448162936) (lf 14027432077) (lf 14027432077)) (node (lf 8255299691) (lf 130855172161606) (lf 8255299691) (lf 8255299691)) (lf 3195187))) (node (node (node (lf 112710479126669) (lf 3178869) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957927) (lf 8043618172535514284062) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 14094180434) (lf 1810645) (lf 1810645)) (lf 139104664330421)) (node (node (lf 17044376608779) (lf 900814488306286627) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091067) (lf 9371756731943835041836) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 7748542315054057996300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727732019293)) (node (node (lf 12081004709) (lf 7600833256674315042832) (lf 12081004709) (lf 12081004709)) (node (lf 1468220762757849154) (lf 9372080996614564446262) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810649) (lf 137449289236506) (lf 1810649) (lf 1810649)) (lf 3244303)) (node (node (lf 1071961176664227982) (lf 8043537106642709839900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300559) (lf 1157515273717448718) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749316948012) (lf 134155988795496) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473729))) (node (node (node (lf 9961593097067841052682) (lf 3375485) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 16778535034) (lf 8120901719) (lf 8120901719)) (lf 17114521783)) (node (node (lf 119859250954395) (lf 1135007169977540662) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341871) (lf 9150566939844758159404) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 9530343438) (lf 8389369885) (lf 8389369885)) (lf 14093889002893577404510)) (node (node (lf 2751782949) (lf 9372026932528314974224) (lf 2751782949) (lf 2751782949)) (node (lf 50033081294923) (lf 9372026955618059157562) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 1071946878650515492) (lf 16040927463) (lf 16040927463)) (lf 3244315)) (node (node (lf 11879686313) (lf 7600896313666168111132) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 141298384551958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191861423) (lf 945866979670638666) (lf 132507191861423) (lf 132507191861423)) (lf 3391821)))) (node (node (node (node (lf 13288915086) (lf 3408225) (lf 13288915086) (lf 13288915086)) (node (lf 31339638579237) (lf 6346436652957855711262) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 11007172644) (lf 16174948497) (lf 16174948497)) (lf 1153054011731804368)) (node (node (lf 792721505079378060) (lf 900799095143424016) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11585104751533025091610) (lf 7600959370658021179432) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278171) (lf 141302814310504) (lf 51133398278171) (lf 51133398278171)) (lf 9445854496202495295672)) (node (node (lf 52231030431767) (lf 1135039055815114819) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 13288128534) (lf 6375989279) (lf 6375989279)) (lf 2105585)) (node (node (lf 33538124849165) (lf 6641602569237720039448) (lf 33538124849165) (lf 33538124849165)) (node (lf 128657491869899) (lf 9372081009808703979598) (lf 128657491869899) (lf 128657491869899)) (node (lf 136905372803241) (lf 108863597101106) (lf 136905372803241) (lf 136905372803241)) (lf 3326245))) (node (node (node (lf 5033385995) (lf 3178861) (lf 5033385995) (lf 5033385995)) (node (lf 9002857885867424759972) (lf 8043564129339985739806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230546) (lf 11946696754) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 68727597867093)) (node (node (lf 47832447000599) (lf 837756396606275614) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 9297942734051098345516) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 91268860657676) (lf 121510733439131) (lf 121510733439131)) (lf 140204578660539)) (node (node (lf 1319057) (lf 7600761199080276983824) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 8043618185729653817398) (lf 680003) (lf 680003)) (node (lf 1056863) (lf 1126027458379579414) (lf 1056863) (lf 1056863)) (lf 3547567)) (node (node (lf 11142328850567662002214) (lf 6862900449926877265948) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535523139655) (lf 1157503178955145228) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 127556905664586) (lf 16040943819) (lf 16040943819)) (lf 3391797))) (node (node (node (lf 112160656195725) (lf 3375481) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819292339) (lf 9371783745845017919518) (lf 12819292339) (lf 12819292339)) (node (lf 12617996333166656897046) (lf 15570313320) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1135041812513849524)) (node (node (lf 50031738724379) (lf 1135001672419401772) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 8855274919476792344620) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 9529638926) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 114852675792889672658288700)) (node (node (lf 1324083581899038754) (lf 9150359758868735950864) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14430101703) (lf 8855355991966666555450) (lf 14430101703) (lf 14430101703)) (node (lf 1777873) (lf 97867541135396) (lf 1777873) (lf 1777873)) (lf 3457297)) (node (node (lf 3288719377) (lf 8043555121041219354652) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 17248141326) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 16778215532) (lf 69826572574799) (lf 69826572574799)) (lf 3162439))) (node (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 16711622839) (lf 7379481348182792060968) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1157540564901183538) (lf 5973385241) (lf 5973385241)) (lf 1144050661036048566)) (node (node (lf 10478020867438799962124) (lf 927851479636181027) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 8560090969007209201678) (lf 14832853149) (lf 14832853149)) (lf 14093889002892771967038)) (node (node (lf 97318121824421) (lf 6346382606463792283672) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081278475) (lf 8855401035659521736776) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958119) (lf 108862791794726) (lf 1958119) (lf 1958119)) (lf 3391773)) (node (node (lf 16174686377) (lf 8855274910680699322396) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 141300800765974) (lf 5436465169) (lf 5436465169)) (lf 140203773452463) (lf 3457359)))) (node (node (node (node (lf 4899282961) (lf 3514795) (lf 4899282961) (lf 4899282961)) (node (lf 11363716799950966136868) (lf 8043537107742221467678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522263958689046594) (lf 1157559255659610148) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1153054011328954544)) (node (node (lf 936845490254913676) (lf 1080943082922860560) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015911276699) (lf 8855364989270316662824) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 141303216980076) (lf 52232909905947) (lf 52232909905947)) (lf 68727731871803)) (node (node (lf 122606218076303) (lf 1144052852273938499) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 9150566940944269787182) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 884758) (lf 17114587355) (lf 17114587355)) (lf 3227907)) (node (node (lf 97318390243469) (lf 8043564126041450856472) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 9372081014206750490710) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465768) (lf 11946262578) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772698647) (lf 7600878300367170224158) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 13288874054) (lf 134705007206611) (lf 134705007206611)) (lf 1675407239156768852)) (node (node (lf 1252047979033067543) (lf 1080950779504255006) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 111060070252556) (lf 122610245066907) (lf 122610245066907)) (lf 9372081034555501134010)) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 1671368) (lf 9371864823832450269238) (lf 1671368) (lf 1671368)) (node (lf 1056857) (lf 97866870046746) (lf 1056857) (lf 1056857)) (lf 3227913)) (node (node (lf 131403519221927) (lf 7822131141761518780444) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 9396297740) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722712141) (lf 137452510462026) (lf 62129722712141) (lf 62129722712141)) (lf 3522871))) (node (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 9371864810638310735902) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 2105452) (lf 14564384967) (lf 14564384967)) (lf 16712097975)) (node (node (lf 50031738707979) (lf 918829986596020270) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 8043681230626878980140) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 7748371179367729233934) (lf 6241869901) (lf 6241869901)) (lf 139104664395965)) (node (node (lf 11745435815) (lf 7600842263873569800208) (lf 11745435815) (lf 11745435815)) (node (lf 12101532535098593321030) (lf 8043744288718243676218) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1712289) (lf 127554355527716) (lf 1712289) (lf 1712289)) (lf 3211543)) (node (node (lf 7583703085) (lf 8043564128240474112028) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717199) (lf 945844441963970574) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666798638) (lf 7453376416366379712562) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3293511))) (node (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524441) (lf 8855220874082240544808) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1157536168196784198) (lf 14564384981) (lf 14564384981)) (lf 2039929)) (node (node (lf 10537361549) (lf 1135019264605519939) (lf 10537361549) (lf 10537361549)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 7748542316153569624078) (lf 16980353229) (lf 16980353229)) (lf 140204578824415)) (node (node (lf 128105521160359) (lf 8043483061248158040088) (lf 128105521160359) (lf 128105521160359)) (node (lf 99739700883462732043010058) (lf 9372081006510169096264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892519) (lf 11140956198) (lf 1892519) (lf 1892519)) (lf 3522845)) (node (node (lf 32439284441139) (lf 8043681221830785957916) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 17247862806) (lf 7583965257) (lf 7583965257)) (lf 8855513644349823500462) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p28069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc23a84e70d1610dc3f988589e231894712476d8e6e1db2301c4ef01f9180630185670c013c3e31882a504253c3619a80350701387e3138e1e9e17108c3fec0090ffa20fc3914f098aee17ea783c2a501d11cee432873a9e0b1e640ad4f038f42396e72d834c9e031c4429485609dff165c34b4efd89c6141c76449d983de051c0c249d393a60aec15b89d893a7274c16289fa9df70c443448ef99d961f32764cec901f93b5e2a587111dad3bde18d854b02453bd6316825c9de71c2426e86a11ddb150c77686f29de3175c777c5431cee3bb643c88149dd71edc10f42cd82660b3417983309dd311440564ee78c62083a772c1e703512966203851d1dc229642b08387090e0d0a30fc7170826187a771c7170c3d3b8627884f306853b7e1c383e69dbb1f2c1884ed98c12177a52cc4071db2158251aca5900d2019c51a4a5994b201945834ec19d820c42747c6771d1e19d4315835508cd3b6e05383429db30d8c1f34ed787ce0fb42db85fc8cef19dc2b4867a9dab0974769c62d04213b4631486729d9f1cdc4104ecd8ba6072a765c73110b53b262a1877710e6205a763ceab01ed3b160af81c49d870d0c40ec1330a02014c08247f390e6200a3d2c735103a150a0cec2c509d617240ce83a30f4a207c3f94ec18f9221e643d88788ebf219c3af4ebf831a00541b547fb81ca1fec3b7c8550edd0a8615082550c62084a75ec59b0d2d3aee0f782d1028e068a75cc1351d2615641984eb781fa087c3bc885d0f713ad6314856c9d67123c1a04eb1828e3abe16882369d5b15d42b64eab8efa0c4439a87d09d5309fc0a64ea789fe1ba24c0c131026a2602752cc3b186e0cc2751cc23184a0cc2750c22d02f2053274fc0a91d3202ba720ce410ebd3a762d68d609d37089c1084e9989163a4a74bc22701513a5609a848f01953a4e09a80ca9d2318c42b64e8f8afe15f400b4e8d8fce1fea745c27f01953a262bb856c9d0f1e6c742c8550e9d3a0e2218da89d031be42bb867c9cff118c21647c190f61f0273ec5b7072d39ee3168e798b6a15b237bc7090a2a1bda73bc7090ded39d638584ef062203f43e58e7390e61dda738c70f0c1e0c4442388490f9d39be221842a9cdb21544344e6b86ca0d62734c62d0ad9202643d88088fff21ec3fa47298ffe190c3948852906f219441b4e678756015a731c235029d2c3e3cc8156904b20942b24761907e1d8255ac7170e261c445cb85d917212a563898ab5161d2a4e0d98bd6951f1c5c38a8a95151e160c5494e378c5638da390c1510e2e1c44196831b0e4216d473185fb0bfa02140e24e6590261f7a38fc71f0011398e2bb87209cc3114c221842897371c5c38a8b9a9cbf0024393c7290e4d1cb639687a09cbb1e841a78e5b8e5a1f82729c3371ca51d36433874c95f70ccc1de8afa9cb31f7c409879e9caf10bc1a14e5586b60cfa5a4c7170e2a161c2c48b489737161c2c48b9a9ca70d3c2118e438fb2390643387f895f716b455b47e790aa1f9a390c7130e220c8c18d8afb0e421b0c35e8631054d1c6638c8008905316a42b247978e5a1e5a390c7211c862bec2b6863118751c86390882918a137ee1d5834290532bec38987110ad21afc72085530a961c8441484d088430cdc210482998ce0cdc2b4849302761c543888553065e0c8c6fd856510521c943fe8421084610bc22983430756041405782090ced390657d87130e2215a47204e0d801238340a24b418bba17645a04e3b827638ea728c8130ffd393e0218bc69c9b18ec7244e479c8e1592725c3370c7a39262b284211c8f20a4722c83f0ff9390e3148e428f3315943cc88671049390e0fe8afb0e261c44720c32306360a9c35f4e3f866e108c1038e3d8ffe204c3d94e3b8366056a390c4c70e4138e60b881589c47159471182069c6f1c5438883290636097433a4e35877618245c04e339c021eba38ec2030f5e1c743cc81589c6320a42b24e2f8f5a1e36432878c9c5b38ac71185649c57086c102474590ca1d12714c443015d389e19a85ad1c39389638a8713088a1942711c8291c4320fc3d84e1b870600243f38e0390aa1c7a390cc67092637ec70188270e421f9c6068c4b066a386a701ce03066a312a701cdfb1c05387e38a87130452194a55bce1507092ad638b8713156e2ad23f5c8130fd5387670a8382954f1c5c38a8711155a2a9c2ec8a809c2b381c3f34afb8e261c442b585b915f61b0462585a71c2a209c39087e7066a124c6338c0d1c3700dc1c283bf07762f5c0098c429c3338243f24e159c2a312a70bc7150e22118c3394e13866a159255bc7170e26171c2e48b24956b2adc2e18ab495f716e435d8afb1c25385619a85a71c05384e2b585670e221c5433a4e118456194a707c0091c1b1e3443287189c0704ec2b24afb86460c6c153856b0ace082460687110e2a054418d867308a61c4c3298239065a071c7068e0308c631ac6258c51094e2bea706c7110e2a19cc2298c6703662f5c0098e0398960cd409d87170e2a380c394879f02b205a42cf814d1bf9382e4128e0990ce1f62703c7211c0b209c2b24b1f88ce19ca57dc7150e262c7c590863915f5380e62187df069e319c1dd8c4a9c03219c3cc4c7f86660cd463f4dff827630926fecc5902e230626fdc5a918bd37e609d815a9bef15fc33a4df5827a080a20ec3370839) (q (ReplayFast.packedGroup 6 0x26a42ac854b065e0c6c0928a7115a22b9c05a8b9d15fe119c3158e2508861edc38987110e2e2eb438a8bab173202ac31b80ff182204245f44ae78e221c5438b8bab0f6e26a4137847d025a00e43898bad0e0e154c2a58bf7018e2b9c3b386350e5e1ddc4388a050dae285434c80ff09aa2fb42558ba295a30eac5684aff8e2e1c442ae832f065a0d5404e8af996f600744b74ad18e221c5c2a5831b065e049453887b713521c5419683290e622b9c05a8b9d15f20e441c98ad10ace00541aa875b0b3a063257cc55d0a960d5c56883ed0b6e0e52573c7110e2a1c5c5d587b7135209bc23e812d00721c4c5d68c05018e18dc31c876717322cd439780a70eee281450a4ad18e221c5c2a5831b065e04945388713175a1c545d5855908ce10942648b990c6e30445f4810918091efe38987110e2e2eb438a8bab0c6e18e45cc80a516690936431824d0e6e1efa3ddc87b0f752a7626986990dad2a6e6438c050e2e1c442ac854b192a119c22a8b9c951b207c3b54a5f961a2c5c1a38b1c948700440e34a05858e03f23f7c6391e310fee63e8c3106520c6c602825d07f51f2e38b87110f96160c3f747cb8e2e1c443e58b7a93d31e0440a49a78aba0cbc196807b01351d5e3b4885d10311cce39987568f0321ec3c049a1827204f460d4203827a1c5438987110c4219cc33a865308a608e410a841f1c7a080a4b6c72300111ee6194831b04b91c7609d871c8ea71c5c38987110ea61ee45d646038e2a1c4c301485b813e25ba3f7c58915551f2e2c28a9a81431c5438980a3014219623dcc5c715f11d4e38b87110ea51ede196832906460c6c75c475b8e2e1c444d48aab00422dea3a9c5c30b922bd2398c4510685087631c82c1043a1a2c3db887310b1180e3138e1087f7091403c41df8e6e1d6a087c32d021e1c443898b8b0e2e2e1c19181ad03bd087e08783fb0e221c4c5c58717170e077e57385c518bd04567058564821f1c543888b890e2e2e1c0878a9d0b0a316438a8717021e15c42cf410f83be1c4438a8b890e262e2c08786390c6e2cbc5c28147014e016a087c1df007204fc38a871117121c4c5c5810f12da0454502805b09de0b1c0a38b2f04d204ac75b411583be1c443898b8b0e2e2e1c02687ee821f1c443898b8b0e2e2e1c087814715ce171411a8ca0821f1c5c3888b870806079409781df007204fc38a8b890e262e2c3838b2f058209a408a89a7043e1edc3dc872f0e621d4c3e5877901220c4408786031409043e02f87150e261c4419780ff01463bdc32c8a5f021e304208ac7150e222e2423e82690e262e2c1608717170e100c0f2812f03be00e409f87070a960cbc18d821f0f6e1cbc3a987670f960244063831100be04540928a5e8fdf2b9c2e28e631941077e38a871117121c4c5c58717170e1fbc597885b1342051c0ef8ae7140a171465080a70c6e2e124d0c32d064625860d4814a90b71c443f78235165d077e38887ef165e1c4c5c58717170e1574197832d028e2b9c04f81df12d9211e38b87150aea05ec2cf47ef8e2a1c445c487131716085431c87ef1942208e31086528fdf1c443898b8b0e2e2e1c19683230b8a06a457347e3904615922d2c733108d0fee19683230349077e07981910b8a00fc02e8bc6822f1f8c42e884482230cb4194818c80f3045c01c87110222268403c8b3d0aba0cbc196801d1e35045e3888717169601e459e83ff0e2a2d342c18713169e169456885c50e0e077c30888470e66206c3e788450e621da4421872f0eee1fbc6508639165204444d0826f025a0fec23c80a7018e045c4f445a58e221c5c5a58715169a01e459e85830e262d3c196832312c218e4594885b167e170c64b81a50e2e1c540a385a492c31c443f7871716961c4c5a78ca10b862cfc42dc7110222268403c8b3d003a3c4c4b0411187f61c4438b8b4b0e2a2d3403c8b3d0b0611e43898b4f0e0e0cb41918a4310b602940518b2913d20b04134868b022221640d6872f027e3baa42dc3fb0e221c545a6871310b62d3a521c7ef07f61c4438b8b4b0e2a2d343898b4f15a21714650885b8c72216a088c0390e221c5c5a58715169a01e459e858308f21c4c5a787071e2e04442e1896100a22cfa42dc0a516511fbe22883fb868201e642d83430e221c5c5a5885b167e0fec3898b4f0b8613ac38a8b4d0e0e15742ac8a4306d6160403c896103ca1844421872f0fde0e8c02089e9014e11445948639194101e6388871716961c4c5a7885b167e170c2ae832f065a027403c807b15fe2d0c30085db193d290e388871716961c4c5a7885b167e170c2a5832f065a0ca4191831b00260d540928eb917fe2d1c52180b51341216e19c87110e2e2d2c38a8b4d1e3a2a342c2826d0e262d3c3838b450c6e11d42738f2282231c4c3888b4f058e13bc38b8b4b080607940978715169a1c1c197868b10b2216c39787310eee1d5440c80fb0122150c066811100be3bdc5214f1d8e221c4c5a78f1d0e2a2d343838339168a18dc23a84e71e421604791c68b10b21cbc40184389e4315742ac832d06523afa78fc0150319045e3898711169e1c1c2a5832f063613bc163854301f60c4408b80cd0242290a78ec7110e2a2d342ac832904de3a4c4d04f1b813e258278cc2c10db53c5e16384ef0d161b6c42c8f1590e621c2789c55d065e0cb4028809e886f) (ReplayFast.packedGroup 6 0x1c4401e87150ab2152c196831b0ba6176c59381cd02ca3a3a39ac55d0a960d4c1f6472f865e1574196809c8e4b079420180908e471c5438885710ce5180e3108672886f320c5fd845519210fee31083c78ae215b210ec7170e2a15742a583eb07ce15bc1a9859c8403207c3be410f8c4215b2027c04f142627f406e89ca809f013c52b80d316d1033e6068c73052630ea050c7370f15013e06b80d114dd00f6087804f007a033c5e5403d8e261c5441187110e2e00f450a80a104021c4438b89a90aba0cb4197804f013e25bc10e8b4484031c5c388803d142a029c5cc8b1d0e2a2eac05089a904de11f408787070aba156421c834110060dac397858110b21a2a067c7110e2e1574196832f009e027c4b7810f01162fa438887170aba0cb4197804f013e25bc08787b71352006c55580cf0652004421b83fb030a089c05640cf8e221c5c2ae832d065e013c04f896f0ab20ca40678aab00361d9a087c7110e2e00f450a8713175a1c545d586370c722c32067c7110e2e1574196832f009e027c4b780cf0e621c4c5d6871517563aec59a86391796022c5f487310686110c0098a9a819f087c02787170e222bd43a98e4e807b013c38987110e2e2eb438a8bab0aba0cbc196832906460c6c04f8eb912de26a401e821f0082006c5558731179618e459a8ebb0ea62f1a01ec55d009e00f42a983b2807b033c38b8711007a033438a8bab065a0c6c19183291d7226a4137847d0aba0cbc027809f12de1c4c5d682c709de04ac383801b01f22aac3bb872f10b23c842c08688819f1c4438b832d06360c8c1948eb913521574197804f013e2be2046c329063615fc12e403d86da013c38b87110a960cbc18d812114e200f45d180d30a1a2ee406789a90e221c5438b8bab08fa1c4c5d682c709de04ac02787070aba0cbc19680f90eee1cbc40b8543011a216a067c7110e2e0c6c2a5832f024229c428680d30e262eb416384ef02560c8c3df80f918221dd439c880d09621a6434f8b6f0c060aaa01ec7130e221c5c5d682c709de04ac01e80cf13521efc07c8c110efa1cd443a8a9c819f00f438887170636152c087832f024229c43898bad0e2a2eac2a980b501662e7403c80cf04022e6421284d30b7219a435f420184de11f416384ef02561c1c31b80f904021dda067c0cf078d00f638887170636152c197812114e203445b780cf00790f1e38887170636152c087832f024229c405a80b3173a01e4338875a84031cbc42c8686819f0c8c18d85b9055900f638887170636152c087832f024229c4084804f065a0ca4191803d019e087c1c989a712de01045db80111d7206143f740cf86da1c5c3888387078e2e4a01ec10f0ab20ca43fa8e930e2e1c4448d8919021e033c2ae832d065e013c04d896f02122edc01e80090e461c943d880d101e626a405480b3042a089c1008bd88feb1c5c388832d06520c8c18d801300223ae44d48ae7016a02cc5ce80790ae21d6e334856c878f1c4438b831b0a96043c197812114e203445b780cf021a0424027855d065a0ca4191875b10de21c439c872f0fea205c1e38011013e3ae40c2896f0fdf2d144d443c78e261c4438b8bad09de04ac027891b12321c545d587070aba0cbc196809b176e2f3c4b7800f07ee00242a183c70e5611bc23c8e5a8eb71c4438b831b0a96043c197812114e2013c3898bad0e2a2eac19683230eb606b457a8a9d0fde2cd431c8c1f03322f2a54ec2c709de1c1c2a9854b0c6a3c4454e47ef8e221c5c2ac8329064608dc104807901661d9e74989a88eb7043c38987110e2e2eb416384ef0e2a2eac383832906461fbc36d8b350c6a08dc10487bf00f202cc4d4410f8e221c5c027832d0646043c3ad81a315e91d6e38987110e2e2eb4277812b0ece1cbc3bb8a05009e1574197832d007e216a087c7670e5e1ddc38987110e2e2eb4277812b009e1c545d5855d065e0cb404f896f167e2e645a18639166a281401f8af5028e043c052875a821f013c38887170aba0cb4197809f12de1c4c5d684ef02561d9c3978777140a01040878b3f06722e625a1c7170e221d9c3978b3f173221c43bb8713175a0b1c277870716861b5a5a2c01b15552d0e34c87110e2e1c4c5d682c709de04ac2a9854b01f20334228844309a632542548ba2967f1c4438b88030e262eb42778715175618dc23a8438967b13bc09580fc8ecf1c4438b812b0e2a2eac3b387b7135211f413780c6965f1c54388857f04b22ca63168674963b1c4c3888717175a13bc2738a15014e2e623b4c85d0ed11f363e68310962f3be41884aff8e2e1c442ae8ed70c012b462b7859c858b0cb418d8ec4843b1c5c38887150a960cbc19683290636004c00a8125031a29c42b98aff0b3a2e741a980b51726019c5e6404f8e221c5c3898bad0646013c16382c1058a285459a8af501fe029c761404f8e221c5c3db8713175a087427784e709d628545cc821f009e25bc21bc7110e2e26a419c801d16f5087638887150e2e2eac3db89a904de11f43838ad10026004457385810d121c4438a871717561edc4d4826f08fa04b401c8713175a1c1c2ac854b065e0ca418d885910c21cbc39a87770ed628140638a1501fe048453880b501662e7403c846704ba10640fe8437043a2c365cc80a716692b9e2ae8559065a0ca40c6836b0eb52b4638887170f6e))) (q (q (ReplayFast.packedGroup 6 0x20fc4284771907e1dc2415c85510711d2642a87489043219c418473d90ce1cf240dc865109d2066432882e8acb20ac2b245439042150a40bc81b0a85205640c85428fa3205c2a147cf902a150a188c7d106211cae3e7831080131cac004471b8e360022543c71700f21c442fd441f866e107a211c337084504660948118950b04f47154205827a08120acc13b02b1055609d815482af04ec0ab434f86660d3a08dc12902350fa62d783e883c70ffc0f1477d8a4e1df23d8c51d0f611b9638986e48f6f1c4c3db47ef826e1fba392c12f0e491ac627186b0950301e457f49d984f2276253fc7131d4d29f613c8eb094f7177455a409f826e027a04cc1370131025e09b8096813b04dc04e409b826e026a082c133020929de03c8e36824b04c409241218262048230ec7170c39186e38b861a8c331c5c30c46178e2e185a374c7130dd11a5e38a8696824704c409147058e221c12373c7130dcd1b8e38986e28dc31c4c37047bf826e1efa40ec2d710391f4e18885431d9e1f4a539c0ff01dd1f263e4831094e30c443ea87d294df181c2fe4a5f827638e21f7c5b30b5636e21f4c5a91bad073e1f7854907d107260e48317039d1d3e019874e94af00d457d49cb8666272a3d3c87b0f4d2856704878e939704ec16249ab827a38fa4b2c0790e2a1c442ac854b12c90456199813b0b5e04544d5834e822b16bc199813b022926ae2ee8f04935316ac2d78c9e8cf701e438a87110ab2152c194831b04ba119c33d497180f21c5438886750ce608e422987de8ea3204c3a849658c5a2c7a2c4c717135225942c4858516e5259638b8715171e161c5ba486b89920e5a088c83f10d501e62be857f00f215dc4b8805f06360cb40e6857112ca044462c815b8e2a056a4d4c7170e2a26aa0adc15b14f62a042c18a7692e330940d98c66840f04f410348698f5e1f6643387d906970ccc1a5483d8e2e1c4c01e8ba10d3a2d8a414c5a91c61209e2d786cb10521a9c73688268fbf0ccc72e8df88f97215441e47a19c0e21a2393c13d1c45056e38b871514e1054e00487270f3d02362b280090e4e20aa03cc08d17ae004400987110ad2159c38986bd065a0c6c19483231d461c842668c4b0d7e0a942ae854b188615dc0e38c6707ca0eec03c408d92e215dc5eb801318e6319c2d787150e220cb419483230636310c2b8857f18b237fc0e38ea3011a054c33b823917ea056c62884550e2e259408887a10f9617643ef415b9bfe16bc191831b14de259408882ad0f9626a42eb85d902b526a63e587170e2a25bc34e8a8f16d616245a9496f8e2e1c54389896e82a715fc2b883330b5e159c38a85590a960c8c18d84530ce22854156846712ca044426487cb13960e5c1da834f0fb6215441e815314e629ec2ef41538e2e1c4c0a985d915521a6c552408d8e2a1c444d4808d0ced26a6338832d06460ca418d8ea50afe3a8c2b88c5912ca04444e5824517e91f7e5518b9b16ed1f2e38a8711007a1f2c4d4858716f91e8652b87170e221e840ad83b5068e297c2eb8b088f432fbc22a8c2882b70ccc0ad879f0f42204c3e387df10820d2c2ef85830b0e2a9a52bc7170e2a295a53dc5850b0e2c2a539c7130e222a14541869b14f929c65918a7f0b122c22537c569099210b252bcb1b14f6161458c4a158ad2084a509c333069e27f600487d910ce1c6a4f4ce470845272e38b871513962d2459c85851675272e38b871515122a2c2c18a86934f1e640ac49718aee15fc6338c4b0e2e1c542ae854b065a0c6c0e385710afa316462183e5077604444b28971134d01e65fa8717065a0ca4191831b1d4a0234122807916822bf24b8c9710bb22a7c5c7858916e526ae54f8aa10b062a5a4d4c7150e221f2c55649a78e2e1c545898b110b062c1a4b8c7150e221f2c5ca483b90ce20ea416c82d0ac925be5d48aa90b122de24b2c55d0ab20daa48cc6a10d3e032a438cad50d3a2bc22eec5dd0bb600f2437c8271c25216e09d8b0e90471594705834a9007087c38b87131702175c57285c517051fd651a89648e9f042403a80091c061d3a322c6450ad9078e38781e30b0e18423f7c1f101351efe20b81f901391ede16d86e68f63101476f478b881a13cc2b0460f8e1e183a3bec13502491b9632784fb0dc91dde16386d88ed715142a483b28ecf120429184070ac10e8e1fc83a28eb7150c4f4811a8d6304ac15c80d701f10cbe1908555065e1ac437340fd825e010427680fc8eb3014c16b8ee48eaf1894222842a8e4709bc23e85430eae031a162cf0302b1032e1978329058a156406580110eb21d4c38b87150a960cb43ad85710c5a167c391818508ce089c22180ac8eb71c44389832f06520b142ac80cb135600443ac87530b021c545d7854b063609745a7875b016e2e7c23385711c6d1d6e23e826f025a1c1c063876b103e218434447598eb20b143898711065e15742ac832d065200441b5818d01962dfc557802113551d6600982c48ea71c5c38a87378ae60d942ce47358afa18ac70b42c58e261c441628b7f065e15742ac832d065202744b880cb003a26aa162c7170aba156416283530e6a0dac2b78ed70e2e1c542ae8559065a0c6c1b58ec50b3d0b163898711172e1cdc39789710e2e0cbc2ac854b06520c6c0658125135629cc0338be7003618041628aae8e73207c3ac47378e26) (ReplayFast.packedGroup 6 0x1a0c34085c90c721b4c5758b311c0a20940d281470f96382454f8ed916860754177851117621f4a4b7c71712de310c71a8c6692df310c38b87150e26319c30483bb171e2e445b9863706722e32101c20318d5259630483bb16e5080e78889650405247622883408e4318a464a463f80f21c543888b288b1316044b785888c072c2c48e863f0c0631cc24980790e2a1c4c388832906361b0462587350c5219d412e82a50e4230242538c289617005448e4af798be30640cc8bc095df3c44233491d86ba310a487c90110dd219e42b88790de518fe62f890f06b6219c31f490f8b5a312a31fcc4b066a0d6c31f8e311c8a0d0421784210886314231fc13d000a0e0c1a087e9085e3914210863f088631da31fcb2f1bfd180e1ad863f007a317c2d5891d0d361b2c1a08aef18d6323438b890f1c6239142178f110c06114c20e8c508c0701e438a87110c052bbe34c85530a96133c7888c6a92df0cb41948f1e923b1c4c38b863f18be0d6c4b78915122e16ac41287e3104220dc2e585cd0b020cb41948b0b031d18fe31f8c5f0b061714365891d0d3631ac34c87150aa6152c196832306362dc41548e1f034a2bdc5774b718d32154c2a58ba715ef3c44267491d8d321c5438885530a960cb4191831b15ee06946358e1f1e220aa42678b708c7f312c2c1869906b61c5438985530a960d0431f84cf174a1294628463f885e1c4c38a891d0b660cd478887e3103618fc6354b7996f21742707c147034930ee0b8815684071c5438986210ca210bc03c8c51040630ea606cc0d0409382e0ab872d1069381e19a8e1c991f08e410a820e973705a45cd4c8d866e0cd46468f11191d2e9e38a8713174a1a745b24b718e2a1c445d3891916e1380e1a58c42960f2c1c1a74ca180f21c5c388832d0636071c0e283df0bf5327e03c87170e220f5c2fd4c999cca0d2a64bc32d0636004c00a81cc992b01e42b64c918366055a643c0331cbd2c86389883d0bb22c845804c839e2a1f42618c59d18b12c862ec8b20985f04f42b24c25894a108a60fc5d71649306e09d8e0496431a745904c11870e133a557c02d155d2a860168aa095270cb4194832306362a4c75145d58baa1592606ce3d084130163c78e0102b12ffe0a9815897f71e3454d47e587021f663ec87e48ddb169444045dd82b617742c446db993205cc617461183ca100c16384ef025621d442586d90db6183430886830dda0c425fbc10505a602b25f7c4f109a92fb63188e9a85af0b5c0d44be983da186a5ecc01503912f3e3048b790b9d2f3631784cb08552f2e4fe834a978f0d6c2d04bb99ca2108a5dbcbfb17f20cc25d7c6d71e2a3b725d6c2390e4d2eae1a1842f0c852e8e2658b74961b06445864ba185a2079c1984b9f881e3b8a5cec1f30c352e6e10a814c97331b4c27087d2972f06440a54b959d821bd25c9c49308412e2e229834e97130d6c1a04b879c4225b25c2ce0f02811af636386bd059e1ba25c1c2d50dd121ee1de887b06952e060b9815896ff0d9419f4b7d8926114c5ba4b7b88860d025bcc8370fc52dde220842896eb18bc2164b6f812601525b5ce6516892da6732834e90df0e043f3886e96a70a945394b4f9d1a10825a6c5b510b92d2e304858c820303ac09981010ac12a9e2538aa6969310bc21046c384de1f4a360c6c30ad61b02554c16f15512d1e202833e968b0eec1a74b4387760d225a0c00d1cbd2cfe3af80c096771e2418848179c320e123fbc7f7102d2ce61cc8e56966b0d0419f847f09f21582593c49308452c8e3e18edc963f086c6fa4b1d86b62c6e217834096332a5c37a4a7f85aa29fa589c35d06992c463e88b0f9ce61ac2585c19116162c360b4814a96170e642e3833f06b6163253bca770ac92c2619f834306b610bc1a68b079c86107a57fce5f15f71ecc6fa4af5853a2bd257cc41101392bd6151833095e312440564ae790b23c5436b43b187620d0a55ac2fd02492abe045804a955b08541024a6f8dd629ba555c175155300340a04aa7870a3a344284aa5883e38f46fa4aa3835e181c2ff4aa18116002c38f874900952a7671781449537003c0a04a978f4a220a547ca710862150a545c0ff00b52a2631882a5042129de728841e940b38641c0487b870221ce1ad886787320cfa432c71b1c120d3242ec6230ad921561cf838090a3129c211484f877a0d3a424c0ff015d20fe0958ec8907304ac763483182563bf240fc2e51de51c8e096872284070cdc101467b825639d2272ca770cf50e8e27283a28eef1c2c3bb481382562812408c7151dfd1f5638a8ebc8d171c3434546898e1a1a22342c70d0d0903ee09580fa81f304ac07c40f7825603da379c7090de51bd638486f48ddf1c2437746f18e121bc2343c70d0d0d1b5638586d4828304e40a0434986660d221a6c3330699051609c8144828704e40a14091825e0242308c70f0c21031e09680c68daf1c2c36b46db8e161b6a36cc70b0db10e0619a838087070cd41c1437f866a0dfa1bec33506f90e1619a83848c1b1c3c306477f8faa1dfa3e3c81f10211e2640f878880131f1c00447b58f8e1ed23b2c7c70ec91dce40987728ec7204c3b1474b90261d2a3a1c8130e851fde42487f68fe321243f847a990921ea23d1c8490f45202e42e880a900b2174402480f90e6203a3e1c8730f85203643d880c905f)) (q (ReplayFast.packedGroup 6 0x18ac628856b02b60ca464f8c4308aa2fd201ec323063600f4154862d019d00f66398c5f00f200f40ad80cf0ad61c5c1948a870e260cb41918b6d0d362d8c1c38b570b922b5c10e81a480f3317c0658a9f00f2033c2b5815b0652327c1998c4280f331cc2d5871700f21c54105859d06b62094704815b0652033c2b58a87076a327c701420b8196056c19480cf0ad62a1c1da8c9f18e6317c2d58c591832310c09c8333104a1f8c704878d06960d6c2c3833f07562bdc54d8bc08197317c065819102b6033c2b587170e2201e419485fd1942057c0a540cb8196033c2b5815b0e260cb4191831b073608742498395075606a41058ad88737032c639869b043b056c067856b0e2e1c4403c83290bfa32844238c9f0aba15641cd815b0652033c2b58a8707be327c6398713065a0c8c18d87b1075606a410588708197056c0678711065a0c8c18d80cb043a17141d581a915b6082e0a7820b05510ca60678621065110de1da8396865331ac6398329162a032a194cc5f019e18b41948823066e31cc4d48e471046033c316862118e610dc31d86cb18fa1a6c34e833713521c54388842308a62eb433b4437819e18b41948c6710460cdc6398681086e152c48c86690ba91a0606786210d0231ca194c32d06520c8c18d813d1d4919a62298bb88c7718ec0ad80cf18ce208c19b8c73135215ac38b8713122a381441587cb0b96177c1cc83b5072518ee2a58453086e31cc48c8c6710460cdc4d487170e26176448a89e88a97033c31684370c4231ac639891918ce208c19b89a90e2e1c543898711065a0ca4191831b0cee08e42a58c590c1224545d4882d0aca1ed47288ea51bea18ec210454b8e221c5433b80cf0c5a0c6c194825d0e2a1c5c03c859f0e2219dc06786210c5a10dc6358c731232319c191831b0552208c19b89a902b61c4c1968329108e05740d289a1046e1cd45908387152a200c2ec8e4d175110de63383230636033c31682a9104610640ad80790e2e1c54389832d16da17642eb860916062d6c0e381cb07b2152c334815d16c2167c21b454b8e2a1c442ac854b08ce19da411c0cf0c563142401c7170e262ca459647b9966629b23a9c0d313f51cbe0168e5e819f033c62f472796062c1434d8b00822b190c2108e5110a5033e067872f1929033e63980cf022a1b2c34d803d043a182403c87170e2a1c4c6358c590f72194208acc73019e24640ad80790e2e1c543898711065a0ca4191831b019619cc33a845304721c9c2ec8a7b16da0aa45978ea315260f6408a8c428e4f174c03c87170e2a1c4c196831b0e4e071c39a8b25076a182461880790e221c5433985d3065a0ca4191831b038e3a8c39a897106a2310a393cc73019e24642d580790e2e1c54389871106460c6c33a8b2f04720aa45818b6d11e60574304859f0e4e31e239aca7b1045033e03c80cf18e616ac38a8711065a0ca4191831b0ce619d45978453047237fc7518c73022a310c39a890f18a1033e63980790e2a1c44196832906460c6c15487530d963a943398675027a200c067882708a604f463985ab02b620b42b2872d1cca3944488883d0992108c62849118472114c06580790e2e1c54196832906460c6c30485d90bae31642cf859d02d20d6c0aa83491d46310c0ae83511045209e0ad8713066e24442648c5090071b2c38988f3104d1d4e03c87150e221d4c33947b9867216723a9cc6b0e2a01e438886750f7200542ac854b15dd1cbe0ad85b718cd173e2c68b0d0b9d1b6e28c82f11dd91aee35d80e88c7f20944108b4a8c07280c52e80d116a9177626580ea8b1326bc51780d71451139607d821f8e4a1ccc3bd421d9006087a101c26f08fa1a2430785a510bd075609d89a6838705cc0ab415b989601e438b8715065a0ca4191831b02b613940e18c4318be3a8c62c80110b3e211c10e872f17ae057c0d283bd15020754633820300b113960ad832d06520c8c18d80151d45056e0ad87530e2e01e438a815b0b3a0d6c2cf816902a204ec6258335188613945b8863f08a608e4162415b82b6070c62c415b82a2056c1aa8b7082b731640a88b7106ae0cb400987170e220c6c301815b038a18020adc589065a0ca40c680130a960c6c0928c970bba056c36d8be700d628725c6c2451be92dce1ad834a96e301e438a871106520c6c33b8ef50ce52cce5b380d114212cc63a6807096532b342e38b32962b1b2c62f4b0b806e0e121bece1506f92bae76588148bbb325c2ee4a9f827230624b7ce311c4237d2487c33713d1208e06587170e26307c58a4803807a170c06547d98c122352383c13b0f3238ea340c6cb18d5154e5268a3d016e261a1cec3ab0725080e2ae83990b5a152c1f58717006a080c304890e84070e642d680790e2e1c5462c87530b3a310c1ad868283ab15742a9832d064606a41d98bc1073e200c63341c38c06160463f8c4b18be080c0ea8c430d02070c1cc839c838716b40e18bd70d070ef43ec8f0c83871c4403c87170bf616d430081af0b5a16040e18dff065a0ca4191831b18e63a8c3658e0510b620ac0b48dfd172e1742340cc431896317c2d68c7f0c0616041da839d07321f940028822873b15742ac839b86d60cfa0eac55d0a960f941018c4b18be31fc301896f1886319c1ce839b0b5a1c5c38a87130e0e0cb41918609077600f44808b8f1722) (ReplayFast.packedGroup 6 0xc841958319189e311c0d28c5d0bba16b41548c6f11f618cc63484410452195a47dc005000e1f363658b788ed3031c3b487cc91ef0b1c36b47559d961d5247acb87040d236621780b0919f01945da46bf8c620a6c35f489d844e05320d5c4a90845069e0d3831f0355226e1de8a1284e30c9418e82710352052244bc1e50806183a44ac06505da046a448c27303d205740c6488b84de1a1a443c52d02491d1625484208e7f0eac19f419f833e0684065402594f6005401246e585aa1b921ecc3d90725096e1a889e9067e13e41a0402594f60044012405d8aea1682025c57f1d69011e2db83df0725009648c8047004a04f46728d9714f6208c025814b029e05dc0bd8d9d06ba096c02e8d990b6e0eac4d4839c80bb158c34183991db6017212dc13d0f7e027420a841111f623d446785c71b3d012e09e8ce514f624640cf804b1122014404e8d9d082a102c1ae88f7077a36640b0c5b70725012e48c819f034204f453d857b0e7e3a940e08d1504b6059c0b4817b028e36741ae804b0e7605843eb8895112e0d3474a80b7110d012e09e8d150006009c025802884b7096c53d461f8e76009a0b0c7430e7620cc3eb858d0696181c1da89a7060a1802025c13d14f624642bd81c1009605ec6ce835d018629ec0b080ad0c3e0d2c1a68069016e236230fc42f027a1f7472284431b36186622a841e809729ec12d8166808f009409e8cbb123229ec30c8ce50116365c445861f113606441ad857b029a1f1410a873f035207cc0df889d1b3e3a5411a8da3008e1f5c1a583b5077a17fc2db8d98808f001400187451036012c02385c301e6190c473c42f01551cfe53d8ea11231187e09e8d9719ca32ec48c8a7b004a208c30c888b06b6022c2bd80050006158c0b4817702f205ec0138d9d0e7e1d0c39d87e710661f5c2c6834b10f6181c1da8d990b6e17fc0e0861e9137052c48c4619812e05dc0f8814a804b04f46728d971b420f0c01286191136026420a840b11ed226e53d8919027a0d6c1ae8d9d02f615d43df85a08c3329ec48c813d112236741ae891914f6224409e8ce51b420f0c1a587d7103220dc30c489182f615d40a587bf033e16843b2c4150139186609e8d9f123236842b18d9d0c122d2c2e781690732052c0cf804d0c3223ec20a8328804b2464012813d19ca365c6d083c314f600143b281af11220d2c3ed815f1d0a345403a8109020e34fc0a5819f03960bd444cc0ff01d1224653d8919027a0d6c1ae8d9d02f615d42d0833f081e2fa23b2c025027a365c44c8d9d06ba04f46cb8ce5004a22646d083c3113623dc09e8d9d1b42367c3b28890913704f46728025039e04f46cb8da10786158c1a588991b3a24646cf86090fae206441b8823120a226c2e78567073226a244dc13d1b3a24646d08a7b1b3e18245a58169029a052c0b38271033e3a9430c82fd11cd226648c813d14f605ec2ba814d02961f140b38271033e096c7524025827a33946cb8da1078600140018cbb11160d6c1a587d70fb61cec742808b004a2264037840707da148c44d80b51a29222e53d8919027a022c44b835d1b3a05ec1a0814d014a222a30fc61f0195238647083bf0786377a470cde5077a378245dc4f50dcd224630489009117022c44388970042222a444c8911176269c444489191c22244035889891c301944d388e0950305ec13e814c94f704f409d8d7494bb1234244834094b31b0436386230dd128a62fd860503da3b8a50ec51b019e280e240847f068127a610e8523068211fc06749a986860e5419f84870a3a13c420380ce921f146c48749a780d2019c45949a199061b5a450c4a50841223e0a7827902951c8644788a10b8a227230fc31f123204f409d8d75134233946cf89a703220b640d08cbb012e022c45089a90f8a225c002800302d205ec390861f0b8622724d4c13d123204ec6ba80151b2e0d746ce817b0f89269e48c8231029e24624d0c13d027600446ba497188261872482c13d027635d448c8003002200546728d970f8a05a40bd8d9d06ba0d2c3eb873b004e00a404580c319761576118855c8f8b052c168814c8f471e8c3e248d391a624042e28904923304e409e8d56922b14a43824911898e2dd2487c481055d23ce1c28e8d0845239e45e88e700ca2272438c3a906c6033a423c273059520f617e852702490b2e0f782cb0195209e0bd814a904704e460b813d186e200e09981351d2d1f5622a8e528f170aa407447678c6610a23b2c4130c2d1d1e3b287e08e6b11fc29180ce8e43012c013873d0e8d1c5e31882108e2b16cc25583848e270cd455b4711827609145ff45418b6a15bc42e45398a7214fc2a0869d05ca2eba340c62b085119a614087d484bf0b7c12f8edc8c8f09a431c86868c770b6437345e78bce186a2c9cee30c361b9c2c985b50ac32174374455d820602a22acc64705aa15b42da86e68a97131c1ca439b8c523a22198c5510a9e1514008801508ce18ac196832909ee13f4215432d89e613e4215432980b6015c0f8809c864702bc055831b84f63a4a01ec03d17410b3601e8b34820300f408042b1807a2bd2157c03d0f15087601e8766841700f452c415b807a0b32067c03d0ac1032e01e833080f30abc18982b0807b056c01e85b90e4100f60ad8c73019e15ac1948c9f150e0ed401e8919188618ac6288e53019e)))) (q (q (ReplayFast.packedGroup 6 0xb8c09b893b15d6023c2ad8327024e157c195824b0d82013c651828b1dc61a5c64d8a0d0c6a18240f286f110fa221478a8a710dae099c27389e30c9a2822145c133026e24ec00e801b13fe166c4e7424b826204cc4e18aeb0cc6279c0598bf2811f04cc34d824b0cc61984047828b15d60c2c0688a0b13ce02e45f9430b8262290453380b717e50a2e09881350aaa0c8434c86e7026e049c099855f0656293c4b18b6713ea268c5af8b370e1613bc16380b908e2144c13182e917fa1b2c601868d1dc62d8c0f284030fa5023e34c854d06321c142aa83210dce04c40938135093612a4251828b05221b3c385808f01a60c2c2a98a4d08e220544058456811f1c2c0988137024e04cc4db893513ca27cc059826305d211c422b8bfd10121b443e4808f0f9d0a2e09881330d3d092e34d855506421a6437381310266092c145869f81ba035c34f89c885171a642a683190e0a04dc099872705161b3418580d3126a100c1fb89f70bd627ba366c29108fa09bc2aa83210d321b9c367870b0946126c09b81270266157c19587b90f4a16044308ee30d0e1b343e9830d01a624d40f289f6861b04dc098894103ca2942145c55506421a6437386cf0522153418c87050ba60c341454727826204cc52980d313f11b3e09881330ea50c3609b81330616034c176893513ba100c2f689f6861704dc098894108060fdc52885eb14910a460988133026a25ec069898685170c2c184830d0946126c09881270266157c195847d0f721e942c0886110963b8c34386cb0c1a294406989f684971a642a683190d361c142e9855506421b9c09b8131024e157c195813504963b8c3dd828b149e258c5b389a316ca2d8c38582c704de11f40f284030d9e1db4538810b018d0a2e09b8131024e0a2c1488aeb01a229ac53689470e4e29a23ddc137024e04cc09a89f51422283c49d897f141a0a2c14887278e1609bc23e81e5080629c4367c863109a1a1c365860c84971a642a683190d361c142aa83210dce04c409985810e4e0a4c14582910d9e092c50780d114d5092e5758137024e04cc386826f08fa1a2442b885f10c61eec2d28a71170e1ee45c780d10a2e144c086893b140e282c12581d70bf219bc4ed4b8f8ba604dc0988947112e075c53485ed146d2e1e2e9813702622e1c0688947112e0fdc53485eb14c52e1e2e98137026624ec44b83f7141a17ac50346cf8aaa0c8434c86e7026204cc5bc8a110d9e31725bcc0d109de29b2575c131026604d44c580d112fd1ee6386826f08fa2bac34447278ba604dc0988127026604d4527896316ce27d44d18b650e1613bc137847d0d12217c43085a5112e2d8c2f58b590a2e0fdc3d2469b8aaa0c8434c86e7026e04c4099855f065604d402787b90d36258c4d1872716f207940f08b6315223b8c2cc801d16a12de609989f50aaa0c8434c86e716ce13bc1638131149e14641788709024e2de453888851ced2de60988a4f0a320bc409a89a3026e258c384855b024e09ac131826f04ce2a4459b8b6516562cec5b1840316f22cd43328b5d1cee2d7c2358a9696f316042cd860f16a2212c23d87a49677157c19585971dc51c9e2aa83210d321b9c0988133009e1ee434d89f516ce0b1c527851905e204dc4b187090abe0cac2e9861b16c617640f28727026a268c09b89630262293c093832b0632071c0e5805f16762cdc0ae8b7580362a425b8c7330e552cee05982631676046a3dcc13102661a8434e87b88d3704c4099869b0ea71d4c52a4b6d8af639ea1ecc3ab073a0e541ec820b067d2d0e59287e1069528161dd834106860d6c1cc8a0516852d8618185f70afe07325adc29904212d5e23a86370d0d2d5627b8104969711b42878542966b09f43268696965f07c404f4b2d80660022594c447089a033a592c13b00112a9e01b8aa6835706ac25487fa96430e542028396962b110c1a14b0d8fda0e1250ec4f30682103450e486b90d613242b5842c960b0eac1c846bd8b721af2423c2f3029e211c0a64b0386c60d0239ac4050c5e0cb43178b750e6a10aa57ac43b06812a662d487e293d338143e58ed892cf0cdc72448fb892615542a688fb0832259c26884cf13d204cc0988f0715312b5e2b983650b412a6661b813317e604c407482850022004c6118a9f187d29860bd85a093d3259c53d49a583322a6a4b3c9a512ce0ed447d84931ca611545f949a5987e259c1c3838d07b227a455b49679606156c47d8af500260cac5308ad7064e00440c6855f06d6156c20c854d08ce2fcc61f845506ba04dc09a8967134a006c54c4b0394c22b5c62a4af7850a081257ac1370266399c55b4aef8b522f3a530c13702660e2c2db8a4300ae2ada521c13702620cac18c8a43011126260988135131202dc5304adb81122f4a55bcab717792b662b98e6a95af15c42b688fb0c5a15542a684190c522b5c26941158d96045256bc13302620c8418c878a956f00b45e94a9f88aa09144d54a939cb20d2a47dc8fb1526313a54ac13702660152549c4c9181600bc543cbbd026e04cc7334a7b988e00d45e949e9826e04cc02b48fb91f604dc0998057120123ee47d89a7988e00dc60546538d1a194a48cc245184d24162bb862b0ad923ee47d8901977a00c462348fb826604c4074813700aa0cbc47d437d800a001c2d9837c91f706441cc81310266) (q (ReplayFast.packedGroup 6 0x46a145c0c7052211f413781370266034c49a840303ca1c3c086850d024e0c842aa832b0f721f4c3d2858510c2273434386350dd21b3c4e982c11c1e2782125c319026e04cc069893508060794387850d05220c9c09383210aaa0cac331866113ca27cc059826317fa11c46008609176e1a343748c0317321b3a089c1370266034c49a84030e1e143414881270ba617cc2fb85f913de019c0aa81130e4e198c33089e513e602cc238875a822711f4089415582660c842aa84e109ba27ec4f886450dd1044e09b8133126a100c0f2870f0ab6049c2af87a50f9e212c3ff860f079216042c1834506d627aa086c1370266031c06989351162036c148808f104604c417882ed05d2013c4ee89e50036006472f89cd0f3e05740aa86030df230ca063c1310266092c52780c716c6043417882ed009e179c580410d8266092c4fa8131149e157c19580c716c6186c77180f516660b1c27785d3026a268c15c8b6508fa09bc22b813712c6023c093810d009e146437a8883110a1e9453883f703ae2d642f78b00821b157c195861b026e258c0988a4f024e179c2f58b0116b2075c28b83f70fa5042e573868a81eb0c842aa86e70a821ba2063c1350496268c15c8b6508fa09bc22b813313ea04dc4b18131149e049c19085550656042c59986e70dd203d406382bf05862cac56a801b1c1e2a4207ac135134604dc4b18131149e04cc17882ed05d2013c5808b370516006c4488a90818f043420181e50fa60c4407a8739151a1c9408480c6821b0794086410b83ca11f413782c702160436089810d0ed10c2e54680c682170b1c277840303ca11f413787d302161c8a15cc457049604d44d1813313ea04dc4b18131149e023c2ad81270642155418582b904d6098c1338a91166e2cac59d866316c6013c201851909d61ba43348b3316a213bc23d86da89d704d44d1813313ea04c452781270c6a19343258b5d166613a423b89a088af092c0988a4f011e04cc190855f0aaa0cac38787090e162ecc5b1804f16660c26355861b0bd2158215cc24b026a268c09b896316ea092c22b830b057204dc4b1808f16760c242018b6288af04c4527813305e20ba40278663166d0c2e099824b13ea04c452783210aaa0afc1638b2b0d362cca184c135134604cc4fa813712c604c4527855b024e0c4476e8a8d1e2a00745a8866906122d74274847708ae1f4a184c6350c922ccc27786d6857304dc4b181e103ca2a4459d8b628497023c09b8131024e04cc575824b01a20ae44a383090a6614fc23b847108f611f45328a6714b629ac1858661009e13ac34f8a7103c2079450f855314d11a7e2ad813104d6099c50f8a3b0c9a19a2275c8850de50c2e098813305be0b945208663009d0c26098824b01a204dc4a38aeb0612006c50f43098262092c0688137128e2bac047812702660c842aa84eb06160c24131826f04ce29045358a3b167629a42018663009e199453385110de6220c3d28b790d37192c374430b84960344098808f02660c2c17082df05ca28dc520804f02ba180c37c8c6e8c070cac18c81c68bcf157c19585ed0c350c2e12580d109d604dc0988947011e049c09983210abe1554195830b03ae079451b8a690bce186c2a985d30bde17b452d8a63009e296420085150dce1bd45bc8a968617092c06884eb026e04c44a382b915d6023c2ad812714e221dc00e8a5b061628ec3018a6b0cd218d43258b790dae29b2301c24b01a204c41858a3b15d604dc4a3812709d60ae400e8a5b0aa629a4538880710ee0c842aa86030dd218d43278a6509d210e2301c24b05720344047813102660c841958b7914da1ddc36b86390b8a28ec70785888aa7157c19585991dc513ae098870f0e1a29a459d8a6a861704c412580d1026e251c57583210abe1554195801d14b60c2c387870b14d2164c536430b849604c40688aeb026e251c00e8a5b042a0ae409381330622080407e860306160ce4532430b826604d446c424b82660c842aa813504962844374830b09cf192c32480b086171554190813304962844374813113860b8c09b893b15d6157c1958a0f04de11f41858ee3141a139c15b82b513ae278c275801b139d13ae190832b1c1d139e09981371276079423e826f0e1a18d40938a7110c6222a251c35106d5126e6318c550c123172185c133141e1c342aa83210dce1ba431186350262270c17181371276049c2af832b0b021504345861b10c628340f28a71056e0ad44eb89e305161b1c2b38e0f0b3d0a2e35583fa849704c409989c305c604dc49d8aeb0abe1b2415d824b141e09bc23e830b0d820a2c2c0849b03ba075c0f289d713be28342f68b9c893711f4137870b024e3bea145c26f08fa1c2c09981371276049c2af832b1dc628340f28a710622218c546868910ee04cc195855f1dc6283404781310b0627fc14586d50db218dc2758a090672180a145c1330656157c7718a0d0b0627fc09b893b080611f4137870b0262270c09385c30c060a2c2a18457821a031a145c13309ce0a2a185c70b026604dc49d808f0262049c2af830b0b021a2442b886310f229c40ee81d703ca275c4ef8a0d173a17b42e986f1009d0c2e0478ca30e1604cc09b893b0262049c2af832b1dc6326c50681e50b06170c53889ff0c06218c5ab828b86722822125c2bb0e161b2409881331386) (ReplayFast.packedGroup 6 0xe41d981a91376010c2c440f58266155419086e7026a1aac32280b081ab031c00c80dd026604c406b854d0632141c28584a1093e14244e0804f137a06b409980c70032035c06e81310a1226f4285804f064215542fa80d505760ad44e489b30ab21ba206ac019018e037406b81310266142c0278509137a17e44d882e10ba604d44b98507138219844e3826f026e24cc05c89c5080607942ad81270abe39c42c08583094626e205cc0c70032037406b8131026604dc499813512e602e400e89b8817304c40998137126604d44b985530123006c4d64019818e023c09b8131024e04cc190855f0aaa0cac14880b9136e250408d810d0e4e09bc00c853508060fdc2008a511492291430d81130bde164c2e9804f14661b3c17781d7058e2e5200cc0c7052204c405c81371282006400e8a450036154c50d4019818e0a44086872708fa049c0988133017226dc271811b0122013c28587a51096220c06a8137128222dc047882314a2006472f810b01ea174c377410b8baa225a07ac131026e02e44a080c7052204cc4db810d0e4e11f408d84e3024e0244027850b003229443d280d5116e023c41183210aaa03d43738a590b4e023207ac1310266013c36786c10c2218246524091818e0a44086872708fa09bc08d8131026602e44db80d509c604dc4a088b7011e208c09383210abe155419581bb0f4a218443a80910c36294434380190c6a1ba436787770b7a0232048c11b018e0a44086872708fa04c409980b9136e138c09381bb0a86077c3d2886104de04dc4a0855f06560a2c524810b1dc6179c2c080f514661a2c36781d700d218dc00e80911496092c522410b826202e41458a490ba6046c0638291021a1c9c23e8133136e138c09381bb0f9e1ffc3d2884b01aa04dc4a088b71046156c2af8a51061a042c306801d148a00641b58345078a16b4046428b8ba6046c0638291021a1c9c23e8131026602e44db84e3024e06ec3d2884b026e25042ad83270abe0cac0898a51061a042c307801d0b0a291475f8a1a8377031c09880b90a0e128424f8509149a29240dd85f10bea199c2b641bb8a9a0c640d6c7050cd6199c0d685b90ad906b62a6855f07ca118c645410b8b0202e40988a51018e0a44086872708fa09bc09989b709c604dc4a0808f0ba615bc07a88970d9e212c42182c704023c5408587770c6e18e42e185c5149628e452381ad0b11044e2af832b0bd6186a086c11b026202e406381330376044c08685070a162934330804e823704c405c808f02660c842af855506561c3c384870b17662944027830914a9044e09880b9026626dc06382910ab60c9c23b847108f6292c5268a450cc2013c08d830d0496044c34b8b350cca192451c8a3d0d9e0b0413382eb0cf5044e09881371282166c089424b826204dc4a08133136e010419c8a468237157c195811a837704c409b89410abe0cac201840114a2291408dc5951dc504360638131026602e44db84e3026e250414881270abe0cac3d287d110ea39cc3f9810d14a23b8c2ca801d148904360638131026602e44db84e3026e2504148808f0642155408686350dd21b3c3bb85c30b8a291c2c4811b1496007419c8a44835b04c409989b7058e06b401c8b3c835b0c8419581ad028e0ce42d0411b826204dc4a08133136e0c84195863d102628e401c81ad028e044e00d8a1a821b04c409989b70642155447b8a550dd2192421c8a4a8173031c09983210aaa04d408686e90172139c39340b98266031c069811313ee143409880b9009e1c242aa8321021a1ba431a86e714b20a44137847d0ace06ec08d849a837719fc09b8133126a27dc20181270b02167434588610f4a137c26e89ed067227c2086c11b026e04cc06380d3126a044c4fb840303ca04c405c804f0e1204342868291011e049c36786c109c2328c6528609193606ec393826f08fa1f4c3d286d310c21a2a0ddc137026624d400e801b13d6166c4e6411b826e04cc06380d3126a044c4fb840303ca04c405c804f0e1204342868291011e156c1938127064215542e986f51102220c2d2860f0b02055437386cf09c21e9423e872702361a5a0aac3210aaa16d452c411b8c6a21f478a8883024e04cc27086d70f4a0b0423b89e10c9a27c2089c131026602e40278709021a04dc06380d3126a1434148808f0abe0cac30d8ee30ba6160407a86f50d9e1b0443f8883110a13846518ecb02261c9c59d801b1399044e09b8133126a049c137847d0d161e9436983f714e227bc0eb85ef13b902e609b8133018e034c49a808f0262157c19580b913ee186c2f385eb13ba022403286f917d502e60868133018e034c148808f022602e408d87270cc6279405986f9180d046e2e981370266034c49a89dd00ca100c0f2870f1162036c28682911046049c23e811b0f4a1f3c3d5884b0f0206ec30788950b0a02cc0ac801902a5046e099813702620c842aa84e109ba125c4fd89f10dce1ba435581550bea02242208bde8173031c0698133022627740868137126a1434148854d0642155418c870504961c9c23e828b09c227ec37486ab0c6a0554445866b0cda215c4f989e50f0202e444a4113821a031c28680d30522153409983210aaa0cac18c81130e0a092c393847d051613844fd86e90d5618d40aa888b0cd62d84336885713e6017c4f287810172))) (q (q (ReplayFast.packedGroup 6 0x16ac6b947ab96e60cf206cc7f913561d7c06c80c08f23390c2114777852616ac26c463b88aa0ccc31d45c18b82163229cc4a7006e14e23b6c5a91b851da66d6875b8b5236ba3a9c2590cf11ce622a834e8e533b8c2ff461188aa1842393c39d07560ed430883948e471ff430c471588aa0d32306c78f0f2a382430646ef806e336a36dc0ff015500860ac8021017d1b661d680cf07960e4a36bc3d507591b5602a8af900b51b4e16881a48da309f434b46cf84f61b362428e9281c703cc071466b85920b12169c2d305a219ac18f82d305a2027402a46c384b2059a08ac4a502291a7e67485ad19dd1a6e36586a68ba305142e8882b0f211a2e50a834a8cf71f841a6466d90d20812335c05b082201521d6c3a7075919a618081248ccf07ac04e466388ba033a327c4f50dc1193607484d48c97129c1c1464784b2083a31fc6fb07d918ee31c880110a118e601b80088c6f030c05643cd879a0e9c1c946118926394a306ce51098f0d3c1da8b27072d0c2626383090e6a0e5a301c78d0f5a2a122fbc4a7006e386a2fac21b171917be01b886486e70f24416437186e20dcc29c45e9894a16cc4b345e78cfe19e22eac21b19e516f614984a913550eb61d680ce8b2b134c00c4593852612a460645859d263a542b0c48506b1156667a85ab19dd154e40087448a97124c1cc83948a731ff42104535806a21ea08dc12d023514662d88a048a0704f44b744ef8b5227a2275c33714ed02e609680b889cf04f478544e1806a226a26cc1391c59135e09486da895b16a431f44a38a16207a250c12d0f71127e1fa8b4a856b04f4596425f856a097a24dc36110e1125e4d4839288f704e4414447782722d02238c70d0e45115e3128b7687930ccc592427184e609c21cdc00b155d0a462da839a84970a04148418b88fa092a085c571021503d62b880f48313062c192818886fb0da457a431188fa222a186c0370e290c262dc854a860b18a474042f18c663a6a177c1351d15099e17c826685db122459a42e9860a221a170c48d0cd10b1e27f863a858b18cc10942c38c660842160c5030f6d0afe1e181b30fbd0aee26c854509ad0ae623c85830d110a46244881085170764307426b8ace0e9419f84070725099e35b82638a3e1c12125c26f0d110806350820082bb05740e3420185ca1bca0efc21b0e52107a0ddc81b0c8506b62bf856c830f15bc2b641558c5639fa093c3df1cf9046e23e86c2803304c409980ed0032302a089c01d15a504363bf80f8809f013c3c1410b8d1a167207ac68d0b3d03561be8e06818f16ac3e640b984de11f477d409190960804358408f8fa2013e73980f88033156c19381370262049c09983210aaa04d404780c70032037406b8973126602e44e2870f03ca100c06a80910ba603d4027815505ca1b9c37a89c910fa220443c84e105763c542d287cf0dae183c23e86350b021a5c4e340f58122174c06a8133018e006406e81370262035c49980b9138a100c387812706421554086857701ea225c42587a509c213744e489bf0dce1ba4355864481eb031c00c80dd01ae043404880d5026604dc09889330172271420181e50e1e04d44b9808f0ab60c9c09383210aaa0cac2c086f90dce328c4e484e1057617143e888150f4a162478a8ecb0dae18d434b89c704de16143238311135a26cc16f814714fa26d412c8186812304c409980c70032037406b80b9138a04d44b980910ace03d4085866b07f619b44e089b5016e30045fe860917f1042e07a86350122159c06a8133018e006406e81370262035c49980b9138a100c0f2870f026a25cc457808f1046049c1908555009e296417286e7194632944e4860909c20aec36b8c9b10ea21dc2ba85730f4a29c46198c8908e211ec1358263058903d604885690ace04cc063801901ba04c406b80b9138a023c19085550dd21b146518ca50c1215c464d409181aa04cc063801901ba04dc09880d7126602e44e284030e1e04d44b9808f0642155407a86e913921384048804f0d820b9465185c31376042c23b847b137e0ce44dc410b824e3bb2048c133018e006406e813101ae042c4d9855506421ba44e482bb09c2035409b893301722714201870f026a25cc0478127065604343e88f150db217142c481a5028e0242085c0190262031c06e80d70266155419086e913920aec27080d5026e24cc05c89c508060794387813512e6049c133810b021a20543e98ecb05be191c4da8663138d04360998131026a25cc238847d138219844e3410b818e006406e8131026a04cc06b897304ce155419086e913920aec27080d5026e24cc05c89c50806079438788af01be023c4118127009e1b041728ca3194a329c18887d30b7a170c2eb863d0f8e11c453b886f095903d606a8133018e006406e81370262035c49980b9138a100c0f2870f026a25cc04781270c6a03d44e484e105761b5c43a87a508ee11c423e89bf1382271c32686611366013c133853881eb18d406a8133018e006406e81370262035c49980b9138a100c387813512e6049c07a864b0c9e271c4df826f08fa137440a8ecb0d16160424d40f58aaa0c8437380d50266031c00c80dd026e04c406b8933017227140f2870f026a25cc04781270abe0cac18c89b3056a099c07a804f14b20b942dc831114e21ce444286f50bb226c40e5805f0e4a) (ReplayFast.packedGroup 6 0x52412788230296053401e84b48293095419882c480072a340018025031e05dc0a481e7096b15fc3614149804a089c0a442ed8dc61ba425a82ec8293063c0bb814885db13ec52d418f94a6009418182c3049e056c36680a880072a3412780251046000c2bf8259141a0bb416282c9031e032a198c2f502cd0bb618f8317004a04e42b1857f04b2283416282ed0022005452d876719ba35642498453102e356c4da84c90559000e09c8d5f151a093c01286331046158c2bf8259141a37dc33c82c50dd6114c22e846305920be46ac80cb00223374174835d069a1f5c3ed873b0f96000c0b381af037e358c1e185e0800704e40088cdd1046000c0b481e903de07d40138889011632cc1988059080a3c020c7c2f5031e059a45dc0151ab1057e37188bb02be1b9a127c025049e2962366c0250d9a093c13d83028d9b3a640128aa70d9a1d9a553c025060618cc36780a508512a3601281391aba089c5464a978c5a37dc52a84830da12a3609d8d7b004a191e316864694ef0b2c0a747179dc2087226fc47f09f6033a14dc29b0e2d0dbe1b784df0fa2203c25846ed8bae183c37686f48fdf0dbc25844af883612ba026c04d0fdd0b5e0f782d694db029c4b9443f8412296c05380ee82bf10fc0af46cd84ea1b32535c3371cbd29a61288223041d299e2b9856c8b430d9c2d04a6589e2147c0674a63837e05f40b340e58066039252dc63308550886110825106052966111830294ab18b412c857f0cf9294e113802494a33b84269484781d20bf410943038c66083a14ac7c3052908a6313822902cb083c423821082bf189421540f58d1a18842bf801102ca057c33a80f50bda0c0c0f681ca949f015c205807b065129361ae8bca949713c423f851b019d28ee51d834094932bc432a4a47888a133a522c4a50b661a8a520c2a905ee03aa51ec90f075208741cb4a3b8686243c2154a39895223da51bc1b31b4128ce11a814c943f020c0784a1d81fe1b5250dc02d196524ee01a893a912b04e444a47a1866e1e8240bc035102d245619a8914902304ec4084a118666397a31cc3350c71139e19b84e692830ccc5a144d78e12135a49ac9351b7122064408940861316e41844a0f943a0d0a4d1c5b9134524d62d68934941b18ac32343cd8b6e0f32505c28501e1158624785608c6f09ec11b40bf817e18dc6fa4a0981fe02a238ec14f0e3a052a503c03319cd23d60b889c08f8f15f44da40df8026338206dc10919b9036622a824511ea036406f80db0f8d23d61228455027a25b42738a0711e918de10a8636937b04f44de49e18aea25be2dc885c8ff704f44b747d587b639f2329c4931cf9177e14984a900661fea1bdc6210ca50de62ef8e091c020d2c4f0815686eb11541ba837906f61f521bac13d14260dd427346d98b721b623ffc5b90ffd281e3b080dd0181036622a80d9084528162b88eb493ff1f0414b49fb881e27ea4fec5a313f707dc30d49f98b6e27de2bb810e93eb188434686508d3716ac34d497b9c420444102897b0d4d06b631081ac93e716ac6d649f19b6616cc6d349ef9b6616bc6d749ed88aa12941dd8e5293d71e7c64849e9894e2c2a4f3c1f501392796720841e93c716c46d049e182d22f1a38ec21502d21c724efc5b11b89177e30385de93bb00b465749db9ca230924ebc4d10031274e6e485af1b89273e6b485b31ad9273601b803319fd27266da85b31b91039608480e4938b27146ee49c79b7e16bc6dd49c58b6636f24e1c3ef1bad192e2538b4f0c9523d609e88f48ddf0a4c6eb4595806a1bba155c3190aaa0c841558594938330140a04687962e1a1a4dfc5250e09261e2da8986937b12a414988f78066042447b896c9137226c33945cf8b52173a4dcc5b9072d26de01a8ce08b9f18242e749b38c4226ca4dac5b91d6926ce346865493631a3433949ab875a033c25d8390935316e47484799827a1e6412285031736056236bc5b90dad268e2da8dba92f71b244bd49a18b72261e317856c92f7085432b4153827205c40a9496f848a2bfa47ac24511e925064a08d5092c700dc6cc4947806e36f2440c0371b710f8e2d6888082a7054c64843d387c60f4c0674941806e352249dc5b1077e1c4a49ac5b11ba524562d885648db313341ca46d78dae130425c86d891ef1dc407246d7872e1b5c1ca47fb82121fec21048d99d5603f23fbc5a91b010f163fb83c4915f0a4c6d9489b8cf20bfc48a489583322a82325c0370c95224601b83bd0f762c3213bc2770d2d213e0b88b84902f0ef440b884e91171154199808d0aca3994728873906ee108a2c5c70f0e1a162a443c54702491f1e3e3820690a3115442848818b5236ea385c70b0e1a19023a7c333077a1d3a43dc3bd154d21de765818a90eb0ccc4fe871490e30ccc15a83bd0fda3c323a5c74b0f2921a6732871490cb0ed45c5485f87521af2391c13d06661c8a426c7151c8618623d0c13d09520a4c2d587a10d35210e2d48dcc903f07cc77148138bea38cc3dc481186660f0c0d9874e901318240b98e0b0b19201e2d4808c8fff13341cb47fd848a1fce0b787df980a050a3e9c67f0b1d1eae73287aa8f9b0ccc64347ab885e1eaa3dcc1710f711f1e59f87ae8f770ccc59647b9848a0562263c7e11002131a3c8c4550f221c523dbcd9f0b5236823d6c7ad0b5216bc6b847ad9ade)) (q (ReplayFast.packedGroup 6 0x4c4099855501d2134a4a1c79705d924ee007871e927304c409980e8926f1324445491588a6138247cc6290cf1215601885ad10a923de2ad855f078e0daa473c3331186055a469c3bf119316c44f448c39c020e2245ec56f1cf506fe45e81bf185522f60b78173183922e631685b71d1122d624988ab866e22aa459c93912a201144b546b59c120a0220ec6b5083922ae35a8422905b2f6c613854d026e04c42af832b063232140e683ed036620b2326c3330c99229e12a8afa9123178c382488b826204cc0754889826604d422180aa90eb00340b7886f8e5e050a33dca85001a19ea427c8e708410c2e185886090470aac4da878a900f0d941a048038016095235ac009100119ee12a87b285571534155464d801219ea1f2c5770cea178c2ce417d873e09220bbc1370266253c022893682031ad42a681310266155426780ea80d705f4035829110061932035c1770afe05f409b81330642157c19583191046072c035817b0d6612d4403864d020206a430d80570b3e29843328339085101ae035884f10460f92035c32b0632213c41181cb00d630fa1f2c55f065618742ad836b0a9a0f945ee8be117ca2f8c5ed835d12c9213e00a8176900f18ac3148806904700440bb46bb870a1f9c18146b382f60fae2ba816680d731542ad854d0abe0d141ae83e706d601aa0c7c0b5049d05de6118177187e05f40988133031e0fac0748bf30d66200c35d43eb831e0fac2a685550d6a13442da862f1d11063e0be813102660c8418c818e8d670a142498829189e2a7c61b4683869600243f043eb8a9a157c0bb83e514860cac09b8133064206a402b839906560c640e3854d0abe0f941938137064204d46238c631d4630fc5e985b1104606cc341899d003a257a0bbc6b302ee1ad43c5862f07d615e473c43eb87d6318a35ac54d0642155418c86b482ef05f440183eb02ee318a416cafd12b6019c51841778d7605da403c54d0642155418c82a9099e00620bbc5790a9a04c4099855501d6133c0bb81008f17153419085550632201a1f5c3eb00262f4a35dc13102660c8418c85dd0f151ad615684d500311ace401817c87d705f4401864d0a9a157c2e9805f07d615f43148327063209743598463020315b42a6813102660c842aa832b0352040435d84d08d6718a42be855b064e0d6433e867906ca1a5c42e86b50d660062326c54d026204cc190855506320aa43268018905315342aa84d1054a133a412c1090262262451f482387760efc5ed4817866e0cd46454807854e275a397c2550f29000e001872e8feb000c53547e3800629321b9c00306e517a600185e88f9b000c49d47bd8006201a3ddc00312291d9e00188908e9f000c42747478006222a390c00316591c7e0018e0c8e37000c3a7471980061f32389c0030f751b4600188748d9b000c50845f7800617da29cc0030a7118e600186388c77000c31d45ef800617ba063c003018d0dc60018370811b000c04644e180061382361c00312cd1ae60018a9889df000c277466b80061c4a2b2c003105112b600184ac89d7000c27545638006381a28cc00315dd1236001886e8713000c38d433180061c62181c0030e3d0bc6001896c85db000c41642dd800638c2162c0030fc50b0e0018e048543000c2b242818006209212ac0031cbd00260018008849f000c509424d8006295a124c0031c4d08860018e4a84130f0c1a741eb800623da0dfc17502e6304a0dec003154106ae0018a38831f0064075818e80d704dc098806a831f200c153406b946a063c4ae806b1285063e09b81310fe905f6190832b034905de2a681310266155426884cf0d7203a2080c55b0a9a04c4190855f0632006408082a682cb056c1d88b03019d056e224844f019d035600185b301a904ee12686888273032405640db850200960f7818c800b297417083650da20532001c15b004a000c4118139000a04ec3168a6902ca354c12c864704260894142817701960a8400a829f1ace356469d8d0f08aa06ac00880da82ef059409c80250276354c323822b044a09642bf862d14d2000c0028011002a343c66e8d5908aa05dc348856d14c605f47498d63096a0f0c0f381ed160e10bc1a180ab0a3214046ad8d610dd20e244694177827204ec6a98d0f000600546ac8455004a09646af8a970d2e0d74330848d11f10596012862d14d2208c1138ed302ee083a0adc025104604e409d815b1aa6089c316816482ef0bcc07a415f844e191a0adc02504b200942bf8003083218b433c8df70a4a0054501846682933a541a040c58c5a083a001c13b0272000c6a98025151a0314178413d8e8e0d32062c025151a04ec09c80031aa603140128a8d027604e40018d530442208c12b820901eb29dc0a640c5844e0c0a001c025151a18cc4118139027a04ec366824f000616042ba80f502f605f4687814901960b7412a82c505f20a7c17b82f5002234ec66e8109114e22d445988c3018a092433a87bd0b36165c2d288b9117a0ffc2ec828a829303d40be8025049e1b3411282c30606056c05440f5804a208c2ba8149049e03d406582590cd6283207ac1770d9a04e418f818f03ce06fc0de81ed03d62f6407a8d6505da04e46b38d6102be1b2c39088ab00362322176c13919ba358c6ac83c3004a208c1848d6105da073c469418f896a00920bbc0250aea) (ReplayFast.packedGroup 6 0x44e516807d1565030e23485570806030c576855b0e1e027404f8039107e144c2878a2f00fe2ba2061c4690aae04b428380c31062150c01c877f013e1ac4089894a8187030c3878af3091202c2201c70d0cfe114c23485470aae100c01c883f1062144c2878a2f0ab62ba403f809c880704b404f85550806156c27185070abe1c343e88e7308e202d407c80cd024216222afcae3003a255a2adcadf003a254a201c55b15c2100c4a6455b803a0ffc4aa455595ba00744a8441d8886107221fc4cb1e1e10fc544432b8a3a13c421d832b019e063c5a3454d8b5e1c1a273c40506ce0cfa0e6c523067e10140e644df8c4a110420e44c7867e0ebc0e6449b894a19aa1f7c3ef138616b46df4497815202ac10a842f1549107620e8428845339641a74019803208a220ec0191475056e00c815a87c7006426f4165803205921ecc0190e2d0f4e00c8a64875b00645254349803228f207ac01901e90cbe00c89aa865700641e9432780321b5a184c01906110c8600c83ac8633006459442cd80320f620cfc019033d0b2e00c890e85630064507425b8032096a157c0190e69099e00c82ca843b006424d420b8032125a01ec0190079073600c82cc8397006415841bf80320aba0d1c0190439063e00c820a82ef006478040cf8032033a065c019019504de00c862b072e2c8421683db0cc504d600c813307260e5c19c8a4b06b104c600c813302622b62099c3a5072504c6525839682032c6c275405180a22cba032c4a70ac50066099813712ee006201fc74b073500662aa803f0abe0ecc00c8937189e0194098406b8666131a01fc10117a600fc4448bc5026a2f0c032cbf308aa01944b688b5104500fe09a81010032156c2a68321065601ac49b882308ce124c0d4803e808b00243f08348807f00fc032896d17e624cc0228067031e06fa035c55b0a9a157c03583e7126605dc033896b008b2fcc4998045016a04dc09988b2826b0d14098c03f0926208a022c137026a24a4022894482030064098813301d60404032896d17e6124c01f81a3111220a4627845509ce30da0dfc9290086256a0bbc13312ba05dc021804113a9068e49c801882032fcc00c8823092600fc0238a43076a24dc0808455189d040601f806512da093a01fc03f00cb23ec411403f92da040401f878b0012040401f8801026604d4444884f190100fe5f9803f016a00540328015026e0c9c0988133065601ac197818d029601540df893d135a107450b406588a6004c0e5801302662fcc05a8453003204c41958319039a01941f180ea80cb0cac193818d026604dc733801902620c8407580e904ce25842af832b0c3a0c9c0c68137026204cc19081bf034624f450c8a23135a28844168a16807f004c032806b065e0054035832b0632071401f432f826e04cc2af855506ca01541d9833e807f04d409b832702660cac0c68055029606fc4ba89231322264c4c0803f119d01960098453003204c409981cb00ca03a20e5c55f06560c642bc83d70b6e0d6400a8365038a1ca2032c133026e004c09a813106560c640e586bb065e25cc490806512f10cbe133832b0632072c09981371cce04c4190855f026a0cbc0d4861b104a205c4c68983130a263c416c03f0bb22f22412c55f0656186c09b8135125a24944988927125e17642e28c9c902f0c8409981371cce0cac0d48319039604d4543803f132a01960328bd28d7704cc09b8e6702620c8419581351256262c4bf899f03520194412899a87c715cc1f1441d807e2ef2080cc3f020204cc09b8e6700262adc4b688ab12d20062080c101003204c4099841d0d76240478385dd002625b464084e718e91076444881714f604cc09a841d0155209601f8bb48203222408048239116006220ec42f189e25b420e44c78012131a3c5c3371112320235dc06b152910de5c4834c87c70d9419f838706b107ae1f18934803322246058c4f0f1604dc09980191cce10dc14881ea886f00bc5de42a796920cf20f5c2a70f1600640f584370c5a16e41e3855b0a9a0c9c2bf825910ba1a5c47c801508cd10de31685b912da2fcc1958319135215f463181c7184630fc416881117a507ae153878b003216e44d4896d17e604dc098832b063215fc2be81c703d6308c61f8455049e20441da8ada83d725b45f98c8508aa10dc12740198f1615342aa84d1134e0a446238337094e00641da896d18c616c435d401994860cdc5f98019050a25b425381eb17a51e2e19083191112253a155c6b50e710a9e444878b064e0c644be825d12da2fcc2ad854d0642157c19582ab0c5216e415380190522071c4118333068a119c4168bd307da302c41283c3192630b406c8c7a905b04dc0988089070e23dc19f48239046004c61f482392fa20b42be8822905b0c9c18c825d17e631d448c882c8f1722243c5497d8afe2224411496d826604dc4b689779cce01ac02a496d80162ef24b5c88908cd25a649b8c4e92cf16a415049658b560a82022c0451249251609b8133026a24a44bb8043124124fe22a824e926724cc49f4929826604d44be8137026a266401f8928926704dc0988133126626ec01f8944926704dc0988133008a010c499495f88aa22aa4a7c2ad129d24fe09b8131026628ac4d78041127d257609b813312d22b9401f8a0092b704cc09a8977008226624a7c0190a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc27d84f5157e2b0c563847300fd0d1e18987050dba1a4406742e38226160416c82d501360c4c08d8acf0e0a1aa435583c682370b6416a80a9157a11e404d810d05b627441678abb05660c7c08d80cf09fe13d455f807f158d046e16c82d5059e2aec17280a9157a11e405a8ac907fe026c08682db13a204ac159831f0626153c0bb8ac5090a265c08d8515158202e40c581e503b221644a48ab11ce6020409180f88237046c41f81e50072027a0bbc5110f4a220c43086f30d0a1a6408cc6350dc1044e16a82d90152026c08680b5022613d406784690ba62af456483ff05b6274409582cf1576046456782e515a21a5424186e1158a1a642888b18822705dc2c082d905aa2b1c08980918ba60b6416a80a9157a02d456483ff0136043416d89d1059e2aec159831f019e13fc27d8abf158611cc03f8acf0bf22ac4048828a82270b6416782d505b605dc1da85d30b0202a405a809b021a0c7c2348abb13a22b1c55e8ac907fe04ac358877b1ce616943e88897051614340898948837f0b6416a80a9157a02d456483ff01360b6c4e882cf05660c7c18983e3037d05de16c82d501522af405a8ac907fe026c08682db13a20b3c55d82b3063e0c4c5608177158e03b427d83e3019e06fe562848b0186265a0bbc4f5019e13d42b781190bf616d42ce86950dc1046627a86ad02161b82076cac308e60ffc0958118816b026c08682d905aa02a455e82db13a204ac1678abb063e02d4565847901da2b3c17185e30bd62b041fa8ee301422b1c08cc509162103ee3bf86b0814313d435683fb0dc101fe1fc812b01ae1a841b7850b0e962b042a1805f0efe028408c80fb144e010403f894881db0b6416a80a9157a02d4565847901360b6c4e8812b059e2aec07680cf09fe13ec27a817681db1bac05a809b05aa03b42b882e3037e26cc31083e30ce50b8e18f861a8163121405841bf8ae216042a782d9059e0b5455d82e50dd62b2c2e986e10d323b44378848510fe21dc4cb40b5863e3b8c18f809b05b20b542c880b5159e06fc2b6861b0ba617942da8ac10a2a0b6416782d515760b9404d82db13a21a4434686f7019e193c43e84ff158e203c55f80d70d421fba0dfc2d905aa026c05a8acf01522af416d89d102560b3c55d86910cba033c56284ff09f613d42368177957e2b0c56383f9094502d634880b4821b0b5416c870f0e121c345648acf159602d434880ec81ef1aa4355856c81db0c7c77140b5863a0c4c06786dd0dbe1c1434b856f0bc6196c2b6409b85aa0b641678abb05b6274405a85470a0a15140548abd02560acc18f80f71292043451382e3013622140df80ed0a860fd41ff8ac1159205dc28e8acf158e186c350840281db0b5416c82cf15760b6c4e880b50a8e151455e831f0e1e1c243868ac9159e2b2c0bb851f0a4a3b8c56080ed158a16441a38359181d06fe28282d9059e0b5455d846d158a146c2928ac7037e2b3a04dc2b3063e1dfc05080fb023200e402f809a821b02d4095852d0a56149c5678ac1158a1c24086849e81ef0b5416c82cf15760b6c4e880b501522af415980f908022aec4e880b50a8e14142a2812b0eea1dfc22c8879101a03dc5138067158205dc2918acf158a1c24236854281ef1414290852d0a562b1c5678ac105ca03da22cc7750f0221e455d89d1016a141408c8a270a4214b4563820184022b3a0dfc6a10de5048e0668122824303e406680d10242289a043ca271562021c56040b581a2035c5138521158d02a605a80a882330b8c08c40a985aa0b6c05440b5863a3a52027c2d905aa013c05a8ac105b6274418f84db09d2138c5618ac70a3a033c2458487132e2af400e894900f60272027c2d9059e0b5455d82e305b6274406883130a92155c02784ed09c62afc56381bf0822103c2028abd12922b24560858300ce04643c385a5112e174c2eb8acf0d5a1c12027c2d9059e0b5455d82db13a20344159804f07e2154455d82e301a21c34095811908b239cc3e8847908de2af456281a3082a2b04033894888b3116455d40b585b20b3c16a8abb05c60b6c4e880d1063e02d43c187750f021e2207bc6a10dea0efc25840b585aa0b6405a8ac505b6274427480f708fe2b0a3c1c2d505b20b3c55d82db13a2116606882b301f102d616c82cf05aa2aec17182db13a20344386812b05660c7c23787890f061e0473980b501f61f3c01c83f7013f027c4a440b5863e0b5416c82db13a20b3c55d80d105c61e243c2880b08de13a456180f70916121c4cb8abd016a0d1c22c40f785b20b5416d89d109c62b1c26d80f7019d1e2608c805f00ce02744a440f785b20b3c16a8abb05c60b6c4e880d105660c7c28f8acf0f161bdc43e88831ce61e2408c805f00ce252404d803901ed1e2e16c82d5063e174c2eb861b1591048e06880d7144e2b1c29081228e970fe43e88e7301f600e4020809b12911cd614184911d251ca617b81248e2f13e420680ce80a310440284707875a13c4212840f0726133a36bcd591b5a066465e463d85920bd406544219c4239140888205084218f435346bb8726198e0c783948c3b16dc1d5820a8b1310ec759455f9b2a05d46aa43d187a2033a2adc335011915560b7800d11cd144e25c839488e3367c10d8dd48807174c37a43f3996206646a4436f8a120fcc1b74113813a044c03f80811449) (q (ReplayFast.packedGroup 6 0xb6c16c82d513a2007456184e9059e013c1898abb0122048c07c8779100a021c03f8409158214542848acf158e10e435686350c9d024618982b305b60b5416c82cf1576013c00e80870a6e15241f8855113a204ac02f808f158214542878509159e2b1456386ad0cc219bc3828acb1572174c13282df01222b2420785ed157e011c558804109aa075c0668838812307942c18e70811f10142048abf1592010410f80fc810f274403f8ac309d215241f8812b010e2b2438785430efe0482043c413081e0cf203fcac30a6611cc23a846b157a2b2c562840d080e10542098661157e2b044a48ac9159e0b942eb80fd0eea21e473b401d809e0b6c16c82d513a204ac1678abb056600745648413082e103c55e8949157e01fc29f847908da2b2c56286490cca092c55c8a7505be078413088d880ff0b6c16c82d513a2013c00e8ac9081e2afc27684091582105c4a48413157a15241f8812b05660c4c07e877f00fe150c24f85150a122b145678ac70d5a2244383407f85b20b54027801d1592105c4a48413157a1c3456586490496007c53a401d809e0b6c16c82d513a204ac1678abb0e1e01fc56384e3003a10342028abd1582021c56280fb093d021e16c82d500fe2b1c1678abb05b6274435882d905aa01fc563804f003a10145608509081a2af416d89d109c61c3c1f8812b059e2aec3ba8e7310f21f4423c8acb0cc2080200ec2d9059e0b5455d82db13a201fc56380d709c6013c1598313157e021c28385090a1a2b145608a270816101c4a48abd0082139402f877d003a265a043c2d905aa0b3c55d82db13a201fc563870f009e155c1f8831d010e2b2c271812b0d6239cc04f87d0810f0b6416a8087159e0b3c55d82db13a201fc56384e30e1e013c2ab83f102560c7432486610d2e2b143588e730fa211b41b38abc810f0b6416782d515760b6c4e8807f158e0b94350850b0de62c3c43e407f8e1e013c16c82d5059e2aec03f8acb010e1a643568acf05ca023c55f80910a2a2b0404dc407067d024616c82cf05aa2aec172804f05b6274415986f309da0fc4095887d110639cc3d280fd08f2252420a8abc811f0fc4208840d080a252455e8ac103ca160c28a86ec810f013c2a886e1009e15242a88a4705b20b5403f8acb009e021c2068abd0b0610444a481e5080a2b042a483f105b6274409582cf15760c741598313071602443228acf05ca175c738826504da2ae453a81631da9021e16c82d500fe2b2c02785570a92154416d89d1063a0c4c55f84ed010e023c21284cf01222b3c04d809f88fa3a4c4cb409b85b20b3c16a8abb05ca0b6c4e88abf09da1c3c02783f10256026c1c68ac10a2a3bc204dc2d905aa27e41678abb05ca01fc565804f07e20b6c4e8812b05660c7c1898645035a0e4c33883d9038e2ae455e8ab104ca160c2ec81d91ce102464fc8704811f0b6416a8acb0e1e013c2a483f10aa20b6c4e8812b05660c4c562846f01222b3c38289f70b6e17c426a8ac1019a143c047409188de1c3c02783f10aa20b6c16c82d513a204ac1678abb05ca14440bb8eef0b06175c55e84071581021e02785510dc101fe02785510c921b8418e804f0aae19240438696809f0b5416c82db13a20c7403f84e909c62b0c563804f1596122432486970c9e021e3578a04809f0b6416782d51576021c56782e505b6274403f84e3158e13a456184ed157e14f429884db05660c7c189804f144e148406784870916265c04d8ac9173e02442c0869910ce062a04dc26f157a2aec1728583057202e442b81e503b221e44a48ab11cee01f476640918632193a043c2d905aa0b6c4e8807f09c62b1c2768abf09d22b0c18f83130a3e0f4c35684870912122c3828abd1596265c0438ac9173e178c050408786260b6416a82db13a2138c563851f0d5a1c142bb85d309d22b0c29d85830406076455885f30c8a193a03fc2db05b20b544e882cf15760c7418980a9157a026c08680b51592021c03f8acf013e033c36e84fb0dbe13d43828697158e2b2c2c1809101da2b0204fc2d905aa01fc56780a9157a02d456483ff05b6274416782b3063e0c4c2a7809f09061244562899701861ab434786e0813f0b6416a809f158611a403f8acf01522af405a8ac907fe026c08682db13a204ac1898acb0b0603443d287cf10c2212c40680b1158a044c38285d30c1e0c3c344411385b60b6416a89d1059e2aec34c86ad158e035c25740b185b60b5405840d185b20b5404f807f159e026c16d83130226174c38286ad158e141c068411385b20b5405480b51592027c03f8acf01360b6c06882d905aa2af4565858308d2153c1ff83130a0e143c5638ac10d5a1c142fc8ab10516211476581190d09027e16c82d500fe2b3c0548abd016a2b241ff809b06260f8c24481bf09162b1456586ad132e160c38285d3040612840ec850f156217e4560407f813601fc06782d905aa02a455e80b515920ffc08682db13a20acc18f809f1596160c08d40d181622b1204fc4690906124456289970a2220fc01c801d013d021e08982d905aa02a455e80b515920ffc04d810d05b6274409582cf15760acc18982e315960d1c56782e500fe033c234869509061b8456286990a221e942a188830efe1bd407c85d70bb20344043812280ff026c08682d905aa02a455e82db13a20b3c55d82b3063e) (ReplayFast.packedGroup 6 0xc5c14544ef86661a0a276c3330fc5112e2258a48880704fc201443d866610f2096c333025913a612c8a9683570cdc0d540d986660362272c3371379138e1998802826f114409b44db8666259a26ac57f0ea504e6116813889a30a7c42344138aea298210fc413043d12c6264816283c318840f044af8aea298a10fc4f3043d128e2438716894301cc61e4371866a0dc21b9c33306e5127e19a85f6893b0cd429c449b866a17ba248c68d0c42194416a89b2891319e42928674890b10544f341818196067c0c0814a87ff0fc41d640219c1200841a6435f882a0262010ce010ebe00820f1c1991551045e1ff858703c6045c1af4483833233ba1efc45f019d09be1ef87fe831709bc0c54479881a247223ac0f91d3d11ce4ff87c888df00d46cc445d866e1fd4617445989e6146c067430b840a34520c5c18b08fa0c2a21ec3c30b5e1ad41a744398afa118c1ac443584360664542800f153902d605a8428882f0f541e580cf091205da204c40f1739101e1a1833f080e056a032c399006e019217dc5490b6e10220aec1e905f60572123c4c3160908fe07f805483bb00340b9835d08aa1c544e587d7048e08fc39d878d1032009c55581430b1a077439282bd16e10e7e1ea83cb02b6043410e8342873706641cf839a8827151c2a78c10881714443848eee88130f6c514440382de157a200c21b058a206c32043f589fe1b9a0fcc41703f23b8c2b7861a87e315242ab846683ef0e9406741d78b720e7439f8dfb080e075a0f2cbed044e0794773418582e21f7a085c68d0ace042c2d181f703090f8e19b82c487b306cc27742ab866e0aaa1e8c443084d0e8e19982a082670f2c09940db846a398c51980db0ca90e8633c867505f226fa1c6c46106df10f40674349844e0794107434784b23c3a196c5690ca90cae18a831d04460aa2096c96707862da2094c4930d8502f61e78392805700ac0378c4d08861a02015c073187a01bc62680bd0eba1cec0158b7a817b2fc4229812d025202f2187c633083904f6317841c80e701bc626844317e204b4094834106b601cc09e80bc80e701bc62684530d0101be0968bf100e604a40378c3d017a1d7c3fc87610fba0ba638a82e386b62c6c30c412b874a056a05dc5b3093501ce0378c3d08aa2fc2037c12d02522fc4037835b06ca314c01587410e861d8441980bd0176114c11c857d002a30840b98245186a18b43e9867880df005461083410afa2fc4171845306b2004c1da8bd100de1124227812b186a09140398c6105cb0f841e8412b825a04ac094862d0cfa083c17480a514d90b8e217812d0252279405e402b825a04bc1ad83650056314c0b9801518410b6e27c80ce814f16cc1de849a8103102c040406f847204bc09483b500e63184053879f0ea201ba053c239076a01cc630812f0252029c037c06f006a00b4622861d1775029e1da8239025a04ac0978e850fb60b6c61e8159069605a40b7835b182a0d040a6833f02960294053805112410b6e3a88239076a01cc6308b8118a615bc1eb8c45066a0b6c3148c6d12ca316a039c12f025206cc71d8e8700e50b6e1da8239025e04a41eb856d188a179401a806f1d0a1e6c5c0815918a605a456b42d9844e3b4a169c22b0c8d0b3e53e816685730b4c11b42b385e60bf4074428b8c7a0c0407442838ade39e2136cd1b0e3636d2133c5a70541092e73287eb0a69087e28e8405019d080e19b838884030d942b984630c560d64403832b085902fe3b08e21017d0796179814f029a09cc13341e18ae226c20ebc5b906320ce42608394838f0c4c18f81c4811f15dc04741bf8b560b74088869a82ef18ac2158429096611740674163888639bc2b5839506820ce421584270ad60d2209bc6270caa247405682831d2902060408666824707a40c28315038902c60588156824307d404b411b846a398c31082c70cad046613f818c82270d743458aaa821b0cfc1a0840502b503f6075872901dd03ee07f8a7300261ca407540f9863e0c9411b40ed877632643dd40d7899a1b6437c885e812b025402b40d188862f32061c445179902e65fb80aa816b1b3c05540b180d2009a054c0ff149d028658283ab076a39541a5409f8f620d0a048c5b7072a18ac1968136811f1be42da85fc810f16e4289407f80b2041203ec43d068501161998044809f07dc2cc897080830da41a0401d85b20b540278041129200745618411082e2b24387840b05660b3c55d82db13a201fc274854907e21544095807d0a8620543bf880501f21ac421a80cd158e106426884d30d5e0e4a03ec2d905aa013c020894908162b0420a8abd082e2b2416d89d1003a2b0c274854907e204ac1678abb05660c4c28a850f0a12145c5678ac5158e289c35686610cde1c145658ab90ba609942c182df057239c442c81d91ce62ac407c807d0245010600e804f05aa0b6416d89d1059e2aec1598313010e14dc0478abd081a101c2098abf15822b2402080fd0a2a143c0f2877b159e2b1439986610e4a19bc565805f1572099409182df1071023e18982b305b60b5416c82cf1576013c00e808713a201fc56184e907e2024409180f90ef21dec76588050fe2027c56480a1158210140478abf00820e8c21a83a10b7e127401a866a81430b5416c85150a1e145c5678ac5144e198441e8acb1572099415c409f8566))) (q (q (ReplayFast.packedGroup 6 0x1efc0028b7f066e04d408d8067118a23a402688e3072237ec1ac848706c21d941e981f103d2052c2018d6a809b1efc03388e906ae2394163800506660f2c1a98a4f11ba0134160846d025e045a165c14b05950b1e00285b907260b1c002835306790b2e0d383371b8a370c6ae8dc10b321f62163c5b9000a0e4c1ea83cb02b505de3158177097a10aa097c005025e0b1c2e285c911f90b1e00288ff0b8e245a138c2930409019e08d806684bb0f3c299412f800a235c1c688d080cf14940028b15002a019c19b8013013504ae0ad833c821f338c0b98d0081a7043c069409b9af606cc6754067800a019c04d834280cf019c08dc443000a0d0a087c43b06c60cf2069c0d302660e3c1ea85e281a70d442b58429067e0d84003842c80cf17ac19b81351b8900162df80050bd500662b4832d06aa1942002c12b01a60b2c00283390afa0d62003c43b02c1001616580d306de001425e8426800b034c09583ab05960dbc0098ad9026a00541d280050a0a185c19b8dc10132072400c810f00ce14842968006821f0cdc6754067866e019c3048dc280cf240c45f8067113d006619b8dc4800f244c485890d1212246c45284dd08d60fdc38781e9025e046a002c12b05960dbc0878521072e0e9416580d302560d041d58337026a2b6430b8015021e004c6e080070dd6159c2b5867d0ce60bf4138825d00320012087c2cb0026034c09582cb06de1bac29784c107160e9409a8ad90c2e0eac04c810e84b70b1c37382d5029d043e37583370afa043c6e1864f0a020cdc12d88a3063e33521b7cb0303ed0d5616a86e68597034c095852510d60ea41d283ab07a2110c0b08589017104ae09580d3070e0f4429242b18afa18ac20b889a843b29742f8412b87aa08740958340800f062404c82cb066e02640c480071a0636441588cd285970cdc6c98cd51a0a0ac604581731119001e00383370a6a18240ba88c682570f54095425b88b2245a069c06906660eac1d2825b05620d94069819102961b5a069c3a504b60b2c24081f70a4e0d54258833914b60ac41b285ed00f20ccc6a08d97115e233447888b7103a034c4584355874a096c15883650a490ac612d848106d60d5412dc34109f20f7c1a0809b866e0ccc741406980d20ac4291809b0752068c086409b84b60ac4291809b06de0cf403e81a286df11fc1b7409b8562101404d42b184b601a41e2847f056210ac2b58396878b096c1e2841c88b3247c2eb8906883b01a420e83a508b20e5a20ec06904b60e4c1e2c56b083907a62eb81e8871b170c46a4351878a118422d81f707960d441c6833c878b118422d81f7066a118422d81f702c20e421c7c13302c20e3a1abc3550e7d096e034852506ae0f2c12d435780d214941d6835707220ea41ef43ad86c20e9419f43578a360ac423f83ad03ee0cd61b0833e863f022c68241e98bb623b2090c2f5055101a62df806882370cd419983c481670ebc19f4069866e0cd41998deb00d20d946f785ed1be6004c23284c70bca048448e833f1be2201c27c86cb0dc2228a034c335066e01a46f68169123a0cd419b83331bd611942f6835b06c20c641ef83430c4213fc32886570cfe08542c788350f2e13ec08d8d6880d30cd419983371bd611946f785ed1be637c436580b3002a0d5c009818d19fe0c7c0f481f50dc623ac4518069120d02ce19a83371bde37cc6f886cb1a620ccc6f58315063a09cc13f86e311de22b405988c1002604922f6c337066a17b409e8db48bdb17b42f785b902660f7e23283de8be315cc1b284b28bdf0ea404340e381c602ba2f6c337066636a418485ec803b007437445ed86660cd46d341f7875207da2f5c335066e36d22f2c335066e333c0458cfe8a4b0ccc29245e380fa033a2adc5ad0ab5176626d83c3193116fe315841c8a7f003429f4585815e161405545a584260b24107459983323302280cdc90d96371a251cdc308bf16ac6e443d7802a35ea17fc1c3154612e20b0c4bd05fd04d609a83d70b6e0e4c1eb857908c60d642068e7d097a128c0bb413587ae39f40b083d70af216dc2798135098604cc10e80cf08be0d6209ac16109e604d42bc84d30a3e166417d413587ae16dc1c983ab026912e60b9858c826b15e41eb85010b0a1ffc09a89b9097202e22c2c27b0b091676655848319b914061eb85790a020c7409a8585015905861eb8160826b15e41eb85b7026914061eb85790b6e04d428045619b3a070c6ba450187ae1ffc2db80ad015e1584193810516aa14041c7459986ca16641a041f39dca06a40f985fe8b3316dc1eb81308b2313ec2c3ca151625160e10a84fa8abf0cd401a82548aa300d41de84ee826f08ac09b4543844a2d6a132c1c71dc904ee132813a8a7f1cbc554453d8332331a0bfc56b0ace05fc34986790912168c233c48108cd14ee01984768a730ed432945378c06142a29accdf0c1232d404c800b0116227c3de453387ba033a298c01d0dc5011e1d580468a2300bc2884525866e36a228bc3ab0db1145627d84770f29144e19a85ad05d914460cc893a8293029411681488a1f168c4fd859c8a1b05cc64844b393fa167205ac0b5015d0bfe25980ce84c71a340f0867905fe098a285c21b09f5142600687f28a0f121c1e940fb81fe03ec07585490a560ca419c835889f705d427ac00d0285035e31480d68517) (ReplayFast.packedGroup 6 0xd8e0198476800b00142e18327864e0eac1b18449067917162dc853a8263201c1cf81308b8700142e18013071e04d42dc896f0b8a3a442e3858719c9171e299833b043636822e2ccf30a6637622e1c57d0009118667685331b990e3e0178033195500160068004817b1e341c74005800a11842dc83ab073a011c04380bd07ba01ec12e805902b6064419e848f015a08540a2878d1b5a0e3c6d7458784360cea230c56708c2281c2b28d970fea1e7c6d587b91a2d159e2dc8a04800b1b5c002802f197915965038dab0a9b05c43fa845b0f3e08540ac853f84723b9a29dc73f0756198c1ce4535802633aa297c03302a50676019819c88c314bc1848da9002633ac230816f13d514ce006816f08ef11dc648452f8a5e04d41848dc48a5f0c246d4452782e20d742c88c8f1395148e04c85230a4d00a6162878d02e200341ae850b0051148e2978d430a4603b46a0452f8afa0262293c5771a95149615b84728a47351c196c57101310c7e0188cb0863300d41de85228133350c04c831f0632342c6a780151a820cb419ac45506690cb66a08d431a8a18ac196452388a224741a1835b07321f92196cd4900220cb466d447d86b62dea17ec00d01190266291847d1a860c6468582fd1a820aac00880988a4704f46a2451f8436070a28dc58715551466007808c8a2b086c22d4511894a0e12284c0350ab5141e25287cc8a0b093c5be838489ab13545a24503806a0232243c453162511ee23d83a288fb005418c432d849a124c7374319863234f20abce011c121be42da815902ae08e40d7830510ca181218cc487065a350c6a38d3b05fa0a047008d3f0f72342a188c3190ca100a614082a1011a1cf4410855f006200a4013858d0b1e0c443aa872483b305c4006835d09f600a425c858f08fa076405b44f58a1613763cb82ec89b30a047048b1289ab3824140448989be118c3158155085210ec2448bee898f06cc08744898a3e010a16cc23905b103b61ae80ec870b0e143f38302865b34ec24484871a860cb4263831f1a7e353410d82c50f1a1212263c32d07eb1cc4228849107ea27d2196c2911a76131c17e800d065a0232243cd3b1cd2169c24344c79a82342c22a8d411a92352c5b584da895b0d9408543a18c5a0e8410944898b7e3512243c62d066d12160b784f4890300d4053447f9c8a2d244bd447b806a1b3223bc2550f3d11ae10a866c88cf0d641404005800a14fa230c0050a75116e002886e87b300141ec4459800a1442223c0050a2910060028400885b00143bb442b800a259a0dfc005037d1076002854c882f00144534403800a25921fec00512750fee002867a800700140014375800a0dd21fbc0050ff50fc6002879882a700140a943e5800a22521e9c0050f790f46002874e8797001439043c5800a1c7a15ac0050569031e00280c6871f001435c438d800a1c421c5c00508f50e260028564870f0014256437b800a14621bcc00508ed0dbe0028388866300141984303800a0c0a178c00505e10bb600282ec85bb001416e42c5800a0b12161c00505850a8600282a0850300141404255800a0952004c005001106f600281bc811b0014046435f842a0dea1acc83b06f10d5e22a8c24844300141768797183639b427d82db042a08e4106828504421a9a1aac35b12390d360b981d08677001443a4337800a0bb43cb816f001a0b6c6478142866b276c1d14333800a1362196c0130b290c7e2d98d4e85ff08540c242fd8b5a3522177c17103a10b6e0b781d085b3085428442d586ba1b4207bc0050542399434686210cea19e422984eb069a10bc1ad89f509220cec07b83f4859b1a34310857f04b2135424483f108ce0f9425942cb90d2136a163c005018e1b2c1cc8baa852b188406dc23508a226cc06d42778c5a0d2416c4267800a05bc17681d10f2e08e412fc4fb04530854062410b8ae2188434683fb0216168c18a827304f2122433a83e506f603dc38241e9800a250c0f141d5863a3a7a0e8c00503a9070e0028502833b00144618e3a831b05ec44e415d801a1ff2099c00504cd04be1da82fe8257101416d411b852a097a08bc9f31b65043e002885a816f1c3410d82190d0d028e11481588133336c1de8d4280d30d7454981c280cf367c3778d48808b00d41de8044809f12941b2833f100e0e6421783831d1a2282026cd170026335a021c67304ee19f2002c11b000a17aa00dc4471bf5001608d8333066e36a40098005066a006c04c809d03ea005402685670d761cfa00dc01b000a0cd409a80670086028c00a81c911b60cfc1a1836300ce0cdc09a804f11d201a447288e30236001417783911152141c05b81e91a65028e09a8067002a05740e48893118a028c0028335026a046c5bf8617034e0b2a051c067000a04d40e48335065237ec051812e8087001419a83d506a604aa00dc015000a043c19f801b0ace0b341af804302b9043e09a81c90236019c19b801b0ace15cc1668133031202644628893021e022c65c817319a1006e09a81c9022e019c4498043118a007c00d88dd115209d474a415d826a019c0028343029a072405288c5112604be00d88a880870b1c09a8067000a057413988df11260ff45bf818d031207440f7813f0686053c46586e5008606744754117800a0134242833e809b04d400281c9009a0d7c19f404d86ae)) (q (ReplayFast.packedGroup 6 0x21c40d9818e811f021c00280731b6a27340428dc109c2114c4e6836f1c020d142b8824b0b6a1be418281e10472094412b8df9035e023c30286130c2a0f9c065854505362e0c35f424b8836346a10ec24b0541063e03a85e107f2126426b4073810e00140398ce9006e0dbc0c783730b6216b468481031a0d063e67481fb006e0dca039c08700661c4c3f6818f00e60ef40abc551094e072c1ad837f07320dc4217833c80e70014039410382e2170a039c03306de01cc6dd85770206055a0c7c005010e063c0e581fb8b4e28120c7c7191b72136c0c741cb894e1d9a0a9c3c303660d62042c2550109021e0028087139a00146da81138ab6370a042c79f0109021e002808719d2001434f80370119021e002808702a600cc00487ed000a072c46981130ab600cc6e58dd302e215e422d8b4d08e1044e01987f50f3e18c404281131b95072e01987f50f3e36dc0b8852f1b76021422d85791b32086c5a68dbc82a7369c01980090fda234c6d785b50aca365c6d589f702e214546d84087800a054c04380330a66063e4d18a0482a700cc00487ed1b4e234c1488dae810b05c404241138b5a0cda081c1711b6d03262d88336810f12742178806810b14fc0ac407382a636da030c5b1098d0016184800480370da439f4005800a006c6ae403f8016022c1ae8173003f187c1984005803e1b641d5801f0ffe133436c82af00360014660800f1b86066468d824502de2702002c0050036007c3ff86d9099a01c41578d9a800b0c2400d8005007e145c6a2403f8036007c26687ff0db20abc1cc8ceb1982370c0cc803f03c5007e002801b0612351200dc01f0a2e006c69d801f003616e41d5839d076a018403980870892101a03dc18f0e7d01ce2e2801e80c30c9c6a0401f80f601cc00f80610ffe09bc1da8d631ac216a41558d0e80ff19fc33b407b803e32cc00f807300c2337401685ed0ffe0ed42dc8629078e13b46af4073803e179400f80610ffe1b641da84051ab204d41ea85f3043a07da030c01b1a76007e00f806100e61ffc1da826f00f633146638caf0b520aaa03dc07300c21b6400f87ff07ba07dc0d383cf076a01c4266826f02a2003c0ad8041010a020c03d818902de185c07881fb050a072c06480ad042a050c3c787931c12388439c830a80e7007c009806104de32f46d784771b590186030801b0b7235246588d0b03c611543064071899a1ffc1528a1e80d32a2416c8f0e80c3006c6a08013003f007c03880730ffe0ed4655800d00fe159c661817106ba01a41a580610c3e1f5a03fccc50b720f4c66389f701ad01ce00d8cb100e3007c03887ff076a01cc016859d0ace044c67640738ffe0ed4007834512820d6c36c83a90ffe10142668629123a035c31f86bc80e3003c00d8cdb005a000c3ca800f0b7235244d283d302e2352c31481871a8d012626687ff0b7201c200fc01b00fe007c0068049197a04d46578cc500e6331a024c6d907321ffc2668103026a0f5407e80f3009233c423b8cee82071b5c0de8ce6803f00346588cdb005a007a03fc5b900fe1ffc36c84cd073201c465d85c719c901fe0818135003632c40078cdb005a34fc2dc863114ce01fa081c01b1a8101fe6a581531a8d01c631882a500e214a436340719e1e0a9455a80f0809300b418187490116012200fcd41026a352c1e98d488037106400f8071010e151c2ab854f08c207f406685b907560e7400d815b149e01ec19e8103064201fa0cec60906ba12e2038c5f70832118403880d90bdd01c620c85db003f17142fb819d08c200142dc801f07560e741ca83b50926337401982b5054d007e0ce800519ba00142f186290b720f1c1b7801f1abe358c2bb817302ad007e1818e8507860d8c0d984ef003e01c20cec4610b8a06722f9c5f31abe33741ec8d60833b06742fbc0050bd9067600285f3000a17bc122819d19b917ce6ac81351ac517be0028d0e8bc700bc0198ca888c300146ab80051aba001423085e30b720eac1ce8395076a184468745e3800a178c2f6c00b1965178e23085e3000a32cc6af802f06ba1b4468744618bb611822f2c0131ab1176e00985da88c317140028cdd0bca11840028d5f0bda0a446b145ed878606cc03445e5800a355c2f1c5b90c620f1a230c4610bb6001466e80051966357c00581351ac605cc1b145db800a3562230c0050b7204c46ac407382de01ca190c48f015a03e40d240878b72021c1c9839709820c82043c3dd04ba0c84043441b99d620446e240e3885e106c071440780f60cf402c835b03220d2c3eb878d155100161e88004854f13bc400835b054d0f461d585b9073a0e542608406800b0f4400285e280e709142d481d0800b0f44230805f000a01cc5df85671986077465743d18bca159c017800f0bb60c246e1859907a117962f2802f000a003c3fa879502de26942f641d9847607622f6cd9f01b2347a2f5c19907891796318800f005e1fd43ca85b9078e05bc4d2854d1b9511862b38461071e32ac676800f02e209543ca89a519dd178e1848cc08bb70c246e04461800a159c1c78461198600340b8836f0a5e170c66345d784aa1e522e4c3c307b10bfe11c82fe88c3003c1c7836f0e7a0a440b7846101160d74013453f8a7e116a2e3c3e51b3d0cee3cf815904723b9c10a833a8b8715dc0ab453f842a14fa23bc5a903d1) (ReplayFast.packedGroup 6 0x94e6918d1d09ea343a10cc5d30b62271a069c00b198d023e069808e8007002c0014217805a32c20bbc3e9011903f60168cb6811f04f404740d386a2034c48883a9075a03f421c833902ed080e0d985af021d080671082dc83c3091420e41dd87960bb2059c3610165055637486c0811f15f410084890afa118c26f82010c56055421484b7097e10ec047804306c210e4172870511360c5434b41d383a22e6c0e141b9871a2e6c1fb4025829a00940a7418f815e06160a682d7029d05fe116814c82db16cc6b34133806200d465541078b663692081c2a70c8103f609a82b081b315c4131403f805a00fa068c25302fd032618a828a818713fc12d40c1806e0c7a03ec3a900f901c621283fe809301c40244029827e00a2047c0cf096e109c27e80fc810f00dc2538384810b00146ad4073877e0f62017c22f1d2900a60068029010e00146db807301a200ba039c0730052021c0028523006e0dbc017818706163732039c029019100be0478029805e00a4193402f805200bc042800501a2137c2918d23006e161a017c029005e346a014c171010a00a4002838d10261ee43cf879d1c42030403980d90186148a06cc4cb0eae040a061ce650026251c6d3848708ad01ce03980c1810a1ee43cf8763048a061410a8171071a204c0178005006e00c429180d91746114c06081070bba03fc0618cc881b3371c19e8cc0810b0034099862f010a0364002816d06ba366422180d10852148c229849a82db02141b9413382da021606c80850c6204cc730852682670214002843f0a46021c0f08db6810b00340178087000a36d40428dc081b303640998d9682db00bc6cd4133801a001401480c9010a04ca047c02f010e3702039c02f000a36d2037c4a7009b1b0c59c8562805f0034017804d00de023c1ac817101da01ca047c06f009a00bc04383591a3901be026802f000a0cea026c00d02da03240b8802f0052017c002806f00260134409838d02ba36c401b821508a22124291406f80de05b4064802f0052017c0478031002632f2047c17108b6095410b82190f2a1e7c41987bb028230ec0ac81d3048206e43d3826e805f00341b1808700520014017805f00de30e46ce8d9902e2004c6cb808f00620772047c4550406093c1dd829a80d3127c59c849c805f0014017818f006e0aba017c06f06c6021c014805f000a36dc624808f00d2148c01781dd026502160028085006e0bfa1b1c3271a2a0d8c006837086e7021c6ce4371800a0bfc01b854c85ff148c54482ff1e1d0d8e0438d1c864f001468c40f78026345a064c0870052004c6d540878192034404340a38b621352043c029000a021c0098327014636d468d816f048a05643cf879d1cca388412885f50776371c1aa834a81470cec0b7800d01ee091422a80a3071903de006816f03f60b6c17682390f2e15c40a180f70436348a1acc3750e8d0cee68c816f048a115401089cb0f5e0d6c48e8102864f345c6d3816f048a05643968326810f032419d800d00520324009800500d236646cb8d15010e278c3a3433b80d2366a14dc5c31b41073e262811f01d505ae0098d968193003409e80c8822700bc65f40c9800a148c0648db5006e044a06cc0130051032600680050a46032401b80d907921fb4289825702d5036601480370012004c19340c981920014291816d01b234620b6c005005204ce0098da6819300340028523005205b406486390fda04ca064c16d006e004c06483c90fda095c31d80871a4105b66cc863103f60cda099ca05002616d46cb82571b41032631888bd019236ba085c02d199900a6006802880e7347c69085ad0b860a02014c29b000a01cc099810b19d21a7c0148cec821704cc039829b000a33a40fd815105da0a843cb8e65052233c41dd834b06b605bc08585d50285028e0ac80a30f3e0ddc5dc4133826601cc14d800519da1a7c1408e010f72335a099c29b00e6339c0028cd7048a0544256869f0a3e33ca039c13300e605b401a83bd052215540d984ed1b9905b6002807302660a441a281cf02a236dc6dd81c902e206cc1e1818914f104ce0398133006a0f242898555036605ae1488dd2826715c450285a7134606cc1e1846680e70d640b6829b00e600d42af87b300121a6401583630afa04cc1b8821b163e0f1422d823b02d605c462b833a86e3144c6ea4133826621721b1c03500120c9a1acc16d0abe04cc50243278a2636b20b6c29b000a01cc291816d005a001465f8327042a086c6de833d88a221220b6c16d1b4e086c29989a30afa21746de419b856e066c3d18296867737d410282410a490c9e0ae8d1882db09543d98699078a116c6fa820502da05ac12082b7052e3114190cc4916450c2e0b785c28537003414d430591320b662628ab485370b6467282d9053600d42ad8d9e85b3001403982af80d2148a153c81b05890a6e00280730a4601a46cc426f8b161f2212bc3bb119109461488dc484970efc2d88f0c83c300dc0c7c00d02de095419d4187877616c42824073827a01ca047c08f1b31040e68c85f51b79023e0428db6810f16d4314818680e700340398ceb011e021c00280731b6a27340f0836f0d32366c6e08103031d07866da89cd09c2114c1788e210d32366c0c786f9060a078411c8b1f1b8d063e2a884e108da0dbc3a683c910820ef44ef8dc50ece)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4679809109be33aa048cce910a2335a03ac3310f1a0bc4710821b0a1609c46768cf519ae18ec675862b030e0a0c678406780b208f403380750c4a0d44655838f020a33bc27184db19e101d6033805919d601d467a8cef09520a4c2d589f90c4233c423f838a80eb10fc0eb8cf119de0e3c1e9406780b201d4679821b00ce33d4149853702c233b203acceb19e6086c03a8cf50526164c1fd842f1bf60e3a03ac21b00cf16e467784590a7632aa02cc07509be01d411e80590a461c643d982b50fda00cc0338091061a055a048cdb51b7e0a4c138821501c5019e21f806680eb08f402c852301220ad43f680e500ea00cc10d845b02d21c643d98b1f047209c43ca8dbf0a1637442ba8167035e1c6c69240758066086c22d81690e321ecc58f8239150a0dbc3a68177077a061c0db857b02ce06bc38d80751a3e037412641b78e321ecc58f80330436116c13083c503b62a14143828d068a12840a88c650f921e9c0db871b1a4105de31787950a1636dc7568db909b6268a072c0331b7a0ef418684ed1bba373c317828308523762048c23d00b2148c38c87b300660394048821b04e236fc0abc1571b910396033857b0b6a1c643d987950066024410d8b1f08b608e40b48167035e09b40ab850b140a36da048c0331b7a055c6e34067806607ac046405980b2137c0338059047a353404885b707f2353c6a485ab0c560f1c27a8d468123352c6a484150bb202341ad873f042d019e02c823d09be0c2401982f10ee21c643d981770122086c1fd8271078a019c24481990b6e14ec66540918612348c6ee8dd9012203920bbc03302ed04162bd85b70ad902be23e831e80db152c4af4059847a01646a28d491a1611540968d4b0b6e01b410d8d4d123a114435d8dfb0732121a036c53b042e0fcc1e24059847a016448e84511bf60d0c1d480b91d2a0c741178105015d016638c80590f66371c6e1821b09b609c4128405980660dbc3a687190f661e5415a845708c6086c2858b1f04e20f1422d8239032205a4244857b0b6e059c0d780590102022c0cc806d0212347a040c48b199501661d5808100b1122e5028cc28913374c6ed85c50a79118e0198d231bb213942db84631bb909461288dc8810302041ce448787e606f465844779ba60f9466344638c523ab469182d51b9d115e38c80330ba60f0c27682ed09b6169c1f484411b9511162dc804a82af0ef438987ed02ad0c361de830c888318a4756423d847a22ea048c49301210bde07582f7080908f600a823d1b2d0f5636d863710910c0e2db853a847b005411e8ce6805f114448e8849005e1b6a15cc625088a02d212ac0ff09be0ae211ec23d002a0c0c6d389f1001a140a05ec0bd09f5042e12a855f02150d462208dfa8607118c1a8845681c700cc181876f09520f5407188aa88c7005422b84631a8211d607f8467143a07560d286d303a9119e192847488c708f400a88af00660fec6d84461891e0daa22bc23d002a36cc4f984571979007e0ba802d003d115e0168518884f00340168199084d10b62168d44887f15ec5a6443b9092122c504401f8116007a11ec23d002a365a11ec23d11750e6e0168cc0847b00541cd813d19ce36a465e800d047a36c40eb82439b5a14246d3423d99ce345c11e85c51b4d08f610d800d188200ac34c8035082e0fec1e2845b088e090c11e82b703b636ac76e8629078e1f0c2d38069052d0e6e00a800f19ce00b418187491b5a0e6c2bf89b51b4d10e60478d5888530eec2d8800d0a090fe62bd898687d30fa41fc44278bae2aaa212c2ff1b9910761dd88548837347c42a8cae882b16a46a44037806e01ba026c4a50099044e01b811283fb366c0fe8db4880f16bc6d2440585520b240ea43ff81523562038c07101b10fe66e985ab1bb50fb60fb839287cf155c348836909650f661ae879087ab0f2c2a943cf876227d424886e68573110c15c8e28848f20bc12340d5894a035459c86c28793153c2a384ce865f00b4197438d80160f4a03fc07f0c810c46310868f06210e0601684e281cb0a4c072437f8a1e0e42127c3c3049d0df622a887a85b33c3c5a982d91e0d0dde11f807711310c6e424831b0db50d7e42482b98db609ec15c432f8016022c598836e85c710bc3a2416196f60df41b3816102c50b2e1e1802d127d02a62df80a8848f03141af83a08153358c6ae8d610712391468782e30595006e1d5801b0e7e0dcc0548367048e0cba1bac35b0e7d091e1ee824686e70eac07f8e6706520dc620a833e86c713a435b86fb072e2c841f643619ace16ac6b0435f842a19fc320435188a237ea097c35d025d0cf6687833b8542394422a82ab0a72108a058c35d02e6002c058834a825f04bc1a5432787860aaa18fc3c3006613ba185c00b01190bfe1ae864c85630d742ec4009801220043f68b7f100e0e6421782b085af114c56c42b1883e0e04145c453076a2b620fec08f1aba023c6e1808f06da0a2c6bd8029139207f4157808f1a36057410a821b067a371a157c1e9198107f60478d5d06da148c145808f006e0db40fe8d7b0b0e00a40b7800d1b8e0aec6e480791392002417884ab052621b471086a7152209c4364835f03110a9e0088cea85170544145429b93920232145c08f07ad09be01a80311959063e11a818e84c716b46cf408f8026023a12dc16d1ab5) (ReplayFast.packedGroup 6 0x2be2db8423083e124c21780af0729028e051801d0bd9033611e801d017b0a4405440a38146007450d823d003a1b346b384031ac102be020839707b607da051c23d003a028c6ae80a90c520a0c68782d51abd028e00e8a1a812300d46da406b84c63662031c76d1b89007e2cc8dc2803b003400e801f19c9016622a806a803f08f402c801f003a018c21f81070631018e11e8059003a278c23d4059803e137c00f801d047a016403189f91b3101c66d285ab1b3d018e0d685a700c606b42d38345012200b465d80710145018e1a28de311c20aac6934059803e007411e843f0f6e02340138d9913c2367200fc063003e007411e810708f5007e031801f00b208f448a8ba280c7016400e801f0962366200fc01d1b36007c00e823d077a00d449f8d14803f00746cf801d1b36007c00e8d99003a016411e85b700c63452036c0270119018e03183731975018e016806d07c9007e00e8d9b003e08f400e8da51b4210f422a8d14803f007402c801f01ae366200fc01d047a007c1ae8d991b3a15d44da401f9b3e17646d0401d803a137c11e801f00c633ac1ac8cd680c7007448e8731081a08f41a2862100c60fd41b5854f0a8e112c18882330dcd018e00f844519d1007e00e84df003a007c01a8090803f08f400e801f00c602bc046802707ea36da057c01f00c60fba04bc02d197d018e00e823d00c616dc0d64027854239943a1802680c7018c048802d015e371466083c30542399404b40af805a018c05780a280e31a342bf8621079e1cfc038844d0346226a057c57f068a0a8473280af017a0ed4038c621079e01c458240bd8d1a18841a7834b08a60d6c06c889b06fd02be66383c3055632ba051c02d054239943a180271b9a330c6e583750bb1025e5b9873e8123018c0464067999616ac66240638b4e06b200fc23d003a016400f84451b6a02341508e650e86009c6db80630a8236ea031c3c305563462013c17506ba009c031834a803f007c2d3862303d615ec2b6403983ea08fa00fc01f005a1b643118105007216a41d58cc680730eac662401f8ffe0ed41aa84ee803b007c00e8059047a33cc674821b019a0d1434f82c50666070c3c682df047205140a1819103b60adc1308039012213d40468cf119da019c09940918436070c162878d028609841998145056e076c16f82811c120b0c3e5834502a20eec2508bd519ea29c439584f510c61ea4051834b036a11b42f086890d3a100201cc699052e12845ea8b22803f08f401c8059003e024410d8035019a0d1423d855f078a116c20b85b30f6612840ed826109c22a1422982b705be2e8c0574091847a00e400f801d006a02442af89c5074502460c383f91bb100e602c801f003a024401c80970436111c1e28417032208e46dd8db7095e36e403a8a1d197d00e611e8059003a007c0488039012f00b465f825500b100e61a286cd011a00e410c4091803a36f200fc01f19d6007c66b801f047a00741ac8ce880731a6410d80cd0f2a1ecc0a28143150a2c7c0ed82df056e098414b84a10641007e00f80390122086c02c80cd012e00d42af83c508b6105c28187b303b616cc2d68a8505be066a04bc059003e024400e823d1b6a346422a8db9025a36ec1488dbf0d96077c217835e803f024411e801d00b2025c10d80cd068a007c01a855f078a116c20b87b303b6098454282df056e128428185b3015f31c4239401f84360d142508cbf1b6a31246df802d003e0f1422d841707f636dc0c9819702d2098411c828f0aea059c0d78d19065e257c39183c10772125454740978d32086c0668345012e00d42af83c508b6105c3d9885303b6098454282b705be128414b87c10e161f2204bc21b197e01d46dc4091847a00740488dbd006a0ef46e38ddd138a1442048cdbd1baa157c26d82911bb1020625285b30709019e2578a1c803b0164258801c807733bc3658cf4803b019c677823d00b200740338cf30436156467a86cb06e6069c655859d07fa14c42e88acd007603e404b895880cf019c6e1823d00b200740338dc7043614041b981a719821664045853112b22b3407c809680cf08f402c806704360204048837319890246016801f082e116c6e5823902d215d40b381af1a3e0cbc165895f076a194c6e9408180ce01641b9823d043601d400e815119961b2c0408cc7195e11542c881df198610bc1a1804103ee130c3ea40818d9616ac10d83c30bb204b405e82ab0666070c200846d051e04ea03ac02d0bd5019e11e80591baa019c1b98cc880cf00b41f283790732136c6ec85b700cd00762dc84cd0db20ea41d5807519e633bc655859d043610d400e82850c521b1203ac6d907560e643ff83b500ea086c0408cc5005a007c197841708b6372c0d7823902d20faa040c6d907320eac03a821b0b721a641f2808101ae11da040c0bd010101d666483e51ba90166006805880cf1aec19f405980b234fc02c8ce500b2019c11e80911b3636641de80330e2613b403a87ed1b3a36841868575130e3692048cd99077a00cc0e584ed0b4e041c5028d9c80eb02bc11e406780b2019c6cd8033047a1c6411e80751b420fe46d284031b3d01d61e184ed1b3a15d44d084070119019e11e80330fea019c6d082911b4a12a44af8d1480cf136c6cf401f86ba007a02cc00d00b2336c02c823d00ce33a42ca82f11c8a)) (q (ReplayFast.packedGroup 6 0x52c10a816907ee19040c5802280b316ac02c8dbd0c3a332401681018016117202cc02b0b56160402f81510d960fc41f182c303a620dc40d8e6d1a3218742db81010322099416385cd03fe0162080c1d3048208ec17687b507c6206c0a7814b042a05a43218641040a043c218870d0d120a240d88b1681e7000c65e40e78712080c4178169029a052c10a8191058d03962d5857104ee368c6cd8d971b321b2c1f18281106e054c6d085b704160e6403685cb0e020f6c3038f0881c70344061827701023664032880708923a4c227842f01022dfc6da8d19048a07846dd82e515b2114c1ef8aa5092e0ebc10a818481a3030c13b85ab01a208746d480e1806a16ac02640d1806a16ac068804f01bb0fc468d40d196fe0e6401a8d9b094a0922061c277018636941f483ef0c3a332c016800b0372021a061c0c301a236cc2b88dbf05020a840a98ddb0c3a0e0466540d1810236fa061c277006a16b406180cd843a36ca061c5ad16fe0e640618b7f0732201c21782dd07e212347228d35076a0b5c20f40c386ca16b46f381010516123205dc451123a28cc39882350b36030c32c4081900e113c1d6839f010102de018817c814715c41f34085811e07f203ec007024501d611a8ee880cb060c0bf40458022001a006c269016d001666e8075001a01146ac800500ca24741ad83651ac6357c0d988091ac1019600280650af22d32032c1351ab604d4002807d010a34ec12d80650e61021601785ec80fb04d412d80a3011900761528f0f060a2d4a002c07d010a3a7400e807d000a034429184a7017600d4066866a81a303fc16c847481770a4403e408187be2b6203ecd67010201f401a80bb019b0efc6b1407d810205b403e8579019a00d405d83b5094a0a843b985e9085e161407980ff1a7603840848d0e819b05b400ec0350039013e2d9804e8103356c03e81350f5a0204062c2dd1c8a029e1d5833f1bf60d4c2178b931609020609a87ad1436007203ecd59008b02f40228d5d010201f2051c0351ab5020604080a90b6e0eac1ce839506c20ed424982a10f561b0a040c081143617b41b0845c812315dc38082fa810302a42bb807500fa16dc7348d5680fb356c1de80350176359a03ac0451ab901b61d283a90083056c02080ce808b10e4054804500bb16dc482404580fa011202cca6f0d4900366a98007801a3374006801507fe001c02c8015001a2db41b08d5d1ab2343c19d808080b30c3c00340278b660cd200ec5ed01190036003830f001a009c00e800700b22db467583450122128c0368dc080b3009c00e805900ba01d4675405d99d6001c1a3852307961fb46e28db5063e21cc1254059803a009c02c80070afe096432383a1042a19fc4e98dc305a6371c280810280b30d1400386310b723ab40514027803a0d14003805d00b22db4048802719d2335c67a8ced06ba12943c840918c5a09641e380d1095e0b3406282130b4a18f406584b505f229546fb82e10b2e07343004027800e2db41f785031a3236dc22a802705fd016600385b70c5a09641e3820f042a01646768cd708aa164202cc0070b6e18b412c820f042a2db402c862d078e035c68e84dd09f5016602c80879a4a16ac68f40598b6e115402c802d0e4e019a02ec01d012207ac02e800719e233a466b83bb010e27b4291834719e9017604880a7000e18b412c8213018a0d141e380d103d60172053c1eb014d0246066809081af115415084eb1cca10bc5c487148123001c12c862d0afe0d146788091078e26d41668cef19e60e2c01d82468123335c22a809109b233b2066c007012209643168345019a0f1c06880c50426017610a82ed05421e5c732814302d212d431e81ed00ba0d6c38a834b07863482066c0070122029e0538d1f1a3a0ac469040a788aa029c19380271b99029e127842481470964316857f0b7225bc06283630425024612c862d068a169c0d683c7018a084c1b183e8803b003400e801519cd007600a801d1b5101262908124803b0054024801d000e18b412c8091078e12bc45c80d1018a16941098215019618f414f84b5065a05a4019845a8123001c3168259018a084c10a8db3050a36ac68b8dad09f606ac21387951a8232f42af8da70b6e0eac1e6839501ce0ca203ac0910535012600a8da9002a36bc00e801500ea01246d94075802a36a40038015014600746d982590c5a03141098215050a345c0d58d411b5a006c03a8cbc8147005400e80071b5227bc1f1878d1b56096412f40498a0e369a00ec01d002a090a00ec00716da00740038049002a07746a0409f9086372a00ec01d002a36b200ec0150eb5001e00e8d57003a001c66e40819ab600d46ad8d67014e357203ece9d1ab5001e0038081003a08f412d8045843a356a003c045047a007405483450b6e01f41d583cd073a0e54003809e80fb01142588045047a007405485b7068a110c03e80b90886058c04f8589097a0fb2040c045047a00741fc80a8808b00746ae801d019a02040518045047a035c68783bd04b6000422a837d11e6148c24980ff01b30bdc53940d7803a356a040c0cd014608f400e80a9075616dc1e6839d072a0ca41ed84f706e6134a022c0a3019a011406b823d003a35a44e7847a808b0334051823d003a035c6ad8035077a0204688803508aa011458e872281af08f400e83030151) (ReplayFast.packedGroup 6 0x26e03c803b004604dc0a88013026a07241f483ad07560ca40c4816f058203146e185011b8a026c54140798076008c1f7805100f202160b782c501221e3440c808508a22474398847906b60ecc2c784ff0cfe160c32c4085810a003c4d284710285021665d84f5199101e6028803b07de008c16280790f1a372c27d82fd08e200bc4404079804605bc042815103120b14176878d0e5a02bc01782bb00f20bf4000814302b202c412281ff1a3234942528a908163258c29140af85ba0444176872d058a1e340b7808500560bf400081430282056408782bd032a0b9c05780b10f72094a058cd991b4a368c61c8963094a046c34d40af9b9e086c6ce40919b9607a4661408184ce3702028c3ef004605bc16281d10f1a08e4028800100fb08a40a1405185fa008a01dc08116fe0e64403842f06ca247400983ef0076014423a832d010a192c6cc8ce91b7e177c68c4051900e113c1b28b7f00261dac1d9810d081e2b6439b8ad700fa197433083c70c0216ea01dc807089e11240098b7f0ae639a401d85bb09ce103c56c873715ae198403e8600807715cc73483df0b760b9456c402781ae3462012c03b004a009c0288dad1b3e370c6e58d1f048a115406b8b0907d202441d2815b017e1e745c04051804e009401d806d1b5a375c6cf8dc31a3e091422a871d161216f46a484c30162374c15f8cef07ba047c02880eb0eb20222036c06d067e0d0c1b3815a812f36b46e1808b81ae347a012c151004e009403280cc804f00ec6d68dd71b8636e40138d1e807700ec13b813507d2347c1f88d9e809f044c0608d42807f0c2c65d403b807e054401283ef009e004c01d8db9006a33ba027cd3907e237a201fc151007e375a026c133012e33a201fc277100e113c5bf80131b8600fc1d9876b09ce103c2678ad90e6e197433083c70b76180433481c7024203c4440804f1b7100fe032880708923a4c2278573002602cc0b2855d07be060456c870307c2147429585f10b76072407d8a6700f2197c183403b9b8601346dc40239ac200860a88023018600fc01d8021015e054401f80250026022c2d580bb018e16ac068828107e2208468b8d1d033a3482068c5ab024e124c16282dd07e2206c0888d1d1a4601fc1a640bb8b56031c2d580b79a2a035c6cb408b9b663694045845f016d022e05d83e9011502ee09384930176021c1ec8dd081770a0406b81d31c12380441080e11a6d02be0a88021004a1564071402182a200fc01d80bb0042117c03280cd018d008603280cd0026054401f80af01a2368c6d88d23048a115458485bd004201b46a687af0986047c505820681a316ac03280cd08060b1416e8e651ca2206c710811101a20ba468a81d301e6006c03f849301aa03c40758285155a061206ac11f010601b41c840d18b560194066801302d60fc468b40af80ca03346d28db301160fa4043824508aa02bc01087f8819b089c74f81850756082c2b58349042102ee0a8803f0076020400b40b18b6e082c73e83db00d900fe05d803e80ff08e42018e510d9616ac0df84230d4607fc22986eb00fd00c601884e280770fbc01d80cd0162031a066c03b019a0fbc06a80d101ae0fc46cb40d19a2e346414088211c02382468e8b8101da08e40688d2081c308e406840d5816200ee1f7803b04ee031a05bcde707e234d201dc0cd04ee03541f7803b016e038407380f31a460cd46d840f387e21e8468540e79a2a0cd46cb40b7816e038668c83f11b3102de25280e101ce02dc1f88cae81cf02dc65d40e180ca03fc74f8215046205240c086db023a10bc44c8285037e30346d140d584ee0382068c57702e60d74589812f01a2163a01dc3ef05860b747368e4519d22f446798ce519ce00ec25280d507762914361842303a60edc17584330862102a066c53507de054406680250026038e67283f119ad03861f7808a819b004c13b80cd100e10bc00985e919d103361f78cfd07e23362061c0cd018635741b08d59067a02a2066cd5b0186359c12d8d5d05ba39146ac83571a1d030e009800481630544012403f9cc628cc03a81ef02310096113814f029a00940f7827304fe0c5418e81a9041a282415640238046017c00280c3007e16ac0668151052a09dc1408e090e7a380407080e301e6039c2e48dc51bb2017c07287a10162352c1b98cc681cf36c40738dae81e7373c0738dcc81cb054451b856081c736dc6d385c91b7503862bb803f0b560a044108e011c120a8406680e10c3a16dc001812f01e5000e0018cc281c315dc14088211c0238246db8da702e60d341ae8b13025e163c11c80d188a615ac2f3403f819a36cc6df8dd10b92376c30e803f1995033606685ad006a08740268da8819b16b406640c380be001401180c302a20a5406885ab050238040708dbd1b9e04d42868dd881c309dc07380e10b560fc468c81351a4103866cc81351b4103466df8dd1026a05cc1f484c71bb5030e2d6805f000a09dc06180e1018f03746cd40c38b5a022e6d283f11a4901660c28e9e8047017c00280bb0186034407180e50b5615c42c080591b6a371c28080e708060b146e28743103618742db8cc10736002c04580230322031c1cc820a80b316ac02c81031b7a36c46ec83c302a606cc3fc832f1992006c6fd82e31a99040e20180e70f4236bc6a58dbb0702006c6634023829e))) (q (q (ReplayFast.packedGroup 6 0x1e44249884d085e0d1402885a716420e541a0846100ea02b453f821515ee1b12032c051000201941848577013e000c031835d08aa1c543eb881903ca01ae1ae80a9008a05d428d85c11afd01964d4805080c300046bc405183d60a441f7404f8c3a16dc0bd88270f8a07cc1ed806c808701146a94035806a35e201fc3ab16fd00ee07f82b8805733dc67d837b19f100a676a820c804f3b8426740259b7a36fc6dc86cb0b5606ec16240239b9616ac6e8402181fe2904539401f846206840a7401b93ba335a00cc19f029500261ad85d8800734842d48d1e8003000409e80010052000c00280130006006c00080291ab1000e00480030002079400c8021002604d43db80228033000400485b90006079400d81311b2d0026004801300410026004800103ca0084001806b1b32007c0598165004616d42bc801880470a0470080e519c9007e137803e801300040108151004600245bf8807085e079400f800300d61dac0958ad908a613ac6cd4021800600040f2801b1b2d007e2248b0280330f8437f8a288007006c0a880010046000c3e389b50b722814148801f041609ac1cc815b06820d6c3b4828105860fc4410882b1a5634bc2e78d2c80070004148862902a2008c0018019004215f405981650a8e119437d8042804300040f5801b1b4e0fc4012804d004234a2012cdad1b5e339c0398daa80330004001829103d60544011801b0012369c00c804d1b5200861f880371a1900262b88291014601943148807016605942278e930aba0f7c37d818115b219f428e82f302a9000e01280010522000c4ef80dc8007000c000829103d6006c1f880f6800700940998001052207ac004828105423804010808d000614340694009804a04cc000829103d6006c2b88021004e00244038b7f089e0ecc20785a102d2018406940279b5a32f41c68dae804b000414881eb07e2346200dc001005600040f2801b1b36000414881e500360d143db80b6803700ec012800107a2000400d8025052207ac01380dc809b03fc0e78041008f056c0064041875e0252013c001052207ac14082a107e238243f58d191a42095c1dd8d0b069603fc1ad800d004e073c19f844f075e0102012c001005205440128023015216d44fb4025804a00ea013cd2101da3472012c01b004a00043148291004e133436c87ff136a007c13583a9076a020c12e815b021a1af4078813906b61bf4142846b01e9009e0f580dd03d60a8406b87eb004e34841dd841a80770004015c029017900961a28001004a16e4105801f140a0ea41d2815b0682118405c402580020a4402781eb004a0a843f5802b00de370c660841d1b8900ae6588d49083a352a012c04f03d632fc0808db48047188c06d4021809a32ac678838d19dd007e314854509821bec35e401b868a00660a88016801b1b6c0a48848800316fc000813f00420092000c023007600646d6801f1b9600046cf800d0b4e0fa44fb8d1f10263752007c3e90b4e0eac1ce8395008e01ea006cd9f1b9605c401582c505de043c39d878d10320032000c0230032007c6e5803b1b5a370c6eb8001003605c4162828105de1e34704823900a23314007807c80a304dc6ea80a10926088200fc03b003236b46e180010046007c6cf808b07ea11c403c401f8116006e45c83e88033006400f8023000200ec00d805100fe16ac03880671ba2003c0cc88f5048a021a03fc02b058a20643c6873b02de024408781d1134a0b9c0ec8cba80a3008c01d8001003e006400d8051010a128a028c3ab0e62008c0288dc11b3613d46e340518046021400dcdb31b5236ac2d583e302e21e344d28cbd07561cc40574019803e008c000801900360fd402885ab00e2377410d807982ba021a028c2c50f1a07a465d809b1991006e30e83ab003637ec39f83e90e6210bc1ad82811c120d2c1da839109261b0c6e48d9b085a371a00fc0510046020403c84a31b82330400f82c502e22fea03cc081004600ec000805100f201fa040c02300a2025c2518080812f0004011803b00a201fc042c15102de37ec39f8017085e0d6c023884d1a420e1c68e407f9b6616ac1338daa80a3008c000801900a2128c15782811c120eac00d80a1066e294428e856b07250146028807980f216ac1f180d70f1a078c6574079999634940f481e308aa169c30640518c3a37ec1f4842f0502382409480a08033008c000803b1b6636a42d583e308061e347288079003637ec1718d408003025c01583ef0076008c02882c505da1cec3c688190e5a00046e58d9f003236b2000c09707de0144176872d058a20643c6873b005600ec01180011b5237046cd801994be30ec006c24103b100061f7809700a20b1440c803b004601fc48e835b016205c42c6860b07de02c40b8891d06b60b1440c858f0cfe1cc420684510f1a00ac042836b076211a424780190db60bf404c800112c6050c1778241001902c66d580d71a39025e1f7803b012e01441f7803b004602c46cd82db048a346a058c3f500ff0fbc162878d015e035c05b8d251a320b7408882c510361294691807f05b502be6d88d970137086c24240798dae2aa201dc023007601e404d813507d2004c05782ed0e5a031468d8dc10f72366a04dc079026a004c011809b015f05bc1f482c5021e1e3405789a51536120c6eb82031ba502be66381b31955) (ReplayFast.packedGroup 6 0x1e4438a84930fba38846fa820504720a14359803d060203c440e80aa802f00fc00b4021827e011400085bf0042007c0488d7a804300840378cb6804316fc6bd805d0fd639440108d81004e004c67088d3004500860098ce1026a00d41bc401f8002007c010402d80ea1cc448e848f075e0daa00fc01f1b4e00b42df8da9006e00ea016ccbd003e00046bb805d0022339c005810a803f010465e800b000235dc00f8011005a012a020c03b003f01040008073008e012400f8d771b2e004400582b519cd007e00f822700b1012665e804780fe39141e88dfb085e1d146d940418b7e36a201dc00d1a8100b6673802d1a82003465e403988a2063a017cb7f100e0e6421780868057057c0224029811a35e2013c00d1a7900961ad800f069500660bc85750031001602f80048047029c6bc4021808a35da00fc325063a06a4447401d80d235e200cca810b3d003e7048062801b007c0068a09001e0c54749400f801a03fc010801d0032101444c400d803e006400780291516008c27980cf0a4222641958e9300320074011800f0052007c54584f3019e148444c800d06560b2411b84510db5007e21d801f0047006400e8048803f00ec007801915160eac1e44019803e0064262800f0052003400e815b06ee00bc14e83d4803f003c0148019098a003400e815b005e0d7a00cc00f005208fc006801d01fe03ac01080190026027401780f8803303fc075802114e60a8c14e800f0002006400f800d008a33840078a8b0756008c0108399005208fc00e815b08a20ce4296852b01f208dc0e2827904fa00945cf81f90b4500960208d788043003c0148a8b047e2124504843b09f2033c08f809d064a3a4a00fc6db04f6016a00cc0ff01d6003c03b823e801f003400e80ff005e0142006c01d01fe001c0068a7301d604740268404801b003c0038001007603fc0068547098a0064731814f042a00446bc8d83064610bc04f4019801a148444c84c50a8e003c00380010076007407f81a105520c540088d7906463a7c2178215046a027c6c1400f800e03fc00c84c3001e0e9c04a400f801e0066003801d01fe03ac02780830ffd003e0038011003a000407f8493099a12ec067843b042a08d46c18019001e015a00cc0070022000421d82351b06133400e803b042a124c10f8019001f01dc44c8285001d006607f8055000e08b40cf811d01920222007c07d00e639b43da820500d5001e00f8007001a151c2628a730546003c504822d033e032c01c8018801b03fc02383af06e2015a003c373001a007400f803b01320aa418b8a1d032203fc01080270a920ca41cc82f505660c541428493000210bc228806d000e1acc74f821500f200ac2378085004901e603c820480db35e46c189b700f635ec6ba8d8501161fa2035cd870d36362201dc01d01fe00ec18484c901b1014623381d4809329cc16480208077110c01d4029847e10445454007800e15ec00e80ff034200a418a82b303820b3c74f403b90921b6c13d80ff007608fc545805b082203ac25f84b70b12033a01dc8490db609ec20c801d01fe0124008803b0e6a2764000819f016a3a54191811d019215a42b585a30aae226440f82f90bfa01446bf404990921b6c13d80ff0092001c0a3819f016a0acc064856902cd01265e6801d10920b440108493011e00046bc8ce11afe09346bb40298552012200ec097003a0c4c18e8225053200a202dc0ff047e01dc36a8e93062e221a00ec01d012e01b407f80011af20eac02d401d8c5a01ac00e8a0901fe150c268820f04ea032a035c01d064a03fc74f40418c0201aa00ec01d014a3acc020406b80d60202020c01d014a0c6a00ec01d08861b6a00ec6db003a089403684f901362a2a00ec6db06da0074112822301fe112402080cf039e047c04c80eb053e1474065809316de079c044401d8db610bc00e405b80b6026e04d81a4803b000404b822b1b06085400e809f9af635fc08a8d84813703fc02b81f11515026607f8a7311321484267854f09e20c8a04bc06d008900ee42486db04f600ec1ea8eaf013501466bd8097196e03fc04c8051088638a41af83d501f21b4c04dc2c906ed026626f8d7a812f36046bd808f1aee136c6bd808f1aee36043f5841d096235e2048c0671a2501c665b80fd09c501be005801300e1003e0078e928007000c0374037800600da046c003043901a600180688117000c21040878006192a042c0030ac50206001848c80ff000c16e407d80060b0a03dc003070501e6001820080e7000c176407199c200b4025406d81fe089c0a68a09029e09fc0cf829f05660832024c0ef009203a2035c06b1b160efc6c6406b87860ef46c7406788aa000c15084eb1cca10bc21b40658016012a031c0030501017600182a080a3110c006404f803e0082025c0030119008e4db8d78801f09ec7544003801e01740fd8002801f000c028800f0022001c2b7804e801f000c01185a708820fa2001c003001e1da400a800f004700043fb8d7e801f0144001800f026a169c000804b1aed003e02883e9026a045a001c0030046003c02ec0011b0a16ac6bf400f801e128c028805d07d1003e1ae80510022003c033800b0ab200b43688086800701441848003136a0142001c065000215a42bb809f0006018c3db835d08aa1c543eb881900d60d7438a87dd1c42)) (q (ReplayFast.packedGroup 4 0x17646e240058b7e000c00083d680070014001801f0002002c0038ce10052000c00f80070002338402e807100021cfc30e80091afd001e0128003003e1604007800d000e023402e80311955001e003808d006e336a007c02d007100360128003003e003400380670056345468f8d0b1a4634643d083d11a490036001801f00ce017400d84e3195d002e00880128007000c00a800101bd000e00180150002003c01a804b0016003465b400f826a35fc6c0842b1ca2029c0134003802a000469e8033001e32dc02e80031ca2029c030400f800200cc005801d026a35fc1e98d80800b00140008d7d0032019c68e4005801e008c010805f000a000401d801f00de32dc00b8d79005e001c69e403b800235fc01d803d011a018201ec0010c3a1cfc004c0091b0100ee0008027996e03f4032402580420004021402380023384009c013003e0004048400f801e005400f80110046348466b82911a4a120468c861d195e006c0324023802a019c00f4019802a007a007c0150022007c00c802308aa0094672800f041100960c68044804701140c68d148033005400f80110ba6006466b83c30046009419f4023808a05ec0a58191073210240de8413195e0da419c805306450066022817b029a052410a8015003e052c22a8b090812104c00c835b0672) (ReplayFast.packedGroup 1 0x16fc001800719820174002801f0b7e000c0008d7b07020a9a003c5bf000600046bd801119d6370c002801f011a36d439f861d06b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28069 : (runProg 6 (evenMask 217) (s28069,get4 s28069 0) p28069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h74 h75 h85 h98 h114 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s28069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1275 u9 9),Z5157,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2048 48),(R Z6278 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2837⟩,⟨⟨Z336,Z3884,Z336,Z336⟩,⟨(R u96 Z1457 96),Z5337,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6574,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3066⟩,⟨⟨Z706,Z4633,Z706,Z706⟩,⟨(R u96 Z1606 96),Z5537,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z7152,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u123 Z3254 123)⟩,⟨⟨Z1028,Z4921,Z1028,Z1028⟩,⟨Z1894,Z5792,Z1894,Z1894⟩,⟨Z2628,(R (R Z7574 u21 21) u85 85),Z2628,Z2628⟩,Z3460⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3764,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1335,Z5204,Z1335,Z1335⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6401 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨(R u74 Z497 74),Z4041,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1505,Z5394,Z1505,Z1505⟩,⟨Z2310,(R Z6680 u118 118),Z2310,Z2310⟩,Z3121⟩,⟨⟨(R Z773 u75 75),Z4733,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1650 96),Z5579,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3322⟩,⟨⟨Z1138,Z5001,Z1138,Z1138⟩,⟨(R Z1946 u34 34),Z5864,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2677 u114 114),(R (R Z7639 u21 21) u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3506⟩⟩,⟨⟨⟨Z262,Z3825,Z262,Z262⟩,⟨Z1371,Z5253,Z1371,Z1371⟩,⟨(R u98 Z2170 98),(R (R Z6459 u21 21) u85 85),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4247,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5435,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R (R Z6975 u21 21) u85 85),Z2335,Z2335⟩,Z3154⟩,⟨⟨(R Z906 u50 50),Z4773,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5683,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2467 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3355⟩,⟨⟨Z1192,Z5067,Z1192,Z1192⟩,⟨Z1995,(R (R Z6056 u21 21) u85 85),Z1995,Z1995⟩,⟨Z2738,(R (R Z7667 u21 21) u85 85),Z2738,Z2738⟩,Z3589⟩⟩,⟨⟨⟨Z303,Z3863,Z303,Z303⟩,⟨(R u32 Z1418 32),Z5286,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,(R (R Z6477 u21 21) u85 85),Z2226,Z2226⟩,(R u123 Z3031 123)⟩,⟨⟨(R Z640 u9 9),Z4389,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5469,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u67 Z970 67),Z4848,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u98 Z1845 98),Z5741,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2487 112),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3427⟩,⟨⟨(R u32 Z1218 32),Z5116,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,Z6146,Z2020,Z2020⟩,⟨(R Z2813 u51 51),Z7701,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3716,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1281,Z5173,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z6300,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2841⟩,⟨⟨(R Z350 u69 69),Z3981,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1473,Z5359,Z1473,Z1473⟩,⟨(R u112 Z2280 112),Z6598,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3077 u59 59)⟩,⟨⟨Z735,Z4647,Z735,Z735⟩,⟨(R u32 Z1628 32),Z5547,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R Z7163 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z1038 u68 68),Z4929,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1900,Z5815,Z1900,Z1900⟩,⟨Z2648,Z7587,Z2648,Z2648⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3771,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨(R (R Z2133 u73 73) u97 97),Z6424,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u123 (R u113 Z2930 113) 123)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4067,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1514 u85 85),Z5413,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2314,Z6887,Z2314,Z2314⟩,Z3132⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4742,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5597,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R Z7363 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3326⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5053,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u98 Z1955 98),Z5869,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u49 Z2682 49),(R (R Z7653 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3540⟩⟩,⟨⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R Z1382 u59 59),Z5260,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R Z6463 u21 21) u85 85),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z2984⟩,⟨⟨(R u74 Z607 74),Z4305,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1546 96),Z5439,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,(R (R Z6979 u21 21) u85 85),Z2339,Z2339⟩,Z3158⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4800,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1787 u3 3),Z5702,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2474 112),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3375⟩,⟨⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2002,Z6086,Z2002,Z2002⟩,⟨Z2754,(R (R Z7672 u21 21) u85 85),Z2754,Z2754⟩,Z3614⟩⟩,⟨⟨⟨Z310,Z3869,Z310,Z310⟩,⟨(R u32 Z1426 32),Z5303,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R (R Z6482 u21 21) u85 85),Z2242,Z2242⟩,(R u123 Z3041 123)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4407,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5483,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R Z3210 u118 118)⟩,⟨⟨Z989,Z4868,Z989,Z989⟩,⟨(R u98 Z1858 98),Z5746,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2512 113),Z7539,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z6160,Z2026,Z2026⟩,⟨Z2818,(R Z7726 u118 118),Z2818,Z2818⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3739,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5185,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6340,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2866⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,⟨Z1482,Z5368,Z1482,Z1482⟩,⟨(R u112 Z2287 112),Z6632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u123 Z3086 123)⟩,⟨⟨Z739,Z4703,Z739,Z739⟩,⟨(R u32 Z1642 32),Z5562,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z7319 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1095,Z4937,Z1095,Z1095⟩,⟨(R (R Z1919 u69 69) u97 97),Z5833,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2659,(R Z7613 u118 118),Z2659,Z2659⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u74 Z1350 74),Z5223,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2139,Z6440,Z2139,Z2139⟩,(R u113 Z2937 113)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4147,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1518 u85 85),Z5418,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2319,(R (R Z6934 u21 21) u85 85),Z2319,Z2319⟩,Z3141⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4750,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5628,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R Z7370 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3333⟩,⟨⟨Z1154,Z5059,Z1154,Z1154⟩,⟨(R u98 Z1968 98),(R (R Z5906 u21 21) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2693 49),(R (R Z7657 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3559⟩⟩,⟨⟨⟨Z289,Z3847,Z289,Z289⟩,⟨(R u123 Z1390 123),Z5264,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z6468 u21 21) u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,(R Z2993 u114 114)⟩,⟨⟨Z621,Z4335,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z7016,Z2343,Z2343⟩,Z3167⟩,⟨⟨Z936,Z4807,Z936,Z936⟩,⟨Z1796,Z5712,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z7463 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3388⟩,⟨⟨Z1201,Z5089,Z1201,Z1201⟩,⟨Z2009,(R (R Z6121 u21 21) u85 85),Z2009,Z2009⟩,⟨(R Z2759 u50 50),(R (R Z7677 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3618⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3874,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1440 96),Z5309,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u123 Z3045 123)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4535,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5501,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R Z3233 u59 59)⟩,⟨⟨Z993,Z4903,Z993,Z993⟩,⟨Z1879,Z5751,Z1879,Z1879⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z7560 u118 118),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3446⟩,⟨⟨(R u96 Z1241 96),Z5141,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2030,Z2030⟩,⟨Z2827,Z7800,Z2827,Z2827⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3760,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1312,Z5194,Z1312,Z1312⟩,⟨Z2083,(R (R Z6356 u21 21) u85 85),Z2083,Z2083⟩,(R Z2888 u118 118)⟩,⟨⟨(R Z401 u68 68),Z4017,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1498,Z5376,Z1498,Z1498⟩,⟨Z2304,Z6660,Z2304,Z2304⟩,Z3105⟩,⟨⟨Z748,Z4717,Z748,Z748⟩,⟨(R u96 Z1646 96),Z5573,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3317⟩,⟨⟨Z1114,Z4957,Z1114,Z1114⟩,⟨Z1924,Z5849,Z1924,Z1924⟩,⟨Z2673,(R (R Z7635 u21 21) u85 85),Z2673,Z2673⟩,Z3500⟩⟩,⟨⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z6451 u21 21) u85 85),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z2959⟩,⟨⟨Z531,Z4213,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5431,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,Z6964,Z2329,Z2329⟩,Z3150⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4762,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1749 98),Z5668,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2461 48),(R (R Z7391 u75 75) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3341⟩,⟨⟨(R Z1172 u21 21),Z5063,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1984,Z6044,Z1984,Z1984⟩,⟨(R u113 Z2724 113),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3859,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u123 Z1401 123),Z5269,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2214 u59 59),(R (R Z6472 u21 21) u85 85),(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R Z2998 u114 114)⟩,⟨⟨Z632,Z4373,Z632,Z632⟩,⟨(R u96 Z1560 96),Z5462,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2347,(R Z7067 u75 75),Z2347,Z2347⟩,Z3182⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4811,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1812 u97 97),Z5727,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3397⟩,⟨⟨(R u32 Z1210 32),Z5100,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,Z6128,Z2016,Z2016⟩,⟨Z2796,(R (R Z7682 u21 21) u85 85),Z2796,Z2796⟩,Z3644⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3880,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1450 96),Z5332,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6512,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u123 Z3049 123)⟩,⟨⟨(R Z694 u10 10),Z4565,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1602 96),Z5508,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z7123 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u123 Z3248 123)⟩,⟨⟨Z1017,Z4907,Z1017,Z1017⟩,⟨Z1887,Z5784,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z7570 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3454⟩,⟨⟨(R u96 Z1247 96),Z5145,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6270 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2833,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5160,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),(R Z6282 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2838⟩,⟨⟨(R u67 Z344 67),Z3885,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1458 96),Z5338,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6580,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3067⟩,⟨⟨(R u74 Z714 74),Z4635,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1607 96),Z5540,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z7153 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u123 Z3256 123)⟩,⟨⟨Z1030,Z4922,Z1030,Z1030⟩,⟨Z1896,Z5794,Z1896,Z1896⟩,⟨Z2645,(R (R Z7575 u21 21) u85 85),Z2645,Z2645⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3765,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u74 Z1336 74),Z5207,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6402 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u74 Z498 74),Z4043,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1508,Z5404,Z1508,Z1508⟩,⟨Z2311,(R Z6686 u118 118),Z2311,Z2311⟩,(R Z3126 u57 57)⟩,⟨⟨Z774,Z4735,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5581,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3323⟩,⟨⟨(R Z1142 u85 85),Z5007,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1950 u34 34),Z5865,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2678 u114 114),(R (R Z7640 u21 21) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,⟨Z1372,Z5257,Z1372,Z1372⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R Z6460 u21 21) u85 85),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z565,Z4249,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5436,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R (R Z6976 u21 21) u85 85),Z2336,Z2336⟩,Z3155⟩,⟨⟨(R Z907 u50 50),Z4774,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5686,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3357⟩,⟨⟨Z1193,Z5068,Z1193,Z1193⟩,⟨Z1996,Z6066,Z1996,Z1996⟩,⟨Z2748,(R (R (R Z7668 u21 21) u85 85) u118 118),Z2748,Z2748⟩,Z3591⟩⟩,⟨⟨⟨Z304,Z3864,Z304,Z304⟩,⟨(R u32 Z1419 32),Z5287,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2229 123),(R (R Z6478 u21 21) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R u123 Z3032 123)⟩,⟨⟨(R Z643 u9 9),Z4391,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5470,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z7100,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z971,Z4854,Z971,Z971⟩,⟨(R u98 Z1846 98),Z5743,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2501 49),(R (R Z7508 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3428⟩,⟨⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z6150 u118 118),Z2021,Z2021⟩,⟨Z2815,Z7705,Z2815,Z2815⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1287,Z5178,Z1287,Z1287⟩,⟨(R u112 Z2065 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2853⟩,⟨⟨(R u4 Z354 4),Z3985,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1476,Z5360,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6602,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3078⟩,⟨⟨Z736,Z4671,Z736,Z736⟩,⟨(R u32 Z1629 32),Z5548,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z1039 u68 68),Z4932,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1905,Z5816,Z1905,Z1905⟩,⟨(R (R Z2650 u50 50) u51 51),Z7597,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3773,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u74 Z1343 74),Z5213,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6426,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u123 (R u113 Z2933 113) 123)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4113,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1515,Z5414,Z1515,Z1515⟩,⟨Z2315,(R (R Z6889 u21 21) u85 85),Z2315,Z2315⟩,Z3133⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4746,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5603,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R Z7364 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3327⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5056,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u98 Z1957 98),Z5870,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2686 49),(R (R Z7654 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3542⟩⟩,⟨⟨⟨Z270,Z3831,Z270,Z270⟩,⟨(R Z1383 u59 59),Z5261,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u74 Z2178 74),(R (R Z6464 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z2985⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4315,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1547 96),Z5440,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R (R Z6981 u21 21) u85 85),Z2340,Z2340⟩,Z3163⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4802,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5704,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3378⟩,⟨⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,Z6092,Z2004,Z2004⟩,⟨(R Z2755 u50 50),(R (R (R Z7673 u21 21) u85 85) u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3615⟩⟩,⟨⟨⟨Z320,Z3870,Z320,Z320⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u123 Z3042 123)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4415,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5484,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3211⟩,⟨⟨Z990,Z4870,Z990,Z990⟩,⟨(R Z1869 u68 68),Z5747,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2515 113),Z7548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3437⟩,⟨⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z6166,Z2027,Z2027⟩,⟨Z2821,Z7769,Z2821,Z2821⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3756,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5186,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),Z6350,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2872⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,⟨Z1485,Z5369,Z1485,Z1485⟩,⟨Z2295,Z6638,Z2295,Z2295⟩,(R u123 Z3087 123)⟩,⟨⟨Z740,Z4707,Z740,Z740⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1107,Z4938,Z1107,Z1107⟩,⟨(R (R Z1920 u69 69) u97 97),Z5834,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2660,Z7614,Z2660,Z2660⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3799,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u74 Z1352 74),Z5224,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2142,Z6446,Z2142,Z2142⟩,(R u113 Z2939 113)⟩,⟨⟨Z518,Z4197,Z518,Z518⟩,⟨Z1519,Z5423,Z1519,Z1519⟩,⟨Z2326,(R (R Z6947 u21 21) u85 85),Z2326,Z2326⟩,Z3145⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4751,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),(R Z7379 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3335⟩,⟨⟨Z1167,Z5060,Z1167,Z1167⟩,⟨(R Z1974 u118 118),Z5951,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2698 49),(R (R Z7659 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3560⟩⟩,⟨⟨⟨Z293,Z3848,Z293,Z293⟩,⟨(R u123 Z1395 123),Z5265,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2189,(R (R Z6469 u21 21) u85 85),Z2189,Z2189⟩,(R Z2994 u114 114)⟩,⟨⟨Z622,Z4337,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5454,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,(R Z7017 u118 118),Z2344,Z2344⟩,Z3176⟩,⟨⟨Z941,Z4808,Z941,Z941⟩,⟨(R u67 Z1798 67),Z5713,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2479 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3393⟩,⟨⟨(R u32 Z1203 32),Z5091,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R (R Z6122 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2787,(R (R (R Z7678 u21 21) u85 85) u118 118),Z2787,Z2787⟩,Z3619⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3875,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1444 96),Z5312,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u123 Z3046 123)⟩,⟨⟨Z671,Z4547,Z671,Z671⟩,⟨(R u96 Z1599 96),Z5503,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u4 Z999 4),Z4904,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1881,Z5764,Z1881,Z1881⟩,⟨(R u113 Z2604 113),Z7563,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3447⟩,⟨⟨(R u96 Z1242 96),Z5142,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,Z7802,Z2828,Z2828⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3761,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1316,Z5197,Z1316,Z1316⟩,⟨Z2084,Z6360,Z2084,Z2084⟩,(R Z2890 u118 118)⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,⟨Z1499,Z5381,Z1499,Z1499⟩,⟨Z2305,Z6670,Z2305,Z2305⟩,Z3108⟩,⟨⟨Z749,Z4719,Z749,Z749⟩,⟨(R u96 Z1647 96),Z5574,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3319⟩,⟨⟨(R Z1119 u21 21),Z4961,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1927,Z5857,Z1927,Z1927⟩,⟨Z2674,(R (R Z7636 u21 21) u85 85),Z2674,Z2674⟩,Z3501⟩⟩,⟨⟨⟨Z251,Z3820,Z251,Z251⟩,⟨Z1362,Z5242,Z1362,Z1362⟩,⟨(R u98 Z2164 98),(R (R Z6452 u21 21) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z2962⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4221,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5432,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R (R Z6971 u21 21) u85 85),Z2330,Z2330⟩,Z3151⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4763,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5669,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3351⟩,⟨⟨Z1173,Z5064,Z1173,Z1173⟩,⟨Z1989,(R (R Z6053 u21 21) u85 85),Z1989,Z1989⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7663 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3860,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u123 Z1404 123),Z5272,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2217,(R (R (R Z6473 u21 21) u85 85) u118 118),Z2217,Z2217⟩,(R u123 Z3026 123)⟩,⟨⟨Z633,Z4375,Z633,Z633⟩,⟨(R u96 Z1561 96),Z5463,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,(R (R Z7070 u21 21) u85 85),Z2348,Z2348⟩,Z3184⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4814,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3399⟩,⟨⟨(R u32 Z1212 32),Z5103,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2017,Z6134,Z2017,Z2017⟩,⟨Z2797,(R (R Z7684 u21 21) u85 85),Z2797,Z2797⟩,Z3645⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3881,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1451 96),Z5334,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6518,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u123 Z3050 123)⟩,⟨⟨Z695,Z4573,Z695,Z695⟩,⟨(R u96 Z1603 96),Z5516,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z7124,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u123 Z3249 123)⟩,⟨⟨Z1019,Z4910,Z1019,Z1019⟩,⟨Z1891,Z5785,Z1891,Z1891⟩,⟨(R u113 Z2614 113),(R (R Z7571 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3455⟩,⟨⟨Z1250,Z5146,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z6272 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2834,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5164,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6284 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2839⟩,⟨⟨(R u67 Z345 67),Z3886,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1466,Z5339,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6586,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3073 u59 59)⟩,⟨⟨Z721,Z4641,Z721,Z721⟩,⟨(R u96 Z1608 96),Z5541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z7154,Z2401,Z2401⟩,Z3261⟩,⟨⟨(R Z1036 u68 68),Z4923,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1897,Z5801,Z1897,Z1897⟩,⟨Z2646,(R (R Z7577 u21 21) u85 85),Z2646,Z2646⟩,Z3463⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3767,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u74 Z1339 74),Z5208,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2110,(R (R Z6404 u21 21) u85 85),Z2110,Z2110⟩,(R u113 Z2927 113)⟩,⟨⟨(R u74 Z501 74),Z4047,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1511,Z5408,Z1511,Z1511⟩,⟨Z2312,Z6698,Z2312,Z2312⟩,(R Z3127 u57 57)⟩,⟨⟨(R Z775 u75 75),Z4736,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1652 96),Z5582,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3324⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5015,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 Z1951 98),Z5866,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2680 u114 114),(R (R Z7642 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3533⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨(R u74 Z2172 74),(R (R Z6461 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z2978⟩,⟨⟨(R u4 Z573 4),Z4259,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u32 Z1534 32),Z5437,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,(R (R (R Z6977 u21 21) u85 85) u118 118),Z2337,Z2337⟩,Z3156⟩,⟨⟨(R Z908 u50 50),Z4775,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3372⟩,⟨⟨(R Z1195 u85 85),Z5069,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1998,Z6074,Z1998,Z1998⟩,⟨Z2749,(R (R Z7669 u21 21) u85 85),Z2749,Z2749⟩,Z3594⟩⟩,⟨⟨⟨Z308,Z3866,Z308,Z308⟩,⟨(R u32 Z1420 32),Z5293,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2232 123),(R (R Z6479 u21 21) u85 85),(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u123 Z3035 123)⟩,⟨⟨(R Z644 u9 9),Z4399,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z5473,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R (R Z7107 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3207⟩,⟨⟨(R u67 Z979 67),Z4860,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u98 Z1847 98),Z5744,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7509 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3430⟩,⟨⟨(R u32 Z1221 32),Z5127,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z6154,Z2024,Z2024⟩,⟨Z2816,Z7708,Z2816,Z2816⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5183,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2864⟩,⟨⟨(R u4 Z366 4),Z3987,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1478,Z5362,Z1478,Z1478⟩,⟨(R u112 Z2285 112),Z6604,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u123 Z3080 123)⟩,⟨⟨Z737,Z4691,Z737,Z737⟩,⟨(R u32 Z1631 32),Z5550,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),(R Z7298 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z1040 u68 68),Z4933,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨(R (R Z2651 u50 50) u51 51),Z7601,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1347 74),Z5214,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6434,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u123 (R u113 Z2934 113) 123)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4115,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5416,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2316,Z6890,Z2316,Z2316⟩,Z3134⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4747,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5623,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R Z7365 u75 75) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3328⟩,⟨⟨(R Z1147 u118 118),Z5057,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3553⟩⟩,⟨⟨⟨Z287,Z3832,Z287,Z287⟩,⟨(R Z1385 u59 59),Z5262,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u98 Z2179 98),(R (R Z6465 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z2988⟩,⟨⟨Z618,Z4327,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5441,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z7001,Z2341,Z2341⟩,Z3165⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4803,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5706,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3384⟩,⟨⟨Z1199,Z5077,Z1199,Z1199⟩,⟨Z2006,(R Z6108 u75 75),Z2006,Z2006⟩,⟨(R Z2756 u50 50),(R (R Z7674 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3616⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3872,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u123 Z3043 123)⟩,⟨⟨(R Z668 u69 69),Z4419,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5499,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3226⟩,⟨⟨Z991,Z4875,Z991,Z991⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7551,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3439⟩,⟨⟨(R u96 Z1236 96),Z5139,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R Z6236 u75 75),Z2028,Z2028⟩,⟨Z2822,Z7797,Z2822,Z2822⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3758,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2873⟩,⟨⟨Z383,Z4001,Z383,Z383⟩,⟨(R Z1487 u21 21),Z5370,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2301,Z6644,Z2301,Z2301⟩,Z3092⟩,⟨⟨Z741,Z4713,Z741,Z741⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1108,Z4952,Z1108,Z1108⟩,⟨(R (R Z1922 u69 69) u97 97),Z5836,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2671,Z7619,Z2671,Z2671⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3800,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1353 74),Z5225,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6449 u21 21) u85 85),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z2946⟩,⟨⟨Z519,Z4205,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5427,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,Z6952,Z2327,Z2327⟩,Z3146⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4757,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5649,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2458 48),(R Z7382 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3337⟩,⟨⟨(R Z1169 u21 21),Z5061,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u113 Z2718 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3854,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1397,Z5266,Z1397,Z1397⟩,⟨Z2204,(R (R Z6470 u21 21) u85 85),Z2204,Z2204⟩,(R Z2996 u114 114)⟩,⟨⟨Z627,Z4355,Z627,Z627⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z7018,Z2345,Z2345⟩,Z3180⟩,⟨⟨(R Z958 u51 51),Z4809,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u67 Z1800 67),Z5720,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2480 112),Z7497,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3394⟩,⟨⟨(R u32 Z1206 32),Z5094,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,(R (R Z6123 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2789,(R (R (R Z7679 u21 21) u85 85) u118 118),Z2789,Z2789⟩,Z3620⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3878,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5314,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6498,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u123 Z3047 123)⟩,⟨⟨Z680,Z4553,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5505,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3235⟩,⟨⟨(R u4 Z1005 4),Z4905,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1885,Z5765,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z7567 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3451⟩,⟨⟨(R u96 Z1244 96),Z5143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2830,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3762,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1330 u10 10),Z5198,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2105 u9 9),Z6378,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z2891⟩,⟨⟨(R Z404 u68 68),Z4033,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1502,Z5389,Z1502,Z1502⟩,⟨Z2306,(R Z6674 u118 118),Z2306,Z2306⟩,Z3109⟩,⟨⟨Z764,Z4721,Z764,Z764⟩,⟨(R u96 Z1648 96),Z5576,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3320⟩,⟨⟨Z1121,Z4971,Z1121,Z1121⟩,⟨Z1932,Z5859,Z1932,Z1932⟩,⟨(R Z2675 u114 114),(R (R Z7637 u21 21) u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3503⟩⟩,⟨⟨⟨Z258,Z3821,Z258,Z258⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨(R u98 Z2167 98),(R (R Z6457 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z2965⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4237,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5433,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,(R (R Z6973 u21 21) u85 85),Z2332,Z2332⟩,Z3152⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4768,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5671,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2463 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3352⟩,⟨⟨Z1180,Z5065,Z1180,Z1180⟩,⟨Z1990,(R (R Z6054 u21 21) u85 85),Z1990,Z1990⟩,⟨Z2736,(R (R Z7664 u21 21) u85 85),Z2736,Z2736⟩,Z3577⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3861,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1407 u75 75),Z5280,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u123 Z2218 123),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u123 Z3028 123)⟩,⟨⟨Z634,Z4383,Z634,Z634⟩,⟨Z1572,Z5467,Z1572,Z1572⟩,⟨(R u48 Z2349 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3194⟩,⟨⟨Z967,Z4816,Z967,Z967⟩,⟨(R u4 Z1828 4),Z5733,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2484 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3422⟩,⟨⟨(R u32 Z1215 32),Z5104,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨Z2807,(R (R Z7686 u21 21) u85 85),Z2807,Z2807⟩,Z3647⟩⟩,⟨⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u96 Z1452 96),Z5335,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6524,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u123 Z3051 123)⟩,⟨⟨(R Z697 u10 10),Z4607,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1604 96),Z5524,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z7127,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u123 Z3250 123)⟩,⟨⟨Z1022,Z4912,Z1022,Z1022⟩,⟨Z1892,Z5787,Z1892,Z1892⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z7572 u21 21) u85 85),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3456⟩,⟨⟨Z1254,Z5147,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R Z6274 u75 75) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2835,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5167,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6290 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2840⟩,⟨⟨Z346,Z3973,Z346,Z346⟩,⟨Z1472,Z5353,Z1472,Z1472⟩,⟨(R u112 Z2279 112),Z6592,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3075 u59 59)⟩,⟨⟨Z724,Z4643,Z724,Z724⟩,⟨Z1624,Z5543,Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R Z7158 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3264⟩,⟨⟨Z1037,Z4926,Z1037,Z1037⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨Z2647,(R Z7583 u118 118),Z2647,Z2647⟩,Z3464⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3769,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u74 Z1341 74),Z5209,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6414,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u74 Z504 74),Z4053,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1513 u85 85),Z5412,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2313,Z6706,Z2313,Z2313⟩,(R Z3130 u57 57)⟩,⟨⟨Z777,Z4737,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5586,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7345 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3325⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5028,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1954,Z5867,Z1954,Z1954⟩,⟨Z2681,(R (R Z7652 u21 21) u85 85),Z2681,Z2681⟩,Z3536⟩⟩,⟨⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1377,Z5259,Z1377,Z1377⟩,⟨(R u98 Z2176 98),(R (R Z6462 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z2979⟩,⟨⟨(R Z588 u10 10),Z4299,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1535 32),Z5438,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R (R Z6978 u21 21) u85 85),Z2338,Z2338⟩,Z3157⟩,⟨⟨Z920,Z4779,Z920,Z920⟩,⟨Z1770,Z5697,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3373⟩,⟨⟨(R Z1196 u85 85),Z5070,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1999,(R Z6084 u118 118),Z1999,Z1999⟩,⟨Z2750,(R (R Z7670 u21 21) u85 85),Z2750,Z2750⟩,Z3613⟩⟩,⟨⟨⟨Z309,Z3868,Z309,Z309⟩,⟨(R u32 Z1425 32),Z5298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2237 u75 75),(R (R Z6480 u21 21) u85 85),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u123 Z3037 123)⟩,⟨⟨Z654,Z4405,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5480,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z984 u81 81),Z4862,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1856 98),Z5745,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2511 113),(R (R Z7511 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3433⟩,⟨⟨(R u96 Z1229 96),Z5133,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z6156,Z2025,Z2025⟩,⟨Z2817,Z7717,Z2817,Z2817⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5184,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6315,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2865⟩,⟨⟨(R u4 Z372 4),Z3989,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1479,Z5363,Z1479,Z1479⟩,⟨(R u112 Z2286 112),Z6620,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u123 Z3081 123)⟩,⟨⟨Z738,Z4693,Z738,Z738⟩,⟨(R u32 Z1636 32),Z5557,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z1041 u68 68),Z4936,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1918 u97 97),Z5832,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7608,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3793,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1349 74),Z5217,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,(R u113 Z2936 113)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4123,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1517 u85 85),Z5417,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2318,(R (R (R Z6920 u21 21) u75 75) u85 85),Z2318,Z2318⟩,Z3139⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4749,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5624,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2453,(R Z7366 u75 75),Z2453,Z2453⟩,Z3331⟩,⟨⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R u98 Z1963 98),Z5872,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2692 49),(R (R Z7656 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3555⟩⟩,⟨⟨⟨Z288,Z3842,Z288,Z288⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z6466 u21 21) u85 85),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z2991⟩,⟨⟨Z620,Z4329,Z620,Z620⟩,⟨(R u96 Z1549 96),Z5442,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z7009,Z2342,Z2342⟩,Z3166⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4805,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5707,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3385⟩,⟨⟨(R Z1200 u85 85),Z5083,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2007,Z6116,Z2007,Z2007⟩,⟨(R Z2757 u50 50),(R (R Z7675 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3617⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3873,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u123 Z3044 123)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4507,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5500,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R Z3232 u59 59)⟩,⟨⟨(R u4 Z992 4),Z4900,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1873,Z5749,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z7557 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3445⟩,⟨⟨(R u96 Z1238 96),Z5140,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,(R Z6244 u75 75),Z2029,Z2029⟩,⟨Z2823,(R Z7798 u118 118),Z2823,Z2823⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u75 75),Z3759,(R (R (R u67 Z139 67) u68 68) u75 75),(R (R (R u67 Z139 67) u68 68) u75 75)⟩,⟨Z1309,Z5193,Z1309,Z1309⟩,⟨(R u112 Z2076 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2887 u118 118)⟩,⟨⟨(R Z400 u68 68),Z4009,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R Z1490 u21 21),Z5374,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2302,(R Z6656 u118 118),Z2302,Z2302⟩,Z3104⟩,⟨⟨Z743,Z4715,Z743,Z743⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1112,Z4953,Z1112,Z1112⟩,⟨(R (R Z1923 u69 69) u97 97),Z5837,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2672,(R (R Z7634 u21 21) u85 85),Z2672,Z2672⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3810,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R Z2159 u10 10),(R (R Z6450 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2958⟩,⟨⟨Z522,Z4211,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5429,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,(R (R Z6959 u21 21) u85 85),Z2328,Z2328⟩,Z3147⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4760,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2459 48),(R Z7387 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3339⟩,⟨⟨(R Z1170 u21 21),Z5062,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1978,Z6032,Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R (R Z7661 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3858,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u123 Z1399 123),Z5267,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R Z2212 u59 59),(R (R Z6471 u21 21) u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R Z2997 u114 114)⟩,⟨⟨Z628,Z4363,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5460,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2346,Z2346⟩,Z3181⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4810,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u67 Z1809 67),Z5721,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2481 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3395⟩,⟨⟨(R u32 Z1209 32),Z5097,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2015,(R (R Z6124 u21 21) u85 85),Z2015,Z2015⟩,⟨Z2795,(R (R (R Z7681 u21 21) u85 85) u118 118),Z2795,Z2795⟩,Z3642⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3879,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1446 96),Z5330,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6508,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u123 Z3048 123)⟩,⟨⟨(R Z692 u10 10),Z4557,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1601 96),Z5507,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z7122,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R Z3236 u59 59)⟩,⟨⟨Z1016,Z4906,Z1016,Z1016⟩,⟨Z1886,Z5775,Z1886,Z1886⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7569 u21 21) u85 85),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3452⟩,⟨⟨(R u96 Z1245 96),Z5144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6264 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2831,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3763,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1333 u10 10),Z5203,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6392,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z2892 u118 118)⟩,⟨⟨(R Z405 u68 68),Z4035,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1504,Z5393,Z1504,Z1504⟩,⟨Z2308,(R Z6676 u118 118),Z2308,Z2308⟩,Z3115⟩,⟨⟨Z765,Z4731,Z765,Z765⟩,⟨(R u96 Z1649 96),Z5578,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3321⟩,⟨⟨Z1133,Z4974,Z1133,Z1133⟩,⟨Z1934,Z5862,Z1934,Z1934⟩,⟨(R Z2676 u114 114),(R (R (R Z7638 u21 21) u85 85) u118 118),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3505⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1368,Z5250,Z1368,Z1368⟩,⟨Z2168,(R (R Z6458 u21 21) u85 85),Z2168,Z2168⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4239,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5434,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R (R Z6974 u21 21) u85 85),Z2334,Z2334⟩,Z3153⟩,⟨⟨Z883,Z4769,Z883,Z883⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5679,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3353⟩,⟨⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z1993,(R (R Z6055 u21 21) u85 85),Z1993,Z1993⟩,⟨Z2737,(R (R Z7666 u21 21) u85 85),Z2737,Z2737⟩,Z3579⟩⟩,⟨⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R u32 Z1414 32),Z5284,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2223 123),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u123 Z3029 123)⟩,⟨⟨Z638,Z4387,Z638,Z638⟩,⟨(R u32 Z1573 32),Z5468,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z7088,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3203⟩,⟨⟨(R u67 Z968 67),Z4818,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1839 u34 34),Z5738,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2485 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3424⟩,⟨⟨(R u32 Z1216 32),Z5110,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨(R Z2810 u51 51),Z7697,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3649⟩⟩,⟨⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u96 Z1456 96),Z5336,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6572,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3052⟩,⟨⟨(R u74 Z702 74),Z4615,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1605 96),Z5531,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z7145,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3251⟩,⟨⟨Z1024,Z4916,Z1024,Z1024⟩,⟨Z1893,Z5788,Z1893,Z1893⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3458⟩,⟨⟨Z1255,Z5152,Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2836,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28069 ok28069)
