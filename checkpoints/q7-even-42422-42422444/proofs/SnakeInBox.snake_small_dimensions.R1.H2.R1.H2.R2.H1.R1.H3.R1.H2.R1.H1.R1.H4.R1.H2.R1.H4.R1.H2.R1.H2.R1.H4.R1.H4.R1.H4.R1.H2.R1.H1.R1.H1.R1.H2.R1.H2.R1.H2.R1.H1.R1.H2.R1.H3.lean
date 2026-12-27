import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30370 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9297870667660967264284) (lf 2113540) (lf 2113540)) (node (lf 11879702673) (lf 1157560354231730198) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 909835985775804428) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067049149) (lf 137453047005220) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 13892837519) (lf 7600959365160463040542) (lf 13892837519) (lf 13892837519)) (node (lf 8120639513) (lf 111063962533921) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 909824990793580558) (lf 5973385241) (lf 5973385241)) (node (lf 3293467) (lf 1126008770439725106) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576584) (lf 9372080995515052818484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 7305550239107557474312) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 7305712376390724501526) (lf 8523604047) (lf 8523604047)) (node (lf 3391821) (lf 130855978221650) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 725157614727577612) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 639588119879991308) (lf 13893214411) (lf 13893214411)) (node (lf 139654017433774) (lf 891797395594592282) (lf 139654017433774) (lf 139654017433774)) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 8043600157037493141532) (lf 92919001391241) (lf 92919001391241)) (node (lf 12483739827) (lf 141297579786266) (lf 12483739827) (lf 12483739827)) (node (lf 14832804051) (lf 9076743917160580661260) (lf 14832804051) (lf 14832804051)) (node (lf 1056889) (lf 801732000922091558) (lf 1056889) (lf 1056889))) (node (node (lf 97316511015049) (lf 9150359772062875484200) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916399648923) (lf 13556842529) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278171) (lf 7748524301755060109326) (lf 51133398278171) (lf 51133398278171)) (node (lf 3309861) (lf 1107983372787810354) (lf 3309861) (lf 3309861))) (node (node (lf 120409073901723) (lf 9372026955618059157562) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 74771354386440) (lf 1548465) (lf 1548465)) (node (lf 1056863) (lf 945866982489210902) (lf 1056863) (lf 1056863)) (node (lf 3391835) (lf 137453047185490) (lf 3391835) (lf 3391835))) (node (node (lf 57727649128485) (lf 945844441829752844) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523106831) (lf 693631310845132812) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675405039931916340) (lf 137449289089050) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6862900443329807499280))) (node (node (node (lf 1155085) (lf 8855419025868775440412) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 91268122705958) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 7748308128972945932302) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 1126008769634418726) (lf 3416479) (lf 3416479))) (node (node (lf 14228553880) (lf 6715425585324827770924) (lf 14228553880) (lf 14228553880)) (node (lf 4094074909) (lf 17248927848) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675162) (lf 1126015365093670926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277107) (lf 1108000964973576260) (lf 3277107) (lf 3277107))) (node (node (lf 17044242358287) (lf 9372081008709192351820) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 909824990390927368) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1107967979625021462) (lf 1777873) (lf 1777873)) (lf 3408241)) (node (node (lf 4094009381) (lf 1157509776159227918) (lf 4094009381) (lf 4094009381)) (node (lf 131405532684431) (lf 76972793561100) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654621749430) (lf 891810587452260388) (lf 139654621749430) (lf 139654621749430)) (lf 8043618164838932889616))) (node (node (node (lf 1171471) (lf 7379481342685233922078) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 141299190399026) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 111060204158990) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440913) (lf 1108016361357885478) (lf 3440913) (lf 3440913))) (node (node (lf 100066162573463) (lf 8855337969871575646252) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341807) (lf 630578717038575624) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 945838390623109142) (lf 16980353243) (lf 16980353243)) (node (lf 3195205) (lf 945864780378947654) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627843104910) (lf 17247830049) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874311) (lf 111059802161160) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974445) (lf 909818394529021978) (lf 1974445) (lf 1974445)) (lf 3309943)) (node (node (lf 855780697969049742) (lf 130852689395726) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 7305712370893166362636) (lf 7583965201) (lf 7583965201)) (node (lf 140754200232120) (lf 111063962533924) (lf 140754200232120) (lf 140754200232120)) (lf 6641602569237720039448)))) (node (node (node (node (lf 2483134469) (lf 9150341751067296202780) (lf 2483134469) (lf 2483134469)) (node (lf 11879653521) (lf 801725399423000602) (lf 11879653521) (lf 11879653521)) (node (lf 14631469267) (lf 891789699818504204) (lf 14631469267) (lf 14631469267)) (node (lf 1720445434923302974) (lf 16778068004) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1187857) (lf 7600977379558972555294) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 108862456528966) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 801718806782558222) (lf 14564384981) (lf 14564384981)) (node (lf 3473693) (lf 111062620733490) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 9371846809433940754486) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 675614713312362504) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 891795194289618966) (lf 14967070927) (lf 14967070927)) (node (lf 3457359) (lf 15973564520) (lf 3457359) (lf 3457359))) (node (node (lf 161631833538599) (lf 88520081571852) (lf 161631833538599) (lf 161631833538599)) (node (lf 1679437) (lf 675616912335618060) (lf 1679437) (lf 1679437)) (node (lf 13577380161131920359472) (lf 945866982757646362) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408255))) (node (node (node (lf 92369178460297) (lf 7600896313666168111132) (lf 92369178460297) (lf 92369178460297)) (node (lf 64324987412517) (lf 137449759260698) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254355) (lf 1107962482066784268) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105593) (lf 945847186716393510) (lf 2105593) (lf 2105593))) (node (node (lf 114910844559497) (lf 7822320299542938452008) (lf 114910844559497) (lf 114910844559497)) (node (lf 138001528610995) (lf 15973564449) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439179) (lf 9076689875064563744782) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260711) (lf 130855171833924) (lf 3260711) (lf 3260711))) (node (node (lf 33537051025421) (lf 8855392028460266979400) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 74773770305544) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1107996569074843670) (lf 1056857) (lf 1056857)) (node (lf 3440993) (lf 1108000964973854802) (lf 3440993) (lf 3440993))) (node (node (lf 101716168335497) (lf 141303217225740) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423588720590862) (lf 909811796519632908) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511223) (lf 1126035157108572186) (lf 69827109511223) (lf 69827109511223)) (lf 6420241635954756255760))) (node (node (node (lf 42334217805837) (lf 9372026939125384740892) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 141300801519654) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1125982379744346126) (lf 135804250415315) (lf 135804250415315)) (node (lf 3547567) (lf 111061815427110) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 7600869300864496861228) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 17249026152) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 137448483782670) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 16778068036) (lf 3424567) (lf 3424567))) (node (node (lf 52228882915343) (lf 9150666041026793046100) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167279687) (lf 1125997772504711176) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 84666959036442) (lf 1712289) (lf 1712289)) (lf 3506545)) (node (node (lf 12684992653) (lf 747686058359308302) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297806) (lf 137448349007884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393833) (lf 130853829492772) (lf 66528440393833) (lf 66528440393833)) (lf 9150485859658302554128))) (node (node (node (lf 43433863667727) (lf 8043600158137004769310) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 13557309508) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 78073110495246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 111062620340274) (lf 3211543) (lf 3211543))) (node (node (lf 117659959279767) (lf 9150666019036560490540) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309023) (lf 7305541231908302716936) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 137449020096534) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 1126015368851767366) (lf 3342661) (lf 3342661))) (node (node (lf 270365) (lf 725164211529007112) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 945830696323792904) (lf 57730333745221) (lf 57730333745221)) (node (lf 2072781) (lf 747682208323780634) (lf 2072781) (lf 2072781)) (lf 3424633)) (node (node (lf 1071961176664227982) (lf 141296774578190) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 1071954577244700684) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 108859436351524) (lf 140204578660539) (lf 140204578660539)) (lf 9371864807339775852568)))) (node (node (node (node (lf 13745036271621) (lf 8043555121041219354652) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 891801247240732698) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 111060070498316) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204578824415) (lf 135247850012708) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 26939175854089) (lf 8855419026968287068190) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 141300532674630) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 111060204421134) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 1071972171981144114) (lf 3408159) (lf 3408159))) (node (node (lf 1270064576834273307) (lf 9372062982216054931510) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056817) (lf 1125982379341692936) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 1107967979624628246) (lf 17114587351) (lf 17114587351)) (node (lf 3277139) (lf 15973564532) (lf 3277139) (lf 3277139))) (node (node (lf 12215189671) (lf 801729253753634828) (lf 12215189671) (lf 12215189671)) (node (lf 12249052440094493409292) (lf 7305586270103599759372) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16174948529) (lf 1107996569343279130) (lf 16174948529) (lf 16174948529)) (lf 3539327))) (node (node (node (lf 900812294652559497) (lf 9297996768450533867548) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622771) (lf 10805379108) (lf 12416622771) (lf 12416622771)) (node (lf 52232641470535) (lf 137454926528524) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 1107976775717650470) (lf 3195139) (lf 3195139))) (node (node (lf 7674638256168252833928) (lf 9371864816135868874792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004373065261234) (lf 141303754604662) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245066955) (lf 130855440859150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 115462277578820) (lf 3195179) (lf 3195179))) (node (node (lf 10478164998020239958028) (lf 9150666034429723279432) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 7305658325498614562824) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 945838392905187350) (lf 1827033) (lf 1827033)) (node (lf 3539297) (lf 135255903092840) (lf 3539297) (lf 3539297))) (node (node (lf 828759099802173576) (lf 1107962482066202636) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912858267791) (lf 693631316213841932) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684415537923153974) (lf 111061814788132) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7600833256674315042832))) (node (node (node (lf 10537279629) (lf 7379454321087469649950) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 141303217438758) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 909811796653850638) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 1071972171175837734) (lf 3293449) (lf 3293449))) (node (node (lf 1252047977422454807) (lf 8855247897879028072492) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 17249026286) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 1107963581578510350) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 16778166340) (lf 3375425) (lf 3375425))) (node (node (lf 86441664234464075638292494) (lf 9372026971011221946454) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13826064583) (lf 909835985507368968) (lf 13826064583) (lf 13826064583)) (node (lf 62129453998121) (lf 84669374955546) (lf 62129453998121) (lf 62129453998121)) (lf 3277173)) (node (node (lf 3154436111) (lf 78073983172622) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 909818393589497868) (lf 5436465225) (lf 5436465225)) (node (lf 66528440295481) (lf 108856349327396) (lf 66528440295481) (lf 66528440295481)) (lf 9372026932528314974224))) (node (node (node (lf 1216014783430770703) (lf 7600896314765679738910) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655861) (lf 15972466721) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 7305658328797149446158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408153) (lf 97864320057394) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210760) (lf 7600959373956556062766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 1071933686255026184) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 909818394260586518) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 137452241879110) (lf 3260743) (lf 3260743))) (node (node (lf 1319069) (lf 88519813398536) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 137454926495752) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735759) (lf 891797393312874522) (lf 140203907735759) (lf 140203907735759)) (lf 3539321)) (node (node (lf 3288703017) (lf 141304022548494) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 891789696731480076) (lf 16174948553) (lf 16174948553)) (node (lf 138555311210682) (lf 13556842532) (lf 138555311210682) (lf 138555311210682)) (lf 6346391615862070296604)))) (node (node (node (node (lf 40134926082057) (lf 8043564128240474112028) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806259) (lf 141300801421338) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327403610181) (lf 137452510609420) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445881518900173848766) (lf 7305712385186817523750) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 82209907429036952849072140) (lf 9372026940224896368670) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 115462277578785) (lf 4094124059) (lf 4094124059)) (node (lf 14564270233) (lf 78073110757390) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 1107983372787712050) (lf 3522847) (lf 3522847))) (node (node (lf 14698127515) (lf 8855419042361449857082) (lf 14698127515) (lf 14698127515)) (node (lf 1564849) (lf 7748326140072920563720) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 891795196571336726) (lf 17114587295) (lf 17114587295)) (node (lf 3424597) (lf 16778870900) (lf 3424597) (lf 3424597))) (node (node (lf 31338833174565) (lf 891789696731193356) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432077) (lf 1071939184081682444) (lf 14027432077) (lf 14027432077)) (node (lf 66528305913909) (lf 945840591928442906) (lf 66528305913909) (lf 66528305913909)) (lf 7379400270195359711248))) (node (node (node (lf 1269903) (lf 9371864809538799108124) (lf 1269903) (lf 1269903)) (node (lf 31339772796951) (lf 17247928356) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 6567716508253387145230) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 891803992664358950) (lf 3293443) (lf 3293443))) (node (node (lf 14295670941) (lf 9298275998224501112872) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 141303217799250) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 945833994053369870) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326251) (lf 135253487173700) (lf 3326251) (lf 3326251))) (node (node (lf 12684861581) (lf 9372081006510169096264) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 1071947979906400264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 137449020653590) (lf 1810649) (lf 1810649)) (node (lf 3309929) (lf 16779165812) (lf 3309929) (lf 3309929))) (node (node (lf 483373) (lf 137449759145996) (lf 483373) (lf 483373)) (node (lf 131406606491851) (lf 76970377641996) (lf 131406606491851) (lf 131406606491851)) (node (lf 140204444672183) (lf 91267250044964) (lf 140204444672183) (lf 140204444672183)) (lf 9150359758868735950864))) (node (node (node (lf 13758734477) (lf 7527046288075924013086) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841255) (lf 141304022745126) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164807) (lf 693632415725469710) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293453) (lf 130853024628774) (lf 3293453) (lf 3293453))) (node (node (lf 100615985504407) (lf 8043618180232095678508) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 137455463571574) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 747680004066017302) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 130855441317958) (lf 3506497) (lf 3506497))) (node (node (lf 87421577519247) (lf 9372081028500401651824) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535120453701) (lf 1126008767621152776) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551554600) (lf 137449288531994) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211639)) (node (node (lf 131403519221903) (lf 141300801323022) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 747674511742386188) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 15972466724) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6862891440528599253016))) (node (node (node (lf 96217938927759) (lf 9150422816960100646942) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 16777773089) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 9076545759876487626766) (lf 8120901719) (lf 8120901719)) (node (lf 3522841) (lf 891810589734125618) (lf 3522841) (lf 3522841))) (node (node (lf 14563877015) (lf 8043618184630142189620) (lf 14563877015) (lf 14563877015)) (node (lf 12819292335) (lf 5682236760618164142088) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 747680009300525078) (lf 6376087583) (lf 6376087583)) (node (lf 3424585) (lf 1107994367904088134) (lf 3424585) (lf 3424585))) (node (node (lf 1315079681447624741) (lf 141296371826696) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118760746303624) (lf 639588117464072204) (lf 118760746303624) (lf 118760746303624)) (node (lf 139654084813006) (lf 130852219027482) (lf 139654084813006) (lf 139654084813006)) (lf 3391869)) (node (node (lf 7583703081) (lf 141300801388566) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 130851279503372) (lf 50033618231379) (lf 50033618231379)) (node (lf 1711438235534327868) (lf 16778870820) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 7600770212876601507868))))) (node (node (node (node (node (lf 872488965) (lf 9371657643955939688476) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 137449020071958) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 7748524300655548481548) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153060609606779068) (lf 15972761636) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892968591) (lf 7896107270340352737310) (lf 13892968591) (lf 13892968591)) (node (lf 12416639157) (lf 111063963017286) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 7748434229762512535566) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 945866984368259122) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 8043618185729653817398) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 909805199181332488) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 909824991330451478) (lf 6375989279) (lf 6375989279)) (node (lf 3457357) (lf 115462277857362) (lf 3457357) (lf 3457357))) (node (node (lf 30239724216359) (lf 725162012774154252) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 1071934786035105804) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 1071965573300666394) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 9371765730346996776988) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 130852689494042) (lf 1482805) (lf 1482805)) (node (lf 120960776315090) (lf 1126015364959453196) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056881) (lf 1125997774517977126) (lf 1056881) (lf 1056881))) (node (node (lf 97316510998665) (lf 9150395800859894513704) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001394393267) (lf 13557309544) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905947) (lf 891790798524825614) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326245) (lf 111063962533956) (lf 3326245) (lf 3326245))) (node (node (lf 14698373275) (lf 7600977402648716738632) (lf 14698373275) (lf 14698373275)) (node (lf 1548449) (lf 891787497707962376) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 111060741586966) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 130855977517138) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999397) (lf 1157540562351046668) (lf 57728185999397) (lf 57728185999397)) (node (lf 52232104501263) (lf 6125012663782550487052) (lf 52232104501263) (lf 52232104501263)) (node (lf 1675407238955171892) (lf 130852219420698) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7379409277394614468624))) (node (node (node (lf 24740957921293) (lf 9150566931048665137180) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 111061814788129) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 675618016410648590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 945866983562952742) (lf 3449251) (lf 3449251))) (node (node (lf 14228553884) (lf 6862999537914772619308) (lf 14228553884) (lf 14228553884)) (node (lf 8389107765) (lf 17247928424) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 130851414016014) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309875) (lf 137453047005252) (lf 3309875) (lf 3309875))) (node (node (lf 34636696870935) (lf 9372026966613175435342) (lf 34636696870935) (lf 34636696870935)) (node (lf 47834058006599) (lf 7748434226463977652232) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 137449020751894) (lf 2105561) (lf 2105561)) (lf 3441009)) (node (node (lf 3020201997) (lf 78067741761550) (lf 3020201997) (lf 3020201997)) (node (lf 131406606491791) (lf 130851279241228) (lf 131406606491791) (lf 131406606491791)) (node (lf 136356019486902) (lf 111062620192804) (lf 136356019486902) (lf 136356019486902)) (lf 7527172381168909221904))) (node (node (node (lf 25840603766799) (lf 6862999530218191224862) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 141304022843442) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068439) (lf 945833992576598030) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457297) (lf 137454926741542) (lf 3457297) (lf 3457297))) (node (node (lf 117658348617879) (lf 9150485875051465343020) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341791) (lf 6124949611188743929864) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 82470351699990) (lf 14832853149) (lf 14832853149)) (node (lf 3227973) (lf 1071972173323321414) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627843072142) (lf 17247928353) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57730333745223) (lf 1107996568135319560) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980517069) (lf 7748380193164053757978) (lf 16980517069) (lf 16980517069)) (lf 3342711)) (node (node (lf 1071961176731410598) (lf 78073110470670) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448525) (lf 909824990659362828) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140443) (lf 945864778902454308) (lf 140204713140443) (lf 140204713140443)) (lf 6862963498122637312024)))) (node (node (node (node (lf 4630618117) (lf 6641602571436743295004) (lf 4630618117) (lf 4630618117)) (node (lf 16174686377) (lf 801725404724740122) (lf 16174686377) (lf 16174686377)) (node (lf 14631485651) (lf 9076689873965052117004) (lf 14631485651) (lf 14631485651)) (node (lf 14093889002893308837950) (lf 15972859940) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 9346855575561) (lf 8043699237328807100446) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 141300532576326) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 9076599803072016171022) (lf 14564384969) (lf 14564384969)) (node (lf 3490077) (lf 1107996570953891890) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 9150539923744552026166) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 7305586267904576503816) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 111060741292054) (lf 17114587355) (lf 17114587355)) (node (lf 3162451) (lf 13556940904) (lf 3162451) (lf 3162451))) (node (node (lf 100617059377319) (lf 747674506507853836) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 6124994649384040972300) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161131920359472) (lf 111061010022426) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441023))) (node (node (node (lf 109961364504713) (lf 8043618171436002656284) (lf 109961364504713) (lf 109961364504713)) (node (lf 64325255864357) (lf 10805084196) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 137448349564940) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105585) (lf 91266444984358) (lf 2105585) (lf 2105585))) (node (node (lf 7674566190327676371080) (lf 9150485872852442087464) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001528610971) (lf 17248927946) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139091) (lf 1126008768023805966) (lf 138003542139091) (lf 138003542139091)) (node (lf 3309863) (lf 108859436351556) (lf 3309863) (lf 3309863))) (node (node (lf 10478020867438799962124) (lf 9150539933640156676168) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105529) (lf 130851010805768) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 137452510691350) (lf 1056849) (lf 1056849)) (node (lf 3473761) (lf 137453047283794) (lf 3473761) (lf 3473761))) (node (node (lf 101166882300070) (lf 76973598842892) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912858300615) (lf 7748326142271943819276) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440148023) (lf 801731996492808228) (lf 66528440148023) (lf 66528440148023)) (lf 6641602564839673528336))) (node (node (node (lf 9887652997286160605188) (lf 9372062967922403770396) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 93696104730989123407757334) (lf 945847186716147745) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 693632410356760590) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 1107996570148585510) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 7822230229749414133804) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 17248927860) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 130851414114318) (lf 6241869901) (lf 6241869901)) (node (lf 3522871) (lf 15972859972) (lf 3522871) (lf 3522871))) (node (node (lf 52231030431771) (lf 9372026969911710318676) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167328839) (lf 111059801767944) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 891797393312612378) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539313)) (node (node (lf 103365905588364) (lf 801729253887852558) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125265038) (lf 6567788564747913576460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393817) (lf 97864319909924) (lf 66528440393817) (lf 66528440393817)) (lf 9371846788543219826704))) (node (node (node (lf 1215997190170869775) (lf 9150404802561591132190) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 9076653869361651925158) (lf 13557047364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1107963581577854990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 945853783786160178) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 9372026947921477763116) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 909804099669688328) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 6567788570245471715350) (lf 16980353229) (lf 16980353229)) (node (lf 3162439) (lf 130855172112454) (lf 3162439) (lf 3162439))) (node (node (lf 270361) (lf 1157509775756574728) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 9076743914961557405704) (lf 57729259970569) (lf 57729259970569)) (node (lf 2072749) (lf 1125991176642805786) (lf 2072749) (lf 2072749)) (lf 3449251)) (node (node (lf 3288719401) (lf 1107974028549603342) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 801717707270930444) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 1107994367903711268) (lf 139654890217690) (lf 139654890217690)) (lf 9372026936926361485336)))) (node (node (node (node (lf 22541666230281) (lf 9297933718055750565916) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 891797397272313882) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 130855440842764) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578824383) (lf 16778166308) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 44531361898505) (lf 9150566932148176764958) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 1157560357452955718) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 945833992576860174) (lf 16711885013) (lf 16711885013)) (node (lf 3440927) (lf 1126015367509590066) (lf 3440927) (lf 3440927))) (node (node (lf 1270064576834289691) (lf 9372080996614564446262) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 96718788214909369626001440) (lf 693629111821877256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 137449020358678) (lf 14967038111) (lf 14967038111)) (node (lf 3293523) (lf 135255903780982) (lf 3293523) (lf 3293523))) (node (node (lf 12215238823) (lf 801717708143345676) (lf 12215238823) (lf 12215238823)) (node (lf 14027432139) (lf 909809597496344588) (lf 14027432139) (lf 14027432139)) (node (lf 1153054011731607728) (lf 137452510724122) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 5829873768000938803216))) (node (node (node (lf 1171597) (lf 9371783744745506291740) (lf 1171597) (lf 1171597)) (node (lf 12685058227) (lf 8657895460) (lf 12685058227) (lf 12685058227)) (node (lf 65427317907539) (lf 1107962482066882572) (lf 65427317907539) (lf 65427317907539)) (node (lf 3219847) (lf 137450094100518) (lf 3219847) (lf 3219847))) (node (node (lf 12147990681) (lf 9150539916047970631720) (lf 12147990681) (lf 12147990681)) (node (lf 1126004373065261210) (lf 16778870945) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356819) (lf 111060204814350) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244331) (lf 13556842564) (lf 3244331) (lf 3244331))) (node (node (lf 10537361549) (lf 9372026963314640552008) (lf 10537361549) (lf 10537361549)) (node (lf 9445588753034933305504) (lf 909818393321062408) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 1126015365630541846) (lf 1827025) (lf 1827025)) (node (lf 3178857) (lf 16779165800) (lf 3178857) (lf 3178857))) (node (node (lf 101166882300040) (lf 1107962482805096460) (lf 101166882300040) (lf 101166882300040)) (node (lf 131405666967695) (lf 9076491715581447454732) (lf 131405666967695) (lf 131405666967695)) (node (lf 1684412239320891446) (lf 945847186716147748) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7895981161854204739600))) (node (node (node (lf 13758505101) (lf 8043537107742221467678) (lf 13758505101) (lf 13758505101)) (node (lf 101717107859607) (lf 137450093854753) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 7748326143371455447054) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 945847188998209574) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291973655) (lf 9150395803058917769260) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 16778166305) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 137448483880974) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 137455463219268) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614550798358) (lf 9372026973210245202010) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14362935495) (lf 7748524298456525225992) (lf 14362935495) (lf 14362935495)) (node (lf 66527500509225) (lf 130852218765338) (lf 66527500509225) (lf 66527500509225)) (lf 3309941)) (node (node (lf 11142112670088899641358) (lf 141296774184974) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 7748380185467472363532) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077753) (lf 13556547620) (lf 66528306077753) (lf 66528306077753)) (lf 9372062961325334003728))) (node (node (node (lf 10671497359) (lf 7896044219945569435678) (lf 10671497359) (lf 10671497359)) (node (lf 3825655849) (lf 15972966468) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 909818393723715598) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 137450899406898) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028833030774792) (lf 9150485876150976970798) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 630578722407284744) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7748380190965030502422) (lf 6376087639) (lf 6376087639)) (node (lf 3293511) (lf 130855172210758) (lf 3293511) (lf 3293511))) (node (node (lf 1319065) (lf 891801246032773128) (lf 1319065) (lf 1319065)) (node (lf 118761216090310) (lf 5682236762817187397644) (lf 118761216090310) (lf 118761216090310)) (node (lf 140203907735727) (lf 111061009727514) (lf 140203907735727) (lf 140203907735727)) (lf 3187075)) (node (node (lf 3288702993) (lf 88520752660502) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 111060070203404) (lf 14027399313) (lf 14027399313)) (node (lf 139654822838458) (lf 15973564452) (lf 139654822838458) (lf 139654822838458)) (lf 6641539521041959993372)))) (node (node (node (node (lf 9740205143287027277828) (lf 6862999529118679597084) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619602099) (lf 945844442769276954) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262711230546) (lf 945832894541742092) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2105473) (lf 909824992404193318) (lf 2105473) (lf 2105473))) (node (node (lf 82209907429036952849072136) (lf 9372062969021915398174) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341787) (lf 115462278226002) (lf 4228341787) (lf 4228341787)) (node (lf 16711884953) (lf 1107963581578117134) (lf 16711884953) (lf 16711884953)) (node (lf 3178789) (lf 137450899701810) (lf 3178789) (lf 3178789))) (node (node (lf 120409073885339) (lf 9150566947541339553850) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 693629117190586376) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1071965573032230934) (lf 778333) (lf 778333)) (node (lf 3359063) (lf 137455463907446) (lf 3359063) (lf 3359063))) (node (node (lf 22542605918217) (lf 891801246301208588) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 675616917704327180) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 1126015365898977306) (lf 68727329169461) (lf 68727329169461)) (lf 7600761199080276983824))) (node (node (node (lf 1663119) (lf 8043708243428550230044) (lf 1663119) (lf 1663119)) (node (lf 31339772698647) (lf 16778534948) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 675618013994729486) (lf 65426781003799) (lf 65426781003799)) (node (lf 3318163) (lf 1071965574105972774) (lf 3318163) (lf 3318163))) (node (node (lf 12080873624) (lf 9372080988917983051816) (lf 12080873624) (lf 12080873624)) (node (lf 4094124061) (lf 115456506216481) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 1071972169565224974) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359023) (lf 16778870852) (lf 3359023) (lf 3359023))) (node (node (lf 14832345229) (lf 9371900864724097204300) (lf 14832345229) (lf 14832345229)) (node (lf 1459208065542299652) (lf 747672312719130632) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810641) (lf 130851950985238) (lf 1810641) (lf 1810641)) (node (lf 3342697) (lf 137455464202358) (lf 3342697) (lf 3342697))) (node (node (lf 483375) (lf 141304022532108) (lf 483375) (lf 483375)) (node (lf 131405532717199) (lf 891789696731217932) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775308983) (lf 1107976775717404708) (lf 136905775308983) (lf 136905775308983)) (lf 7379481334988652527632))) (node (node (node (lf 112710479126669) (lf 8043555122140730982430) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841239) (lf 111062621102130) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 747675606019506190) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 91267250585638) (lf 3211535) (lf 3211535))) (node (node (lf 118208171548823) (lf 8855274919476792344620) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 141304023400566) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 82467935780886) (lf 8389369885) (lf 8389369885)) (node (lf 3522881) (lf 111063962910790) (lf 3522881) (lf 3522881))) (node (node (lf 7010483411371519295630) (lf 9372081032898448162936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 48933166964805) (lf 945866981549686792) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843598065704) (lf 6567788572444494970906) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3228023)) (node (node (lf 105015105872015) (lf 1157540562485264398) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 9076545758776975998988) (lf 5436448785) (lf 5436448785)) (node (lf 140754200477912) (lf 7785185316) (lf 140754200477912) (lf 140754200477912)) (lf 8043483061248158040088))) (node (node (node (lf 113810124972175) (lf 9297996769550045495326) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 16778534980) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 1125991175837499406) (lf 5973401625) (lf 5973401625)) (node (lf 3195163) (lf 1071965574911279154) (lf 3195163) (lf 3195163))) (node (node (lf 119309428007063) (lf 9371864822732938641460) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 639585916293333000) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 9076545764274534137878) (lf 6376054863) (lf 6376054863)) (node (lf 3457353) (lf 137452241977414) (lf 3457353) (lf 3457353))) (node (node (lf 1315075283132653572) (lf 88519813791752) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819656) (lf 7305550241306580729868) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139654084812974) (lf 84670180524058) (lf 139654084812974) (lf 139654084812974)) (lf 3416479)) (node (node (lf 7583703057) (lf 1157540563022135318) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 76973599129612) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14020102025498824769596) (lf 115455700910116) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 2483101701) (lf 6862945485923151052828) (lf 2483101701) (lf 2483101701)) (node (lf 11879686313) (lf 747682203089248282) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 891789699013197836) (lf 119861130461395) (lf 119861130461395)) (node (lf 2089087) (lf 7785480228) (lf 2089087) (lf 2089087))) (node (node (lf 113811198828687) (lf 8043681222930297585694) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 141300801781830) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 801718805977251854) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 111062620635186) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 7822320307239519846454) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 7748272096877392019464) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 801723204023762966) (lf 8523603999) (lf 8523603999)) (node (lf 3539277) (lf 1108000970611015762) (lf 3539277) (lf 3539277))) (node (node (lf 161631296618535) (lf 1157507577001721868) (lf 161631296618535) (lf 161631296618535)) (node (lf 14698537163) (lf 639588120685297676) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200673872) (lf 891797396399898650) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 7379535384781250838556) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638579237) (lf 88521021751322) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 130851279798284) (lf 1761367) (lf 1761367)) (node (lf 2105599) (lf 891803990382641190) (lf 2105599) (lf 2105599))) (node (node (lf 114908697043081) (lf 9371765736944066543656) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393243) (lf 13557047400) (lf 138001394393243) (lf 138001394393243)) (node (lf 12765570287955625000986) (lf 1071965572495360014) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 945864778902454340) (lf 3162407) (lf 3162407))) (node (node (lf 981886983952629915) (lf 9371864833728054919240) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 111059801505800) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 130855440924694) (lf 761937) (lf 761937)) (node (lf 3375457) (lf 1108016364310675538) (lf 3375457) (lf 3375457))) (node (node (lf 57727112224777) (lf 88520082128908) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322848423588720590862) (lf 693631312992616460) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2023543) (lf 137454926643226) (lf 2023543) (lf 2023543)) (lf 7526983229984559317008))) (node (node (node (lf 42333143965709) (lf 9298140883638609985564) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 111061815795750) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 1071939184215900174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 111061815328806) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 7379508371979579588652) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 141303753916520) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 78073111052302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326259) (lf 15972761668) (lf 3326259) (lf 3326259))) (node (node (lf 52228882915351) (lf 9372062995410194464846) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757857351) (lf 801715507442368520) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1126035156840136726) (lf 1777825) (lf 1777825)) (lf 3457393)) (node (node (lf 4094009357) (lf 88520215789582) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 76973598867468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654554370230) (lf 945853783786012708) (lf 139654554370230) (lf 139654554370230)) (lf 7600959357463881646096))) (node (node (node (lf 43432789811215) (lf 8043591150937750011934) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015642742935) (lf 108862456250436) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 78072305188878) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490065) (lf 137450094493734) (lf 3490065) (lf 3490065))) (node (node (lf 117659959230615) (lf 8043708252224643252268) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341883) (lf 6567671468958578475016) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 130851950329878) (lf 14832804045) (lf 14832804045)) (node (lf 3260741) (lf 945864781184254022) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 1157502079175065608) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 137452510576648) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 747682207518474266) (lf 16980517037) (lf 16980517037)) (lf 3375481)) (node (node (lf 1071953480082833550) (lf 88520216444942) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448521) (lf 7748434228663000907788) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140411) (lf 108858631045156) (lf 140204713140411) (lf 140204713140411)) (lf 9371765728147973521432)))) (node (node (node (node (lf 4630814725) (lf 6862963500321660567580) (lf 4630814725) (lf 4630814725)) (node (lf 16174686353) (lf 88521021358106) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1126008767889588236) (lf 1744981) (lf 1744981)) (node (lf 140204578889967) (lf 135255903092772) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 26939175854093) (lf 9371864810638310735902) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 141303217700934) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 1125997772907364366) (lf 16711885015) (lf 16711885015)) (node (lf 3522845) (lf 137452510920754) (lf 3522845) (lf 3522845))) (node (node (lf 1270046982769180699) (lf 9371900852629469298742) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 466993) (lf 909809597227909128) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 945838390623371286) (lf 14967070879) (lf 14967070879)) (node (lf 3195219) (lf 135253487173736) (lf 3195219) (lf 3195219))) (node (node (lf 100067236446375) (lf 747674512614801420) (lf 100067236446375) (lf 100067236446375)) (node (lf 51132458639373) (lf 6567716507153875517452) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194321) (lf 130855440957466) (lf 16175194321) (lf 16175194321)) (lf 3473791))) (node (node (node (lf 109962438246537) (lf 8855274910680699322396) (lf 109962438246537) (lf 109962438246537)) (node (lf 64325524299813) (lf 13557309476) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254343) (lf 130851279896588) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 130853024333862) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252850316) (lf 9371846801737359360040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001260109979) (lf 13557309556) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 945866981952339982) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326247) (lf 1107994367903711300) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020239958042) (lf 9371900862525073948744) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1450145) (lf 1107960283042971656) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 945838392099880982) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490145) (lf 1126035160866668626) (lf 3490145) (lf 3490145))) (node (node (lf 96768366002312) (lf 76974471938060) (lf 96768366002312) (lf 96768366002312)) (node (lf 131405666967755) (lf 693631315408535564) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826975031351) (lf 91264028819492) (lf 69826975031351) (lf 69826975031351)) (lf 6862963493724590800912))) (node (node (node (lf 9887797112474236461060) (lf 9372080982320913285148) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101717107957927) (lf 945847189870624806) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 693632412504244238) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 137452510822438) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 7896017206044386557996) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 141303754899574) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1108016359747272718) (lf 8389369947) (lf 8389369947)) (node (lf 3391803) (lf 135255903092804) (lf 3391803) (lf 3391803))) (node (node (lf 34636696838159) (lf 9372062998708729348180) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 74773770567688) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 111061009465370) (lf 66528037642313) (lf 66528037642313)) (lf 3178869)) (node (node (lf 1433647) (lf 78069889245198) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 747674508521160716) (lf 1712209) (lf 1712209)) (node (lf 66528440393785) (lf 1107983372787269668) (lf 66528440393785) (lf 66528440393785)) (lf 7600977371862391160848))) (node (node (node (lf 1216014782356914191) (lf 7379535385880762466334) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 9076653869361651925142) (lf 17248632900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 137448483225614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 97863514751026) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421454856) (lf 9372062976718496792620) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8523341871) (lf 7748263089678137262088) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 747680006079299606) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 108859436630086) (lf 3211591) (lf 3211591))) (node (node (lf 270353) (lf 88519813136392) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 130851011362824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980222125) (lf 801725400631099418) (lf 16980222125) (lf 16980222125)) (lf 3473785)) (node (node (lf 3288719377) (lf 1157560353694859278) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 9076599801972504543244) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217658) (lf 137452241600548) (lf 139654890217658) (lf 139654890217658)) (lf 9372062965723380514840)))) (node (node (node (node (lf 40133852274697) (lf 7527055294175667142684) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 1157533966220705818) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327672045651) (lf 111060070596620) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445881521099733975230) (lf 137455463219236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26939175837705) (lf 9298140884738121613342) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622809) (lf 137452242346054) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 78072305451022) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 130853829935154) (lf 3473695) (lf 3473695))) (node (node (lf 10671595675) (lf 8043681238323460374586) (lf 10671595675) (lf 10671595675)) (node (lf 1564861) (lf 693629113969360904) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 909835986446893078) (lf 17114587343) (lf 17114587343)) (node (lf 3342675) (lf 16779165898) (lf 3342675) (lf 3342675))) (node (node (lf 1384489) (lf 88520081833996) (lf 1384489) (lf 1384489)) (node (lf 14832738507) (lf 7748308127873434304524) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 945840591123136538) (lf 68727597867093) (lf 68727597867093)) (lf 6420169578360718196752))) (node (node (node (lf 1269901) (lf 8043681221830785957916) (lf 1269901) (lf 1269901)) (node (lf 103366442524850) (lf 17247830052) (lf 103366442524850) (lf 103366442524850)) (node (lf 52232641470487) (lf 137448349663244) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 909835987520634918) (lf 3227907) (lf 3227907))) (node (node (lf 14295474329) (lf 9298113868637915480104) (lf 14295474329) (lf 14295474329)) (node (lf 1548349) (lf 17249026250) (lf 1548349) (lf 1548349)) (node (lf 138003676356811) (lf 1107996568537972750) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260715) (lf 15973564484) (lf 3260715) (lf 3260715))) (node (node (lf 12684861595) (lf 9298276015816687157320) (lf 12684861595) (lf 12684861595)) (node (lf 46734412161093) (lf 7748380183268449107976) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 130851950886934) (lf 2105567) (lf 2105567)) (node (lf 3211625) (lf 137455463219304) (lf 3211625) (lf 3211625))) (node (node (lf 3959808045) (lf 1157560353560641548) (lf 3959808045) (lf 3959808045)) (node (lf 122609439695047) (lf 747674506507878412) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537855774774) (lf 91266444738596) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043555114444149587984))) (node (node (node (lf 11611119757) (lf 6641602572536254922782) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669479) (lf 137450094862374) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 693632414920163342) (lf 135804653068499) (lf 135804653068499)) (node (lf 3178765) (lf 9076743931454231822374) (lf 3178765) (lf 3178765))) (node (node (lf 1252047979033067543) (lf 9371756731943835041836) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 16778272884) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 693636808403271702) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 945866985710436422) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614550798350) (lf 9372063002007264231514) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14362984647) (lf 891787500795248648) (lf 14362984647) (lf 14362984647)) (node (lf 1621361844068098120) (lf 84670180261914) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342709)) (node (node (lf 97318524477583) (lf 891801246435426318) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 747674510937079820) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 115454224400420) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9372080975723843518480))) (node (node (node (lf 11745239183) (lf 8043618172535514284062) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 17248927812) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 7748380186566983991310) (lf 5973401685) (lf 5973401685)) (node (lf 3473689) (lf 909835988325941298) (lf 3473689) (lf 3473689))) (node (node (lf 10268893321) (lf 9150539919346505515054) (lf 10268893321) (lf 10268893321)) (node (lf 12819325087) (lf 9076428662987640897544) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 747680008495218710) (lf 6376087631) (lf 6376087631)) (node (lf 3342663) (lf 1108016363505369158) (lf 3342663) (lf 3342663))) (node (node (lf 1319057) (lf 111061480046600) (lf 1319057) (lf 1319057)) (node (lf 972891882211819656) (lf 639588115316588556) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507191861423) (lf 945840589646626842) (lf 132507191861423) (lf 132507191861423)) (lf 3219847)) (node (node (lf 7583703085) (lf 1157533965952270358) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 945832893065232396) (lf 16174948497) (lf 16174948497)) (node (lf 2072701) (lf 13556940836) (lf 2072701) (lf 2072701)) (lf 6862900449926877265948)))) (node (node (node (node (lf 9740205152083120300036) (lf 8043591149838238384156) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12215287987) (lf 1157540563290570778) (lf 12215287987) (lf 12215287987)) (node (lf 12544308438262711230532) (lf 1071972169431007244) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1056895) (lf 7748434242956652068902) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849055752) (lf 9372080983420424912926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959840795) (lf 115462277963858) (lf 3959840795) (lf 3959840795)) (node (lf 9150562459341049888920) (lf 137448483487758) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3195173) (lf 130853830033458) (lf 3195173) (lf 3195173))) (node (node (lf 12550660251) (lf 9298140900131284402234) (lf 12550660251) (lf 12550660251)) (node (lf 2105535) (lf 747672307484622856) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 891795197376643094) (lf 778329) (lf 778329)) (node (lf 3424599) (lf 130855977418834) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241189) (lf 891789700690919436) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 9076473701182937939980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675407239156768852) (lf 130852219322394) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 8043483056850111528976))) (node (node (node (lf 1663131) (lf 8043735265026314502172) (lf 1663131) (lf 1663131)) (node (lf 65424767508519) (lf 17249026084) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 7305586271203111387150) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326211) (lf 891803993469665318) (lf 3326211) (lf 3326211))) (node (node (lf 14228357272) (lf 6641611587432091074604) (lf 14228357272) (lf 14228357272)) (node (lf 8389107771) (lf 115457378910290) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 945833994858676238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162419) (lf 130855977238596) (lf 3162419) (lf 3162419))) (node (node (lf 14832607389) (lf 9372026965513663807564) (lf 14832607389) (lf 14832607389)) (node (lf 1459212463588810756) (lf 801715505026449416) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105565) (lf 1108016360284143638) (lf 2105565) (lf 2105565)) (node (lf 3285391) (lf 137455463219316) (lf 3285391) (lf 3285391))) (node (node (lf 163831125229612) (lf 725162012908371982) (lf 163831125229612) (lf 163831125229612)) (node (lf 131406606491847) (lf 111060069941260) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204310192311) (lf 137450093854756) (lf 140204310192311) (lf 140204310192311)) (lf 7527055287578597376016))) (node (node (node (lf 112711552868493) (lf 9150359766565317345310) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322675) (lf 141300801617970) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804116164759) (lf 78069889269774) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 137450094395430) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 7896107278036934131756) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 5239505895649074839560) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 891795194289356822) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1107996572296069190) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 88520082333708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 111059802062856) (lf 57729259987013) (lf 57729259987013)) (node (lf 2072817) (lf 747682205102555162) (lf 2072817) (lf 2072817)) (lf 3252619)) (node (node (lf 131404458746023) (lf 88520216346638) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 1125991175703281676) (lf 7583965257) (lf 7583965257)) (node (lf 140754200477880) (lf 135247849619492) (lf 140754200477880) (lf 140754200477880)) (lf 6862900447727854010392))) (node (node (node (lf 113811198713999) (lf 9371783745845017919518) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 16778272836) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 801718803561332750) (lf 5973385289) (lf 5973385289)) (node (lf 3244315) (lf 891810590539431986) (lf 3244315) (lf 3244315))) (node (node (lf 12416393353) (lf 9372026952319524274228) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 6567680476157833232392) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1125991176374370326) (lf 8523604055) (lf 8523604055)) (node (lf 3490121) (lf 1126035160061362246) (lf 3490121) (lf 3490121))) (node (node (lf 1315079681179164676) (lf 141296371925000) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118761216090248) (lf 909805199449767948) (lf 118761216090248) (lf 118761216090248)) (node (lf 131957436039342) (lf 137449288794138) (lf 131957436039342) (lf 131957436039342)) (lf 3441021)) (node (node (lf 11879702701) (lf 141297311350806) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 1107962482066489356) (lf 185823237144659) (lf 185823237144659)) (node (lf 16980599005) (lf 130855977238564) (lf 16980599005) (lf 16980599005)) (lf 8855148809891132719132))))) (node (node (node (node (node (lf 4630585349) (lf 8043537106642709839900) (lf 4630585349) (lf 4630585349)) (node (lf 11879686289) (lf 747686059164614682) (lf 11879686289) (lf 11879686289)) (node (lf 14363033811) (lf 1071965572361142284) (lf 14363033811) (lf 14363033811)) (node (lf 1720445434923499614) (lf 135247849914404) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 927837191354318991) (lf 9150485867354883948574) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 1157540566243360838) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1071954577378918414) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 130855441154098) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 9150485880549023481910) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 639585920856735752) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 801723204829069334) (lf 14967070935) (lf 14967070935)) (node (lf 3359055) (lf 137453047988306) (lf 3359055) (lf 3359055))) (node (node (lf 161631833489447) (lf 725164211797442572) (lf 161631833489447) (lf 161631833489447)) (node (lf 119860593524939) (lf 9076437672385918910476) (lf 119860593524939) (lf 119860593524939)) (node (lf 1657395039200477232) (lf 1126008768829112346) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 7527109337371195686940) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661834789) (lf 141297579884570) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 76973599424524) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105597) (lf 111061815033894) (lf 2105597) (lf 2105597))) (node (node (lf 114910844559501) (lf 8043618178033072422952) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015911276699) (lf 17248632936) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154291458074) (lf 891790799330131982) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3211559) (lf 108858631045188) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 7896161336625625464904) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 945830694041714696) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 111060741685270) (lf 729169) (lf 729169)) (node (lf 3408225) (lf 137454927102034) (lf 3408225) (lf 3408225))) (node (node (lf 97318121824393) (lf 130852689379340) (lf 97318121824393) (lf 97318121824393)) (node (lf 1504253957957607438) (lf 7305604284502109274124) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 69827109511255) (lf 137449289187354) (lf 69827109511255) (lf 69827109511255)) (lf 8043492064049366286352))) (node (node (node (lf 42334217707533) (lf 9371927859933582409756) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161703) (lf 111061815533606) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 675618017215954958) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 130855441055782) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 7527082324569524437036) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 16778535016) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1107963581578412046) (lf 1810525) (lf 1810525)) (node (lf 3506485) (lf 7785480260) (lf 3506485) (lf 3506485))) (node (node (lf 34636696870927) (lf 9150548947436481200212) (lf 34636696870927) (lf 34636696870927)) (node (lf 179225630408775) (lf 801715508247674888) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 747682203089272858) (lf 2105553) (lf 2105553)) (lf 3482023)) (node (node (lf 11879686285) (lf 78073982910478) (lf 11879686285) (lf 11879686285)) (node (lf 8191291231262545068174) (lf 1107962482066227212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 97863514603556) (lf 2039929) (lf 2039929)) (lf 7896107262643771342864))) (node (node (node (lf 43433863553039) (lf 6863008537417445982238) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322663) (lf 13556547617) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 130851413458958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522833) (lf 891810587452407858) (lf 3522833) (lf 3522833))) (node (node (lf 963870386419859607) (lf 8855419034664868462636) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309039) (lf 630578719186059272) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1107967979624366102) (lf 16980353237) (lf 16980353237)) (node (lf 3293509) (lf 9076743949046417866822) (lf 3293509) (lf 3293509))) (node (node (lf 270367) (lf 725157614459142152) (lf 270367) (lf 270367)) (node (lf 57729796874309) (lf 945830695518486536) (lf 57729796874309) (lf 57729796874309)) (node (lf 16174915757) (lf 1071947981114359834) (lf 16174915757) (lf 16174915757)) (lf 3408249)) (node (node (lf 1071961176731410574) (lf 78073983565838) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 801717706465624076) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 130855171833892) (lf 139105067032763) (lf 139105067032763)) (lf 8043618169236979400728)))) (node (node (node (node (lf 1122313) (lf 7379472334386467536924) (lf 1122313) (lf 1122313)) (node (lf 8855234388183685070992) (lf 141297579491354) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972369477) (lf 945866981818122252) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578889919) (lf 16779165732) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 44531361898509) (lf 8043744273325080887326) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 108860309143622) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 891790796243107854) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 945853785262669874) (lf 3359007) (lf 3359007))) (node (node (lf 1270064574955225115) (lf 9372026953419035902006) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1056825) (lf 7748308125674411048968) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 130851950592022) (lf 14967038159) (lf 14967038159)) (node (lf 3227987) (lf 16778870888) (lf 3227987) (lf 3227987))) (node (node (lf 11678318759) (lf 801717702841606156) (lf 11678318759) (lf 11678318759)) (node (lf 1495245659191222284) (lf 675616914483101708) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16175194289) (lf 111061010120730) (lf 16175194289) (lf 16175194289)) (lf 3506559))) (node (node (node (lf 109962438312073) (lf 9150422815860589019164) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136882) (lf 17248632868) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426915254295) (lf 1108016359613054988) (lf 65426915254295) (lf 65426915254295)) (node (lf 3187075) (lf 91267250290726) (lf 3187075) (lf 3187075))) (node (node (lf 7674638256168252850312) (lf 9150503887250951602216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855787295844221082) (lf 17248632948) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139035) (lf 111060204716046) (lf 138003542139035) (lf 138003542139035)) (node (lf 3162411) (lf 137452241600580) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280076) (lf 9150548940839411433544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 747672309497905160) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 1071972170102095894) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 15972860008) (lf 3514795) (lf 3514795))) (node (node (lf 101166412513416) (lf 141296640360460) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967751) (lf 1071941383104970764) (lf 131405666967751) (lf 131405666967751)) (node (lf 1684415537923154006) (lf 891803990382395428) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7379472327789397770256))) (node (node (node (lf 9887797121270329483268) (lf 6862945487022662680606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107957911) (lf 141298385092646) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 7305604285601620901902) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 945847188192903206) (lf 3211529) (lf 3211529))) (node (node (lf 1252030385236410391) (lf 8043591158634331406380) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 16779165857) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 137454926544910) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 16779165764) (lf 3350935) (lf 3350935))) (node (node (lf 52228882882575) (lf 9372081013107238862932) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570236615) (lf 1107960283043233800) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 945840589646364698) (lf 66528037642281) (lf 66528037642281)) (lf 3195253)) (node (node (lf 4228243495) (lf 88520216051726) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 7305658327697637818380) (lf 5436465229) (lf 5436465229)) (node (lf 66528440295513) (lf 137450899259428) (lf 66528440295513) (lf 66528440295513)) (lf 9371864802941729341456))) (node (node (node (lf 1216014783430656015) (lf 7527109338470707314718) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 9076653869361651826838) (lf 10805379140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 747675608032788494) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 130853829640242) (lf 3326231) (lf 3326231))) (node (node (lf 10330573028833030774806) (lf 9372080991117006307372) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 630578721601978376) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 7305658333195195957270) (lf 16980353181) (lf 16980353181)) (node (lf 3227975) (lf 1107994367903989830) (lf 3227975) (lf 3227975))) (node (node (lf 1319071) (lf 747686057956655112) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 130851011461128) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554572898476) (lf 909824991598886938) (lf 138554572898476) (lf 138554572898476)) (lf 3506553)) (node (node (lf 7583703087) (lf 137449759162382) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1125997772773146636) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663316666) (lf 115462277578788) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9372080980121890029592)))) (node (node (node (node (lf 40134926016521) (lf 7600842270470639566876) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171789875) (lf 111061480194074) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 1107996568403755020) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445881521099197104318) (lf 801731997700866086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 44531361882121) (lf 9371927861033094037534) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 141304023007302) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 130851413721102) (lf 16711885001) (lf 16711885001)) (node (lf 3490079) (lf 97864320352306) (lf 3490079) (lf 3490079))) (node (node (lf 12550643867) (lf 8043699252721969889338) (lf 12550643867) (lf 12550643867)) (node (lf 1564857) (lf 909811796251197448) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 7748524306153106620438) (lf 14966972575) (lf 14966972575)) (node (lf 3391829) (lf 135253487173748) (lf 3391829) (lf 3391829))) (node (node (lf 26940786663461) (lf 76974471544844) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 675616916899020812) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 1071972170370531354) (lf 68727597867061) (lf 68727597867061)) (lf 6862891436130552741904))) (node (node (node (lf 1663117) (lf 8043699236229295472668) (lf 1663117) (lf 1663117)) (node (lf 1499191) (lf 17248927780) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 675618011847245838) (lf 65426781003847) (lf 65426781003847)) (node (lf 3260675) (lf 7748524314949199642662) (lf 3260675) (lf 3260675))) (node (node (lf 14295670937) (lf 9372026945722454507560) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 141301337882706) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 137452510625806) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309867) (lf 13556940868) (lf 3309867) (lf 3309867))) (node (node (lf 14832345243) (lf 9372062992111659581512) (lf 14832345243) (lf 14832345243)) (node (lf 46734143692805) (lf 747672311913824264) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826977) (lf 1107967979624923158) (lf 1826977) (lf 1826977)) (node (lf 3260777) (lf 135255903092852) (lf 3260777) (lf 3260777))) (node (node (lf 385069) (lf 137448348983308) (lf 385069) (lf 385069)) (node (lf 131405532717255) (lf 801717702841630732) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204444672215) (lf 130853024088100) (lf 140204444672215) (lf 140204444672215)) (lf 8855211853688846254096))) (node (node (node (lf 13758603405) (lf 6862963501421172195358) (lf 13758603405) (lf 13758603405)) (node (lf 135802102669463) (lf 137450094600230) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 1071941383239188494) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 1126015366704283686) (lf 3244301) (lf 3244301))) (node (node (lf 1252047979033116695) (lf 7379535393577343860780) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 17249026164) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 909811797190721558) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 111063962812486) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550765582) (lf 9372063014101892137072) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 9076689871766028861448) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 1107970178647621658) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162487)) (node (node (lf 131403519221927) (lf 111061480095758) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 1071947980174835724) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 6979878948) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 5829873772398985314328))) (node (node (node (lf 13892722831) (lf 8855274911780210950174) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 17247928388) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 1071947980309053454) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 7748524321546269409330) (lf 3490073) (lf 3490073))) (node (node (lf 12416393367) (lf 9371765743541136310324) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 1125976881783472136) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1071947980845924374) (lf 8523604059) (lf 8523604059)) (node (lf 3408201) (lf 137454927003718) (lf 3408201) (lf 3408201))) (node (node (lf 29140078370853) (lf 88519813693448) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362699792520) (lf 6567680478356856487948) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203773255855) (lf 84669375217690) (lf 140203773255855) (lf 140203773255855)) (lf 3375485)) (node (node (lf 3288670225) (lf 111061480161302) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 76972793823244) (lf 1728595) (lf 1728595)) (node (lf 14020102025498824769596) (lf 135253487173668) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 7526983236581629083676)))) (node (node (node (node (lf 9740205152083657170948) (lf 6863008536317934354460) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12483723443) (lf 88521021653018) (lf 12483723443) (lf 12483723443)) (node (lf 14564368595) (lf 945832895347048460) (lf 14564368595) (lf 14564368595)) (node (lf 1056893) (lf 1071954578989531174) (lf 1056893) (lf 1056893))) (node (node (lf 79724190736521) (lf 6641602578033813061672) (lf 79724190736521) (lf 79724190736521)) (node (lf 11584834534455804051482) (lf 141301338685522) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 909835985910022158) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 137454926839858) (lf 3260709) (lf 3260709))) (node (node (lf 14698143899) (lf 9371927876426256826426) (lf 14698143899) (lf 14698143899)) (node (lf 1548473) (lf 801715503818375176) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 1126008768560676886) (lf 778321) (lf 778321)) (node (lf 3359067) (lf 1108000964973756498) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241161) (lf 111061480079372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1125982379610128396) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768820) (lf 84670180818970) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 6346391609265000529936))) (node (node (node (lf 111061010333836) (lf 8043744272225569259548) (lf 111061010333836) (lf 111061010333836)) (node (lf 65425170161715) (lf 91264028819489) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 909809597630562318) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 9076689888258703278118) (lf 3350935) (lf 3350935))) (node (node (lf 116560313417880) (lf 7527055302971760164908) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 1157560358258262098) (lf 4094074925) (lf 4094074925)) (node (lf 8191345281055680184474) (lf 9076743918260092289038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195187) (lf 115456506216516) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615939724) (lf 9372062994310682837068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857246212) (lf 7305712368694143107080) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810593) (lf 137454926610454) (lf 1810593) (lf 1810593)) (lf 3375473)) (node (node (lf 1417261) (lf 725164211931660302) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 945832893064970252) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654621749462) (lf 97861098684452) (lf 139654621749462) (lf 139654621749462)) (lf 9371765723749927010320))) (node (node (node (lf 918828892453732493) (lf 6862972508620426952734) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 100617327796375) (lf 1157540564901183538) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 891790796242845710) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375377) (lf 130853024727078) (lf 3375377) (lf 3375377))) (node (node (lf 118209782210711) (lf 8043681230626878980140) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 5534653800828964536328) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 111060741029910) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 137452511084614) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 13557309569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 130855440809992) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974477) (lf 7305658335394219212826) (lf 1974477) (lf 1974477)) (lf 3277175)) (node (node (lf 131403384938639) (lf 141296774479886) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 801717704049704972) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315055288) (lf 16777773092) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 8043492068447412797464))) (node (node (node (lf 11745353871) (lf 7527172388865490616350) (lf 11745353871) (lf 11745353871)) (node (lf 8120639529) (lf 17249026116) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 7305712371992677990414) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 9076689894855773044786) (lf 3277083) (lf 3277083))) (node (node (lf 14563877001) (lf 9372062981116543303732) (lf 14563877001) (lf 14563877001)) (node (lf 12819226783) (lf 639585918440816648) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 801723201607843862) (lf 6376054815) (lf 6376054815)) (node (lf 3539273) (lf 115462277759058) (lf 3539273) (lf 3539273))) (node (node (lf 1315079681447600132) (lf 1107974028146950152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 120410416455883) (lf 7748272099076415275020) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788145326) (lf 909835986715328538) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3473789)) (node (node (lf 11879702697) (lf 141297311449110) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 137448349270028) (lf 185823505580115) (lf 185823505580115)) (node (lf 16980598973) (lf 1108000964973576228) (lf 16980598973) (lf 16980598973)) (lf 9150296715071022415900))))))
set_option maxRecDepth 524288 in
private def p30370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1643a087d3081a151c29e839d0a7a0cc4192890d0179212e29687ed8ce61dac39447d38e82015c0fac40d017901663f686290c4a1d0426985470a7a0cc447f884b059207d444d805912c60e74331c03500663f3a02cc5470a7a14d4198831d001e03d402c815f007a0e720fac6290c4a151c29e8331065e25ac0078059073a00f44aa8381007627044a280ad00ca1f4a02cc6250c5218ac4ab804100b2014c09888ed0fa61a240fa83e1013a1916322866292d71894314862b12ae186c2a385430a7a14d41ba893708fa0f744b1839d008200cc7e083c70a0625124b1c6290c4a150c2a38375126e00f44aa8a0f142a0d7c4b54955820618a43128331070600ec4aa8fcf020e226a47fc5470a7a0cc41928057121a0e723f6c6290c4a05a40b5884b0fda02cc4b1859b11fd1a3e3c3868e8e83189c315856f028e0cbc19287410b2a072c01b8aae8e831d041978325039600dc53647418c5218942a38543066a0dcc49b42c783ea0b1c2fd87790c821d042c34ff181e63fa40984fef8b6a3fb635f87598eea1d627f5c71107f918de31b80009f2703d40724a4f92120cf249fc553116d24f62a788ac9277005c4bc492592220cea489c33f122324240be46678c92199a47dc19b149d22c60098978911b05044ef48398a8e0cc419780250161051e0a387e98c4e18ac488856e8f9f24240bd41478082189c315856f1226003c47d86250c5224fc4a0893d06622b0c4b1854d0a9e24944588025004e1f3c3f48035006601540fd82811f9e289c4f488391f26051c44648fb8c52189449f86271282165c2ca88fb127602e405b88390fd205a426d82c90262121c14080f31fd31a143bd8670922718a4312893f0c4e25047f48597122623ea7f4c62b0c52189449f893d065e0cac0d988b11fcf153c56147458c8a1d12489c6250c4e2504314893f0b2a24ec05c88390592136c30d8169008204c434586470f0217e2488c32f064a072a380c6410e020e3a486c03d027d23de04e88238cc2190c33980f28fcb0d243dfc33d0b9b3d5437540198c4a18a448886271226186c3df85c112c22b1456185cd0b2a165c2e5890d11ee02e405b88230fca136c164801901e63f9c33840198c4a189c489862912221efc5618595121a165c47b8543016e1f942a3832f0656003c00c4fe78c821de42fc4fe583f60f842c54f8b8ef61de2487cf8b030d242635088a58e461b9a3dfc6250c56243c31489110a9a24242a788a50c36151c2a1837d001e009401387bf0fca05b40fd83e10502121c3a1c0f30ce6190c3a185869fc7192433c401986fa06cc484801911493f862f78ad69fbf0ab41104f8388021c4600087110e7a18da326c7730c991ab63568f8306913f7612086329fb7116c1aa4fd98c4a14542a5411989c6046409f411d85ea04740b04fd7899e13cc7e048139fae0af415c88129faf2034163883085cf11e4310827705ce16ac7eac3130bae1da436a4fd387d60dd27e0cfc102613f460e88bcc9f9f0c7429a81608e2f1c5c2964fcd8a5a1c5c20e4fc582e2138c7e24fc985f23f227e5c6250c5615ea7e4c1ff031607827e3c407097d3f16284854a91e313941ce48818da60c4a430c88100ce019443048819102018c47846d18da20c4a7e1c4dd01793da632487308cd33da433447698c861da27e0c52d0d0a1dec3934fbf9f5204aa38bc7270ef61c5a396c6470e5a14b27dec52d0e4a1e1632587851f293eee29883c68da31b447dcc7870f093ede1bf84be8cf719ec7dac7750cd11c3e089870f0cfb1d7433e4fb38d12191438183909f63049c05d4faf855209641104fad840a0b4c0e54fab82e63e742a1833282b705bc0ad4fa98d160c4c32386d89f4f184c2bd4fa58c1a079a7d1c2f1055d3e8605d80c3092a3e727cfc173093204027cec17302013dce0b782f502b51a9e7b986a69f373e643774f9385923e4a7ccc75d0cb93e5e30685c48c171874280860a9f2b18743054f938c3e136c18981310da63e463bd86849f1f188c7bec58906261d143a386d68e371e1c38d47078f0e1c1a7abc6a90cd71cf433548b5830218ac312832f063a22d42bc857b073e07340f083c107762a145368aa71eae0d747be4f7b9ef60d1a379c7230de518d631a80009f1b16ac2a983489f173d7435246b99eb219f231fc63f0d713e2600086398c7618e27c3c63f0d593e16356834b1f0718fc37a4f818282044c0388f7f8cf6196e3ba865a8c6718cc0c44f7d868e06147bdc6f30e461aaa7bcc62b0c4a15e27bbc4011eeb1bb47b9c7750e1922d63138625116a17aa36fc33f0c5f1b7c317862d8c5a00027b5c00d02fd22d624f8f6b157229d40c086290c4e150c29e832f0656108c5658a3703562b0420b800d033a22d445983ff0b2e1c540be86a38c7e1a8a7b8cf550e153d2e0008f4b02fd1c4e39187129edf1cf43884f6d8802086438987230d853dae25b8aaa9ed31dd435f4f67833a061a319c6a70c661afc10c4f659e8e1afa7b1c6bf0c661a9c0c34f61848608627afc6bd1ebb1dcc34d4f5b8452085a32ac7730ca91b0639e86c09eb31d7431a4f57945e06745534f558ee61b7a7a9c6290c4a11642df4f51853a08627a7c17d1e9b00047a5c69b0ee618b27a4c7750dd91ace3ae86b29e8f1dd43534f4587ba07e42a885889e870cbc1958f41831606aa79fc34d06e5) (ReplayFast.packedGroup 6 0x1fbc477884d04fe0b144aa45978b2e151c2a183728c770064313862503f207ec45d80250fa9165e31386250c76165c31386250c52256c30d82811272120c007863b018a05ac07886770e5e00641ee87490b0918ee31386250a6a0c741988163113a277c4fe8141144200f455345fb8e5e199204cc1fb07c202622fbc7d50fa622ea2ecc6270c4a198c01a8033113a223451045d5804e1fba2cbc0f50fdd165600c86270c4a151c2a1832f065606cc1bd88bb0c7624e220ec45b01c50b1e397868a8123024442388330216200a048c09110fa041c48f41478c921a62049c54f04fe3df2048c109020a225a00cc3250bf614f419886250c5600644248091027e189c08b81191fc10246312862b0032212431389590c52255c2ca859711fd00662fd86270c4a18ac4ac862912ae151c198832f06560c9418e8019018a0b1c0588fab0fa21fac0488147008a259400988b7135e165c47e8fad0add024631286290c56255c2a385fb0126189c4ac80910b2a23c44a540918a8e17ec312862b065e0c74192832b003203141638fab0fd60cc405887d112fa004c04842c78c4e189431589590592136c3148957001e10744a582c70baa1fac24385d8860f05a418345d5858e189c312862b12b20b2426d81690c361752163c0930032031431586250a6a0cc418e810302be22640838953058e1fac3b88aae883b024c00c80c50c4e189431589590592136c31489570c3614f429a8331063a165423f841d0206057c44c810712a612fc1fb85f70efa0c163218304883b1894314862b12ae189c4ac85950592136c0b4861b0839190623f85d982d20a04183c0f31fd204b2049c03d0c56189404989530c4a18ac18e853500320314198815f113213e4083862712b20b2426d8169025a1a0c325871f094d024e31386250c56256416484db02d2186c04983070fd617563b8841d915a04b2183c6250c5618a44ab80930c4e2564163894b0b2a289a182c7190835024e312862b063a14d400c80c50662057c44c8145060a024c4a543058c4a18ac18e853500320314198815f11320b1c3f581410ee200ec4f442c78c4a18ac18e853500320314198815f1132150c29e80c912a2054620184228127189c312862b12b20b2426d81690bf618a44ab861b0a8e0cc4197859508fe17dc3bc877d0f02190432186470ce21c9c38c868b0a5a1074163838b028e0dfc4a183d507a21f4449980b11072008c00788b70fd609fc07940198c561894313895905920064320877909b6186c2fc408f8592136c046c16902610066312862b02d218a44ab867100321fac243828101dd006600c877113fd00662fd86250c56151c198832f00321f4407a80b080331894314862b12ae0c1c4a884790e4e1a44313895909b605a42fd861b011a0c1413b801901b203d444c84ff0a5a055c049808f12c902363b386250c56023447e862912ae0c1c4a884790bb21c9c36986910c4e256416484db02d217ec30d8325063a0c4c3b880f50baa16ac00c80d9113213fc171852d1242086c15781030d0a054404989648bb318ac31281f7116e03d445843078c4a18ac369862712b20b240b485fb0c52255c30d854706620cbc06d80dd1132006413b82e9062603d405887d103ee024645888b6811b1b4c34886710c4e18943158959059205a42fd862912ae186c2a38331065e165c13d86610fd6176428e84790906254449989ff01b6037444c801905d20c4c0ab8061015a1f44048862b0c4a150c195830703ee023445b8157004e226406d8f9c81231894315862912ae1764241893308f2254428e86710cc21fac13d86d30d22189c4ac82c902d217ec30d898501b6037444c801905d20c4c0ab81f7012222dc01389648d0b1c9c34886270c4a18ac4ac84db02d217ec31489570c36151c198832f0b56006406c889909fe14b40a88061011e02b43e845d98c4a18a4315895704f6189c4ac85970c361d9c2ec86710cc21fac31386250c56256431489570b2e27fc31286290c56255c197832b01ea1a140d988ec8d0b151c2a1837c8cc309ec0b4848701dd17ee31586250bf6189c3308fb10f962122339c6290c4a09842e046618c4a18a431589570bf61fac140848702d601043138959128a00cc4b180f30ce219cc32086430d0a1984163884900aa014402b88eb0fa2051c0f983db0139258e31586250a8e0cc4197832b001e06cc05788b700261f424aac16b1fe1251631386250c56256426d84d3109202e44a546d5862603c436a893f8ed619ca49ec6d50625198e198866292770f042bc48f782d623da486c6730ed6198247fc94b017223f22fdc0410c56189431389590c3623fc424816909b60b24163868b0c8e1e042fd87718c4e189431589590c52255c2ca8597129602dc47e46cb8ee2092c32486ca91ff189c31587ca915b1a2c32387810bed1f2e02b80550add1d0614085d501e61dbc373c72f0ced162e0f7858a8c77154449d437581ba3e72163c2c90261016602c8595058e150c2a383750c561894197832b12fa29dc548835f12663f9c0d988ac858f01642ca87410712151c2a18373158629dc54888ed06ba28e4312862b12660654269840d0c36003419d86e70c761a840be817b04460b1c06083e100421f2a476c62b0c4a23b42a6893e91db18ac312893d126522c6197832b03651f4e2a788b080b3)) (q (ReplayFast.packedGroup 6 0x23be0ca819091db17242d048eb869222ee7ba83fc916f03543358636916303d401448ad800e3e22155c2a505560cca44ec6110af122662d0872b0d79225e045804e911b0d7c1a4487d9612001c66d484d886e10ec66e48498c0a1602423c1a5107300140bd4833846e064a411c425073e0d52401c1df031d1fbe04580030c6a195c02747ed842a1fae7af817e8fd3097c7ef47d5832a07340c74787801205ea3bdc41707f91dd607a80bc8ee71cb43c7476b86ae0d423aec2970e5d1d46122875e8e9b1f24208852c8e8f0ab410f47418e260ff239ec6311e920d2239ac5870e8a1c9a397c5b50802181424f85f28b2f12142cb409383f2024a391c1691f811b760b48fbe8d9f05a47eb464987be1922198c16b06611906310874080bb120402e405989aa190200cc059003117de31185f68b2b05ac2ca439189a20e422ecc61f0bb1162e311858a8baf18842eb412f82d204ba096c169025904ae0b4812a8c13187430446078c3a181a04ec16d01391616311858481e705ac07940ed82d603b2077c16b01dd03c60b580f08bf3187c2fc45878c46161a346c6dd0d191a5e397869680031b3c00046c58d9e1b12337c6cf0cdd194e36786528d031c8c340466d8e4619b232cc7230cb1194639186508e131d1c38447038e8e1c0a38ec76b0e391b263b586c88e431dec39046cd8ef61b3238fc7870e3d1cce39e87508cff1cf433f46578eba195a398c7750e69193e3ba864e8e571dcc3a647298ee61cca296c7310a591c9e395852c8e4b1ca429646d98e4e14b236bc7250a590c4e36c83128c7b1b5c18940018c7a0002318c6310001054e0b3815282ab059c0aa409b82da026a0abc16702ad18ee289863a8c8f1894323420782ea081a30dc1750c3502660b680988b97133c2e547d38c463f923e8c4911fa504660b88118823b05bc08e40b182ea02c2055c175015502be0ba80ae815b05d4056413f82e204fa0b1c16f02c5057e0b7815e8b2718ac2c947cd8c463d122f0c6290bc1186631286188bbf18a42ef45dd8c5217722edc6290bb505760b7815c82c305bc0b046178c4a185a30ac6250c29180e31386028db70c4c2968f690db51a6e34d86a48f97243c0bd47c986261b7436d41e987820d520f2c1e5063207a235dc7870d751f167a4869c8f7b189c31285ec8977189c31284bb0bd505e611481788ef311041a54771916a29223afc5c90b651d0e3138625096e17aa38cc34b0dff16cc37ec6f10df71cf43af46ed8dda2b3237cca8b158a10dc55b46ed951a10dc55c46d3910e23cc03187c88d733dec0c4469b8ee61a6c0bd46999e8e1b82345c1890c73000431c86aa8cef19dc34c8a928cef1a2c33b4699950e10ec4fa468b886e11044fd468584be03a233cc4390ce119de55f8439140119c61a5866580021bb43ba86308cc73e140c446618f7a1f3403487a48cbb21843e2464b828201c40008f590cb9165e079836d0b2e19e2324c01503e6010c47b4207840e02b2323c50b0c3103f607e80c086f3096c11082f501c10dde1bb854106f1190e1f584df0a95162631185888c7705cc06d81628c370fcc05645f783de161a2ecc2c90bf11756245850f07ca152a1c8c33507ae0e422e5c16905760424096459588f60324077413182da011426c81308a4f05a4162804302610f6600086b902190cc61408487029f14b43f680ee8033053c0198018829f14f42a387e9073a00ec00c414d8d5a061a02dc16d0502121c411809a8033006429386270c4a18a44ad805b1ea6190a080c7cf0679016e00c89d313d2189c31285430a7a16544ed4019829a189c312862912b60064080854f11760064197832b0366189431380250faa18ec02d800f0c52256c01387ef090e0a0430d816d0e8504060a686270c4a0cc42a1832f065628d40a787ef07b225e408081b30b9623ec45d414f8c4e1894314895b090e053a2e5c5d91586189c312862912b60cbc195867304be2b140c885cb0366053c2ea45d9958628d4313862506560c9411a8a61045224021ecc6270c4a18ac19885470a7a14d41978325063a03d40b189fd113a050451085d9007a09ee0e5839d0add053e13d800f00b6053a13dc6270c4a18a44ad80190662151c197832b015e06cc2fb414f8c4e1894314895b0502258400c861b12f203cc31d86770e5e0f620a6c5270682189c312862912b6006449c83dd0a9a120c323836d0df61d1c33a8961029a1fbc14080f2829b1894313814d12020064314895b12721534323896112f20f74241852706820db437c876b0e52186c1988535063a03d405b80b302c627f44a7884d113a053c26a852c829b191c00c86270c4a18a44ad89390a9a25e44b08ac3146a0f74241852706820db437d87470cea1bf439786d90c360cc42a38535065e0c7413d822d01e61fbc07a816313fa176444e814d015a0c4c0fd87d48c8f189c31289390662151c197832b001e02bc3ea8017036622ea321c9e913be17244f645958846105c4a745278c4a189c2a3832f0662149c05785950fa9165e36e86fe8a4f189431380190c52256c2cb854d1272153c45d80250faa009c31d800f00320f8431386250c52256c3f78487050205ac30d874287b31d242c4405d89aa255202dc00f0c4e1894314895b00320cc42a3832f0a4e14941f083d90faa250405680250046017402d80411176) (ReplayFast.packedGroup 6 0x84419782ae8977003419f42b1833a061213dc76b03c7078c00c8aa683c712ec00c81e304f61ef455a427b8422006431486270c4a0c9418e829705620abc2f585bf0b82127c25c8425046e3db454f41e389760c9418e81e304f60acc197c03503f109ee00c827b0ce61dc213dc01914b9078e25d87bd065607343148625065e0c74531867303c6296413d85bf0b823de454b8425046e0e7c33145d39f0e1cea2a3c43b0ebd12ee00c8a6d156a2ac419581cd0c56189c3128325063a12ec54f88b50bda17ac5248297097228bc0068aaf0b92151c452833b067a0e24206856f080e06fc1578425037a1ac435787591eba16cc0bf85ad846e1546111821c8a8f172414b832b039a1adc39c87530ec2156c0ca8191046e16cc21281bd080e05dc2a1c40d11d912ee00c8a6d0c4e189429e853507ee28bc00685430dd21b1425d8a5d0bda17ac15684be8977189c31288f50975150e00c833d082e2aba25dc0191eb62aba13dc32b0c561894197831d03c624ec0f041f984f6006625d8a510a86151c4d483730a7a14d42a8801915921d0c21184670df2401449340198f9e26a452884bb0aa2242c376839f0a86151c1b9832b039a18ac314862500321d0c56d8ad10b920eec498893713e20d1c37586ef0e523e642ad807100de07e4177850507c21824125c78d0b0d00662a884bb065626a454881810a86151c1b987cf0c5618a4312853d0a6a108c2338019124e24b449589290cee13f42e485d30a9e031430388a90f16062c364890505d6092a00cc5350976150c4d484670a7a1f3c2118a510aa2242c376839f06562a442a383730c52105c55f80190b9224bc33b85ad120e097c1a38a5f0de21b0449a490b8a86151c1b986290a7a2a5c5458a930e8617242118a7f150d154625d832b135229443e7862b0c5218942a1853d0a6a2aac3a1842308ce24e45458a871526105c2e48949129a251c2a885ad11663d0c48549398f9e26a452884bb0dda2aac3a1839f06ba1be455b900511760d2a376c5430a8e0dcc7bc86ed15820d7454646ed9ef2150c29e853515a21d0c211846715721bb453b44bb865626a4548867309762aac49c8f79158524e61cf832b13522a4433984bb14a2298c54b83470dd63d747aa893907120e5c19d800b137524e63e78a510c56189c2b781bf147a003449c4ac386562a4433984bb15a12a463158625065e0c740f181e1077615e253fc417125524d629a854308ce18a43138625150e0d7455f85c9126a24bc49589370b3616b410a44bb864a0c7425d4a77882e249a25dc7bd09760aba53ac195005929463158627065e0c94528856f006e072a528c6270c4a29fc2f5837f1ef229d251bc5c90b5d27fe0a0807093530cac4d4832f063a26be01d81e6935318ac31283b70af11f3e56b8a770656073431586270c4a2b2c2bc839f076e2a44561835d068e1bac3778f550d661f3c2b781bf037a23d614b85ec8f9f29dc1c483970676002c4d7432b9f962b2c3e78fcb0c52189451b88f514ea2b344d48f530b7e2ae4212841707fa1c2c7ae8f550656400a4dac4250ef50cae51b8fcb0f9e294447a8a75001a18ac313832f06560c9418e81bf038615bc1c48397067e26d420b8f53134123d67e58a75146e29443e78fcb158226a42e4800d0c52189c31285430a7a2b442f584b7093e2ae4211841711ea27fc804c1b70d4205ea51bcfcb146d27fe38988a5082e0fec4ff833c87f7105c1fd49a99f9626a4560500793fe156a802cab7082e2b0a801c00d02f5400639f8fb90c113ffe31c81868f1b1d143c64ffd927e03ca542caa7150a0d745364aab952e29fc1ae8ac88f9f1f3c528cfcb155509ee31586270a8e14f4197832504f51f3e7e5862b0c4e0cbc1928037039615bc1c48ac1146e1f3c4d4c19d032a063c52847cf94ea2a345608a371352070c006835d0f9d3fee1ae800b12c53fe62e683469fef15dc30c4ff5815a02ac104802e9fe704fc16a80c09f8f14e42988495091e3f1a7f8c4e91fd30b3c09f4fe789ba130a7f2c0851fc107960f281e703fe06427f0c2ff02c13f5e2488489069d3f4e25c84089f9f19941a345578b92155a419c1cd10653f0621b834a9f7f3e2c4404fb188760ff27d6c23703213eae12181869f4f09240c34f7d884a3dee20684069ed310947b0c4b908153d6628b81609e8b0e7c1a54a1d848a08624d1c2d303fa0cca4d0c9a313420cca50dca1d14360cca58ec1dd1f4d2b162e4855a8b3f17242cf4a618df61aa251ccc7d06be2bf251ac195144f08dc0c34a2181ea00aa50ac4370691283e1f383508da31b443044a0187fa27fe1ab842506a527f6212834a93f7001c58e49f5846e08724f6c6c10c6d27a62048407088e25924efcf4d02f5276e2f885ed05fa191a4e9c2890bbd1f3e3e7833a9383254c3504985853a3d82216c35b085a0d22424c1cd109125f60cf818692f31084204496b87e212441b94965895612cc2a549638c5e0cea4b0c0070dbd256e30285b492b30914490495785021b6a41cc19b1071254e0028f8892a307444a7c2490311252e34b8312928b1d043b0494383a2062211ec247047a1b6a4a0c7090e4d24e6114817e926700340028b2e924308a410a491f86ba0d22480c5b30b5e187417587738ee6182247fc09f005923f607a802e91f70d941a448f38db23e442e548f1846e))) (q (q (ReplayFast.packedGroup 6 0x2104082889090870cfc421891a8c530cfc0b781710c51219e1728f94903b041440e484382de05c4421481f867e05bc0b8890310ce041c40f433f82de05c4092833f130e00dc50b433f82de05c4092833f142d1bb62e486ec867f0cfc0b78171024a419c50383870be628443068a229423151429b832902ea1524196831b02e6297430c83b7031e06cc1b9802a940f419c4dfc5690be10cfe834816f02e204945038a25143e28340058a1b14220e2419f86e11e8e05d40b98381137e06140ca819f20c128461c3839f20d60cf43708f49068e288c1db8a10a0d705d40b9835706d600ac4b44a1b86520c8c196831b081a105c2048a1aa0d305bc0b88125142d26fe0ba816f039a07444df506782de05c40928a28a0cb1164205506383f6161a39ac1fb07c21cd24abc48712ad235e00a88d6a0b71a340964691a0b61a42830c02912d1417e1b58a1e9fab0a042438fd4a0bb1d2416385ca937f021c4df505b9f2204b27fecffd0e49415e2f8861695373f8c079493d82de0d341db886d0a9a2a8a1e2c5370a920f1422c8a9a8f1714143c5414b83f6121c14082c920ae052c0a2893ca0b31b9c07750578592136c1f081fb090e0a0436d81430661415626d85d8a0a705bc43a817105de0ba404890451205414637384852085214e2a2816f04fa2204429504f8a8a0ca43c8904d9f2a16942ef504b8a8a0ca42db85dea093151419485dea08f1d143e950458a8a0ca42dc85dea0870054079501382e205cc8095041801e0dea81fc17502de1e840fd8876905f05bc0b88879020e20ba3e7c16f02e21f3a3eec17502de1e841f083d510ee15c443847d982de05c40b987d9020e1f72421c843020a224a81ec10509b622523efc16f02e205cc3ef81050fb514d63108281090e14d42eb494b8c8a18f243dc0c704ea252c0ab47cf8f9e21ea81dc261043a098430685c1051e098452fc60d0b82297c7cb5039850609ba81bcadb0a950a86150821ea06b0df41f883eb0add40ce0e1817a956b409455a503182d6059c21c80d0a05f19f40874f7f82d205b4025410d82d205b40b381b9036e04347bf806aa05b138c09f40df81be144c0af502b88ee13ec2965029851e1782813c269150940961a983e506a9408e0a080cea0431cc434e501f882e23b24b2c3e3120a102c4b28408a03b18342bc501b82ea05cc01543fb882e2b2c1fd4f6d88763db280cc35700551fae3f58216883b05bc0b9841c927b03bc49f893ca02f0b84189501593da0862809c40d017d25ce1b5835d12e5404615185eca01f06a455c803095570fa4555500d85160a0c0c8500b86d6172419e8ac90ab54016014802f07e6081a7e5c21d1f8b0b2c1104f79805e00a424583f30a9524361ae834688e30a0424380f1121a026a236c4710a6211b27b8c28503fe062c0d84f538a32058a7a1cf5304423dcc17a816108ae3d0a7a9c2fb143205847a1c50d08152b6e248848906a5131626284c30a12114c1aa4ad78b8a170422685e095a314bc29d83c8959b0ff4565cf7106792b264528738941f2a1c5078592958712342ed4ac184ca064a55fc43907f92ae61438190956f122c2354ab586fa0d4a558c3030a320582557c40d01812aae100807d01592a9e1ae833a953f0c0452e4a3d86a20d542838a3c952f144c7f04a938dc20cf2548c3ff0f7a23b2546c48908dd2a2e045801c950f0fc42c94a8583be064a53fce7906be39b253bc46501c929b61f183c894c717042e28a5f891a178252ec5151fed29664dd855a94a30d7419e4a49896e102a51ec48b0c8528be12a833294330bec06f851302c527e610282cd066527c61a683c68c0f05bc0b9860693d31c541fe49d982e205cc05e49d387ce15d4101859293771bcc39c49a98a2605724d1c0d7069619bc37a49658912143c2a5494d8c1a16fa4a4c5e90441048617a850d0242057a4a3cf471e920d242d5818682030034080493b84823ffa49cc2890bc124de2dd89d2926b12342ef49318912100c235492f85a60b3418f8315043e09b2496c45d080d220614985e084e30b7c1388880901f1444407492b810e144c06f82fb125300e40af480f85fa16f430a47998f32011402487ae8f33203c02387988ba7067c2ad85d3030d249e09c80ba922311941aa411d8a260472485c49b0bc1241e25b8408920b137c272840891eb14e409d88b58842030c05e828d1f39208e32d8fb500e2208c06b48a984aa064200cc0191345215e00c89e8908b00644b242ab80320aaa321c0190c85175600c85d4906f00647e2454b8032152a199c01906650d1621b8344906300f415746298c5222523e7c10710611ef638987528f1b0034488833c8f170bbc30447858cd6033a3b8c8371116041448b47658fe2216c08488568e8704bc37cc0990c8a1a22376c7310eb2156c47885b28d930a0424385d70b121d143b646b1833e061233bc241042919ce4e088388c57229419e4629923a0414422462788b6102a312c65b00dd181e12f80e08a7b003419d45358ed21c92197c35706790cae20b833c864b1b0410a431d9e9a400a13dc389093e0e1a099c133018507e62d28f9483c71e143b240198032189c3128ab50bda006455a81e306ae0cac0e686270c4a14f429a831d14ba0ab42f58a19097e28bc5428a6d03f209ec006839f06a6116c01989f90c96276218ec325063a) (ReplayFast.packedGroup 6 0x1f6414084870c42041c0b881750f2e05943ec84f905da031c1ed88270ac61f3c2b38813002607dc16485f902861df449f80f085db05c426684cb0f9e158c41340c7802607dc063852d0cce026a164c17502e21e5c0b2852507b6209c2b3856310261f3c3e487830bf1052e094833f00221f64140848702ea05bc0b887a10fea133c0a5884f00260bb416483db07c221bc43b85670eca0b14021895485db05bc0a5884f02ea1e840948011067e14dc18d82ed07b60f843ee886f10ee185c2b185f085db1f640b781750f42004c0b887f5099e0a04243862102ca2a6c3a5852d09ea21c4176824b10ed0bb62a787d2829705bc0ba87a1067e05c42a4832d029640fc0f981ed0eca217c2b3886f07b60c24164414b802205bc0b887f5099e05d43d08129067e1f64140862102ca052c04882c907b60f841ea886f10ee21c42b3856313a61d943e7885f058a17e41768fbe85930cfc008816f02e2024427b87f5099e04a43ec84870c420594191853f0e5a1e042ec84db0f9d0aee00a83df1ff9052e008816f02e21fd42678129067e1f6414084870c42052c0b781750f4215140b28549065a0aec43b859304961f742b988710dae14b442f87071fc62a6c03383a92086003c1a0837b10d90aee0b28734829705bc19f80110fb204a429b8329065a0c6c28f84a309ea13cc4388873049621dc15d8619078a16f40d5803b0296064a15dc16f02ea1e8414084870a8a152449e90630e921d2c8288a9b208221b2125c549065a15c42c94129867e0044094810902de041c16488788253004419f854506521784094414988ca0d4a094c16f02e220bc08587fe80230cfc0ba8171025220ac3ce801103e607ec40885611081031e0a08149109603c2008c16f02e204a43fd81750f3a0044063806100c6019440c883b0296149a0fccfb92099055e24382810da9052e196831b0aee079a063c17302e204a43ed81750f3a031c0098807001e0ca419681b2818f151419480c7061605c40ba81290f3a052c04d85fb002220ac0b787fb05c605cc3ed81650c420a0412540c782e205d4094879d0296026c32f8fb90bf620ac0b787fb05c605cc3ed833f0b4a055c4218471018e03240a28821107e3e542de809082af00440b88129105605bc3fd82e302ca055c0fc824b86260ae42b5881083f305c4094882b067e188c2ae884082af05cc0b881290fb609d441090450a4d00460a58171025220ac19f816f0ff60b8c0ba879d0c520aec28d84d702ae02442f7824b0022026c32f83a51f7207e2008c17302e21f6c0ba879d002a00444b18a7a874b05c4094882b0c520af430f816f0ff60b8c0b987db0a8a0ca40b285fb06260a04185c5df1085092e0b7817102521fec0ba879d065a0c6c03080631032079c094817102de1fec0ba879d00ca20ec0318819067e055c048814b105615d43c5824b1081055e0b8816f067e18a415d84d70ee204a43fd81750f3a14dc18d830b1076055c03188190aee26fc30b4157825205c4185883b0c520aec269883d02de0cfc26b87710a3620ac15e861f02961fec17181730fb605d43ce816510f620848228843050218f418986450d2e026c0ab800f002a032441a883f069a1f42185c171025218a415d84d3107a05bc19f84d70ee2146c41582bd0c3e052c3fd82e302e61f6c0ba879d02ca019443d8821208a210c140863d0c8a1c2404d800f002a20d43e8834107490aee3148171025220ac15e861f02de1fec17181730fb60cfc2a2832902ca17e43bb87831f721f2413a82811042210c82280910a0a41320a5c171025220ac0b787fb05c605cc3ed81750f3a0cfc2a281650a5614941ed83e10ee221042b385630c52204c2fc87830f9209d4140814b104104a619f8129057616ec14d830a8b7705d40b7833f025204143d381710c46187c42088950ac61594445805f008a257215dc17502de0cfc09481050f4e07ec420817103e61d942b3888b0aca40f431482bb0bb21e041638130861705bc19f8129020a0aec3ef816502e20c2c28e847b090e223c421904b10a602443e4904e861705bc19f8129020a1f7c0b8830b04ea0a044348843208a02442938629207a17643bb8fb90c9213f444785bb209119267ca85a52091149e191853f09b717cc301430b82ea05bc19f8129020a1e9c15d87df0a8a05942a483130dce4144442830b01e50c262b98592825305cc3f38545025209d4140881f029724e4421412982ea1f040a588d903e604a40b987e7067e059418485290a46121c2938843058e414c189430982ea1f040a588d9008607cc0b987e70a8a152432489150612149447b830b801e0df2184c1750f8205cc3f3814b11b2010c0f9812902de21d419f854502ca149c4aa8687058e004c49f88a701de22040a188430c420c4a164c545065217820a5c2c90c52136c0ba87c1029624642b3891707b6011416081750f820b24314814b1232159c48b81290d1204c20a5c61f02ea1f040b987e702de21d419f8545065205940a585e110850b2609481750f8215942b68919122e011426c82c90d120232164c1750f820f84160c703071d04a619f830906160b1409482c10592236447c891d0aca246448181750f820f840b987e70a8a23dc24390291085240e0ba87c102e61f9c194832d001e004c0d988a691230f6c02287018e021b62420c16f02e2)) (q (ReplayFast.packedGroup 6 0x17cc2f582d11f451e763b8879d10f200dc41d882f18c12196052805e905f003441a883d111620bc229854b006e21946408cb1075e0d441ab881290cb00dc6408229196520ee41a883d111620bc229854b006e20ec658486386de00aa40ec2f110e9206e18a8321063e09b40d981908fe7206c40e87f30212219240ec10b1039206e40d88f9020e218a2f3c5e71109222e2238adb080d2216168860290f300dc43c40f781ea03dc06e8191032622060ff81b290f706942b2487998c2003464f8caf06ba21a243bc58d0c1a2c742bd85c103ae28ba43ac2f3032521ce30685ea90e306a40c8486f8af221b62ae85ea90d30004374833c90bf14340ae48538af215742f6484f8b1e075c2be484393da085a420c5c5127216fa41fc58f0af120ee10f821d05e209341d7858d107615e40eb880f05460cca41ec4210276030a41dc3af0b1a15f241ac17302e202ea417c40706aa4094205842115b6142441b854b02e602ea40fc3e306a11f9e22d84530a9627ac4f289bd12b2272a192c17d064a1a7a0e3c1c9038e0cca3cec7710fce207c40c87dd001a00dc3ce8c81105b08a4413882b8dd220a635186c50fe91e763ed87d70f3a0d5c19e86e51ede0ff465a843b187d204e409833c904f003425d833d07120d5c1a98351084a209c38583fc904f3d74395817d02fe168c0ca81bf0bea063c412c9d30add1e761a983510a1e11ac244879c904308a43fa47e78fce207e01b8cac8fcf1dc43ee87e7103300dc65947e7806e327c01b800d100a30fc3eb8811067a1ba43628c8104521f9c3c648138dd21e3436287e690230d746574805801a2afc4028cae901b3d747aa872b02fa0cf4403c5530b4120161ae8aca9003123c01747fd8c1a17023fdc6a10d861fd60be87e7832a3eb410a47df91de05f23eec03718c11f6e130821c8fb309a43068f970322170422888808faf097c10e47d398d2105c63147d1833a1ef23e7ccb3082e32b23e4c4930bb51f06114878c8f7b09240c38a610ebd1e9e1db83548f43112c20f84068f3b123c06046538ca61cea3cbc0c10f0703ac00f477f9ff20cf219fc35d067d1dc601b877118c11df626e854a8ee31dc463947778b8e25323b8ccaf0e970674006874b063b06dc18e474b8c720ac239acf5d0e131af47ad47058d4e0ff236ac459080d19de11486768ccf05f42cc855a8cbf32bc0ce835d0cbe06dc080465f801a0d7415886498d320cf2320c4251f2d18f614e89ed1eb518a60ce835d0f1917ee21282370b8e170a2ecc425129916ee3de85a08b2f123c1a7459386ba3f3a2c3c4391fd515d61ab896282db05b4448456782d6255a2b2c0072015055e0b581568ac305ac7ea453582d6165a049c621012514ae0b585348a4f0f448154271856e09c2198c6210661147e0b5864089b7002481944cd8006225a238c293018d016e243805a835f0f8483141ad835e0c9c0d643c58a0e24c21d2c3011fed024617b809081bf0bec06f438f892640a2181c3031ea50a5614a890a86f7123449b433f882e0c2e50a843711750c26003836b06790bbe1f480ac85db0d7429e42c989a20e3a08ec0f51f26047407042bd88820d2215cc2690325092e131821c8297120c2a685d6825307f40f040c789261782048c5e90a16185a02dc2810bad004629b816f02e20c6c19f801100b60424085814b0122031c28d851f09ea1fe40948801057a17e43bf874520ae05c40ba816f0f2615c483187fc825305bc0b8833f0022016c0858109018e147c28d812902e61f5c14081750f2618840b285690fee15ac3b28047071e1c1414d82c8818f0cfc02d829b02de05c419f81290022016c084817302161f5c24381750f261884125874b05da1d9415c81f3018e149426684cb10021fdc2b185870ff9031e3c1816f02ca05c429685f9018e2002176c17102ea05bc3c9816505da14b41ed83e10fee159c3fe42ed82de05c4176424b82520cfc008805b021205bc0b9817102161f5c14081750f2618840b282c90eca092c176c4cd099620042b687f684970cfc0b8816f0022016c08581650252188408481750f2605cc3eb828105921d94243824b1002159439a87fc85930ae40f987c8849704a419f801100b604240b7817302e2042c3eb8281090e05d43c9862102ca0af42fc87c90f0207ec0f9872d0ffa1d941ed85670fed052e094833f0022016c084816f02e605c408587d70502121c0ba87930c42059427b82e50296200426682bd0bf21e043c1872d0f920f6c1f081f30fee1ff42b387648297016c172801109ee04a419f810902de05cc0b8810b0fae0a040ba87930c4205940a584cb0fee158c2b687fd0eca07ec15c86d082970cfc008805b0212042c06382e509ee04a40b7817302e21f5c243862102ca1dca063c17102ea05bc3c983db07c21fdc2b187fc80b7004419f814b020e1f64125833f0022052c083817102ea1e5c063882d07c207ec09487d90502121c02d814101e219d43a2858680b705d40b8879707c207ec02d424b82ea05c43cb85450a920b22063c17100220cfc0a5810709f204a43ec84870c42059417680c7100a092c2968fe30fb20a042438329065a03cc00781b28593003c00a837d1049092e008833f0296041c0b881750f2e04a43ec82810c4205bc1ed83d5104e20a42b3880d049607cc04882ef0591031e19f80110252) (ReplayFast.packedGroup 6 0x42260058bc2a10f049c842c2230185420e01b8bbaa1030edc1fe842506a941fe7328e13001a405283ec243128527a621b8acc877f105c1df89e886170d7418548eb86ba23aa83dc41711d52b360068acc866f08dc0c641c988720914834833720e622140e486c30de22874085c66b0216035a83cc35d0e2d1efe1ae87bf14a13fb67f685b2a0ef12242e141db84ce076c0c95075886e0ff2839c6f30e26072419b8abea0e3002c0004f6d848a3db2837c00b177541b614e9014a0d70a7455e50698876091431b8f830cd61b0406b810b1439419e4f68a1c905b003420b882c90970e344255061853a4182831c5370a8a11ac55a506184862af2411c1411045044e0a08112a0af105c7ad86c51ea52c7620b8b1c8c3318642f550538482091472a504b82823dde8258636929f05047bb86368e0b253c21d8704a0a318743b9504f9fc61e42826c00b1f11412e33580d6928b105c4a25049800e11a23a0c4170e8100668068018a08b0bdc30c504384821a2a820c46503d140fe23285c2a07b094c4384fad832a3eb410c503380162efa80ac24120291f3e003836b12c50e661cc87cea057003431e43bf8d461b1441043b1877e0ec42a5445f88be0efc1aa501b882e00341148fa8a027138425f500b83a20ac27fec45f077a0d527fcc60d10de17ac1de83af0bfa152a7fbc1b902fd3fbe07580be9fbb049c05f4fd5882e24aa7dfc223024e0fe405f80eb01a105b626c816c9f532034316492b80023d4a48ac1e90782077c54288031f3624544954f9b83d20f040ef8a85100624ac01283509eef19fc0894945887609144a2875e9eeb1c4c3b04f73889a3d961b883528e1f1c3c1ff4f538e2a1ba458e4c51914a1c4c58eca0106792b2e7d48130937f0a744df4abd83a218ca17ac2f502bd277e0ce89de95771b5c38383a68e4f1c0c393430390be3dcc18185f29537035c085821894c3203435e4a5d8372085a528c35d03911c5e33281c88837106c55e8abb0e2d28be006800b177924f60a0893c8dff1bfc15e4a258012070c7a549fd873e27f2511c60d0be5287e0ce84da8d37067434d82b09437105c55f4a1183923dd455f4a078282035a45dc439082e22ec0e442ef84120bba4f5c0290c3600ba4f2cf5f042d272e20b8a50903308a440c46778cee3d9447c49c58cb601b24dfc1d11fb926f61148f890d421b0c4abc17f03723d6a49ec44101ad24de120893183362476487817c92171c240a0890a9237171c2ad4919846e268a47cc19d11f1245e0c98285031d2456104886492270734481490b9f3601b2481c60d0af523e6120818691eb08dc07580d4914f088c0be489781a2035c13a80f29123090c0a6488588723ddc0e44877832a00a2432c18f03260a140d94667834a199a413c2451fdd206e13481908c8309a432048198d4205fa3f3c41702010e6e1af841707351f761af83468ee30d7c3bf470988720d2a2c8c39f0efd11a6317830887370cf42e681c988720d22053c24d0325015e297853908d1014602b822300a21dc48068709111600dc3ee845908b6029c11a881b062a0b5416b81c904da064c0c8819518c200340be869f0d82164420680bd0042017c1cc839b0fcd1646006878d12260d5c1c4882506a1029e38487dd201a088c11980a70b211f76445822306a60d54203840b204a2ad41ab840d084202dc284854b02ea271401481950f1916460c98191044206540ff81b3103a0ccc80d89c513b20d5c206878c814f1c2422c900d10ee08cc01b825904361f740e3833308a6222c40c88f50a960e6405385910ade017c30180b91122102240cc1a7104e063a3eec011078a27623e7c39b0a951c2601b87cf006a1f7411188650466206465e8cb918a6320c406829d0e1121e607a8f93152e038240cc00d103218b2432c0370fba4034111865f195a206438583fd084a0d4c1ab878d032a063c0c882f90666209e0eb8cb090333d544138818900b06747a7465f8a7e151421189d880a3015c32f880510f21034203803710ca014464f4865a01a21dc07b828f846a0b5405e4051900a21e42068407081200dc63080350a0e014447a8895098602f40b882d5051d01464028879081a101c2048037201a00d4283805108de221411a832305aa072465b884507322192028c48f091602f4028802a910b112413088852052088404885c0851f0ddc65888a7046a0a2c14782830ffa225c65a48a7846240ec7d7846f066615041e3884e912f32cc6578b0306ba17240d288aa912b0a342478f9c910b08cc81d82610442064c0ee82b291030dac0d2878c9023049c0884805910a00dc4028c9e901b00344064805806e3184656800d100a00d4806887710223144640833d0dd20a743628f5b196521de12f82210322064c08e8880900b201461f479d957e001c1af8aca8cbf015c3ce865f006e327c43b8037081a101c212822318c232bc006819d06ba05f43e2834890ef00dc639479d910a197e01b8c9f006e318432f8c72898b098c7ef413386be1e3202bc7710f3a103480988770266221441e8407006e222c20480c308a6131402b80550a96224665883af0b1a15e42f1856e911f25647f6875e90ef404c20681330186030409d8139052a00dc44284070812141c07b848f0986152c23788771961221601b87ce90eb0d7c4b1483b84ce07740c9482f8b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a8c0b8817303ea06fc1968323039629a401989dd065e05d40b9887700560e944b381a506d604021d2c17502e606fc534832d0646072c01a803313ba0cbc43b802b0f7615ac29b85490a7e181c32e835107920e9483184bf10e50e961a9817502e600ac196832303961eec2b581bf06360e9422c81290da60dac4b7869b83a21a6a369c101034a1b4a43bc54502ea15240b9835706fa21dc08043a58a6e05d4196817300560d441a9886508b207341d285ed052e06f435b88ad12e919762a281750a9205cc1b9802b0f4604040d289748c0f06fc1968323039629a401a803313ba0cbc2a2853702ea05bc2a4817301c61094303841d08ba0dcc1e3802b0f46040419e81a50cba1b844bd86ed12fd181e0b7817301c208dc29b853f097e42e43038fbf14890cbe518817102e602f4206817502e611a4000896d0dd20cbc01549dd94d2003451649c981c6100c05e47bb8a6e14fc26187ba932308d441a49779322260c4c3829d129d25ce19683230395197618d81290cba27244ee819f12cd19760ba816f0cb91b4e2a283290bc205d40b7896712ee25fc4bd85c90da521860e881848f770044191831b216d1e8e4b9897706be2a2232ec8610cba1eec03487a28cbb05d40b7865ca1730c8c18d8011006a0aba85bc03505651b2e36585d6a16b0bdc15950b38a1e11aa4ddc3650ab626ec1a450b1a14a064c17f8332a15f0d743f24aab955600c27e2c2611f8a1f6a856c40b08121224287846ea157098485250a98bbe24d4853c493080d42960c881ff0325428e0d381d5031d42862478495080d427e2e09031213b1234814509b891e03a279fc48b1e7d425e24484e70a95425601a80370985057617d80e502b94246151821ea003132c253c4a70db10ea61a183a88e4340042c444a78e42129a847c11502c119ee1fc84a4841b0bc4137410f87ea0832069c0d30cf6043a05cc21b0816102405c812500722862846c5c906d6174a1bac28706e9422e4f68984a1070944118821ca103077456042398ca2229400f8239067941fe05d80c109d204fa448c43711210dd62478374a06f1374285854a879740dc1e5418d84b206321bfc4df06fe130a836c4652073098c2e240e7925a1174131824b016e039a818c2610b8940561109039043d31e6236846b09160d4256bc4ef027d2a6e07a80e2841b08340564a11892e176a44ec3bd1139251626e84890a0e152a485c4171599221601b803d1741165e24c85968a3f18c47a3894288270744821423981d62aba0e4d0150376410a066c945019a10e4485835d14a2284445d88850dd61bbc37886f50826103c0e484a30e523e6433586c120e22a6c11b823915ae000400680070a3e31845428df295af033421c890b06ba221452886f10cd61b0454d8241128a36c4006871692172514485800d1be1242e4a28df1112f18f4785451fa06210e40a0890b01a2225c1d0851f127e15543118724928b03344a2835d1422294437a907108720004006803b081a00dc5ba829d028242524a2c9450016003401b8bc0928b03342c38417053a00ec56b8cc4921710e40a0890b00e203440f6851f11ee0f842aa470f806e2ed2066c0cd001a41b463c8df11be628bc0038b25006631840a08a2d053a37d420b89450e1e37dc6fc849f1ee63fe2836cc79019a00dc01d800d00162dd40a08bc3076e1e9c1a8848b17920334005800d18f22f045e18989053a2f1420b89450e1e2f1c24f8ff8a0372dd47eec03b177931e6066800d1bc20334006800b210503360668fdd18f1404e80985ec9fbb3f5480d906d196637d40008fdd1ea541b680d89151e2220b46f95069922a3c5255bc507156d3fbe0938feea037425c31e908c9cc30b341574c79819a37840668ed720363b6a3e9c97d04071a6418440cd840603348488c7907ee00ec3e9892a98f331e4730906895170dac0d28a8a9fbb18b47ae8fdd046e06440ca817d04262b5a7eec6370d8218c47da86350cfa10340a0904b019e08541fc80eb04463f740875069905a00ec01b8b85038641a438a86e919960edc3d38351084a0d5c200827b0a7941a614e863f211620cc0de4c79905a00ec8488cc496f7011c00e40cd98f200ec14e80cd15ae317a066c6370d820a7410c82370c6a1acc000871504061b7c1ff83fd0712127c0668037070e0f641cf8193039a192c0de804916f531e6101803b18f2406c6538e619cc218c47da862d1eba18d47cc80010dd21c540a084690dbe0e241ff83fd067a127c21583d7070e0e7c325806d039a07b40c78193032a08dc801817d019e011c11288f69cc30a7456b4c798c7a3bb2101c20320da41fc834803b18f23984000829d0e2a2b5c840507fa0da080c71f843b048a412c8474fbf833a1f2a101cfbf20fe41b46de82031b6d41fe7df906d1b5d3efe83f909b20da080c00087150eaa18dc36085fb1cbd080e01d820295af18dc360866b081a05047df4203876e183480e85810406078418b82f915ad426e8368e39203638f283fc29d0c7a41fa84cc49f129d425e8368db09ea33e243618f508217090421c86371f06042c80a50958cde1b1410b80d1044603ac0605093824e03ac05e5091828200047c486371ea61b0c335840d053a3efe4a783d91f7e085a41ccf4d1071423e01d8c70a11b41b472445fb882e08a42d083fd0bf60852845c6c51ea1) (ReplayFast.packedGroup 6 0x178c2bc47af875e0ca23d6c19b000a181a3b2c00d149e05fa0aec15d02c11b9e27380c28d9f0f3c1d3430588ea0c14392454f89ea0f3c80045358ae217aa13fc27f0a9e175a187c1ef202d09e623985410a6a09e4007830f11ce1edc31180af0162010439184ff09f6216c03d88e4861f003c239854102d613cc18786cf0a5a010434680b10b96235c3d6430f81d6188c4748493017d09e6239816b0dce13cc13c852d0c460c3c46d8109060d09e63468fe30b9603cc13c88c28dcf11cc298816b11b2233c46f88e704f2188c18380f30206041433a8fe30eca1914293816111ca018403d87b5013707ec04d453588e605ac31082810f5e03cc373893f0ede1c9427988df11ce15340a5843d0a691ebe31085c7084a11cc2988541001e1ebc02087230d9e13fc27d885b0f6e239403d80ae8f5f05ac00780b10f661ebc3db84cf09e61ee431086d91f220cc406280c9025a040c0af87648f73238c00a87b88f6f237c00a87b48f5f1edc47083e10f5d1ede00a83dd0f6d1ece46e80150f6502e625c8fdf01721d1a3fbc26908ba03a408f840a8f8f14241aa405581ea02ec02a82d920fd1e960ac80e28f271434289840a8efb06247ab80d68ee3069c0d483228cbf1224233433986ba0ce2321cf85030917561f283f1203915d60cf85648033001c3b84011802200622a5c011212d152600890368a8b00444a243cb80220f2a29fc01121610e660088398876300441d8443580223fe20e3c011038d10ae0088a3c883b00447bc43c9802225921d2c01113f10e7600888568737004442242ab80220aaa199c0110c850cbe00885d4865b00447ec43298022152a191c01106650c6e00883550a124094203888b0ef9095e24982950bc2095c072429984d2064423885c283eb001c1cd41b5846e10943af417592b617ca0b9c00b215d05c6131822082df11647b0416d8ab2156c1f081fb090e23da0b2c1d10c0d05162ba835080c7088c51240438d42136a008c06300220e5c0218145001a002c4c44145808600441c4817102e607d436f414387121b7a031c17302e2004402180bd081a018c1c4896112e9018e0ba8173008600ac014819506ae05c441a80bd044610343c68a2c8087010c01e80110a9214fc01a839c808729a401b89951456070c4ca832302e61f1c83f40118022018c02180371329010e0218323065a01040e540438022018c01e8a0d0ff2010c0a0803b139d010e008817502e2017c021899480c70044534404984522892008c01100162054008800b001a00dc4c440118ff20c8c19680490082050c00881410396010a008c063002200f432f8907081a0004374817502e60cf41ab802b20be25a20a1c063002205c40b9803b028602f42a2853f0845050e25b8a49070e10941cf89e1076e19c44ea40cfa06209844a4404980c6004402480cf00762602067c03d0286033c4c4414380021bd41c3887f134d033e4c387f90c623ed432d862d1eba05044ae841d06520c8c196831b093e12dc0a189771062253c4d082970532087c1108223046e05f47a5904b019e09f40da842b086a0174035816d0dbd050e4c387f90c623ed432d862d1eba050420e849f12ee253c14b821f0442088c11b817d1e96033c0da801300d5012601b80118286018c0b88173142e197c1e484b914b6004405d82970446210a021c3a502ea05bc0b880490fee010c3d2404982ea05bc0b88049008e1e4a0a1c9d9102a1034516832f0ff2413435090710dd2059425d833d07160e344af8aad1546070c51284db06d20e94116822b034205140a186da902b05d40b8832f00be267a3f8c6a3114d1f1e11187c68f3f10e47c1406380c629ea29bc43b1f050e960ba816f02e221643f880450f3d018e559886b102a00ec031800b0ff227bc1d28387007a127c4a78a28874b1fe41cf864b007a28a2031c03b102a205c0e689ef159e074452a83a5076e21dc54a87f9083a151429b854908de2b642208ac706e60d7403143a5808225cc1d2487784c2064a40ac81510ed21fe1cf89a5076e24344cd487782ea05c4197805f137121ae40b8297002214dc29f9095052e087c1118a3b144a26e2418c141205e18d240bc3290646264240ac03713711fe620e87f9130600dc4fb47f9883a27cc004883504463d2c20e81c313e51f1e0048f4a8f870a740de47bb828221aa3d8c22906491ea600e87a38c9a18b2356c4250e79018e0ba816f0f8e018c441465d8d5a0622303c639030910760b7817301c2181c00887a30cba107452d465d8cba181c008816f02e603843d1c21b1069198637886fb0ebd1976303865c874b05d40b78171074a19843d188bf008620523d1c06300ce22223ccc00d02f919763d18010883b1074303c65f02de05c40b989c8883b0844191831b00220abc32f817502e610743d4802b007a0cbc01a80390a9214dc1e3860713ae14fc2a4839d02ea05c432e8799133d1ea62a2854906e51e8e191831b10611e6e002819b1e9d04ce20b81328f2b3d6c00289ec8da706541ab814c874b05d40b783a50da61e54024879f00d21ea23cac17502de05c43ca80690f251b4e0b78171008e019402287f0874b1b4c02283a48da705d40b887b100921e6a32ec17502de1f0c43f80651245181e30387a314c9181e3d18a6f06ca25c21e4c2ad097200421d2c16f02e2205c03187f8865f)) (q (ReplayFast.packedGroup 6 0x4b20aac28102d21c942b38723127e07ec02080f30f56003c058415385b60b5c00988c50aba23441ee802309ce152c19488cd092a13f42d3852b0fc1051e17280f189fa169c7de40df85b60b5c00988c50aba23441ee8023010a0b7440582d111860ad4190832909d6139c46388cb08fa025c46a8577117a41742c540af85b60b5c00988c50aba23441ee802305ba202c16882b506420c542a588cd092a09e43f0409b919611f41ee816909ea23ca03dc68d0b95016650c80df00f6040c3d5801500b1025e1eb81690212153c27b887f119214b4030868d028e05540978855008a01ec3d54095891e02fa042c2d705b6188c2ae88d080cb0c7c2f0402385ae0b6c16888c305ba202c078853109e214bc00988c502d20ad401187ab00ca215417180850f22025404b852d07a22324196860a812f0b5c16d82d111860b7440580f10a6214bc462861d11aa0cb42858511119204944668343069e284a04ac53109e20b6c16b831f090611dc46988cd0bbe14442d28f9511a9021615a83210d1a051c097815500820184056406581e205a428c85170a26235446488cd0c3a416c293402385ae0b6c16888c305ba202c0788013118a0ad409683df1186202c29884f10a5e05a4341868d010a3ee404a885500ca2324196850f11aa233430e84770a59004e16e82db05ae202c16888c3056a0db401187ab00260ca4078812d1186202c19480f109e21a0c7dc868f0e3e021404a885505c601940a988c9065e0cb428488cd11aa233c7ca843b09490256278851911aa0b9430440858d061c7c3478fb90d1a230c40580f109e205a420288cd02aa215428685190a2e233c46a88c90c3a0b947ca83d5094a10a4296401385ae0b6c01187ab05ba202c16888c3056a0c542988473092e122c24c88d3119a1f84140805d00c2004c4aa80f3008a19d446386450136222202ec025025a1a1c49f80ef0b2a03140b18854804b040c45f401385ae0b6c24c87e1092e234c14086210916233416e880b08e614c40b482d111860c7c15a8321062a01840098045012a025c4638025025a172c0818105119e21540af80c5066213ec27e88c911aa178c1bf40258d0e0b1c7c8893f06261b642ca82e109f6215445e80851191004e24c87e10026227c007849711a60a0424588cd08e6023434186870d7624fc07780cb11823dc40d888bd03020b840f681d280470b7416d82d7101605a416888c3056a0c8418a80230fc201742988473092e122c46988cd0c420a04012800f016202bc020808d0d0e0b1c346893f0b2a215403c807b117a232418784fb11a214b41e78552804b0a04310830712aa040c0828041117e2154058807902be009445e80c5113e0b840f5815680bb0b5c16d80230fc20db416e82d1056a0c84194805d0c3602c4030800f004a227c13e88c3101603c4183812d08f61a0c466868f080903c6082810910aa1434467405d86da0ca416b82db00461f8402083d3001e009404f889f04fa00d416d82d7056a0b74405805d11960b444618315117e04bc34186871f721a3c49f844510aa144c0ad88cd018a11ec078444589e20b6c16882d711860b8c0a980c90d2e23321e9c32107a5101627888c30a26141c42a87f302ab0b8c0aa40238642008c05883d3806602ba1b6c2dd05ae1b9a095c45b0809014e16d82d7066604ac46482d111860b8c16e880b020a0c84263852309aa136426788cb118e233c28485450652233424a84910fc22314064828102a61a4c49f886b001e00543d5805301610cce16d82d105ae230c17182dd10160414299854106da136426788c7119e0ccc1f783ed07c623143d588d1119215340328155208e1a521b6c2db05a20b5c46182dd1016041415a8691079a14ec46182e3020a18840b4815506da3e4436c848308f22314466832f07e6232403287aa86db0f4c461412b85b60b4416b88c305c60b7440581050c4205a415a8321025623341b684450d063e447dc868f02aa018403287ab015e003c34b88cb08fe016436c87e107a2008c462469785b60b4416b88c305c6152c288860b8c1223521b6c2d705b604ac46682dd101613541b684891195111616b82db05a2230c16e880b07a7041415a812c82570b6c16882d711860b8c16e880b020a18840b482b5064211e4095868f088a1b5c1e983cf114d154e2b188c6888b0c8415a82d705b60b7440582d111860414171812b0d261c7423c831509aa133c46588cf06da14c424a84910fc223140648343088a16942d388d50bc618521b6c2db05ae0b7440584cf119e131c3058328825711e40aa815300c2019406487ab0fc202b405780210082003c011889f118a154c1e8834306da1bdc7c8812a8c170b6c16882d711860b8c16e880b020a0ad419085070a16233446a85a70c161e243c78f910d2e055403080650f5602b4020812a917f04140848855119e22b62868160914f231c444c56311a121fe1eb86d91f2204bc0208045015a1eaa43bc4e507d60ca22dbc4dd0806047c26043e18b6e24d204dc3e1013521ae06480f090b71154205485983260bfc42bc0e101ee03a2422c2cb05e60c8a421c2490882035241ac00700162b82413c827143920c622e80e4902f349c66f82291a05205659e835d167d1fe653f87b986ca0dac73344678a26119a3dbcd091a320dac58547b599de33ec21b8cf28f67) (ReplayFast.packedGroup 6 0x231c46488d1008a04c428084fb09ea07ec34488d5119a233c32285e307c2026440788d300c2230413b802505be1b7202cc315056a0c7c16e82d705b60b444618013002a008c40588cb09aa0164012812d0d0e1a243b4870300ba234403288c907c6016a032c0130a660b5c16d831f062a140427d84f50a06235446688cf10aa178c1f08a190c2a234c46085a504ee052a02ec2b505ba0b6c16b880b002a232c26a82d100260c544618059004a04b4344870307da016e46380450721016618a82b5063e0b7416b82db05a2230c00980150046148429983cd0a76202c0b4806100b2232428084fb09ea235446688cf0bc60f84407861711a6230413b82df00b623441f68573118e00ec45e8045098607b408186dc80b707ec2a68f8e80b30f8c1f388c711a2011437c81308047202c02988cb09aa14cc1e68169017e016446886230e461b5c29680450e0e1a34463812d07d6040c0828025118a2154030815f01b623341d4802280b3022440588cb09aa0f341f883ed118a231c02f8335008a265c39140539196150428e847d08fe11d446288d3119a0fac1f983e1118e1eac46a82e5026207e4341401580260b7416d82d7101605a416888c3056a005446883f107ea0fb446287ab118e014c294848308ee234c466837b08e2230444f82df03ee09cc565405385ba0b6c16b880b0026005446883ed118e13641f388c907ea1eac1f888c50a660f340b482b502621a24346864500a614b4293850109ea140c46688d5119e21542f185b680a70b7416d82d71016004c00a88d107da231c1fa87ab008a0fc446283cd0c420c44469809d08e2005c44f401580260b7416d82d7101605a416888c30c46016446784cf002a0fac1f188c51192014c466807b0a4d014e16d82d700b2233c16888c305ba202c2e582db05ae01644678013002a0f8c46484f507d6231416e880b099e188c2a083cd02d20b44461831f0d063e447dc86d90906234c2ef83e10b4a219c46a401585b60b4416b88c305ba202c02c88cf0212133c00983cd056a0c54463805309e613d427c88cd119221541f483e50f56231402281fb025e1d0c34480610c8a18ec04e80150fc1014e16d82d705a2230c16e880b00b2233c31180130a660f3418a805311a60ccc42a84cf02d2172c7c886d908f2121c46687e101b624a431d40598026150429d82dd05b60b5c40582d11186014c46980590bc62354172805d118e136402d8151119901761e683ef07d60f8c3d588c5119207ec2a685010e41016616d82d700a6234c0098533079a14ec18a805907de0fac1f187ab118a23240fd84830a9a0e4c2c484bd0e7e0fdc201871b119a0d0c27d84430b4a169c30a88d480b711e43118013079a0b7416d82d7101605a416881471185016616e82db05ae202c463805311a6188c0098533079a05a416888c3063e0ad4190831500b2185446a82e50126227c40584d90a820f3429d81b30846100c05d88cd004211e427e87ab008a1c8a02cc8c709b2234c2a08533079a14ec2d28423080623342e1847900b204b4081802500763f9a02cc6870d121da43a2827f0bee227c7a088bc80a7004c2a0806480470f8c464401385ae0b6c16e880b063e004c26a88cb0046031c469402385b60b4416b802311aa0b744058013099e233c26a88cb0a8a1364463851b098e014c42a850d0652124424a87e111120a0446288cd0b4e230c17281e30295008e16d82d705ba202c00984cf119e136446384d5119615242488493092a231446987e111120a0418a82db05ae0b7440584cf119e142c2f186150b4a14942a6814b0eda1d142c2401385ba0b6c16b880b05a2230c18f83150026231401180850aba234402c88d500b60ca430084e709c2185c2f088cf11a6153406f809b1191016e16d82d700b2235400988c50aba23441ee802305ba202c16888c3063e0ad4190831508e6016c246849b119a1f8413c85e30c2e18542dc88c1019609d4077805d0cea2a143a281ab0f9a227a02dc2db05ae016c465847300b2235400988c50aba23441ee8023010a0b744058169062a234c2a6807d0e5a1b5c3b787490e3e025446680970c2a16942c4830d0bad025e16e82db05ae202c16888c30bc6233c084867a812b0b7416b809480fb0b6c16b80130aba234402d805911aa008c16e809705b60b5c46288d30a9a14e416e880b02d20ad418a842509e613ec27f849d119e232442a85e30c2e15dc45e81ef05ce230406c8163080e00ec25e405b85b60b5c02c88d5002623142ae88d107ba008c18a854b092602bc24a88cd11a6178c3f0854d0c2e18542d286c90a5607bc27d88bd0aee232202cc02300b60ca416d82d7002623142ae88d107ba021416e880b05a2230c15a8321062a01f4469854d00b1025e04a88cc80fb11cc0b4848d093623343f084fd0e4a14b4391893f0d1a01040968103020a21540af80c501da003c00a80b10f55016e04282db05ae004c46282dd10160b4446182b5064213ac27384e1118e232c467847d012d016616d82d7002623142418023010a0b7440582d111860ad41908059065213ac27088c7012e233a02cc2db05ae054c46582d111860b9400988c50906157446883dd010a0b744058169056a0c8418a80f1119a123c3f081550a021414464885500b223042d4856100b607ec0f787670f5622f47c8807d004a))) (q (q (ReplayFast.packedGroup 6 0xb7e1bd860d203a1124437858d073509de2d082df04ee1b2a20cc41906b60cf2161c5a10b3a0b0c2fc461f8c3e18842ce408980da034404480eb005519be78586458cde396c01b8c270c8a00ec66246459c0a070c763800d03a23e2451286ab0d6e088c4a181bd046e1912337c66f006e309a33ac9e51ed519be70281c31d8e00343168635144a3d74359822309b606540c781cd037a0a5c10f8e97053a00f46cf4669838620e2333c19b02c9191610e82131d2d18ee7c386a30f3218ae2d681868c3b092c131860a836b0c6c0da8094855f0bcc02982ae802b0bcc00a40218042038230cc2850516087206fc22313ea037a214c771031d0a8e15482a309fe0c8c41f858f085215ec0fe856e850f0a1c146821c80d33ddc00086f5069601a4345461799c2353c4a78c628c1718347cb8609a13a1702300d091043a093419145e7844217c410f82d705060c8a2efc32f064608c4127821c8baf0e5419442db88760b6a2e5c3b906510a461488ab88b73064c48b8865063209b22dbc5c9087609147f689588b5319a450e45a7853a044a2cac35106aa122c2ca843518f112be25784348b2b1444283886e813b252c04e4591873215ba2c5c00916f116264e085208b0b12bc43945738eb23dbc39745679ec624822b0cffd0c1a404c5114553992e074471640998132030a2a7c2290a4115362e490070ebd14b623289110a572a6c07a851702b914a600289308a4f02047ac45258a1e27c20b0cb7f0386318a056c3150642058429980ac8a470d7419c8f7d069114860d2800502f9016e240805a8a3b001c43a4279800609e228dc7b91029146600688348a1b003419e450387ca3cfa011c2850045137e1e083508417137c1054501892221da27fc4e10bcd13f6002866687bb1d7c47685c90aae167c51b855b07ba134c175847d069614043b944f98b8614442e044f7843a02dc0704169807605a2275c0590c31136601d802b006e3fd226ac50f0a22160225ec50f0a2215e2252cd3b1b463b2c0668f22812f122404b449b86be1cf2243c4f5090d12662ff85ec892f2e741208bec891b0f940ff857c842b0b7c10a44878d9e132c4a04483801a072223fc7b508fe38fc21c8e5488ff10ec2208e3688f3074472c447385e607bc157447187d200b2222c5112089110e24b837281e3001c078442989be14247db421b84360b2c7d1440587aa2d340ce8b2e82e3098c0b8845d01221712133c60d2169095613382550645026604c840687eb12dc1c343ef914a1c4c58e43ed84be429442c832287c30a942f643df83ba16021eacb211bae067c6d643d38c3a1b421e6cdad1b6a0d746d743bd833606745b643a984be0c6a1d2caa70b9a247a1bfc19d12390dee4a683311f2d0db61c3854506a90c6e10e831b04410d3e1ae82bc86870d7439e433386ea02ea198c37b214e24e218dc2cb103a429418d432f8466424218dd00d06450c4e376863086231f6c130903b0442024484f430f86ba04b448f430d86a642cc1a8430781ea038217fc91b0b850bf61de87ae85cf13a4211416782d6059c21c863105c73ed406842e188ca1e9a16dc14105ab1d7c06b866f0ec50b460068007106a00dc59242b7924e0c8a14fc5c90882091437f429986ba2852147c2490ef90a062a08fba84ff14347f04279811627143184273a1061f6c13090ab044221140c9427188b20252132c355204a142426e8adb0651085615b821304e21b3414f41e78602079a105c50907c60ca20fdc417001a242c114833d1ea61b943628733042a16ac2d041f9892641da0fbc43901a907be18a832103c107b6114800903861fb20f5c28304d60c5411a41e38436276a033c067030905a607a816883a72b0413282ff01c106c61fa83ef0add06be20685910af105a60ae8a9a82ab03d40ad40f78d421e6205ec0f7018202f4806815482b700bc01483f306e5055e14780c082ab0b5411a4153833a090c487879882a315f40a5c0450af1051e2e4813586d606943cc8131a042156a097c45d0b8504b62128f7b0679045e19083270469045607a80bd018204d408a823505060382084c0e5052a170a082c44f1ec903c61b581a5124903b66f182291dc9037e4be85d30d56166431540db834a0d940be869d1e92193c3988349003e00742ac855b08f20a0407781af01b31d1433a40cb9efa1d7a063c45d053224b2058c45b012902be0578d2908b63b72057c45908ba345204dcff30179026644a80bc812f123c05e406780ce007204ac31b0815024e1aa90250659021612f819280fb1e1431b407b85a213bc08b813e80f3082c142832280cb0e1c01e88ac80bb00f40b0405b82d613540a74059855217cc17e822080a70c5419081e6808b0c0430a4025876e0e1c1ca83930abe0d541a8889d09160ca2011c2f107490056168832280270b6c16b801300461eac00a88cb07ea23443118315056a0c7c16888c305ba202c02984d5079a05a4022852d0d1a04b4082802500e62152022c2db05ae004c01187ab07d223241f988c507ea234416e880b002a232c26a8533079a05a416888c3063e0ad418a850109f613d428188d5119a233c42a85e307c2203c30a88d31182169413b854d05be052c7c7876703de3e4445e812d00f20092011c01500260b5c16d82dd10160b44461831f056a0c54011852100b223141f583e507e2) (ReplayFast.packedGroup 6 0x674169821d17d62f841ae82830d3a1b840be89cb0a1a2f942cc8a59061d0b4e006819d04463d343cc42839e8e06140e687311e920d7448f83470ab61564212839f0b8e251c2c185c30afa30ba113c23700de09240fbc01517be2ff40f9c21d00fe08c405ec21d04420b2c531826717f101fe7ef8bfe80df00540ce8bdf171e08741118f4f04420014573811d00bb00ec5f9401584221a1c00a805d00de00140068ae717f62f340ce86770ace2e3c11b824301ea3e4c1838bfd08c601cc365845108ba0dcc29d8423022a026a037c05d002a1a1c5dc8bb5178a14640378bbb00fe2ed437b8bc5017a02541388425178e1d7c3b186c5130902f65da86f704222efc0668b8901ea02f41738117050607ac11a82d705a6055c232825705fe16fa05ecbc51f261b2c2128bc700e31dec7ba875e80df14641ae807f00de08dc1218241178e2e247c9845d0da101be835807116e9017600a805d001a1a1c037807100fe003411b8bc502060a7401f821917861afc3618f490eb21c4c5e480bd17760d741a4842514922efc8398299171205e63ec8bc6817b1e9c36b84250ef62efa038c03b145d01be00a805d001a2f14168868710e201bc5e385dd00e202f45428bc2817b0b440c98191001a28bc442829d178607745e487710bfe17b42f5811d093e12dc5c48f6d177d01c60068bc70b9201c203fc885145d01c6168800d17862a145178b75110a00f45588307171209143dd406f94c62f0c3068bc880bb00543438bb917f6017435086c31eb6248411b8191032a06e40bc405d800a2b9c03786c51eb6248411b8871214a064c02e8b8f12b22ff45318301053a2e945ff80391f4901760c980f51f26074c070851300fe01745f9406f8cda0014573822904221d540378071044e2e3c05e840d03ee07ca113c4250ec6089c3a88bfc844f10940d4866d042207dc0ab80eb01aa08dc04e8a6283ef10943aa8713081a168c1fe85f517ea100c04e85eb17fd02765fc860d17fd01c60d481a7032a1d5438986810cda08a41088227171e0ba45fe81f7081a168c2d085f50b8e170c2df823712421af47ae8179037e0bfc5f88abf17ea102c038809c85ff0d541a985150a0215bc2b88a8683ef06a4203815717ea03ac14a80270b860d4c11b81f717e10ba611485b711da3dec5fa422781ea3e4c0ab8269081a07ce4768bfc813b1d5411484070816103424f88ed17fa031c5c78ba50b4e024e5f9803b16f101be0028ae70422063c0c88075046e0be40758291052a03fc07a8b8f04da035421285bf00de2fc421c8bf5081601c45d2902316f2077c5fc4071807a12e475d406f80de0d540498b790aee2b44811803d1749005600a8bfb0dce1c7c373801517f608a43438071100a2f32038c237002a2fec3738f4d04521f7a037c91517f1005624b86870dce1be417f8bd9046e06440ca862d1eba05f4113822502f618c432d8193039a000485289ab135a0b2460485fb170a00541ab836b06ce0d441cf806f00e207cc174809c802b18b47ae817b037e05f411180010e761ba44b1850d0ab20e242068583018603042b7829105ba13bc19180150232180c18085f285931ba437a835d068e0d24176850d09f60f3c16484d108ea1c9a17fc237033a090c1208c3317361b2c604835d00021cf439d842505fd1c860ce8ffe8e3b00f45d880b1012a00ec5cd842520962e1238dc35d00021cf43748707884a3dec28646f9892e305401e8f51176117ee48a8c2c892f1b9c38f86870dce1c6c0ce81950e0e08a411b81910bf620342068417092e101c5e945fb8e0e1a1c373871b033a065411b8191179e1af438586f9048a2f6c1388bd307de1d4c2fd46f98e0e1a1c373871b033a06540c88bcf171602c45e986f916391c6e37382291e9d125e24b8241048a2f3c5e9845917b5125e11b849718062f4c5ca82430d96308224bc497016224b45e782431815125e1088b8b1722090c22c84968e0f1b9c114868706ba1be4195850d081a1c7438382370e360d740ce8bd30d5a101a383c22912420c9435f819d1e921c1c5e9471d8dce1c7438fc9ed12411c76373868706ba1be4286840d065608a411b88ef0e3705f434e8f490e62156c2e385c90dfe170c2038c208e0f101c37fc425123d1be637382290dd21a8c36289568dcf1a1c5dc8bc50dce0d74000873d0dd20cac19e8f7d177d1bde11b824304822f1c3658b888dcf1a1c5dc8bbb178a3e243b086d71faa2efa36ecbc3076e2ef236bc0b1012a09c45c484250ea22f1a368c42520f62efa367c36b0de62294184832b081a2efc187840708b22eea145c1b91e9501ce07a8a21005e082403981ab062e0a2c84780ba8d9b063c0c888f500e90b9e06080bb15b60b9a149c2950bc20a4c0ad46cb94ee0a5481f46c9801a059235dc4251599186e316864d0f2d05261ab814884030674124891c80eb00bc01480750402186a349cc2b0d262e0401d8c108d2f0d7c83d42a184660a82349c6970c621a4c608469797ee00345e046938d2607447a48f47069225440c28357172e06545fb888d11fa2bba34ac03d18211a4e21284371492306a348c77b0cdd1a3e0a0843901ad1a363d081548d170034000468797822fdc00689bd0cdd1a0e11b8c25185619ee305821c8c4319bc5e0800d0002309461587150dd2009458e84b7183517e65cb83a917cd)) (q (ReplayFast.packedGroup 6 0xa845d94023835e080c2ee80b1078a10342298447084a10bc19985c9069a2e3c3e88bcd063606d43ad87570d661ca439588ed0b3a088c24b85f5043e156c2ab897906ae160c194835107d20f8c011434d88a6111c1a6860306a10d36223845301620f142fc842106330d34229844701620ca41f4802d005618640d580b7063209bc10e45f98b92103418d81b50ec21d5c452872b101a12ec286859d04460e241ab85f5043e0d444bc832907d20f9c011c02d004615ba199c42f035e080c0588bfb1736003419985f917b1180e1b7842106510cce006840d016206040ce8fa704021aac11188a5043a087c28682f106ae09bc1438285005d080e20685dd084a06bc058842f066606742cc85e117f62e6c57982031f4d178621787d1171e15d456f4333881a177421785e117fa2f6c57a831b1102088c10f8c17007a3fc419945e18bba06bc05883c5081a114c22385e117f62f6400685f9863608dc38e8c148bc310bc0d785c90b4606d43b08757114a3d74394872b0b3a17d42f08ae7034a211c4bc85570ab606fc194858306ae207c2b745e1861214341ab897906a20ca41d78af08b47168c5e645dd812a06ba2d1c87b15c516665fe8c3315ea00341b580df110115de13186ca887f105c21d8fea885f2fdc0d786211821089e2ff9010835f01bc0d7822718362fdc0068c050cde2fdc17f843e844f01bc113842f061e15dc1308bfc8aef0c6c18745218a4213be3e288fa885f089c0378015085e2fac1398c32885f10bc11381af00de00542778be504e63082277c35d001a105c4e588bb0dc21cc42778bed171a206c13481950ab6171c35d85c289df0ea41398b9c885f089c037801517c209cc6054227835e01bc00a822717c2300c1d48c0917e22e442e4841708763ec43868759085d089e0d7806f044e2fec5fa830f0b9210dc1d48311171e2b9c18d82370ebe1c643b0839f0de619b43898a1501aa10041ab80eb093e2fcc1c3839309b1089e0d7806f002a00341ae82270ace2f941d484ef1729159e20b89e889df17241ae8441057a1bc437d842f8a2a16ca113c35d17d6307c1d48717173506be0378015044e13bc00681af0cde2fac6048c3306ba0ea45cd844109ae0e943f286a10e720e2420684070812141c23790a103ee06540d28af300ea063a0fbc00d02fa400c2ac8223037e160c10f84ff0add06be2778227035e302c61489b3136200340fb41af89de01bc00a842f087e17240d78be1171a0d7426b87390ab606540d2868d15c906be1d48b9106ba06bc26bc6f3114a1c1c1a441af86ba0ea42e4800d0e721d842aa8583063608dc3af85b1084a181420381af173110fe00a85f8885f13bc006806f002a10bc5f38c0508820c6c11b80010ce218dc3b18695073e19ac2da8bad0c0a24f46128b8103be1602217c4ef00de1724217844106ba247c37586f10e521bec2ad88f10ebd10be2e484ef001a01bc00a899d13322f8400087630c5a0c6c11b875f084a10fc2178407081a1b7c161cf550e56167428684d706ce1b647c582c28a93163c2bd4515846e0c6a277c22700de2fec18783a9171e2fc45fb8bfd0b9211041888ae7063608dc12c875f0ec219b43668771065e2ffa24bc195031e07341118177043e0a5c0de4311834a26ea113c06f044e09cc187c01517bd089e0378015044e09cc5f38be106ba14343708f49123e109420582c997de12dc5f140cf9f8a100c81880cf2169089e206806f044e09cc00a8bee844f102400a890706222f8a037c06f092e089c5e740cb8e721cdc45286fb01961432113cbcd001a262c4c681f780020b22090c263025d01be24b822700de3d9c3558bf1001a3e22037c497044e3d9c35586f3114a07dc03780c9801a0c3a037c1f7092e089c7b386a90df61a9439587290d5619b4379819d002a2fec5ef84ef084a101c20680c917fa17244768557088216c4037855b0446160c5c7860504b60d9410f8bf917fe2b9c2bc82ad0a4e2a6a064c19d1ece1a942128407083e102c39486ab0d02194437990830bc2170c1318b8f0a2a2b9c0d683770a520d94002801f0446032410f812110a11456212819d080e107c84185e10b86098c20585bf0a920d1c2ac858300ba0e7c5c78b790a2a2fe410f857d016e3f2403a4549884a101c20f90830bc216fc1ab81228a2b127c14b85e902262e9401e8eba8247101c20f840b0a92142c8418515016e087c2f4812301223f9c13383ad0b1a00ec0f7857c8a2b00ac01780a9035513be00a8bdf17f623ec1a4875f15ce0d5c5fe908309de2e3c07a8263106113be2778b7917e600f45038ba489df0354075802b005e02840d541f7844e125c2778bf517f614540028f670d521bec35587130cda1bcc00a8bdf15ce159c1a583490ebe10041cf835717fa07dc24f826317e62e3c1c380d5072603ac26c4567844e125c277801517be2fd421c8437171e01bc1318bfc8a2b125c113872089df3d9c35287291eba1aac4528f87033a0d743cc850d0ab2156c311859913560b2224bc22717aa30445fb800d0076147c5c042e983b2021a113c22717aa00545f38c050d060ba217fc71114350ba63498c28844f08dc00a822717962f3c5ec8bcd17ba087411182e917a60bfc206890717a10bfe1ae880d0dd60d245e8842514910ba600684171f510b4e0ca868c844f00541138237001a) (ReplayFast.packedGroup 6 0x1414161402397be00345f583ef17d62f7c20b887b15ca00343a988ed04460fdc5ef8beb05ce03d421f8b8c803f10bc013801f033a008c5fd80311865008e217801f033a06940ca8027004606bc02e8af515ce2b8c2e4800d07520c6c56f823708760fbc3b085b280bb017420b800d07de01ec5ed83a9031e02fc03a407b8ec21d4c2e488ed0b3a088c2fa821d043e0b9c11b828701ea1d7c2d8843b0c0a2e7c5cc8747054617aa02ecbfd179a17241d4831b171e08dc21d85b30ec219b4366401f804e008c21781af003e01ec02e8bfd082e003404183ef0d421e6411182e7017f03fc1868357016718bc195408381ea0b9c111878d00ef0d5c03b405d8166020c02e407780ee23f202ec5c9075201745e68b7917e63f4415886a517f21ca41db876b0ab502ce2e48083171e10ec3e88bcd0636096411b875f0ec21d5c38987291f62156c206835706a60d44186850f0a72123c20e809b05421dc2041c00d07de1a8439c876102fa16b42a6407b803e009c0118bfb1866020c018cbd907520c6c5cd823708760034018807a81072fec0068083173618e47d3408397f600340d78083046e2474049c223011f03d4173408d94021432041c221023a00c601d8c14803f009c21781af002a00c45fd8c3315e600341b5808317b202342e885cf011e03140498237043a088c0be80f10d3a193c7a38731003a007c158855907b603bc06c85f681270dac006897d0f96247435582bf0ca208bc00f90590d8d023e5ec8b9b1f4e254c3554083986600341d4831b173608dc21d85fb00f730545c2904b007a2ec2018c027085e00c45fe8ae700f62e3c21d87d1179a0c6c11b875f12a61d8203dc42f00622ff42e48ae7004e008c0d783a9035a2f34041808d06ae0d4c561807a811b00142e9855b046e1cec3f8821c80f710540d7835111560234404808f0446166c03d408f87522f3429488a3046e02cc070807f06f2149a046c08d0d120b1c3818781072222bc2b4905511710236047808d11720b142b588a0810717240498ac3089e22cc21184c70a76139427484e706fa22bc40488b91156023c1eb8fb28063009c011842f035e105c01883a9035a020c2e480931586113c4598423098e14ec27284e909ce0df44578809117222ac047836705821a22049c353156a284456d88b2810716645ed4031804e105c217803120922bd2018c417085e06bc2b28adf08760ff42f0870d0b461cc43ac831b046e1532013c023085e06bc5fa8c1f184200342e48031004e2bb41b581a5026a156c11182390e71009e0068c210106009c1a98425012601dc5ca830d0fa2123c5e981b106361a7411b87590ebd01de1a88a2100ee0bba049c35306a2143c04988fd08d5024e4008352804f30842e4800d06ae28442ad87390e762294351850d036205f420680270446166c06f807b917201ec10f4083801a18b40ca819d17a6063c0e683a9172a00340498355073e020c5bf864b175600f460740939eaa024c235830d0a1e0d5c29e8389070e303a049c531091e122c5558c7880630034610803101262f4c1d4831b046e02fc1a9830d06a21094247875f0eae3d7408d8aed036206541a641b182fa088c173411b8e523d741b581a509fa159205fcc210062024c5e983a9156e024c5e9831b049a0ea42e4826503622bb41be8f9f026a14e4111821f017e046c7f441b186aa142413283570636093412c8371065220dc10584e101be06540c789d30ade00440fe821f059a0c8a06fc00d0ab61cec351908502f9024e2e4819d01262bb406f8b9504921f447b384250d4a0d4c1aa8f5d0e520d5c1b8820b03ed037e2e4809315da037c082832909c613743ba40df88c21f1a018cc210b9200c41d48bd301262bb41b78351075e3072049c00d06d6037c09a40318a8214cc2359024804710bc0d785dd0046080c2048447084a00c40ca81a5033a024c0da81b1046e0c6c571847107362f720d8c00d08a6111c1008329073606c2100c453088e10940588201096e14ec5c98ba915d6412c1b78b7d07620d42100c53b09860eac1a8836f15ed06d601e8496812706bc058842f17f62e3c5e681b506361d8411b866d01262e9401e8bf28127035c0a080928063008c2048031095606c62548c18806310bc0d785dd0406114c22380b106520ccc0188237043a088c0d885c904022f3409a8ae306de0d441d78bd6840310bc2e48237043a088c0d780b104922e3c09a8adf06de0d441d78b9883632e6c1248bd880630ccc0d785dd08a6111c194842f0046080c2048425016208345fd8b9b17b200347d382010f961aac3528223037e22947ae8729043a087c17884ff04de06c41438285006214f41c481f680632fec1ab836b00622bca106c5c90ebe1d5c3b18f5d0e523e1c2ad8187179a0dac3cc8ae30446087410f80fd04190cce0d785dd08a6111c194833307620eac01f849781723062199c1af063609342ee8453088e0ca42178023040602c41a8835706de3e7c04d8237007a02e461a8ebb01971724065855a84071094199820288e30dbc238835086672ff4006831b046e305c0588b9d007600f45c3904b1765080e5fe800d17b6067460b803b02ca2e1a011c1af0bba080c0118bfd001a1084199434d9556063a199c0b1173a114c223842506520dbc1a8831907620fa418d8259170e00b411b904b0ee2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a6229844702a1036600883b706a21e9c245845908a605441c384a901b20ca20a8c39507260ca206cc3f102a102263ac87310b9228dc2aa86050b0615e2008c3b70076022406c8387096a12b41a887a709160ca41f8857d0af2184c2f180110add04f609e800900062c8209ecbb9000a2b9a008c0110251048e0cd83d48243105c7f5411d83361e6206fcbc5082e2ee206cc089076e00f401b83510f4e10ac24583eb01be175c297889d09aa144404d858f0ac617bc146884481130edc06c831506420c7c08e80c10186165c16782dd027a02241a8842b07d617bc308832881130edc2cb803b070e12d41a887a706520fc41b785d50afa15e47ce837503c202240c840d981b204761db8fd70f4e037c1fa838709ba108a078c0050cd1037e1a88fd70a021394229842281b30edc01e80c3006e04fc81684ed070d02fe25e87a6817b3ba479080bd1cae070c004869b017d02f606c80bd1a6503660e183a91d263c9c84083b705c21e9c01e84611b36185414e8581039a06f435786b51eba1b047d68786817b002405e819501ab3d3426d40bf8076330205ec009032208dc793803b0f4e330401e84252096366a027cd1d082e345a00bc0090d6e1abc32c88a51eba013c29e801702f502a6242816b057502762a085330b210226180864703be02240c588568113047c13f407f828207443be407b894a3a72036cdc31a9a37bc0668cde80631e4c17a4023882e16ec3bd40158046007c5dc8015176e00945df841700da01ec03f8bbb087210dc5c48bc70752098c5da8f93006101fe00f806d00fd01ee036801f00f62eec03fc6dd06a901ee00f8bb9004600945df841711d62f02036c01f1772008c0128bbf082e2f04212806d11d62eea036c425003e2ee40118025177e105c5e0807f171201b43bd870d0e163d1c7aa872b061201ec5708bc71792007c00a8bb704e62ed42268507011208dc0c3819508e20ca42568bbc8113088410e85e90c1101fe00f8bb9004600945df8015176e15dc5e3807b0e821d4a03dc01f1782008c5dc8025177e00545db901f00eb088c10e823700e101b6062801f004a1b745e185951791009600a801f176e01b45da83a900ea01ec03f83c501122eec5de8bc9004a2f0a044c01f00da2ed403d807f091200545db83a900ea0f141a090ad08de14445e4886f178501fe00f8bbd14922f2203dc01f177a241c5e44075803e00541398bb680db005400f8bb700da2e2403a8bc7125a117412b812080eb007c5dc8bc100da2e240588bbb06ba008c2e48075046e01ec2068407084a247c37587290ab606540cf868d15c101ee00a801f176e087411180b11776008c5dc8bc10aea23b4570874f05a60a0a03ac01f17822ee4011806d171202c45dd807f084a0d742e485d315c22ef4205803d096205a2036c181002a007c5db802317722f04062806d178e01d4206857515c2020c5dd888b012a0f1403d80950a760dbc18c835081070924220807f8cc2247a03dc45312f20ca203ac249003e008c5dc8bc1080e10943de875f032a067c3b08ae10de6247c5dd8471073a2f22036c015003e2edc5dc8bc104e22eec1ae806d080e1024212849f123e1bbc33e901b00ea0a5c089807a80eb420c212821f044208cc11b825d0b7a197419181cd0a922f0a036c01f04e22eec0628015176e2ee45e0840d0062003c03a8221043a07e416580b7071e170c2e084f9084a100c17b891f0dd63d54841842106720c8c1948389015201fc5ba806d073e0e1c5de407f8072056c015815f03fe140c043406d803e2ee45e0891f0de219ac3778f990dd61ca41ae806d00f72e8401e8bbc80db05044ff89a301a201b40c1823b02d901d600f807f16ea01d40ca823704e22eec2068031030200545db841f02b602dc10f8083073e2ef401e8bc304ba01ec0f081ef04ce20fa041c01f17722f041ae81d10d7101fe00f8fdc80f716042be85bd12d6048a03ac237003e09c45dd8bb917820d740c386ab0de622941a3852307120e7c5de83f5179100c6011801f17722f045708519033e0c2436786e10d56289c1414023978a007e00a842f003e008c5fd8beb04e62f640ce800d006208dc7ff403184e62f640ce800d00f5008e00f842f035e00540118273006201d403f8ae703e63dcc2bb8b8f04e62f340ce823704a2097449c81870d5619b404180eb05ce08cc191809d17e62fe41db883e81070354212809d0b7d01fe5e68005210601fc11b863912f901fe03f80bc80eb06bc138801e806306bc217801f002a008c02e800d00ea020c31c8030810701d40ce800d0d3a3d1c7b3823700f708741118f4e80eb09cc1388bd280bb00347ea4031833a3d9c2d6879880472f7c011827117ca2f7c02e83fd084a0d4c1ab803117d101765ef800d0e2100c656684250f4e2f8a011c40d082e1b545f2401f885e06bc00a801f17d62f7c5f6802317ca00c4572887b081a0b242044031802a007c0d7842f17da008c5f280b1171a2fac5ef800d012a10943e88bcb00620c4c206840906ae0d441c28be28063005400f8bed085e2fac0d7802317ca02c45c68095084a1f445e58bdf00621bb4370850c806300540d7842f003e2fac5f68bdf00462f940588b8d012a10944c7899306ae0da41a8839f00622ddc01d8be2806317240068f890c6a18c436f862d0ec23e647da8a370112) (ReplayFast.packedGroup 6 0x3a3c5f2823919050d360ce816482d305a4524433392f201cc0da81f8862f067449d428f9492114c25b9065120e13ac2a5856907560fd2037c28f00de004401d8317197608e401b8c1c862f00ec008819d096e02c4524803720ca109418b8ccd188a2e0c124800903861f2a18cc24920950c5e11c8c2f03162e62037c28f00de0c5c01d8ca0862f08e401b8c0280df00ec01b806f194a08e4603406f920e00dc01d8317006e00ec0c0806f063208e46544319896e241c524848910e6216c2fe815103f10c5e206818100de08e40ce8181191e287c0e1869d02023d1c1ab836b1f4e2c040398c3c851f0a3c7758ee1096e0c4e5248907091225e406c81f8851f0604008803b1e3a330c25b80b11a6a29240a09065084a3cc423c828e861b0a440d942ff90e2298a074c2b904d2244407485171fc90bee21b8f8285f317240d2855a85ef172448042f589de211a178cf7308690b9e114800512a61fea119c0a510c504e61198139107a09bc7d042e385fa213a10ac2131416282410a42e19e8e3d243068187030a08dc0e68f9713fa1602048c0911f9611240b5421f852e087a16ec49f10e50b4e12582630c1240e2164c60d06f60b7c2128449073e190c163c913058b15741f3839b0bd5039e22e80e6843f088c10f42bb88ba3e5a129c22304a5080e1838f9300e6122c233407384060c1c7c9851300e50a8e1248fbe850f0d74065422f845e0d4a142c4251f2508c63ac875f028f109404a40b79ae602dc6c784171a9a0a1c1428d7f028e00346c5835d0f7e335c40d8231032a1f046b74285850a363a143c0b71ae635346c882a3046e363c1438d7f086e01c46c542879b1e08dc6c8800d028e02dc6c583ef00e21d4c21d901f19ae08a414342a39ae6353405b82a3032a363c15d8d7f0ace0d746c542bb828e02dc07b831b1add03960708a9701c90a8e0c88146853f03940ca8782850f097c6b74231849608c411983ec850b0a140ca8147016e03dc1398d6e850b02dc0a3800d03220fbc13086a10d8620846b740f7882e00341148c5101ed0a0e21b888c841305f434e869f1e921cc43ac873307b9051e6b08147041235cc6a682831afe363c0068285050e335c14f824b04460dfc6c5429f8e3e35ba143c2ff016d0a1605b8d8f082e003411b8d8b215e1efc21282c4850735cc6c7800d1faa02da129c0f5155d080e510820311f908266c78d911ae6358405b8d4d001a362c0ce814904120d746bf4209816e35cc6a6800d1b1635840ce814906ae051c21f8cd702e3288447e81710407082414281aa82e33e4c183846100e505261958ac91589051e05b8171028e2c5c6b98d611a9a066c6c78417045204cc141878d1afe052466b4171828e35cc58b8d611ade363c6a680b7082e05c411b87d31b1505c605b8417043a088c08e86a10d3e1c4c39985a10b8e26d42e141479ae62c5c05b8d911b1e105c0a38d7f000e24ac05b4147886e1a5a067c35f0acd02de6c582a31b12101c20680b71a9a0a1c6bf8d8f1ae608a4006862906ba204c6b040b7816e353415182871afe36246b78407081610340678d61012208dc6c5819d059235ca048c40b080e08842e2850b012218347f340e78816101c0b8826301ce3e5c10140cf84c2033c11040b79ae636441638211016e353415182871afe36240a38d8b06ba363c114829f0576335c0ca8f9304a6055407a841f02ad051e1638d911a9a2c5c6c78229028e362a163c0b71a9a35cc6c88d8f1b120a8c6b78407081a0a1c6bf8d8b06ba143437086e51e921ccc15e88ed19ae088c3eb40b79a9a36446b080b705460a1c6bf8d89080e10346c5819d1ae60b1c164c00d04a10b1e151823704920b167c98cd6816f0a8c6c48b17016e101c2068d8b0fa635ca161c35f0a1902de1518d89046e09241218cd71ade101c10e80b701c90b06006834285470a8c6b942bf81ea055a151cd4d0546362a15dcac520421e62151c2871afe0d7400686ac850f35cc1438d6f1b1202546c58d4d084a116c22c8cd71b2209144478d8e851b0c2434c86b0845f08bc1a842879b1235346c58287012a09c4212844708a60c6c6c882371b1e1d7c3ab811b162e3634137816d1b250a1e6c480b119ae362c6b08d8f012a109422c87d11b210a0e002893684ff116c0f4408188ca24442968081153509be19482fd06de0d42132c60d129a124c4204251830e0d74324423b8146069c01442398386002434d422f888e0ec2071c15d01c508367a68a1e823f0bec08f88ac84170dbc19442038f263f9a100c2dd15ad07960d9831703c903a623280e883ff0be42bf41f9870e07de1d685ca83e71244245840683df418475c41e19b0e0a7474041b587d60dca0d8c8110185062e124807e82db12ac4bc41458a0e143c1c3404586520e6c22b840a80230edc0088355089e11841a882e1008a0fc41948395070e0db4271877506f9048e20283d5024606947154011806e0edc008838706a21e9c24580d982a2157c25e4011893e036405e8011007600f43d38425028a03ac6be8401193a344c386814105c5051601e80bd07ee004428384c109c63f0a06cc01101b2002c0068bc881b302f41db80d90f4e0e1c24f84251f0503661db8389028902f6008803701b20d0470080bd184505ae110821d04ce40a42e040bf801a40ca022c011076e15f42bc80bf0089)) (q (ReplayFast.packedGroup 6 0x3524215810b1742002c21680010dd235444e58d54885b00f4215810b1a9600446a9442b807610aa128c19d04a216b4314442b803e00f408580091f121a8450f8c55042b00247c486b70d56070c0e88165128606f40cb8237052e28941108214880b070c7c481d10d561adc0c481bd04263d2a1d3cd71002235e2085c3f7021507166e880cd19b9042e01d8037038a0d041d3806f03020a7408583d520c22af41fc82370482101466d8dd9085604f2202c51900162e245e187fd00e6175422143d598ba002c5ba410b874e0a7403781c5021600047c4908b0dea1b0c10c8217046e088c1ea8c5d18ce31ac2288c6487ab000437486f5068206040b28405085a336c6ec842b07a9114637f8f96885b18d433e80010dd21c5437a842d1c063e5c212877b1c0910b61ae891f03620cf2202cddd178e118470343f99bba002c5e341c5806e01bc0e2846b1ba1071603781c500160fe20e2c3a7019a01bc1018001053a41840e887150c6608dc0b281c5033e10b400884051c1510b666e8deb1646379c215cf970ffa114414943f9977600445e143a78076043211ec2370479080e62f801118cd07c60088dc8821b00dc08641c58e2a37942028644821b0714086806f1ba904360e2806f1b7e07140378c5d038a01bc5dc83f9038a01bc0868ddd047a08dc1318cdb087201fa086c10d0006074403785a5086e062c1a081811642336c039820306ae08dc32e410d80de2ee47c486ab03e2250c11b806f021a08f66ec867b1bb904367c486ab128618d432b80010dea1d840b2843705f63e3450a84a309420d8c1b08901021a3dfa0f8c06f1bad07161fc806f038a37145df80bf1bfa01bc6318dfb06ba0d040c08103209a3f3c4b1873d02ca1aac1cf8389084a067c4a18387164e08dc24f82211f2e0a5c1018616838b0fe403781c51b8e2edc00590710dd2272c6e541c580de071463289c3138e2dd47fd835d00160e341c58fcf0e7a13ec1d38427128107160e28bc1178607c4379829914a22f1c30e8b8883e32f043558753128608dc10e8223178a182c80f8bc6838b07440059071209a059437a86e90d561adc4a182370442087414b81bd021a07c40e2842b0c1611845198e0705f6285421684a309420d6411e446180160a644e58e1087f30fe4230846b802201bc6ec446187f201bc6e843f980de0fe4226cde3085f00446fe43f980de0fe4008806f1b9210ae8448c670c5a3d547c487530d56250c11b821d044605947018e0b082e201c19543f99bca370462f8bbb20e241346f387550d56250c11b821d0446182c6f5901f1bd10ef63bb855a836310341fc81b080df00dc037425d84ba0aa41104183853a060a08ec6a10d5618ac08e4355801218c4327819b06be19cc5bd851c80df00ec03741af80c6092a037c35500de06ba187ca1f00123d32037c06f06aa0c3a032c52700c90c3e18781d1001208e40e18f891cda1adc3e1406f86aa01bc0d7cb7900123e243508a1f192901be0d7806e8723088c4fa8f66843f10e482541af8682087c00481ae86ab0d540378391077a11e423043bd801a11ac242800d08c90e461c88355001a01bc7c480010c621aac37a86e90c9e0ef40cd835f00ce22340c3832b085e109411b8f9719950ef60068f890d420ef45838a1f15b90ef600680010e2a3e24355842b077a250c3068237089a1712247c40d02010e461aa8390890b2d9c11c8aec872300341ee8f89033a066c3558aef07222c1a235c465160911861af800d0a3a3f3c230846a88f3066c3644471911a1734161446b82c219cc5824067801a066c3ee835f00cd107620b907487db110418c4355801a01bc1f68465001a11ac1aa863d1f121a84355841d08e111ae0068f890d421aac23584719972287c5bf446b83a2250c15882371836018c10e4467884a103485744659492241c212840d0ce21b7c230c39f07120fd2201c39f07e90fb6006806f1f12000435086b70d861ba420183ed08c2287c4e58b8488c332145c0844f853a136c0e181838432060c0de442f801a000437a8f890d4210bc50f8299170d10be642908b198d0fb6201800d00021c547c486b70d5610bc4308943033a08dc1f68f97089b10943bd841c885f100c037842b801a000438a8f890d6e1aac43081d1033a10ac21b90610ef63a5a215ce9918520a740e181bc880701bc00680010e2a0f740ce840308562e0451282230496310c50d8cc4885701bc006821f8682087c0d7440387ba067400680010dd21c54006806f030219bc20b832b143641d41ab80731a6d0e461c88a2486cf03e4071406f806e0d9c008803b00de00340c0840280df0d9c01d8f890d5600440c0806f0aa60ac4762406f80de0d9c01d8f890d560004374871500222c74665841d83a20ac432244058dd22c721decf890d420ef40ce8a1f02ca2e0a1dec3bd02ca330a201c5531d8a0ac43558f8900122fe21f6c1d107da070c61243ed837a0a7474a43eb833a0f76006836886cf00dc1b383b7801200345f8436780760d9a1d8c229053a0e3e39a817e86cf00dc1db83b1035e0e3c1b383db84520a740e18f5b1ebe3daa1d8c1af03860ec410fc1c31f1207447a586b7043e06f21dbc1af0cde08e465343b193be328a1c8c22313ea250a1c7cc8f04723a9a1bac71107fd0db60ce83699f123d3c355862a86cf39e41a68c7e86ab) (ReplayFast.packedGroup 6 0x1adc35586a103a221840c482c902ee084c0de42c994ba3daa15dc8a50e2612ec28683fd07fe13cc265847707ae129a0ccc2231fdd01fe0348067016e01fc004800d030700d45f940af80d23a1203fc06900fe0bec640407f80d2019c05b87471fbe088c11b837f0a3e32ba033c0690306019c057819900fd07be2e483108333061464840bd87221bcc05e418586be0014000873d0dd210947bd82c281e718f4659407f80ce01a40c281ef00ce01a403f40d79f4e09242208843033216d406b80f3209e1e2a0f7c0690306019c057810316060ccc65840bd84a23df448f40af80ce060c03480af193e02c4002807f80fe02f2057c06700d202bc58140bd987e32bc18b8c80815f060c0b6806700d202bc1f58cb0815f019c05e407f86da32ba033c06900fe019c04ec00d000a2d2a037c58d0139019e03f818300d207bc03786311e8e0aec0cd8187046e24ec7d5864f00021bd403380ae857718c47a38b5d16be067447c8f671f562c3411b82bb16c502be6858eb505763ae2037c1ef00fe060c03482c90c623d1c108806900de02c43cd82291e1623e440b406f80d202bc0378ed908ba0dea164c6311e8e2d745a888f901622c320f7c07f00d218c40f78f47033621820f7cb5d06da2d020aecd2511f23c22057cd1511f23b5a037cedd00de3b5a03fc2c900d201fc00681ef00fe0034164818300d23a8c14e9061157a0904057809480ff0b240c1810300d218c403f84510666057418c82e0866705b40c087a108c601cc0228ab107ca0fc42998fe10afd05760e89061208634a203fc16d02060ccc0ae8095084a111c229807f04de349218cc19d0826348a164c06905920c641f6c00d1cd10c6603482c905f718e417d42c986320fb4006818302063d0c03484631d66342c0ce81411d6a3adc23582c91d7111ae220824905a90fb608181831e8601a4231863106da3d1c691845112860fb411b867b1e19118e1a0818115360c1c346842500e608dc3694461852e42621f3c3570d590c6618c83e700d2060c0b683eb08990f9e18c800d00d23a8a08bc321022e41fa18cc3e700d2060c3188f4705f60db40588271012a348c786842506310576313845b01ea1184259815c88c3116c54d43eb91160254229826e87cf01a473a836d1dad06160068c90830706140c1800d00d232420c2c18500d2060c169c00d1d6106160348183030a0b4c002800d169607be1088341020607bc14e8abd046e090468580f51f260c1c0728eb508c62ac4481858107ce0f1a169c00d1cd2003419781d11d6a3acc15886ab0d521bcc38986fb07d63ae4306908304ba0c8c2c7901d073e0b4c3848d0a87d73acc5338437142a3f04200836306c20e8c75b84a105ed06160c28183000a003403483eb020639a45a581ef0a5a26fc68543eb801a3a8a0f7c1ef1cd106160c183eb08c2060c002800d0c1a040c0348eb31d462d2c0ce906d1ee607440c28d0b0ac23ff4355829704de1a042fe82dd02251186034844d801a3ad21f5c183000a00340348eb303a2067415886a50d521ca437d806903023a8c75c8b4b1d6e2b142a68357049205c46854183830601a46568069030611321c8c19d0d421aac1c8817c8307060c0348caf048f06747c490090c0d08f625184a107a211f455d418387d601a41238069047a3e2436186b70d5618c417d845103060b82228c34d1e110bee8058e84847b3e2436186ab03a208f41588e848307060c14e8177042d091e1b68f890d5605944a18199032e08dc784821d04463d2c0e08aa5154208dc78582470c163c32123c0010e2a1bd417d8fc120ea091c25184a107421d321f5c45107d601a4656445180d20fac226c34d1dfd0fe631e8f0287d701a41fc8c9f195e067464883eb190203dc65943eb80d232441f58cae87f301a419986371ede18b47aa8f890d5607441588eb306732c747854333869a3b5a11ec985021b18f478b410b832a22c205ec069193d01be0ce8faa80d300dc01d806f00d202f401e88850016352205ec06900de00f46a4810d007a01bc05e8d4b096e1024206840b084a42bc037803d1aa102f6037803d021602f46a94069847a01a408684b700de102c14e83d520c22af41fc824108ba2e240058cda847b01a4226908b021a12dc037840b08a231746ee81d108ba410c66d407f8482412a034c44d0682043425b806f030201a41ea897908161024212840d09120ce46df813d1bb20ccc66d818b047a01fa19cc00b1782247c5e186eb03f23d541c4833880d31134037810d096e114462e8dbf081610942308cdb07da08f40344461889a043425b840b084a19c41cf842a88a31194086444d80de1134228906f1ba111360378451089a3742228c10d096e189c08580bd00de102c8328425040633940c58e0c889b043425b844d08161024206848912f2050c0fc444d80de379a221c425042b10340b9410d806e00ec085806f042a0434221806f0216318c5df829d157a418411b8dff1bfa3e5c2128dfb1baa0d0e0058342821b01bc085810d0429110e037810b0899085601e8d4e80df00ec01b803d00de110c10a44058012101210acc4d042a2e92221c03d00de042c221800d08ca2eac10a8c528887110c62780bd18ad110e2218ba7017a2eba221c2391b0202f46ce442d817a3a42215ca4907ea112c22b8150821700dc01e842b0216))) (q (q (ReplayFast.packedGroup 6 0x1fc630415d814a00dc0f38f890d56391c743815d1be5079e0528037006a079c65880b7012a02c4138823284db412c419864a846710942dc8d25209608dc0f2d0a503ca06420f3c037006a02dc05880a51a4a32c404a8453088e109401a8141209618c411b8fb5214a064c06882af03ce03ac119839d0736152c2f740a584e202c401b80a501a608d66d8800d1c4d034e00f8df2814b00dc04a82fd01a60f142298447006e05b4194836f014a08cc1a880b514da017c2b5837e81a700dc1748035016e0bf404a839d0812127c1b780a504660d4480780eb073e0b4c0698193039a349414e8f8081a7109411b826d062a08d4061812701a6349217ec2d11d690ba6648800d18c1034e0a080d283ff088480a880f03fd0b8e6ec800716550b5e4d4885f08150b4e737800d1b9104967e984b9055602d4092416382c6286418a853e854336b40048bcc851f0b445978003179909fe13f800d000e2c7a13fcdbf000a2cf2106c933041909461ea800d0b15091e1238afb001a2bfa123c005000e3172109c0eb200908364fd8dac83c711641bd410b849a0964085832305ae078a104c31b049a096404a8447065e05b4171832283fb0c8c0eb842880c30c6c1268259012a114c22380b105420c8c42781d7075e10a403041fb8386211a0d7c35306a2111c17e415f82da0faa0acc0950636109411b904a827b0f3c243405980b2179a09bc00b15150476008828e82173ebc30040f18a0e1f1a073c5190279036e1f2852481af08a43fd40af98da412c67440a1815e2414050856e815f24bc0e381cb03fa10a2050c4e10a961022030c0610651019e0e1831680c304dc45a401f80d2019c1748067007201a4123801f112e02da013c29d016d007e034801f07da009c00f80da804f0834057801f87ce007c1b680691d65007e0348027003e019c05e815f004e018400f80bd00d202e4020904d06aa41c431886ab0ec21ba47da832f144a3c2478582230832087483f80d7046e03ac14a8f0d0bb222da00fc01f00d20b4c00f836d0141009e03380e7004e00340048310804f039c0338069071e083401340e782b2009e0348e85003e019c03480e702da3b5c784827100660fac01380f116b9039e00f80a180d23bfa030c06101420c3c06dc06700d20e3a050c0af00c30554033806900c2348c050819d143e1a74692873105c234a46938ac506ba342a030c06900c202e40338155021602f410980bd033a039c00481c307223efc32c82371efe087411180db043a088c75c8a6b16963e4c0d78eb6817b003405e410b80d23acc034806702be01a405c80e71e1a00341a08067030201040e1832f02da1e8409f85db021606b45ae8377033604741af87cb0de622ac2d583488217042c0398775032a0d5c2474061803e01a47418155003e019c03080691dfe2a7454c8eb1001a09441ae83910de6229448f834705da11d427d83cf09a22aea0d7c4250411055600f806700d205540ac8e831a0639d413f8e8682b3019c03482e906d9055600f80691a463b5c0588efe803f0f9c00f410b81ea055447e8539091612443d2809a803f007c03380690216084c0ce831d0c0d042e00f806700d2057a00fc20d003e01a4759810b0906348a085c069003e070c3398b5d1e12019c0858ed71f121a8435b86c302b2113c05b410b80ce01a426f904106ae3c340fd8f0a803f007c03380691cd23a14006820d071d007e033806905d2007c1b680691d66042c006806900021c5450d8f0a82bf00cc608410b80d23b5c00680010e2a1ba419c40a180662e4a00fc0a1003e019c0348e851cd206741ae838f1cd2070c3f38e888143007c050810b00ce01a41b6800d0425042e03380691d66348c608815f013e042c1ee40a1814200241b640a180ce01a47598d2302be06bc78680f506f2177c78580a12032159a00fc01f07cf01a403382e9801a0024109415f80d2057c5ae401f80ce01a400f8eb31a163a8c0ce803317e6136c34e87311d6a137c82083571d722b1475b401f803e019c03483e702bf066c1ee401f80ce01a400f8039016e040c0af8d031cea02045a0415f82060cbc841825d0646104c0af8b5f0c3a2c320afc45f01420204692815f07820ba2209cd150c3a3b6200fc06700d2007c0b8c039016d007e0b880670066007a0b8c10300d206042098e8b1a0639d47428b4102e206741ab81491d11104e0338069082634a46928d151a4607a41e084df143e349c212835701121a72209c04100ce01a40c08413038611145ae8b51143e1a841f78b60888b0cbc03980f506ae0de483f85df044607642c787650afa105c1e08eda882701a40c08f090826242450f44139db22d7c0b8835706563c4206ac00901a90f9e01980f117c505667c486ab02b20f9c51a830687cf056447e83e715350e3e0198be2823b066c08e437f8bd611142f843338c7a3b6a18cc673036e1eb218bc229071d0c460198bde85f710dc21c8d10842700cc5f94177801a00245fa406780fe0024006806900ce060c05b407f80d2019c05b807f02ee324417d8c9f195e06741ae8311042632b2188c891196a32c4170863085f732446578311195a12e431382fa86230c4401a8b7c8623287c35088a50e262c7465942fb839230fa109cf6108ce3f4a0c4c2bb0d4105de03f806902ee07447c486ab05623aca0bbcf890d86) (ReplayFast.packedGroup 6 0x7f478c8099820a00c404c411382463e6c6488eb3020603c40c5829d1d6e08a47ad86c30d7a1a0439581131a1603a481e8eb911da103415f41139d6e16dc0898eb9093e0bc2091c0f11d6a04764168f10821b007c78340f180623ac46f7800d07f23a0a058c031011d02860e9823b0645026601f85ff01ea055c493842309ba0b2c2f84095832a1532018c0b100610186006800b176900c6138810d0062018404c8f1a80c304340188061012a24547894099803e37da04ac10d1c95021e00f818a806304e40c08095023a018404c83c109be07a40f9837d07e60fc422980a103fe00c415386150af100c6018814b010d028608e806109be07cc1be83f1078200cc19785790afa184c0ec90150396179481a4099812a026404a80610272028420580f1007600e42618123015d028603084250076025403080330272028478a8123803e37d45958cdf0492423470140a181ce060409180a11bae336c3de8dda813310844bc84e3013104e609c810d1b62043409c8061122a37ca09cc10d0272393483480608273025409c811d001a05d40af8e4682eb018448a831b16be3c24788823706d60694065413980c2389c052c9151d69025604a8175034e04340308033002a002c6f88df91be60f0426f81e906ae029421281391be9069e086806100660034050c01f1832070c050417582ea062e0a38eba82eb025408680af803e374a050cf0f054634aa04ac0610076025411a8e271c9a01847228e470782137c0f48357014a109409c8e48812b04740308095063624548518a0f015e114c12682590a76028209cc0890dc1047609c811d00223a2c03081e9084a137c1ab801107823a147348e89071e02240058630823b04e40c5811d002234aa08ec0610072062c09c80111e3604740308175027104760c58139023a0044726418b827204740c5803900c1062e0c581a7003e01840088df702eb07a421280110782009c0ba418b80c206bc01c818a835f0044678418b80c20044725801103d2109426f8357078239140088e49016e022414e86bf143905d61208827109218ca09cc139021a3a1a09cc139021a349209cc11d027205d479c8f330cee383a0bac10d01a504e60868e46823b018401d8061122a3a1c03089151e26018448a8d2500c224547848f111be609144ac82310d7d043601d8060815f0254229844700c2082c11740a586ae0dbc19e840d073901fe0088e9e80c3018403f810d0022333a03fc13900c201fc03480111c1d01fe03f80610272029408e8dbc814b01fc0308139023a029404a831b075200f42128237015e3562052c011006e02940accddf00162f22092c1251b5904e60308011021a3ccc09c810d00c2004411c8037186104e609c810d00c20044731414780223b3a09cc10d00c201fc09c800d0752051c0088d3e828f056401e80111b4904e61d480111a1e00f4008813902b235e209cc009025700dc5fc410d80c2047403f406180fe04340308c611bf2374c0588cdf0256078c6d880b119be02e405b8df7028e062a095c0b9016e02c404a831b1f5e05644458453049a079c168813903f901860308cb700c20ba403f823304120432030c06100fe043409581751e1e00341a68e4c82eb04ac75d406180fe0434095831b012a08dc21280b11d760034695904b00c202da095c01f02560824713815f03c6392a0afc62d003e3924722811b02be2cca086c0b100fe04340b7c0b91e2904366f980b7021a3c540a9c01f1c8d0436658807f012a109418d82371d6a00348258d2480ff043403f80111b86054c70d8163803e3a320a9c07f002204340a98e691d1a00447428fd3081a0044824815f1681054e03f8011021a09c47458c81016e02c40088d031b8639a4006863100220254212826d073e0d441ab8e8501123a22086c0b100fe00440868271196a324461f8245002231840288cb303da2df2086c07f002204340a980b119bd054e03f810d02de069c00881631c9a05d411482711e36054c787416f80fe043405880111a56349c173816e834f0044058815482eb004478c416f802202c40af8b0c82c700440588d0a821b043403f801102c637e40088dd309723f4c0b7840d1bee05a400090670dd20a5c19e85f106ae139c0d74169806a079a0b1c10d00fe09c4095801102c63c6c1228035183207b478c41638022058c01a8c17144a08a478b41639ec2109425c82451f12419c3b0829702e9043603f8011021a02dc0088dd31bf2004404a8271084a37dc122904b02be0b42086c07f002202dc03f812b04e204340a3904a821b0044122810c8257004400680051d76057c5a5412580161c3a03fc07f1d3e058c092816919ca116c8128fdb076a0e140958421079505a6092807f007a00dc6d28c31053a00240e183171e71058e092807f04e200f47078ecf1e763694006829d20cd049678a807f80fe029625b82711492241c229837f0a9605a41d5838680ff02940f3812500fe37ca092ccb1012a029401f8fd3081a029409281631ba62c948248df082c7079c318864f1d6a304c5af81371e110496229844702da0ca4058836f06a20fa4807802b005a058c0d3812483cf28bc5f980091ba50576639801f18c1055666f801f19e1029613881e7014a00dc1a0815d018a00d405b82af1c3605546e142af80fe37dc8458db080ff01fc723423398e6)) (q (ReplayFast.packedGroup 6 0x78c0ecc05704e603541048803150a00ec0ef8faf03b201e4302822f03b60ea46948f0d1d72082c78b41db84e6003400481da845f2a1411b84370b6a1d5c10acf5d0429089e19781fc842b200c0ca84db0066005203cc57b044e01e2105c4170f7d082602b827303b200ec7898aa91e123c442e483a91a4a113421b8f890cf21e7c2c387170ec213d4264841107a224020edc03317f907660ec803b1bc1076608680d500ae00ec54282590752077c053903b1006337c0ec8e111bba0cbc0fa81fd1659076621c8237021a0cbc03c857b0afa18141cf85b50dfa1c2204fc39f0b25015e01d80571d06076401d8057013e3ac40068803032a2a1411b87b11e05076602b803b1bdd027e02b803b1e01015e01d80d5013e08241058057042a39d202bc803150a077c0ed9027120618340ec80790b0217fc1e185eb097e14e402b8840842b39a47458e890ace0d74742420b813e00ec6e14209813e07fe01d8e868213193c7a4835f0f3a0d240848d02813f00ec04f803903fe200c0ca8a85046e02dc6f0829d04321af47ae8edb04521e64751404f809e34220ecc1df122e200c54281db120618340ec41ff813e078e01d8ed883b3163c03c82ab093106a615282ab04aa21c204fc0d5035200ec0f181df150a200c11b8195007207640ed9027120601e42ff803310e6079c24f879f013d076605b8803032a2a1411b81df122e0a7410c86bf0d861af43ac89531eba136c0ff90a303b203343cc82230452205c60a908101ea0ada0ecceb71d66076475c41ff96c62d840ec8b5c83e717fc1f041e383c606a401d8039016e3ad40668d2510360654784835d1e2208a420b878c80cf002403341e3835200ec78984371d6a00341df8f10835300ec06a810d150a200c0ef81e303b6409c48180790bfe21cc24f80330351078e5428237007202dc14e82190d7e1d646fb8df11bea076621b875e83a70b446e941af83860bd20d5cecb00ce2fe206ac03b034e200c0ca8df9006603520d4c1e70f3e337a0d3c03b1e29035606a8c1882b700ec6fc40fd821a379a04fc817064900be148900d035200bc07e849102b500a604f802883170d741af8b5c8307097c0f2808482eb105c6fa416b848a24f20b1c26910f20ae20afc2690572206c852830d01c90436707810d1bb237cc4838037149210345e1842502e6380a0a5cf69016d04e62048a8d081504366ec8df3021a002c01b8bc2821b37646fe810d19ca000438a8a1b1c1504366f981391bfa37640868e0f0296057c7068269057221c48528a630c1e26ba0afc30b1c05052e20b8e0a827b073419b410d9bb22cac6fe810d19ca07d47054123827a1002086cdf316560b8c6fe8dd906be043409c4109884a0422086c6310e7a193c21284371c1a0426134829f103503a6001808b0c4a18c2048c00301e101ce03980839bc236bc0348dec80e703a46e18db100e6374c6f78df11be60d746fc832f0106097484183230b1e240c80e81cd03b20e7c140810d0d7208dc0b540839be20d746fb843720f637d2039cdb11be637e405c80730c1a0b7c1bd8091073e10942248237058e198a039cdf502da37c46e9835d1b6237dc2e4808319be1e842ed80450212163434680730c3212340d541099b6237c40d68123164903a609c80e91b560f346da8dad021236cc6de8db91b6a22ec66c861d1b7610dc03885c9046e154401141099b5a36f45248037120e109410a8bb481d301a46e780e900d238047048e131bbe0d7483d88bb084a10dc6748e1504c60422074c0691c1200dc0348ddf06ba056407441399b6e01a4707412386ee067c455411586ba03a2086cfdf098a08dc66f84390cb903c61b2873c81d318b439e8f550259020603b8dc300ee020405b803517c639a400480311d063f54744409381ea28841a883e91fe901de0748dd3010202dc03b809302d20412074c081016e01dc01a80e9003e00e465b40e9803e101460c4093806204346f7407781d2020405b803503ce01dc049803503ce03c4089cdd3020b000438a86e9163a37d2078c0f1105a3c5c7888f731ffa09bc2578f1881e3060c51282291d6d01de04080b7006a079c07480770127389c6d88bd1038639241f7881880ef02040748077016e00d46f88dd303ce00c46fa841707de10fc2e4875319be024c2d0407781d2020405b803503ce01dc4168f191256103408a8d270002419c122843b0e2a1d8c3ae4077806a060c7598eb703da08a42db82371052342c03b819081d3020405b80311c8600c47588def1e023bfc01a8f0701d23c147b98ffd04de17f42c240e98062303c0068f0303da08a411b82451052064469080778e76065403b8ac48103020408280811b860204078810301d2340c7b98e69006200347468e87122a158421a84611901041670d81631b8503c60408e8b1d0a370c0408e69001a03c40188e89082e0fbc2e487530b42088c21f808f1a0503de0388cb2813308dc14240879132085a040c09901e2021c07b8df5020a0fbc3618103006201b44c28080820b026404380f101ee040c018806d03ce0204019906100a103de00f8f1901ee06747874087810e374a040c0811bed026607880991b62389c006829d20ae392204cc113020a03c46e980cd19be40f484081fd02063e6c04c8df8822737cc082c0f1022620b406681231f36040c693903d2102) (ReplayFast.packedGroup 6 0x57c78b40ad808602dc026c63d1d6d010e0268043002602b400086370dd21b04089812784520a2c7ad411396360b0c20689071b4d02b63168f5d162a35ec2a78d76812708a41458794809b010c0098093009a000437482c3081a241c1fb851d00021ba416184d106be18f437a87dd06922b5456983a307420c12026cf890c7a1a8401b8ec703f60092021c043009a02b458c404d8026010c089862d1eba18dc36080010dd2049c1af832b0fea088c00086e9058618b432a86310c9e00dc5d8808b0099049e1738d7a822718b47ae86370d82208458d40e5882e0b0a021c0130126039431e80010dd21bd40218ebf12c60b0c26887dd0e7a0e8c1d08475083503967c486c300021ba431e829d042e088c09e86370cfe03941af82c303621cf2072c03717f502b61738d9881273e2431e803715e6023614e813c80872da41af8ebe8027004c0218ded0086004c70780111bf101de075807c8087004c02180771d0101fe15c826901c901de021807700263b7a03bc0370026010c60681c3001200f40f083171df501be004815a808701bc02180131d1901be009804300fd011638a86e90119010e009804300ee2d941738f188087004c0a38031001a00447938f33006e30c40e1817d16e200f46d2829d019a04f433a8d3f04a63142010c1a50091004e01080131b8207c46e140218026010c0108e748057071c02285ff00dd00860098043004239dc25b83131cf5008601b8013008631fc7338e79001a082c73d8e7d082e0084680843f000239fc38a860d10760ffc017849f03fa17fc2f540218026010c7338e7d18fe2f840e1820b210240f40fe8321007a03d44f581950fce0d5c01582ef021e02b40108fc90af9010e018801300863a0c018842c8087004c021801101023a245a08e691d0a105c8244043802639bc0068fd51d39004e04980431bc2010c0498c9f0026010c0498ea3006a02dc006833281db20ec0f98771115207f205dc60d04d2298a009c0430126300404983b70176010c0e18ea31daa076c76c8edb045207b418b8237052e0a740c98191016e07743b884b9002617c205dc043012630041db81c315022a0c7518edb0452105c18b8f6b053a0622021c093008600dc05d8de3120e292424484b70152379a05dcde51bd2374420b8bbb001611a405d803d1a9502ee5918de91ba2105c1fb829d038a379c3ec8deb0b92021c11180f5018202ec27484230a82124426c405590e2297a021c043012600dc02a84b7007a241c5248489022602a606c806782da07e202ac03701da2894601404981161ea2021c043012606ac02a8037009200f45d34049809200f46c24055806e0a7402a82291eb61af40338c0517e2105c4064055853a040c01b8eab151e302400680cd038604f468e8659114a1c4c81e87d921023be40fe87eb0446089407a8055018202ec2068127059e0ff41ff850d00961f8c21984a1015104f60e186a10d6e1b0c26d81bd0432065409e4043812600dc02181e50452289457441e5808608a42c48a251809010e7768b55181206944a98042835700dc01e81139de6360c603829d00cd024e0498113006201dc5ad822f1bdd044e0d5809300ee374c16881128357024c03b81ff12a61b0c35082e7000a1fd4111800500023adc7858f53034a0dac206861a812700c400880931bfa024c0088031006e05dc60e81c31e4600f41d88d968127024c00880371bb2382c5e18417001624aa08bcdd700162f02049c1e5006e0044049882d17f200240d5829d007a35e2049c037002200c47658c2d038600f403d80f5207a024c08b815706ae27ac20681950201079600881e5046e00dc008803d042908be1738f02842b085417389530d86086414e8da2842b2dbc0f68af083cb07940c9420b9cce003459f851b034a1ea4045803717c108261fe8e89082e39a20ffc03116962d6c4168b60814303d481e80a0809b103406180c1024e03ac02683350035078e190907e83b700245a88ed702b71e8c09b40a580ae009c0ad81a7014a07fa0adc0a500763a32052c15b004e015c01d8039016e069c0868057034e00ec05241d9801a00245c741a783be240c306858106f61124162415b834e00cc4018195150a08dc01d815b03aa0c941148f1883ab00340048bfe823b00340048bde804f00ec0138e8b00ae370c74280311cea3a247438a85100608dc0ca82871cd1009e01d8057007202dc013811d150a200c11b8195053a086435e8f5d09b600cc012411d8076009c01c80b7014b0a74788803300ce304a013c057007600c46f08df7014a37c45428803046e06546e98df506ba2b1439d86c50072009c10c40d59e363b7c787834f1a5502960868de080af015c01d80a5122a3c02052c05701aa047448a831b04e6042c0ea818f032a428c01d80a51e22105c7898b5f0aca3c2208ec057122a0764052803b023a3a1a052c057007602920ecc057122a00ec6f9417d9e9a211a02bc057041200ec0ec8ed501aa40ec01d8f0501aa40ec5428803007609640ef8def0752029c0f181951a42082c0fe9091044605f434e8f4903b5082e1d4803b03be34846f788650b1e15f41cf8779042a1baa104c03b03b23c020f1c00d001200cc5fa41db9e0a3bfc1a78eb083b3076402b81db007609cc76e8a85046e0ea401d8d150876078c76d80711d45078e01d8ed683b7)))) (q (q (q (ReplayFast.packedGroup 6 0x150c75c402180f600fc0108043801a3aea010c013004200fc03d80cf0086183400683411d6202ec05b829d005e3adc5318f5b046e09a435f8d0b1f6a1a3a021c013007e01ec0f3800d1d623ae406b83a3074200d4009803f001a3ac475c8437016e0a7475c8a671d6e08a47ad8eb30d7e17243ac86ed010e16cc2d7804308fa132411f905081af3f0437886c11d6e3d6c14e8035016d033e01f807b089902b601b81d4811b00dc00a407b807e014601b8009002900fe056803f00f6323201fc0ad007e023464084b70626321a01fc08d0042035c01f80510972288c0d48327019d0146010808d01ae00fc306804d00260d041bd82df1076112422a80db078e0b141f183e91206403c0fe85ff0bda3984412404d8c1a00f425b8a49105e0bfa01fc04d011a035c0568021002603740288025007e3f4c20681c3196632bc114812a807f02b4028803e81bb0d0425b89071492122406c83f503f205141d6850309ce11bc26c85eb01ba2a7c0c9404d815a013206bc0ad1962004c056808d08ca325a046c0d7015a0234076c03d196d02360098021015a03b406b808d007a32b41a0802f021e18340f9883b03f9043e6578cb506ba159c65940d781da02b400980d7190e32346418c89082e32142c3835d1872159c3ec8c8a81af02b408780d719a5043e08780ed015a004c0918cad002602b4076810f024632cc08c8cae8247048c629829d197a0c5c0288160824700dc0918b730386316462a8229082e04ae1ae8764824700dc066829d024608a420b83171eb6070c35e880d1701048e4f389e3188e2e1466287d9027a0d7466886f3114a1c4c286853d086e0d142078122821f02b40878cb0823308a441589ca821f03b4056803718ae332c1ed8b8281db02b463e804d809a00f4648404d809a3132056c0ad00f6004c08c80ed0e363a12076c119015a03b403d8013021e045474d41098dd2042208cc07b1cd2004c05680ed00f639cc087c4b70816102421284890ce2036420140ed81da02b403d80131d0e119474f40ed80f639ba056c0ad00f603b401e8e8281db023401080ad00f6004c01e80010dea1c543748e691d1a043c05dc60d01d902b6046807b002602b474180011cd21ba438a86f502323a341048641017503063ec80ba815b01ec010808d0026030405640bb817604aa060c0011f121ce40968e8f006e2f945128223018104b600086e90e2a1bd408c80bb02c604ae68389cb1a09046600086e90e2a1bd4087c10f1d32107474b410f93960a6475040bb94a2286c74b40ad802601ec010808d0c623ed47c486a11cd635b401b8bdf09b606540c7819103ae08dc4f5868f01ea33fa046c07b002639bc00086e91d223a544e58e9c80f7023403d80131f121a843618821025a3ada046c07b0042004c046810f1f121a8436188211e0604647c486a10d86208400086f506823c2c0178a51015a02ec69341199f121a84361882100021bd478b82991e15043e7c486a10d86208475b408d80f63e2436186a110423c4203dc08d004201ec009803d1f121ce436186a1000220843fa82230cde030637486f506820d7417683470a1a00dc1c4839f081a0e1c06080c301fe046410082d90ade160c2c6810f0ab20dcc53a408d9f121a843618821007a35ec14e8037027a2fea03dc07b0256004c38d803d1b3a18f4797407b802600840958f890d861a8403d8037007a36740468c2480f70004374803d00f6365c31e8f2280f70d74286840d13960b2411180c101ea01ea095c12b144a08a4765412d80021ba4337810986ba0396096873c819f0a9440e81fc815b3e2435086c310423c62021c2290b922a4420a841112010086056801301ca0084021815f031206641af803d1d12033c74281a509ae1a8439c84fd0ab21dfc2c1839f203a3a32067c03d1d123a2c7468fd31d0a103443d40438026008407281890332010c7418e8902b6105c06786e102123a2a0ccc03d1cd1062601e8b4082bf0394010803d1d0d049e31782c281cb049c07280430042004c5818cb3045232dc7b084250a4232ba072c0130086049c0c08b03196632b40728c90826f14ec2a08422824f004c01080431f121b0c09380010dd23adc5b082c306be103409b8035182904ce34586e881af3e2406b40e586be08a409980e5082e07d4067890b034a1ba437284270d8a1ccc7ad82771241010e01e8021808609fc01080430026057c5a081851cd1057e0218021002600043748b4102b73a2474180e51cd1008602180130042056c57e8c7d00021ba4161840d120e32320adc0210086004c0ad803700021ba41a0815f02fa1fe47368be70a1a103409b415f838600520adcb3d169200dc524890715ca10942068173168900860218013004232246418a39016631f2010c043002600847358b4306be000437482c3081a04dc01b8be4826f18b432a864d0116070c512804b0332006a010c137006e0d043fc815b01662f7c0108e6c82b73a5c738806f17d5051e1af80b2826f00043748b47167a272c5a2411386ca0be2079c1a5026e194c562402186ca0082021c043015b0274049c03701cd010e02180ad15f2024c62c40ad808603cc021829d0c7a3e2409e80371709013631e8c988087004c02180b7015a18f4026818516c102b60098043016e02b431e8f03016e18f400086f5016e03345b08d270506) (ReplayFast.packedGroup 6 0x84009801100ca00f46c340658176003406b84170206004436f8feb1a3e0e24212908100ca1a1206bc0111df502ee008800d1df610fc1398efc809f01c401080130176013a067c00d0002033a060d079087e19ba05dc0bb001a000437a87150dd203041d4903b1a6e272c6a0404f875240ec008804f195230f4006843f194d013e1d4801101ae003400086e9009e143402a87b681af004401e80db001a10fc06b8d8481b70034008903b00021ba47778ef9082e0c2402a8b5681af003421d803e80e3004c13980710042004c05d800d0002033c69e87d70446289401b8c2e819f1c5437a80c1886e0a6434840bb801a021600086f50e2a294450d866e80e3004c13980850042333400983a9188a004c18d82370876332c0388cc2810b0084009808501760ea468d40bb875200347ea8d3a810b00f400680511dea3f5479b4051887e10ec18d82372096368a010c0511d620144648801304e6014475d802100a2004c04c8084813b01545a7409980aa0272042c0511d690086010805100260ea417d8d0b1d7218c43ac8f4902ce3fac29b8fc1142a132453583a30742024c75940518042004c0288c9301320214761903b1d79026601b8176810b3b0401e8d7507523434220803e80a300840098051010e021464d8c9d2076325a042c013139a274401e8c4d075230ec29b86790e2e08f42c34051802609cc02880210026021404c8ed30c621d647a484371fd63f0450a8f8309920e8c1d08a7914fa024c7644099865e0ea417d8faf0ce20e7c18d824d109e0c8a042c021007a021431886370ce21cf43ac8f6f14e229cc7668d7907460e8420083fd09423b14049c36305ee3f32042c4371d9901fe796807b8cca0af2036c54109b100fe28a904a8043008401f83b7006e3a8a031c05516a100fe0098021007e004404e8ebb00ab3ebc18d824d044d00fe01f802080a700dc5fe403f8012023475a40218042323c010803f0022324201fcc97004300fc0108eae807f00fc01080111d7501361398012807f0084767402b8026060c042825f10e2014c29f83068043008401580131d620ea4685831b046e40ec00087631d663adc2a38eb880573ad4010c0130042004481d83a9007a0e9c7528d091d5a10ec8258237006e08740318bf080433b14009803d1d960e9c75e827306360ea4766823705b6343a009c0210056370c0158021002600fc0268dcf096e102c4838037084a10345db81731b8d0136010802b1b7d00fe010802b1b8600840158dbf009a00fc6e7404d801600dc5db403f805600846df8dc50026000437a87150dd200fc6e680c1021900fe14c8dc6805700840158c610056021c010802b18da0154015802100260434036803f18c612dc0268409081631ac206842518ca31a41ae86ed152500fe02a802b004200fc010802b019a30dc01580130042043463487d918ca105c1858c6a80db0154015802100262bec1af806d18c612dc204840d10d101b602a80130056008457d835f016631a202ac02b0042317201fc03d189500ae010802b1bf2008401580550026008401f802b0002377c0848e08807f00ac0108df9004200fc0158055806e056201fc013004200fc0158e0100021ba470489cb1c2500fe0108ddf005701b4049816900aa004c010806d00fe024c05b82d1021a0d04517802f005600fc66f82df02820e7c03d409380aa004c010806d00fe024608a8df080ff00846e9406d8026015401b806d08ca002c012406d80aa004c010810d1492241c2448037084a00f46eb8bb901222c8406c80d71e8a0fd202ac02100aa37c4009802100aa01b46e98093021a37bc0ba80bb061637da036c055004237c401080551ba6024c6f78021002601b40ba830b01ea01fc6fb409380aa004c01081d31ba637bc6f8862f06ba05d419e4055807a004c010809900aa002c0678093006e02fa049c00b021a033401b811701be2e24185817880ab024c0098021021a37546a4829d01ae015466d903d0fb2377450a835701ea0afc09b84d880ab04340a080db0432287411b80551bb9036e21c83410d7e1b0c7da871301a22afc075840d005e055a06bc6ef0de219f433586c101ad0266049801300423e2400086310c6e1b0c38a8fb50cfe035c06d8dfb1aa23814066829d0ef6338c04c821881b718dc33f80010dd21bd47c486c306820d7419d8fcf067a0e241cf840d070e127c01780db057e353c5288cd481af004c010810d1a920a7410c823710e2064c0ee81fd0bfe035c43c8cda81af04340b585a705ba3772049c03d0026008404980011f121bd436180d701ba37ec59481471c09037600086f51f121b0c06b86370cfe1ba4086835d06763f3c39e833d07120e7c212840d070e00dc24f84ad01360a544a680db1a9e2c4c1418d5681b70a740889087042d035e0868dd51a92375c590829d06ca03c410c8a15084a08dc7cb8ddc819f00dc5d0403f853a00fa050c0371bdd00fe6fb8cdf0b5205aa010c021007e0ba4043c03704a101ee3068341005e02841bd4021804200fc0068e69007e008401b811c8043004c01f807b010e0082050c4251232298a015c16d0f42420401580a0810f00340f38035016e0a7475d8a671d663adc1148f5b1d6a1afc35e8f490eb21cac043842506960d241cf83a307420d8c16f8eb911da17242cf84d31201021e75b837b080e)) (q (ReplayFast.packedGroup 6 0x21f424d8b08807f004c0048021075200f41818055005e00441d4884d08da00f401f8d4902822c840088dd706ca0ddc441403f85a20302017c0110752374466e805500570b4421f8de8804b00440124021801237f40048e0d1be600246ec80371786002c015802119c9009621d803f016d008621f8e0a8013004c13980090026008401280b901d9009601780250012004c1d48c48805f00940048021002600bc02e8058805f00246588025002600847a18009096e013c62240258012009465b80130042009401780090086011402a8246808b00046488109195d010e0048025196100be01080090062327a012c0090042021c012802f004200240128031195500be64e8115199100960048087018a004c010803100ba12dc52490ad070e10941c48ca5192e0e946614009802609cc00980210752002405c803d1a56004c01080090172011401e8f1b007a11041d480311d763c6478780d500ca1bc2004c013004201440228009004a0ea469583a91a52342c6918d2706ba135c39c811300f500961d48043075201740188a031a8a344c6a18d390b920d7408484d70c7e1ce43b08113158a2c440ca81a3034200dc0c78191005e00940e681dd046e07f40e1875f0b620ad40de843d05ca0f4a021c03703b10026009802100a2011400480b700a6010c2208f1a8087010c01f405380a611040318f0d022a3ae2031c00d000a0272029c099007d002602e8063088200240008ed302123cd2004c00d0012014a031c05d00fa35f46d48da71b420d7426b876100c501f603e8009006e0092032c6fb00c714543af405180260ea4010801300c602e40288d3e80c7004c1398063002601440324063802600847a1805100c60ea469f40638062241c01b8a49081a122403f846f03b205141c486df1a1d014600982730042004c028816f00c601440228021002602dc04a800d0c623ed400086e90282412c068823704ea08741108223052e28947a5894f07b2070424f84cf0812103419e82c306b6255204ac4411e25018e75a8051808a004c0108063007a0144212844114923cea028c00d00a2369403ed04b046e08741108fcb04460acc7a782f3032a0632028c0c500a1018e01e801300423d0c76780c5006212dc483803714920dfc85683870ada1f247668d791d8a2fe476581410b92070c42e4045802609cc0318013004201141d480311a2a0ea4018805d1a3d018e0098021008a00c4031807d20763b7c13082211f8a1f6c01e8267213d01f60188edd00ba3bf2031c013004201140318031012a3b7c018803d1b0e05040068f890d4218b401e8f430b4a00c477d8ef10b92046c5ac8037005e0c6c60690a9046e070c26d807d10ba0654109409580260084022806300623aba031c5a500ba00c475180990c5a3b5c76d811b00c501761d48031096e04e4856861110dd013e03f8408808b013c0228013004202e47a1805d00623b6401889071a3601fe12f84f680bb00c476c8273018a0034028c031096e241c5248139081a050c0a2404f809e0082022c0450041013e0188ef6808b00c47544021809e01146568045009e3c1c0108045009e004c03f809480430084022804f00ba004a010c04f008a0144220802105823bfa04ac045009e3c0203fd03b1e090146009804500a2013c1398f0480a30144022804f1e0d0146022804f0026014402ec3a91a410146010804f008a004c76a800d1e020c6c11b8eff1e06172402880b70e8e088c09a805516b5014600086310e761d8c41187d50a9901160288045009e004c02cc3a9187d0146022804f196e0144009903b008a00840278cb5063610ec11b80f7195d0146022804f196101160098273009e01440228013004201641d48d2880b3003400086f514a23c32022c0510042013c009804504e63c6a022c00d0002011438a86e920763b7458e8058808b016420b80451db101661398f1680a30164010804f00a23c642b3835d1e1d016602780511dbe0084027805100ba3c62022c00d00020112028c05900260144010804f0752348c693841710f601ee02a8b0c80e33f7c156823700e1016600980510042013c21d800d063608dc82580b7055a1d1c111800d0a6e3d3c24f819500b2075c0c74071887618c42b9863680a301440278f1480a3013c010801300a201961d48d2480a3003421f80510e8e00d41118a251859013e0108013009e0194038807b04e632fa03dc0111942003465c835d00f60ea4620407180260084027806500e201fc04a82731e590256006903b00023e24374873b0d423c7c794835d0a1a13f402a8b6a80ff01c4032804f0042004c04a807f006e00346998f211e56308c12f835d0b92070c0c88195026205ea03fc0130042013c0328071012a16940068f2106ba01fa04ac3a9012a0154587835f1a5a34c407980371729025618d8441007a003411b904b00aa2c646ca81ef1b3101c60328011009e004c0388ee720763ba2038c0650022013c01080131dd20044006862d1dc23b9408d805516a501960278cbb00ca013c00983a91a5d0196027802100260194038800d08821cf41ae8f1c80cb013c009806500e309cc7924065802600f402780211e463b8c6cb800d00021d8c39d8631063608dc41181cd1e3a02540c7404f80ca013c0108013019e003403880b306ba09cc79a407184e63cf2032c04f00e2) (ReplayFast.packedGroup 6 0x392c7218e451c4e392419f8e35010217247138075004500ae7138e4d009e00ac1bd8e4a80573934016804f006238d47228041088233c420584b301ea038c019802b17a101060188e3500823912027c0311c8a109471a804186ba1cf40068db0805b39147138f61084a3f4c20680311c6a00d40b98bd0801701ec005802d0082013c008803d1abe358c01b8d651746241c2218a48805b01ec005802d009f00f46ae402d806e014c0164041807a35aa016c011005a00f46af402d805a00f46b4402d80021ba438a8f890ea6105c30f877b08320cac1ba86df007a10c41ac84cb140a129a005c07b005a013c00582d1005a013c03d800b1676004459880b306ba2cda005c08d008200ec005810300be00047c486f50d42002c3378db914a201fc07a8cf880bf002c20b8587082e02cc1ba86df06ae0d7424f8389070e0eb426c80f519e901060088041006e2f3a020c0111c7a105c6d7800b007631c4081804119de03340a08f89144a38643508223043a01fc11b80768083002c020803b07ee03d403f86a1114a1c4c19e805f06ae01b203fc1c30082136c0bf81950446078c4f5404f80f600b401d80111c4a38bc6378e2b009e38c401b8dad179a014c512863d0446385c125821d19da08dc10f404f947e2904027803700a5013e21b80010e7a19c47c18feb0ec60d841d184a1012500b603d8011005a38a47178e25020600447198a3f165e241c01d8a49096e05b420f8c6f084a0a4c0fb81f91c560b7c2158393036a05447188ced05ae136427886110b92050405a889b05aa221c44987ff05d60d8c1b084cf20a100b603d801100fa00b472b8b350076393c03f832f009e0034041825d21061834191809f107d020e727800d06ba258c7e7873d07120e7c212847f070e3e4c08f8a9a80ff394c70e902b004900b603d802d1b7a3974006835d01ca04cc6de402d920e00dc01d8a49096e10342128489002a03641fa81f9075a140c2fe85eb0be215c42b78207059a072c102802d02e62cda03ec0111c8238dc4838a490912004472084b7015101ee723803b167201ec716405f81ea0ff421280e30a5e017a03dc07b001a009203dce47007a01ec728807f1c8e000438a86e900fa109436f8375067a0e2424f8357070e020c2958cf68107109421c83531c7501fe20b8e5e80fb1dec72f407b9c8e398c01884b71c7638b401b8bd708161024212840d02e63962038c01f00d237c2032cedf003e3782031c0311c850186154825b0441017e211809a8057002c0154029805223fc07f85d506e501761ae860d00ba08dc7cb85c1084a171c52c891e80bb061c0a686a5084a1ca41de4059800a05f2024c0030091015e018813880a701841504051804e07aa027c02f1b6501160528012804f009c0094043922a004a017c057002500ae8388108804b00ac012801318b601a40ae402b98da0096012802f0056378c2178dee805700ac009802f1b5e36c40088db6805700bc022802b0085011602180691bea374c0228081164a001c7ea4045808601a46f9804300d2374c6fa804503ce3f52022c04300d207446fa8dd3082e009400980351faa001c59280451be237dc2e4870502aa023c07a83790446177c011858f084a22740714045865e09748418ffd1ee60c8c0e3826f0732028c09d805e8087383c0178df9002237b2017c025002600bc0218013008a36c46dc8dad1b6a0494000804d8dd2272a022c341002601cc017806903a237d46e98417008a37dc83a86a720f9011610880691bea105c08680131be20d7414688bb20f62c940aa8425129a3e5c1328289057d010e6d980691bdd00be0128e011bf200dc6ef8e1302b2000437489cb1c11009601880fd002600c40418025006200bc1bd860d05be109422e8449073e0b142bd81cd00e619c402180690cc609040aa4043824a36c2017c025006236f40e880731bf200f46ac829d137e18cc674823708ba24b412b812e804b00c40128082805701a46f040258062009401581d100d201cc6e98df11bee0d74121906102961972015cdad1b6200dc0308464804b00846fc8dbd1c2a373c830803d1ab10086108803100e5004e0048013004a01340108c630062317c0868c6d00ba3182010c009004a00bc02680210056378c0088dee805f00ac02680090062004c6f380311bc201746f6402b809a00940048013005637540868dd300ba377a015c009009a0094009802b005e0ea4670402f821a0ea466f805d19d100ae004804d002600ac086802f0086002c168808d00aa37e2021c10d008601740484043821a356400086310dea3ed470a8779127a0e7c11b82211f9642d41ef82b2805f02e401e8df88057002402680251bfe110401580a1017d00ae39e835d1bf500960098273001200946358c5d005e30dc0158c61010e0302015c009005500be1d480128057080c630402587ee00840048013004a377401583a919ce37dc042800b011900ae6f580111bed00961fb8009005e374c1fb802f00260024012802b007f37d445d835d1be100ae1d48cde804b0fdc004802f1bf200bc01080090026009402a83a919be374c1688070804b004c010802f001201541d48cdf0056074c012402b80563742017c02f007e002421b8ddf006e2f241a18e08807f00bc0108011001237b2017c0210022002400983a9109a00bc01f805519b6))) (q (q (ReplayFast.packedGroup 6 0x1c00b401d8006006e75d80af1c4d005e00180150016005c00c801b1b6200740c28e42803b002c02081268037010c01980248033019471a4017800600540188033004a005c7218fd51c91005e005801f0336013200ac3a9005e031c0134003806e00ec001800b002a00446678039002600943338e62802b00ec00980170076005200bc00b001e00dc07380031c66000c01d8037018a2f7452b8a5318f63904005808b06be18c4000851d00923f3c32786e907160e341d1801b067a120413e814e802b010c0124003805a01a401580151ace00ec01b8c7717ae005c1cf8e5f000639440188907081a0062001ce2d0016000c04584170c6a03a413c83750cae041c0db804a802f002c0348015006e2f5c001842b1ca238b40348e5f082e0dd413d86de802b005401d801d0056002c007803700a2018430e81ad00a60e1c1d68527015601142ff85fd0aba08040fc8017049e0c8c107804f153e17cc10d80c280a700740288061002a0e14029856f0b1e177a029c55d0f65014601d802b00a20154436838500a6214a02ac03b0af215ec1c284730be5014600a803b003a00dc01586131562183402c856f0bfe17f42f181f9002e09ac028805480b31844306802b002a00ec5588613006e16342b88387095a0ca400b805104d60c7c02ac0fb20fd005e84d80e0802b0e0c1c0803b072e0e24034800b0ad2157c00a80250be215f414b81cd038606f435b80170cb2133463740538bd211cc2c0404f803a013c029802b00aa12d42568423092a122401d80e280ab00ec1c38395084614c424a848901c5014e008801d009e0ee41d68053077600ac02a84ad00b101561dd83b9005601542fe805986ce07da02ac5eb0ae20e042b740538a8a197c2a58872809f12dc215840b08120f241dc83ad0a96011629a856e803b01a400e8031096e241c5248457085610342258151073e00b40338019801638b400c8e3a803b00ec009801c8073002c003800317f1007601b803b037e01a4062800b001e0a3c01c8a4b17a638a45268c750116394403e835f008a103400e833b0712013c375864d0caa006c849804a809f002c1af803b00561f741a4839f084a0e1c25a84ad01c603e4194858d0afa15e41808128803b002c1af808b0dc21b8c7a4864f0cae1f7400e801b00960e841d1827d00b50116005835f01160cf400c86e10dc60e841d18f490c9e195c1a4801d0036133423d827d109603ba01cc03b004a00dc01d800b001e01a414781bf009e00e4022801117ad013e00580591c550116034800b0072004463b806f1cb100e60df800b1f12000435086e9108e00e420b8e5a8073002c1618e38806b002c0028e4904523d2a015c00b0056084401e8045007239346d88005006a018c7218e351ec23f4c212840d1c8a0d943f28e26806b00ac01e8211008a00e46d88103006a2f440e1800b148e290c713804105761a844238e448073013c00f8038809f002c01e83191bf101360b28cb6808b00bc3fb802680870c64005402b807a00ac78a8e870fd2054c01c402b805600e601c8024805700a4021801f0055010e00580050052010c726819b008a00c42bb8f071e363c647878ebb06d60522022c0290086393476f80451e0e002c76f8f0f0336001475d8f190c760132022c0431c9a3c3c05e8eba808700e4009402b80161fa43a380b90446390c713804111023912014ce8d0052370c00f8e1b204e009a014ce8d0026009400f8e1a801b0614713400b8052002c006807100d2007c0128de1164a00c46f98def00660f0426f81e91bea374c0f3835706e210941fd832b093e1b8421a80891bed00a6005800d003e06041a080730016003400f8069164a374c00f802500d200a46fb802b211605c2015c025006628ba014c01f021a0d04038802500d201740ca802b005228ba015c01f00d201c41ae802b1bde01c41ae8069003e02cc6fa402b803e0434012806905be00cc1cf81e71f9d00360068ed10016010c015800d0e9619ba006c04300160114015800d0e9600ec6648f890d56250c11b804f144a00dc615404f844608a410e8e9a808b010c0058ddf015a377c01e8d7d1d9218f40ce83691ce5010e0218ebb1bf200340188edf00023c3c37486f50191010e00580431bf23aec0068f890d421aac787819d056206dc80140438016010c6ef8043006e2ffc1878ec8808700ac01b804318460c3c7904043801a010c20b80010dbe0dd438a86e90eaa132c3bd832b0c3e11dc27983d7008a26dc38040458c5a19547c486b70d42070c51287871efe08b41158197094e1b6c14d81cf0379010e61a830f0cdd00ae01d8024801700ac005802d8076004a015c00b004600ac02180451db200b476f4045806200ba021c0431e2a009c009831b2146042a021c02f004e004c18d8803046e06540168ebb1e1e3c6c6fc82871e3100b602a80268057002c0118b6316be2c94017801300862a144018b5116ba2d8411b81951696062c0654023805e004c0188273008a3b640d38ede801701ec0058b330056008c5998e431c92389c0168db1001a0482020c4171c9100b67268e27084a3e5c11b860d005a38d421c8cf12072386c72484171b623914490822914c100b63068f731081008e7218e4b0046109421b843b1c6a33c40f483531c92389c722802506ae105c28686e50e66407c11180b08047) (ReplayFast.packedGroup 5 0x33e44e58cf480270054004800d005a001c008821100e6002c71c8e251c7a0dac009400f80120034016800700fa00240068011005a00541088073000e002c0078e4f1ca60d947148013801600147c486a100021cec27e9048801f002c004800d002200b400a8211001e01cc4838a49081a10942388009001e00545248425006e0034008802d042201cc003800b1c5606bc5e6400f801200b4003800b001e009400b80131cae06147194017801200340168011000e3902009c0130016003c0128005001200b4003871706be38ca009c009005a001c0018cfc801f00ec004400d801200b4003800b001e0834004803d1ace003401d803718ee00745eb400d800e000c67b4009800e002c00b80091b62390c018800d00310026004801b002a00bc00980230062007c07e4009802a006c0058009005e008c018801f1db2061475a401f865e00bc05c803302da04fc005800f00620ddc7d78003150a200c0ef80a7066201e40d98611109e015c1d9832d1f8e107c04b849c8037005c003800b1c9a3c547838f0f1e323aec1b58013004637e45428f1b034a08dc065401780160fdc003802f003601048248e44802b005c0168014803b18c432d81410016022c13c806b073e06dc0dd87ef04f6253a00bc0150046009a00ac015007a001c00b80111ace001c00b8011006239440018cf71c3e03347164017800e002c00b8e191b5e001401e8d5f0c7a38f200bc017003a002c003803d1a8e00147c486a11ad208a47fb8794803b001c01e8d5a802f002c0038003002e33ac7118dab000a18c47a48e211c2e1f7428e81f5073e0e241fa8e1c802f002c0038003002e336414e879519f1005e0038017053a36f4003800b0f2a399200bc29d0016001c00b810d0f2a397a00bc00b000e003c1068f890c621b0c7a48219046e005c1af87dd019a147439e839f071210941fa8f9720a5005e003800b001e08346d6863d1c5d00560038e1b1b62001c00580351c9206e43ca40078086009401d81810006002c66f8dd3000e37e40e48dc3004237bc00b80151bc1005e001803f19bd005600f81048007000c00a80171e2a034c7234017805600a400b80030072007c60c8f0f0016066c00780e7002a00741b587cf008e1ea201cc02b002e00540018bd1038600a2015c015005200ac001800b1c4e39141b581a5108e040434e840d00821cc47218e49125a2b14725402b805219cc0054029802e000c015800b001e37e402280b700e2039c012819f007200a48458df70c6241041708de0807300540108038808b000c00a8db08073000c00a80170016079c00e8def1bea02cc7ea835f1bc1005e00a800b003a)) (q (ReplayFast.packedGroup 1 0x844004800d002200b40398005001e004c0008ced1c5610e407840018026002c1af801500120034007802d000e000c008821100e6001400087170dd2) (ReplayFast.packedGroup 0 0x1c001800b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30370 : (runProg 6 (evenMask 217) (s30370,get4 s30370 0) p30370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h85 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s30370 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5071,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),Z6288,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7001 u37 37),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3194,(R (R Z7551 u61 61) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u69 Z341 69),Z5269,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1432 32),(R Z6569 u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z7120 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3447,(R Z7704 u61 61),Z3447,Z3447⟩⟩,⟨⟨Z616,Z5652,Z616,Z616⟩,⟨(R u96 Z1607 96),Z6739,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z7344,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3672,(R (R Z7799 u37 37) u55 55),Z3672,Z3672⟩⟩,⟨⟨Z936,Z6030,Z936,Z936⟩,⟨(R u69 Z1901 69),(R Z6895 u116 116),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7455 u116 116),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3878⟩⟩,⟨⟨⟨Z184,Z5133,Z184,Z184⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6328 u116 116),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u74 Z2169 74),Z7020,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7585 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z385,Z5324,Z385,Z385⟩,⟨Z1498,(R (R Z6605 u37 37) u116 116),Z1498,Z1498⟩,⟨Z2302,Z7138,Z2302,Z2302⟩,⟨Z3495,(R Z7730 u122 122),Z3495,Z3495⟩⟩,⟨⟨Z660,Z5749,Z660,Z660⟩,⟨(R u96 Z1649 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2459 48),(R Z7370 u37 37),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3735,(R (R Z7822 u61 61) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z1002,Z6074,Z1002,Z1002⟩,⟨Z1984,(R Z6932 u82 82),Z1984,Z1984⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7478 u61 61) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4773⟩⟩,⟨⟨⟨Z247,Z5183,Z247,Z247⟩,⟨Z1374,(R Z6411 u98 98),Z1374,Z1374⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,⟨Z3331,(R Z7604 u61 61),Z3331,Z3331⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5431,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),(R (R Z6660 u55 55) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2344,(R Z7157 u61 61),Z2344,Z2344⟩,⟨Z3559,(R Z7752 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z735,Z5816,Z735,Z735⟩,⟨Z1765,(R Z6831 u37 37),Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z7395 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3827⟩,⟨⟨(R u21 Z1100 21),Z6112,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2022,(R (R Z6953 u82 82) u116 116),Z2022,Z2022⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7513 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4854⟩⟩,⟨⟨⟨Z300,Z5225,Z300,Z300⟩,⟨Z1401,(R Z6512 u116 116),Z1401,Z1401⟩,⟨Z2233,(R (R Z7087 u37 37) u82 82),Z2233,Z2233⟩,⟨Z3394,(R Z7628 u55 55),Z3394,Z3394⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5469,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6717 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z7313 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3633,(R Z7776 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z774,(R Z5930 u116 116),Z774,Z774⟩,⟨Z1824,(R (R Z6860 u37 37) u122 122),Z1824,Z1824⟩,⟨(R u118 (R u114 Z2773 114) 118),(R Z7415 u37 37),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z3856⟩,⟨⟨(R Z1195 u85 85),(R Z6154 u55 55),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z6983,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7531 u37 37) u82 82),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5085,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1244 96),Z6305,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7006 u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R (R Z7556 u61 61) u82 82) u116 116),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z353,Z5277,Z353,Z353⟩,⟨(R u96 Z1446 96),(R Z6578 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z7125 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3455,(R (R Z7709 u37 37) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z628,Z5671,Z628,Z628⟩,⟨(R u32 Z1632 32),(R Z6765 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z7353 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3684,(R (R (R Z7804 u37 37) u55 55) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6046 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6918 u82 82),Z1924,Z1924⟩,⟨(R Z2865 u55 55),(R Z7461 u37 37),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5140,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1316,(R Z6346 u61 61),Z1316,Z1316⟩,⟨Z2192,(R Z7025 u116 116),Z2192,Z2192⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7590 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z398,Z5375,Z398,Z398⟩,⟨Z1505,(R (R Z6613 u37 37) u55 55),Z1505,Z1505⟩,⟨Z2326,Z7143,Z2326,Z2326⟩,⟨Z3503,(R (R Z7737 u55 55) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z679,Z5770,Z679,Z679⟩,⟨(R u96 Z1653 96),(R (R Z6800 u82 82) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),(R Z7375 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3760,(R Z7830 u122 122),Z3760,Z3760⟩⟩,⟨⟨Z1023,(R Z6088 u55 55),Z1023,Z1023⟩,⟨(R Z2002 u55 55),(R Z6938 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3006,(R Z7488 u61 61),Z3006,Z3006⟩,Z4799⟩⟩,⟨⟨⟨Z267,Z5189,Z267,Z267⟩,⟨Z1380,(R Z6420 u37 37),Z1380,Z1380⟩,⟨Z2218,(R Z7067 u61 61),Z2218,Z2218⟩,⟨Z3339,(R (R Z7609 u37 37) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z519,Z5435,Z519,Z519⟩,⟨(R u32 Z1535 32),(R (R Z6672 u61 61) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R (R Z7162 u61 61) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3575,(R (R (R Z7758 u61 61) u98 98) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z739,Z5847,Z739,Z739⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6838 u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R Z7401 u82 82) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3831⟩,⟨⟨(R u118 Z1141 118),Z6118,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2027,(R (R Z6958 u61 61) u82 82),Z2027,Z2027⟩,⟨Z3054,(R (R Z7518 u55 55) u82 82),Z3054,Z3054⟩,Z4865⟩⟩,⟨⟨⟨Z320,Z5253,Z320,Z320⟩,⟨Z1406,(R (R Z6538 u37 37) u98 98),Z1406,Z1406⟩,⟨Z2237,(R (R Z7092 u82 82) u122 122),Z2237,Z2237⟩,⟨Z3424,(R (R Z7689 u37 37) u98 98),Z3424,Z3424⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5503,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z6722,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R Z7319 u61 61) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3641,(R Z7781 u61 61),Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1832,(R Z6866 u122 122),Z1832,Z1832⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7420 u122 122),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z3860⟩,⟨⟨(R Z1200 u85 85),(R Z6160 u122 122),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6988 u55 55),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,(R (R Z7536 u82 82) u122 122),Z3147,Z3147⟩,Z5028⟩⟩⟩,⟨⟨⟨⟨Z152,Z5097,Z152,Z152⟩,⟨Z1254,Z6314,Z1254,Z1254⟩,⟨Z2139,(R (R Z7010 u37 37) u116 116),Z2139,Z2139⟩,⟨Z3251,(R (R Z7564 u82 82) u122 122),Z3251,Z3251⟩⟩,⟨⟨Z359,Z5303,Z359,Z359⟩,⟨(R u96 Z1456 96),(R Z6592 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R (R Z7129 u37 37) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3462,(R Z7714 u55 55),Z3462,Z3462⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5706,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1640 32),(R Z6778 u61 61),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),(R Z7360 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3703,(R (R (R Z7812 u37 37) u55 55) u122 122),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6058,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1950 u54 54),Z6923,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2882 118),(R Z7466 u37 37),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3886⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5146,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1336 74),(R (R Z6378 u82 82) u116 116),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2200,(R (R Z7033 u55 55) u61 61),Z2200,Z2200⟩,⟨Z3319,(R Z7595 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z405,Z5389,Z405,Z405⟩,⟨(R Z1514 u85 85),(R Z6624 u37 37),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2332,(R (R Z7148 u37 37) u55 55),Z2332,Z2332⟩,⟨Z3519,(R (R Z7741 u37 37) u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z697 u10 10),Z5783,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),Z6809,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),(R Z7380 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3764,(R (R Z7838 u55 55) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z1040 u116 116),Z6093,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2010,(R Z6943 u122 122),Z2010,Z2010⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7493 u37 37) u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4805⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5198,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1390,(R Z6436 u55 55),Z1390,Z1390⟩,⟨Z2225,(R Z7074 u37 37),Z2225,Z2225⟩,⟨Z3357,(R Z7614 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5439,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6700 u55 55) u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z7170 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3614,(R (R (R Z7767 u61 61) u98 98) u122 122),Z3614,Z3614⟩⟩,⟨⟨Z746,Z5859,Z746,Z746⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6848 u37 37),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2647,(R (R Z7405 u82 82) u116 116),Z2647,Z2647⟩,Z3847⟩,⟨⟨(R u21 Z1160 21),(R Z6131 u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),(R Z6963 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3061,(R (R Z7522 u82 82) u98 98),Z3061,Z3061⟩,Z4900⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5260,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),(R (R Z6553 u55 55) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2241,Z7098,Z2241,Z2241⟩,⟨Z3433,(R (R Z7694 u98 98) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z590,Z5543,Z590,Z590⟩,⟨(R u96 Z1599 96),(R Z6727 u55 55),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,(R Z7324 u37 37),Z2401,Z2401⟩,⟨Z3647,(R (R Z7786 u61 61) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5990 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,(R (R Z6880 u55 55) u61 61),Z1853,Z1853⟩,⟨Z2821,(R Z7444 u98 98),Z2821,Z2821⟩,Z3864⟩,⟨⟨(R u32 Z1212 32),(R Z6168 u61 61),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),(R Z6992 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7540 u37 37) u82 82) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨Z161,Z5110,Z161,Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6320 u37 37),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2150,(R (R Z7015 u37 37) u61 61),Z2150,Z2150⟩,⟨Z3262,Z7579,Z3262,Z3262⟩⟩,⟨⟨Z377,Z5309,Z377,Z377⟩,⟨(R u21 Z1474 21),(R Z6601 u37 37),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2286 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3467,(R Z7721 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u69 Z653 69),Z5743,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1645 96),Z6786,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z7364 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3710,(R (R (R Z7816 u37 37) u61 61) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z991,Z6065,Z991,Z991⟩,⟨(R u118 Z1966 118),(R Z6928 u55 55),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2962,(R Z7471 u122 122),Z2962,Z2962⟩,Z4758⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5164,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1363,(R (R Z6392 u82 82) u122 122),Z1363,Z1363⟩,⟨Z2204,Z7057,Z2204,Z2204⟩,⟨Z3325,(R Z7599 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z504 74),Z5415,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),(R Z6640 u55 55),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,(R Z7152 u116 116),Z2340,Z2340⟩,⟨Z3525,(R (R Z7746 u37 37) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u74 Z714 74),Z5788,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6814 u55 55),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z7387 u61 61) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3799,(R (R (R Z7850 u55 55) u61 61) u122 122),Z3799,Z3799⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R Z6098 u61 61),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z2017,(R (R Z6949 u82 82) u98 98),Z2017,Z2017⟩,⟨Z3032,(R (R Z7498 u82 82) u122 122),Z3032,Z3032⟩,Z4810⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5213,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1397,(R Z6448 u61 61),Z1397,Z1397⟩,⟨Z2229,(R Z7079 u122 122),Z2229,Z2229⟩,⟨Z3378,(R (R Z7619 u55 55) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z544,Z5459,Z544,Z544⟩,⟨(R u96 Z1559 96),(R Z6710 u61 61),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z7307 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3618,(R (R Z7772 u37 37) u55 55),Z3618,Z3618⟩⟩,⟨⟨Z761,Z5871,Z761,Z761⟩,⟨Z1819,(R Z6855 u61 61),Z1819,Z1819⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7410 u61 61) u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3852⟩,⟨⟨Z1184,(R Z6140 u37 37),Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R Z6968 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,(R (R (R Z7527 u55 55) u82 82) u98 98),Z3078,Z3078⟩,Z4910⟩⟩,⟨⟨⟨Z334,Z5265,Z334,Z334⟩,⟨(R u32 Z1425 32),(R (R Z6565 u61 61) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z7105,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3439,(R Z7699 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u74 Z595 74),Z5603,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1603 96),Z6733,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z7329 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3654,(R Z7794 u122 122),Z3654,Z3654⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6008 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6891 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7449 u55 55) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3874⟩,⟨⟨(R u32 Z1219 32),(R Z6264 u37 37),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,(R (R Z6997 u55 55) u98 98),Z2084,Z2084⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R (R Z7545 u37 37) u61 61) u82 82),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1236 96),(R Z6289 u61 61),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z7002,Z2110,Z2110⟩,⟨(R Z3207 u122 122),(R (R (R Z7553 u55 55) u82 82) u116 116),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u69 Z342 69),Z5271,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1440 96),(R Z6571 u37 37),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z7121,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,(R Z7705 u37 37),Z3451,Z3451⟩⟩,⟨⟨Z618,Z5658,Z618,Z618⟩,⟨(R u96 Z1608 96),(R Z6740 u37 37),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z7345 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3675,(R (R Z7800 u37 37) u122 122),Z3675,Z3675⟩⟩,⟨⟨Z941,Z6038,Z941,Z941⟩,⟨(R u69 Z1906 69),(R Z6897 u55 55),(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2840,(R Z7457 u55 55),Z2840,Z2840⟩,Z3879⟩⟩,⟨⟨⟨Z185,Z5137,Z185,Z185⟩,⟨Z1307,(R Z6334 u55 55),Z1307,Z1307⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7021 u61 61),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7587 u61 61),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z391,Z5349,Z391,Z391⟩,⟨Z1499,(R (R Z6606 u37 37) u116 116),Z1499,Z1499⟩,⟨Z2308,(R Z7139 u116 116),Z2308,Z2308⟩,⟨Z3496,(R (R Z7733 u37 37) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u69 Z664 69),Z5753,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1650 96),(R Z6797 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),(R (R Z7371 u37 37) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3756,(R (R Z7827 u55 55) u122 122),Z3756,Z3756⟩⟩,⟨⟨Z1004,Z6076,Z1004,Z1004⟩,⟨Z1995,Z6933,Z1995,Z1995⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7483 u55 55) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4774⟩⟩,⟨⟨⟨Z261,Z5184,Z261,Z261⟩,⟨Z1375,(R Z6417 u37 37),Z1375,Z1375⟩,⟨Z2210,(R Z7062 u116 116),Z2210,Z2210⟩,⟨Z3333,(R Z7605 u37 37),Z3333,Z3333⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5432,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),(R (R Z6664 u116 116) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2345,(R (R Z7159 u55 55) u116 116),Z2345,Z2345⟩,⟨Z3560,(R (R Z7753 u61 61) u98 98),Z3560,Z3560⟩⟩,⟨⟨Z736,Z5834,Z736,Z736⟩,⟨Z1770,Z6832,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R (R Z7396 u61 61) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3828⟩,⟨⟨(R u21 Z1101 21),(R Z6113 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2023,(R (R Z6955 u55 55) u82 82),Z2023,Z2023⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7514 u37 37) u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4859⟩⟩,⟨⟨⟨Z308,Z5236,Z308,Z308⟩,⟨Z1402,(R Z6532 u61 61),Z1402,Z1402⟩,⟨Z2234,(R Z7088 u82 82),Z2234,Z2234⟩,⟨Z3395,(R (R Z7629 u55 55) u61 61),Z3395,Z3395⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5470,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z6718,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R (R Z7314 u82 82) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3635,(R Z7778 u55 55),Z3635,Z3635⟩⟩,⟨⟨Z775,(R Z5942 u122 122),Z775,Z775⟩,⟨Z1826,(R Z6861 u37 37),Z1826,Z1826⟩,⟨(R u118 Z2774 118),Z7416,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3857⟩,⟨⟨(R Z1196 u85 85),(R Z6157 u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2058 112),(R Z6984 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3134,(R Z7532 u82 82),Z3134,Z3134⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5089,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1245 96),Z6307,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7007,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z3236 u55 55),(R (R (R Z7561 u55 55) u82 82) u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z354,Z5280,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6580 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z7126,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3456,(R Z7710 u37 37),Z3456,Z3456⟩⟩,⟨⟨Z634,Z5690,Z634,Z634⟩,⟨(R u32 Z1633 32),Z6770,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R (R Z7354 u37 37) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3697,(R (R (R Z7805 u37 37) u116 116) u122 122),Z3697,Z3697⟩⟩,⟨⟨Z967,Z6049,Z967,Z967⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,⟨(R Z2866 u54 54),(R (R Z7462 u37 37) u116 116),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5143,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1322,(R (R Z6362 u82 82) u98 98),Z1322,Z1322⟩,⟨Z2193,(R (R Z7026 u61 61) u116 116),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7591 u98 98) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z401,Z5379,Z401,Z401⟩,⟨Z1508,(R (R Z6616 u37 37) u55 55),Z1508,Z1508⟩,⟨Z2327,(R Z7144 u61 61),Z2327,Z2327⟩,⟨Z3505,(R (R Z7738 u98 98) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R Z692 u10 10),Z5771,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),(R (R Z6802 u55 55) u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),(R (R Z7376 u37 37) u61 61),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3761,(R (R Z7831 u61 61) u122 122),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6089 u122 122),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2004,Z6939,Z2004,Z2004⟩,⟨Z3009,(R Z7490 u82 82),Z3009,Z3009⟩,Z4800⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5191,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1385,Z6421,Z1385,Z1385⟩,⟨Z2219,(R Z7068 u82 82),Z2219,Z2219⟩,⟨Z3341,(R Z7610 u37 37),Z3341,Z3341⟩⟩,⟨⟨Z522,Z5436,Z522,Z522⟩,⟨(R u96 Z1546 96),(R (R Z6692 u55 55) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7167 u55 55) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3579,(R (R (R Z7763 u55 55) u98 98) u122 122),Z3579,Z3579⟩⟩,⟨⟨Z740,Z5849,Z740,Z740⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6840 u37 37) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7402 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3832⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6126,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2028,Z6960,Z2028,Z2028⟩,⟨Z3055,(R (R Z7519 u82 82) u122 122),Z3055,Z3055⟩,Z4867⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5255,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1408,(R (R Z6539 u37 37) u98 98),Z1408,Z1408⟩,⟨Z2238,(R Z7093 u82 82),Z2238,Z2238⟩,⟨Z3427,(R Z7690 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z565,Z5505,Z565,Z565⟩,⟨(R u32 Z1579 32),(R Z6723 u37 37),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z7321,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3642,(R (R Z7783 u55 55) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5972,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,Z6867,Z1834,Z1834⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7422 u61 61),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z3861⟩,⟨⟨(R u32 Z1206 32),Z6162,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R Z6989 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7537 u82 82),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨Z158,Z5100,Z158,Z158⟩,⟨Z1255,Z6315,Z1255,Z1255⟩,⟨Z2141,(R (R Z7012 u37 37) u55 55),Z2141,Z2141⟩,⟨Z3252,(R (R (R Z7565 u61 61) u82 82) u122 122),Z3252,Z3252⟩⟩,⟨⟨Z360,Z5304,Z360,Z360⟩,⟨(R u96 Z1457 96),Z6596,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R Z7130 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3463,(R Z7717 u61 61),Z3463,Z3463⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5707,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6779 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R (R Z7361 u61 61) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3704,(R (R Z7813 u37 37) u55 55),Z3704,Z3704⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6059,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1953 118),(R Z6924 u37 37),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2891 u116 116),(R (R Z7467 u37 37) u61 61),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4751⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5147,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u74 Z1339 74),(R (R Z6379 u82 82) u116 116),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2201,(R Z7034 u122 122),Z2201,Z2201⟩,⟨Z3320,(R (R Z7596 u61 61) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z497 74),Z5400,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1516 u85 85),(R (R Z6626 u37 37) u61 61),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2333,(R (R Z7149 u37 37) u122 122),Z2333,Z2333⟩,⟨Z3521,(R (R (R Z7742 u37 37) u98 98) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u74 Z702 74),Z5785,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1658 96),(R Z6810 u37 37),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R Z7382 u61 61),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3793,(R (R (R Z7839 u55 55) u61 61) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z6095,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2013,Z6944,Z2013,Z2013⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7494 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4807⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5203,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨Z1394,(R Z6445 u61 61),Z1394,Z1394⟩,⟨Z2226,Z7075,Z2226,Z2226⟩,⟨Z3359,(R Z7615 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z535 u9 9),Z5440,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6705 u61 61) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7171 u61 61) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R (R Z7768 u61 61) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z747,Z5865,Z747,Z747⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6849,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R (R Z7407 u55 55) u82 82),Z2648,Z2648⟩,Z3848⟩,⟨⟨(R Z1173 u55 55),(R Z6132 u98 98),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),Z6964,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3067,(R (R (R Z7523 u37 37) u82 82) u98 98),Z3067,Z3067⟩,Z4902⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5262,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1418 32),(R (R Z6555 u55 55) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,(R Z7099 u37 37),Z2242,Z2242⟩,⟨Z3434,(R (R Z7696 u61 61) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u10 10),Z5548,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),(R Z6728 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z7325,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3649,(R (R Z7791 u55 55) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5994,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6886,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2822,(R (R Z7445 u37 37) u98 98),Z2822,Z2822⟩,Z3866⟩,⟨⟨(R u32 Z1215 32),(R Z6238 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R (R Z6993 u37 37) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7542 u37 37) u55 55) u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z5116,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1281,Z6322,Z1281,Z1281⟩,⟨(R Z2159 u10 10),(R Z7016 u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3264,(R Z7580 u37 37),Z3264,Z3264⟩⟩,⟨⟨Z378,Z5311,Z378,Z378⟩,⟨(R u21 Z1480 21),(R Z6602 u37 37),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2287 112),(R Z7135 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3488,(R (R Z7722 u61 61) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z654,Z5744,Z654,Z654⟩,⟨(R u96 Z1646 96),(R Z6790 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z7366 u55 55),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3716,(R (R Z7817 u37 37) u61 61),Z3716,Z3716⟩⟩,⟨⟨Z992,Z6066,Z992,Z992⟩,⟨(R u118 Z1970 118),(R Z6929 u122 122),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2965,(R Z7473 u61 61),Z2965,Z2965⟩,Z4760⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5167,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1368,(R (R Z6398 u61 61) u82 82),Z1368,Z1368⟩,⟨Z2205,(R Z7058 u98 98),Z2205,Z2205⟩,⟨Z3326,(R Z7601 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5417,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),(R Z6641 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,(R Z7154 u55 55),Z2341,Z2341⟩,⟨Z3536,(R (R (R Z7747 u37 37) u61 61) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u74 Z715 74),Z5801,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6815 u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7392 u55 55) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3800,(R (R Z7851 u55 55) u61 61),Z3800,Z3800⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z6100 u61 61),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z2019,(R Z6950 u82 82),Z2019,Z2019⟩,⟨Z3035,(R Z7499 u82 82),Z3035,Z3035⟩,Z4816⟩⟩,⟨⟨⟨Z288,Z5217,Z288,Z288⟩,⟨Z1398,(R Z6502 u37 37),Z1398,Z1398⟩,⟨Z2230,(R Z7082 u82 82),Z2230,Z2230⟩,⟨Z3384,(R (R Z7620 u116 116) u122 122),Z3384,Z3384⟩⟩,⟨⟨Z545,Z5460,Z545,Z545⟩,⟨(R u96 Z1560 96),(R Z6712 u61 61),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R (R Z7310 u82 82) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3619,(R (R Z7773 u37 37) u122 122),Z3619,Z3619⟩⟩,⟨⟨Z771,Z5872,Z771,Z771⟩,⟨Z1820,(R Z6856 u37 37),Z1820,Z1820⟩,⟨(R (R Z2652 u50 50) u51 51),Z7412,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3853⟩,⟨⟨Z1191,Z6144,Z1191,Z1191⟩,⟨(R u48 Z2045 48),Z6969,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z4916⟩⟩,⟨⟨⟨Z335,Z5266,Z335,Z335⟩,⟨(R u32 Z1426 32),(R (R Z6566 u61 61) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z7106 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3443,(R Z7701 u55 55),Z3443,Z3443⟩⟩,⟨⟨Z601,Z5624,Z601,Z601⟩,⟨(R u96 Z1604 96),(R Z6734 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z7330,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3656,(R (R Z7795 u61 61) u122 122),Z3656,Z3656⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6018 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6892,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7450 u98 98) u122 122),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3875⟩,⟨⟨(R u32 Z1221 32),Z6268,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6998 u98 98) u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3184 u54 54),(R (R Z7546 u82 82) u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5077,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1238 96),Z6297,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7003 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3211,(R (R (R Z7554 u82 82) u116 116) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z346,Z5272,Z346,Z346⟩,⟨(R u96 Z1444 96),(R Z6572 u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7122 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,(R (R Z7706 u37 37) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z621,Z5665,Z621,Z621⟩,⟨(R u32 Z1628 32),Z6741,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R Z7347 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3679,(R Z7801 u37 37),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6040,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1912 69),(R Z6898 u122 122),(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7458 u122 122),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3880⟩⟩,⟨⟨⟨Z186,Z5138,Z186,Z186⟩,⟨Z1309,(R Z6338 u122 122),Z1309,Z1309⟩,⟨Z2189,(R (R Z7023 u55 55) u116 116),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7588 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z392,Z5362,Z392,Z392⟩,⟨Z1502,(R (R Z6607 u37 37) u116 116),Z1502,Z1502⟩,⟨(R Z2318 u61 61),(R Z7141 u55 55),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,(R Z7734 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R Z667 u73 73),Z5760,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),(R (R Z6798 u37 37) u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R (R Z7373 u37 37) u55 55),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3758,(R Z7828 u55 55),Z3758,Z3758⟩⟩,⟨⟨Z1005,(R Z6078 u116 116),Z1005,Z1005⟩,⟨(R Z1999 u37 37),(R Z6936 u98 98),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2999,(R (R Z7485 u55 55) u61 61),Z2999,Z2999⟩,Z4775⟩⟩,⟨⟨⟨Z262,Z5185,Z262,Z262⟩,⟨Z1376,(R Z6418 u37 37),Z1376,Z1376⟩,⟨Z2214,(R Z7064 u55 55),Z2214,Z2214⟩,⟨Z3335,(R (R Z7606 u37 37) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z512,Z5433,Z512,Z512⟩,⟨(R u32 Z1533 32),(R Z6668 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,(R (R Z7160 u116 116) u122 122),Z2346,Z2346⟩,⟨Z3561,(R (R (R Z7755 u55 55) u98 98) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z737,Z5836,Z737,Z737⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6833 u116 116),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R Z7397 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3829⟩,⟨⟨(R u21 Z1103 21),(R Z6114 u82 82),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2024,(R (R Z6956 u82 82) u122 122),Z2024,Z2024⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7515 u82 82),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4860⟩⟩,⟨⟨⟨Z309,Z5242,Z309,Z309⟩,⟨Z1403,(R Z6534 u98 98),Z1403,Z1403⟩,⟨Z2235,(R (R Z7089 u82 82) u116 116),Z2235,Z2235⟩,⟨Z3397,(R (R Z7631 u61 61) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5483,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z6720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R (R Z7316 u55 55) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3637,(R Z7779 u122 122),Z3637,Z3637⟩⟩,⟨⟨Z777,Z5956,Z777,Z777⟩,⟨Z1828,(R (R Z6862 u37 37) u61 61),Z1828,Z1828⟩,⟨(R u118 Z2775 118),(R Z7417 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3858⟩,⟨⟨(R Z1197 u85 85),(R Z6158 u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2061 112),Z6985,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3135,(R (R Z7533 u82 82) u116 116),Z3135,Z3135⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5091,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1247 96),(R Z6310 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z7008 u61 61),Z2136,Z2136⟩,⟨Z3248,(R (R Z7562 u55 55) u82 82),Z3248,Z3248⟩⟩,⟨⟨Z356,Z5284,Z356,Z356⟩,⟨(R u96 Z1451 96),(R Z6588 u55 55),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z7127 u61 61),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3458,(R (R Z7711 u37 37) u61 61),Z3458,Z3458⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5692,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6771 u37 37),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R Z7355 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3699,(R (R Z7806 u37 37) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6051,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1942,Z6921,Z1942,Z1942⟩,⟨(R u118 Z2869 118),(R (R Z7464 u37 37) u55 55),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5144,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1325,(R (R Z6370 u37 37) u82 82),Z1325,Z1325⟩,⟨Z2197,(R (R Z7031 u55 55) u122 122),Z2197,Z2197⟩,⟨Z3317,(R (R Z7593 u55 55) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z403,Z5381,Z403,Z403⟩,⟨Z1511,(R (R Z6618 u37 37) u122 122),Z1511,Z1511⟩,⟨Z2329,(R Z7145 u37 37),Z2329,Z2329⟩,⟨Z3506,(R Z7739 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R Z694 u10 10),Z5773,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1655 96),(R Z6804 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R Z7377 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3762,(R Z7832 u61 61),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z6091 u122 122),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z2006,(R Z6940 u116 116),Z2006,Z2006⟩,⟨Z3018,(R (R Z7491 u82 82) u98 98),Z3018,Z3018⟩,Z4802⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5192,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1388,Z6423,Z1388,Z1388⟩,⟨Z2223,(R Z7072 u98 98),Z2223,Z2223⟩,⟨Z3351,(R (R Z7611 u37 37) u61 61),Z3351,Z3351⟩⟩,⟨⟨Z531,Z5437,Z531,Z531⟩,⟨(R u96 Z1547 96),(R Z6696 u55 55),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z7168 u55 55),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3591,(R (R Z7764 u55 55) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z741,Z5851,Z741,Z741⟩,⟨Z1796,(R (R Z6842 u98 98) u116 116),Z1796,Z1796⟩,⟨Z2645,(R (R Z7403 u37 37) u82 82),Z2645,Z2645⟩,Z3842⟩,⟨⟨Z1148,(R Z6129 u98 98),Z1148,Z1148⟩,⟨Z2030,(R Z6961 u98 98),Z2030,Z2030⟩,⟨Z3056,(R Z7520 u82 82),Z3056,Z3056⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5258,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1409,(R (R Z6540 u37 37) u98 98),Z1409,Z1409⟩,⟨Z2239,(R (R Z7094 u61 61) u82 82),Z2239,Z2239⟩,⟨Z3428,(R (R Z7691 u98 98) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z587 u10 10),Z5507,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1581 32),Z6724,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z7322 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3644,(R (R Z7784 u116 116) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5974 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R (R Z6870 u55 55) u116 116),Z1843,Z1843⟩,⟨(R u118 Z2780 118),(R Z7434 u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3862⟩,⟨⟨(R u32 Z1209 32),Z6164,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6990,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7538 u61 61) u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5055⟩⟩⟩,⟨⟨⟨⟨Z159,Z5106,Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6316,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2142,(R (R Z7013 u37 37) u122 122),Z2142,Z2142⟩,⟨Z3260,(R (R Z7566 u61 61) u82 82),Z3260,Z3260⟩⟩,⟨⟨Z365,Z5305,Z365,Z365⟩,⟨(R u96 Z1458 96),(R Z6598 u61 61),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R (R Z7131 u98 98) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3464,(R (R Z7719 u55 55) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u69 Z646 69),Z5712,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u96 Z1643 96),(R Z6783 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z7362 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3706,(R (R (R Z7814 u37 37) u55 55) u61 61),Z3706,Z3706⟩⟩,⟨⟨Z989,(R Z6062 u98 98),Z989,Z989⟩,⟨(R u118 Z1958 118),Z6925,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2958,(R Z7468 u116 116),Z2958,Z2958⟩,Z4754⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5152,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z1355 u82 82) u122 122),(R (R Z6380 u82 82) u116 116),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2202,(R (R Z7035 u61 61) u122 122),Z2202,Z2202⟩,⟨Z3321,(R Z7597 u37 37),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z498 74),Z5401,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,(R (R Z6628 u37 37) u61 61),Z1519,Z1519⟩,⟨Z2335,(R Z7150 u37 37),Z2335,Z2335⟩,⟨Z3522,(R (R (R Z7744 u37 37) u55 55) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u74 Z703 74),Z5786,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1723,Z6811,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z7384 u55 55) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3794,(R (R Z7842 u61 61) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u21 Z1044 21),Z6096,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2014,(R Z6946 u82 82),Z2014,Z2014⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7495 u82 82) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4808⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5209,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1395,(R Z6446 u61 61),Z1395,Z1395⟩,⟨Z2227,(R Z7076 u116 116),Z2227,Z2227⟩,⟨Z3372,Z7616,Z3372,Z3372⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5442,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6707 u61 61) u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z7293 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3616,(R Z7769 u37 37),Z3616,Z3616⟩⟩,⟨⟨Z748,Z5867,Z748,Z748⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6853 u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7408 u82 82) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3849⟩,⟨⟨Z1180,Z6134,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R Z6965 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,(R (R Z7524 u82 82) u98 98),Z3075,Z3075⟩,Z4903⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5263,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1419 32),(R (R Z6556 u55 55) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z7100,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3436,(R Z7697 u37 37),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z593 74),Z5569,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1601 96),Z6729,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z7326 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3651,(R Z7792 u55 55),Z3651,Z3651⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5998 u37 37),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1866 u98 98),(R Z6887 u82 82),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2823,(R Z7446 u98 98),Z2823,Z2823⟩,Z3868⟩,⟨⟨(R u32 Z1216 32),Z6260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R Z6994 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3158,(R (R (R Z7543 u37 37) u82 82) u122 122),Z3158,Z3158⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z5122,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6324,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2162 u10 10),(R Z7018 u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7581,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z379,Z5312,Z379,Z379⟩,⟨(R u21 Z1483 21),(R Z6603 u37 37),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2292,(R (R Z7136 u61 61) u98 98),Z2292,Z2292⟩,⟨Z3489,(R (R Z7727 u55 55) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u69 Z658 69),Z5745,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1647 96),(R Z6793 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z7367 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3719,(R (R Z7819 u55 55) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z993,Z6067,Z993,Z993⟩,⟨(R Z1972 u98 98),Z6930,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7475 u55 55) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4763⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5173,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1369,(R (R Z6400 u61 61) u82 82),Z1369,Z1369⟩,⟨Z2206,Z7059,Z2206,Z2206⟩,⟨Z3327,(R Z7602 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5418,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),(R Z6643 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,(R Z7155 u122 122),Z2342,Z2342⟩,⟨Z3553,(R (R Z7750 u55 55) u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u74 Z716 74),Z5813,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6829 u98 98),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7393 u55 55),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3823,(R (R Z7852 u61 61) u122 122),Z3823,Z3823⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6106,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2020,(R (R Z6951 u37 37) u82 82),Z2020,Z2020⟩,⟨Z3044,(R (R Z7500 u61 61) u82 82),Z3044,Z3044⟩,Z4817⟩⟩,⟨⟨⟨Z289,Z5219,Z289,Z289⟩,⟨Z1399,(R Z6504 u37 37),Z1399,Z1399⟩,⟨Z2231,(R (R Z7085 u82 82) u98 98),Z2231,Z2231⟩,⟨Z3385,(R (R Z7622 u61 61) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z548,Z5467,Z548,Z548⟩,⟨(R u96 Z1561 96),Z6713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z7311 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3620,(R Z7774 u37 37),Z3620,Z3620⟩⟩,⟨⟨Z772,Z5879,Z772,Z772⟩,⟨Z1821,(R (R Z6857 u37 37) u116 116),Z1821,Z1821⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7413 u98 98),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z3854⟩,⟨⟨Z1192,(R Z6146 u116 116),Z1192,Z1192⟩,⟨(R u48 Z2047 48),(R Z6970 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R Z7529 u82 82) u98 98),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩,Z4926⟩⟩,⟨⟨⟨Z336,Z5267,Z336,Z336⟩,⟨(R u32 Z1430 32),(R (R Z6567 u61 61) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z7118 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3445,(R Z7702 u122 122),Z3445,Z3445⟩⟩,⟨⟨(R u74 Z605 74),Z5649,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1605 96),Z6737,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z7331 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3658,(R Z7796 u61 61),Z3658,Z3658⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6020 u122 122),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6893 u37 37),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7452 u61 61) u98 98),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3876⟩,⟨⟨(R u96 Z1229 96),(R Z6272 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6999 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z3192 118),(R (R Z7548 u55 55) u82 82),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z5083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1241 96),Z6298,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7005 u55 55),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3232 u55 55) u61 61),(R (R Z7555 u82 82) u116 116),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R Z351 u67 67),Z5274,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z6576,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7124 u55 55),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3454,(R (R Z7708 u37 37) u55 55),Z3454,Z3454⟩⟩,⟨⟨Z622,Z5669,Z622,Z622⟩,⟨(R u32 Z1629 32),(R Z6742 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z7350 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3680,(R (R Z7802 u37 37) u61 61),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6042,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6899,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7460 u61 61),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3881⟩⟩,⟨⟨⟨Z187,Z5139,Z187,Z187⟩,⟨Z1312,(R Z6340 u122 122),Z1312,Z1312⟩,⟨Z2191,(R (R Z7024 u116 116) u122 122),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7589 u37 37) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z395,Z5368,Z395,Z395⟩,⟨Z1504,(R (R Z6608 u37 37) u116 116),Z1504,Z1504⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7142 u122 122),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3500,(R (R Z7735 u98 98) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z671,Z5768,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z6799 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),(R (R Z7374 u37 37) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3759,(R (R Z7829 u55 55) u61 61),Z3759,Z3759⟩⟩,⟨⟨Z1021,(R Z6086 u55 55),Z1021,Z1021⟩,⟨(R (R Z2001 u37 37) u55 55),Z6937,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z3005,(R (R Z7487 u61 61) u122 122),Z3005,Z3005⟩,Z4779⟩⟩,⟨⟨⟨Z263,Z5186,Z263,Z263⟩,⟨Z1378,(R Z6419 u37 37),Z1378,Z1378⟩,⟨Z2217,(R Z7065 u122 122),Z2217,Z2217⟩,⟨Z3337,(R (R Z7608 u37 37) u55 55),Z3337,Z3337⟩⟩,⟨⟨Z518,Z5434,Z518,Z518⟩,⟨(R u32 Z1534 32),(R (R Z6670 u61 61) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R Z7161 u116 116),Z2348,Z2348⟩,⟨Z3569,(R (R (R Z7756 u98 98) u116 116) u122 122),Z3569,Z3569⟩⟩,⟨⟨Z738,Z5840,Z738,Z738⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6836 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z7398 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3830⟩,⟨⟨(R u118 Z1137 118),(R Z6115 u82 82),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2025,(R Z6957 u82 82),Z2025,Z2025⟩,⟨Z3052,(R (R Z7516 u82 82) u116 116),Z3052,Z3052⟩,Z4862⟩⟩,⟨⟨⟨Z310,Z5247,Z310,Z310⟩,⟨Z1404,(R (R Z6537 u37 37) u98 98),Z1404,Z1404⟩,⟨Z2236,(R (R Z7091 u55 55) u82 82),Z2236,Z2236⟩,⟨Z3399,(R Z7688 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z563 u67 67),Z5499,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1577 32),(R Z6721 u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),(R Z7318 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3639,Z7780,Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5958,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1830,(R Z6863 u116 116),Z1830,Z1830⟩,⟨(R u118 Z2776 118),(R Z7419 u55 55),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3859⟩,⟨⟨(R Z1198 u85 85),(R Z6159 u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2064 112),(R Z6986 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,(R (R Z7535 u55 55) u82 82),Z3141,Z3141⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨Z141,Z5092,Z141,Z141⟩,⟨Z1250,(R Z6312 u98 98),Z1250,Z1250⟩,⟨Z2138,(R Z7009 u37 37),Z2138,Z2138⟩,⟨Z3250,(R (R (R Z7563 u55 55) u61 61) u82 82),Z3250,Z3250⟩⟩,⟨⟨Z357,Z5298,Z357,Z357⟩,⟨(R u96 Z1452 96),(R Z6591 u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z7128 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3460,(R Z7712 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5704,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),Z6772,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R (R Z7358 u55 55) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3701,(R (R (R Z7807 u37 37) u61 61) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6057,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6922 u98 98),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2870 118),(R (R Z7465 u37 37) u122 122),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5145,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),(R (R Z6372 u37 37) u82 82),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2199,(R Z7032 u55 55),Z2199,Z2199⟩,⟨Z3318,(R (R Z7594 u98 98) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z404,Z5387,Z404,Z404⟩,⟨(R Z1513 u85 85),(R (R Z6620 u37 37) u122 122),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2331,(R (R Z7146 u37 37) u116 116),Z2331,Z2331⟩,⟨Z3517,(R (R Z7740 u61 61) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z695,Z5776,Z695,Z695⟩,⟨(R u96 Z1656 96),(R Z6808 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R Z7379 u55 55),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3763,(R (R (R Z7837 u55 55) u116 116) u122 122),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z6092 u122 122),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2009,(R Z6942 u55 55),Z2009,Z2009⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7492 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4803⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5197,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1389,(R Z6428 u116 116),Z1389,Z1389⟩,⟨Z2224,Z7073,Z2224,Z2224⟩,⟨Z3352,(R Z7612 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5438,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6698 u55 55) u61 61),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R (R Z7169 u55 55) u61 61),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,(R (R (R Z7765 u55 55) u61 61) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z742,Z5852,Z742,Z742⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6846 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2646,(R Z7404 u82 82),Z2646,Z2646⟩,Z3843⟩,⟨⟨(R u21 Z1159 21),(R Z6130 u98 98),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2032 48),Z6962,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3060,(R (R Z7521 u61 61) u82 82),Z3060,Z3060⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5259,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1411,(R (R Z6546 u98 98) u116 116),Z1411,Z1411⟩,⟨Z2240,(R Z7097 u98 98),Z2240,Z2240⟩,⟨Z3430,(R (R Z7693 u55 55) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R Z588 u10 10),Z5508,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),(R Z6725 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z7323,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3645,(R Z7785 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5978,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,(R (R Z6878 u55 55) u122 122),Z1851,Z1851⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7436 u37 37),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3863⟩,⟨⟨(R u32 Z1210 32),(R Z6166 u61 61),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R Z6991 u61 61),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3155 u117 117),(R (R Z7539 u37 37) u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨Z160,Z5107,Z160,Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6318 u37 37),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z7014 u37 37),Z2144,Z2144⟩,⟨Z3261,(R Z7578 u98 98),Z3261,Z3261⟩⟩,⟨⟨Z366,Z5306,Z366,Z366⟩,⟨Z1466,(R Z6600 u61 61),Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R (R Z7133 u55 55) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3465,(R (R Z7720 u116 116) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u69 Z652 69),Z5720,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1644 96),(R Z6785 u37 37),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z7363,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3708,(R (R Z7815 u37 37) u122 122),Z3708,Z3708⟩⟩,⟨⟨Z990,(R Z6063 u98 98),Z990,Z990⟩,⟨(R u118 Z1960 118),(R Z6926 u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2959,(R Z7470 u55 55),Z2959,Z2959⟩,Z4757⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5160,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1360,(R (R Z6388 u55 55) u82 82),Z1360,Z1360⟩,⟨Z2203,(R Z7054 u82 82),Z2203,Z2203⟩,⟨Z3323,Z7598,Z3323,Z3323⟩⟩,⟨⟨(R u74 Z501 74),Z5414,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),(R Z6632 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R (R Z7151 u37 37) u61 61),Z2338,Z2338⟩,⟨Z3524,(R (R (R Z7745 u37 37) u98 98) u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u74 Z704 74),Z5787,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1727,(R Z6812 u116 116),Z1727,Z1727⟩,⟨(R u112 Z2476 112),(R Z7386 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3797,(R (R Z7849 u55 55) u122 122),Z3797,Z3797⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z6097 u61 61),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z2015,(R Z6948 u82 82),Z2015,Z2015⟩,⟨Z3031,(R (R Z7497 u55 55) u82 82),Z3031,Z3031⟩,Z4809⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5211,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1396,(R Z6447 u61 61),Z1396,Z1396⟩,⟨Z2228,(R Z7078 u55 55),Z2228,Z2228⟩,⟨Z3375,(R Z7617 u61 61),Z3375,Z3375⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5454,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z6708 u61 61) u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z7299 u37 37),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3617,(R (R Z7770 u37 37) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z749,Z5870,Z749,Z749⟩,⟨Z1818,Z6854,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7409 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3850⟩,⟨⟨Z1181,(R Z6138 u37 37),Z1181,Z1181⟩,⟨(R u48 Z2041 48),(R Z6967 u55 55),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3077,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3077,Z3077⟩,Z4904⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5264,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1420 32),(R (R Z6560 u98 98) u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R Z7103 u55 55),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩,⟨⟨(R u74 Z594 74),Z5597,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1602 96),(R Z6730 u61 61),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z7328 u55 55),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3653,(R (R Z7793 u55 55) u61 61),Z3653,Z3653⟩⟩,⟨⟨Z894,(R Z6006 u116 116),Z894,Z894⟩,⟨(R (R Z1867 u98 98) u116 116),Z6890,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2833,(R (R Z7447 u98 98) u116 116),Z2833,Z2833⟩,Z3873⟩,⟨⟨(R u32 Z1218 32),(R Z6262 u37 37),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,(R (R Z6995 u98 98) u116 116),Z2083,Z2083⟩,⟨(R Z3181 u61 61),(R (R Z7544 u37 37) u82 82),(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5127,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6326 u116 116),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u74 Z2166 74),(R Z7019 u122 122),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7584 u55 55),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z380,Z5314,Z380,Z380⟩,⟨(R Z1489 u61 61),(R Z6604 u37 37),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2295,(R Z7137 u37 37),Z2295,Z2295⟩,⟨Z3493,(R (R Z7729 u55 55) u61 61),Z3493,Z3493⟩⟩,⟨⟨(R u69 Z659 69),Z5746,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1648 96),(R Z6795 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R Z7369 u61 61),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3733,(R Z7821 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z999,(R Z6070 u37 37),Z999,Z999⟩,⟨Z1977,(R Z6931 u61 61),Z1977,Z1977⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7476 u116 116) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4769⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5178,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨Z1373,(R Z6409 u98 98),Z1373,Z1373⟩,⟨Z2208,(R Z7060 u37 37),Z2208,Z2208⟩,⟨Z3328,Z7603,Z3328,Z3328⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5422,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z6648,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2343,Z7156,Z2343,Z2343⟩,⟨Z3555,(R (R Z7751 u98 98) u122 122),Z3555,Z3555⟩⟩,⟨⟨Z721,Z5815,Z721,Z721⟩,⟨(R (R Z1737 u33 33) u50 50),Z6830,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7394 u55 55) u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3826⟩,⟨⟨Z1095,Z6110,Z1095,Z1095⟩,⟨Z2021,(R Z6952 u82 82),Z2021,Z2021⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7512 u82 82) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4848⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5224,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1400,Z6508,Z1400,Z1400⟩,⟨Z2232,(R Z7086 u82 82),Z2232,Z2232⟩,⟨Z3392,(R (R Z7627 u55 55) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z557,Z5468,Z557,Z557⟩,⟨(R u32 Z1573 32),Z6715,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R Z7312 u37 37) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3632,(R (R Z7775 u37 37) u61 61),Z3632,Z3632⟩⟩,⟨⟨Z773,(R Z5923 u37 37),Z773,Z773⟩,⟨Z1822,(R (R Z6859 u37 37) u55 55),Z1822,Z1822⟩,⟨(R u118 (R u114 Z2772 114) 118),Z7414,(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,Z3855⟩,⟨⟨Z1193,(R Z6148 u116 116),Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R Z6982 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3101 u122 122),(R (R (R Z7530 u61 61) u82 82) u98 98),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4932⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5268,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1431 32),(R (R Z6568 u61 61) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z7119,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3446,Z7703,Z3446,Z3446⟩⟩,⟨⟨(R u74 Z606 74),Z5651,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1606 96),(R Z6738 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z7343 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3660,(R (R Z7797 u37 37) u116 116),Z3660,Z3660⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6022,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1899,Z6894,Z1899,Z1899⟩,⟨(R Z2837 u117 117),(R Z7453 u37 37),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3877⟩,⟨⟨(R u96 Z1232 96),(R Z6284 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7000 u61 61) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z3193 118),(R Z7550 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z5070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30370 ok30370)
