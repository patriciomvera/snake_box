import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s32355 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 981891932425502760) (lf 1106053) (lf 1106053)) (node (lf 15704998062) (lf 9371909862027747311674) (lf 15704998062) (lf 15704998062)) (node (lf 43435743043599) (lf 7453223270889304653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 958579) (lf 882795691616272420) (lf 958579) (lf 958579))) (node (node (lf 1171471) (lf 9372080980121890029592) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 9372026973210245202010) (lf 16443220149) (lf 16443220149)) (node (lf 52232641470487) (lf 7748380185467472363532) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 1108000964973576262) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838921751) (lf 9298140884738121613342) (lf 5838921751) (lf 5838921751)) (node (lf 12819325103) (lf 127554154201110) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 7453367389375915655182) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 160532187643941) (lf 7600869301964008489006) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 1157560357318737988) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044946171204288534) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 7526956208386795044880) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 8855401035659521736776) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 909801896486158344) (lf 5436448785) (lf 5436448785)) (node (lf 13724936103172250681396) (lf 8707809048879858073636) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 113811198828687) (lf 8043699236229295472668) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 88519813414920) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 8560199054298754662412) (lf 5973401685) (lf 5973401685)) (node (lf 8389566573) (lf 9076861049233799479378) (lf 8389566573) (lf 8389566573))) (node (node (lf 3959676955) (lf 9371765736944066543656) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 909815645750247450) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 9076707889463073259534) (lf 14967070927) (lf 14967070927)) (lf 3326245)) (node (node (lf 161631296618535) (lf 9371873826633658515502) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 1157552661676752978) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 738675005982015514) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3228003))) (node (node (node (lf 110510650499205) (lf 9371765723749927010320) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719405) (lf 9372026965513663807564) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 7748272099076415275020) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511255) (lf 8707773021182350671910) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114910844559503) (lf 7600833264370896437278) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622809) (lf 1157552656979132428) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 909805195020648462) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 10478164998020239958028) (lf 8855401018067335692328) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 1157532867380150308) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 1044919782924828694) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 1384489) (lf 9371927873127721943092) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 8707493781512778776584) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441399271468) (lf 7453367395972985421850) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3342703))) (node (node (node (lf 1206988891270283277) (lf 7379409281792660979736) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16174686353) (lf 9372081009808703979598) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230532) (lf 6125012663782550487052) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371592886) (lf 7748542345840383574084) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14295670941) (lf 9371783745845017919518) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 1157559254183215118) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867210) (lf 6125057700878335901710) (lf 999920078253867210) (lf 999920078253867210)) (lf 3547567)) (node (node (lf 999903581619609754) (lf 9371765739143089799212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7822338331541218279556) (lf 141298384814118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 945847186716147734) (lf 1892547) (lf 1892547)) (lf 3227975)) (node (node (lf 101716168319113) (lf 9372062982216054931510) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849485) (lf 945830694041600008) (lf 121509793849485) (lf 121509793849485)) (node (lf 7583948847) (lf 9076707896060143026202) (lf 7583948847) (lf 7583948847)) (lf 3408249)))) (node (node (node (node (lf 9463472261) (lf 981894683016511560) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 9371927876426256826426) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 9002749773083725561864) (lf 114912858300559) (lf 114912858300559)) (node (lf 942163) (lf 9002893903664964468772) (lf 942163) (lf 942163))) (node (node (lf 43433863667727) (lf 8043492070646436053020) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622757) (lf 9372081028500401651824) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907527) (lf 7748515293456293724172) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389550171) (lf 8560235117180634153034) (lf 8389550171) (lf 8389550171))) (node (node (lf 84628054252200188107210760) (lf 9372062969021915398174) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 134151224066070) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9002893891570336563214) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 125905692598437) (lf 9371765740242601426990) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 141302814277702) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1044950569250865174) (lf 66528037642281) (lf 66528037642281)) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 7526974222785304559632) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 8855419050058031251528) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 7748542312855034740744) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 9003056033251550101540) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354318991) (lf 9371873816738053865500) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 1044923633363648520) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 8707809035685718540300) (lf 5973385241) (lf 5973385241)) (lf 1153060609204256988)) (node (node (lf 102815008792731) (lf 9150422822457658785832) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 945840592800858138) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 9076743918260092289038) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 96218610196615) (lf 9371909855430677545006) (lf 96218610196615) (lf 96218610196615)) (node (lf 181424653697099) (lf 1157554862176436328) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052578913616040) (lf 8707601877799440515098) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 8043708236831480463376) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 8855401038958056620110) (lf 3288670225) (lf 3288670225)) (node (lf 7718232147) (lf 693631310174011404) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 8707809049979369701414) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850312) (lf 7600842271570151194654) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548475) (lf 141296773808142) (lf 1548475) (lf 1548475)) (node (lf 6376087579) (lf 1098956382188781582) (lf 6376087579) (lf 6376087579)) (lf 2105593)) (node (node (lf 14832345229) (lf 8855419032465845207080) (lf 14832345229) (lf 14832345229)) (node (lf 178125984563269) (lf 945846087204503585) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 747687700647411734) (lf 1810593) (lf 1810593)) (lf 3473729)) (node (node (lf 31338833174537) (lf 8855337975369133785142) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 6124958618387998687240) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 9002893898167406329882) (lf 139104396091565) (lf 139104396091565)) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 8043537104443686584344) (lf 95117487743109) (lf 95117487743109)) (node (lf 1523892) (lf 9372062998708729348180) (lf 1523892) (lf 1523892)) (node (lf 134705007206611) (lf 7748326142271943819276) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 9002956971651933814852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116560313417880) (lf 9371846796239801221150) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 90170758299670) (lf 16980091067) (lf 16980091067)) (node (lf 990912328639266970) (lf 8560027918612425900046) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293449)) (node (node (lf 270365) (lf 9298077842039919706156) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 1157540564095877158) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 107756837699606) (lf 16443580645) (lf 16443580645)) (lf 3408201)) (node (node (lf 6789194545579406164104) (lf 8043699252721969889338) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886822541) (lf 6125012661583527231496) (lf 130305886822541) (lf 130305886822541)) (node (lf 201218144714798) (lf 9076743924857162055706) (lf 201218144714798) (lf 201218144714798)) (lf 3506553)))) (node (node (node (node (lf 1155205) (lf 981897981551394894) (lf 1155205) (lf 1155205)) (node (lf 11879686309) (lf 9371864833728054919240) (lf 11879686309) (lf 11879686309)) (node (lf 114363102478478) (lf 7748380183268449107976) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727329415253) (lf 1098968476817080356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1216014783430770703) (lf 7527055294175667142684) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633159703) (lf 141302814277665) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 9076680866765797359628) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523767867) (lf 8707908148962381332554) (lf 8523767867) (lf 8523767867))) (node (node (lf 972878685320454280) (lf 8043564134837543878696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 141303753916438) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1044913185855422478) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 125905692565637) (lf 9371846805035894243374) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 141303619682374) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 1062977062656868374) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375457))) (node (node (node (lf 1188989886728962057) (lf 7379409277394614468624) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4228243495) (lf 9372026963314640552008) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 8560235080896750436360) (lf 16174948557) (lf 16174948557)) (node (lf 134705544077493) (lf 8707745999584586399782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 9371927859933582409756) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 1157560353292206088) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 9003074034455920082956) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 102265185861787) (lf 8855337967672552390696) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105529) (lf 1062938033081122842) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 9076861011850404134926) (lf 761937) (lf 761937)) (lf 3457321)) (node (node (lf 127004935774343) (lf 9372062977818008420398) (lf 127004935774343) (lf 127004935774343)) (node (lf 129206509478091) (lf 1157560360003092588) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 747682205236772890) (lf 1941613) (lf 1941613)) (lf 3178861))) (node (node (node (lf 7379454317793297612932) (lf 9371900831738748370960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 8855419053356566134862) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979906) (lf 76970511745036) (lf 117661972979906) (lf 117661972979906)) (node (lf 13798732086116386258998) (lf 9003074048749571244070) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 679963) (lf 8043591150937750011934) (lf 679963) (lf 679963)) (node (lf 12819325083) (lf 1157516373229092878) (lf 12819325083) (lf 12819325083)) (node (lf 6107521051) (lf 7231817309306648477710) (lf 6107521051) (lf 6107521051)) (lf 3252619)) (node (node (lf 34636696870927) (lf 9298239969427482083368) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 1044925284308811812) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 945846087204503574) (lf 2105553) (lf 2105553)) (lf 3178821)) (node (node (lf 97318121824421) (lf 7896134305132256542774) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114897932) (lf 7748272096877392019464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 1044919782925189146) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228021))) (node (node (node (lf 112711552835717) (lf 9371765728147973521432) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950966136868) (lf 9371927891819419615318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 9076491715581447454732) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 945866977925742662) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080579607) (lf 8855364983772758523934) (lf 2080579607) (lf 2080579607)) (node (lf 12684992669) (lf 107762944606230) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 747675608167006222) (lf 8389369941) (lf 8389369941)) (lf 3293453)) (node (node (lf 1319069) (lf 9371873825534146887724) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 1157559255793827878) (lf 179226167279687) (lf 179226167279687)) (node (lf 15906676933) (lf 1107993268392067094) (lf 15906676933) (lf 15906676933)) (lf 3195211)) (node (node (lf 8560118009301034123400) (lf 8043708259921224646714) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707800064226900869260) (lf 7748326140072920563720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279994892218925104) (lf 9003074042152501477402) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3219847)))) (node (node (node (node (lf 1613957) (lf 1144050657881211000) (lf 1613957) (lf 1613957)) (node (lf 15906218149) (lf 9298086864632337252424) (lf 15906218149) (lf 15906218149)) (node (lf 5436465225) (lf 7748515291257270468616) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 8707773020082839044132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198713999) (lf 9297996768450533867548) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 88519813021704) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 1062926485121712140) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936701030458) (lf 8707908153360427843666) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 50029859676187) (lf 9371729708147047514152) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 882794047985975322) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 7748542316153569624078) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 1026919682362613892) (lf 8043708253324154880046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1044949476249731208) (lf 1157552661139882058) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899561) (lf 1108015258624950294) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 7379454313390888255504) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226791) (lf 9298086866831360507980) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 9003056017858387312648) (lf 16174948497) (lf 16174948497)) (node (lf 1117027413064843444) (lf 1062940778772873254) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 82209907429036952849055752) (lf 7379454321087469649950) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 1157509776025010188) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 738668406630432782) (lf 14564368585) (lf 14564368585)) (lf 1153061708849987774)) (node (node (lf 119859250970779) (lf 9150512894450206359592) (lf 119859250970779) (lf 119859250970779)) (node (lf 9445588753034933305504) (lf 1157560354500165658) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 882790193923571734) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 1035927981531660455) (lf 9371846808334429126708) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1053962173263995074) (lf 7231754255613330292744) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 68726792233005) (lf 8707610884998695272474) (lf 68726792233005) (lf 68726792233005)) (lf 3211631))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9150666037728258162766) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 1062926485121318924) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 945863679390826564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147957893) (lf 8043600158137004769310) (lf 12147957893) (lf 12147957893)) (node (lf 4094124061) (lf 1157540562485264398) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 8559982882616152113166) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 52231030431767) (lf 9372080988917983051816) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 1107975679092113444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1107975676205760534) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 101716168335497) (lf 9371909859828724056118) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 747672307484508168) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298226494919463764140) (lf 7748542322750639390746) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3228023))) (node (node (node (lf 918828891648401540) (lf 9371873814539030609944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515701) (lf 9372062999808240975958) (lf 1515701) (lf 1515701)) (node (lf 9003002018649834406084) (lf 9002749775282748817420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456441) (lf 1107996566926999622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47830836387863) (lf 8043744273325080887326) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 141300800765974) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 8707610878401625505806) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 29140078370853) (lf 9372026947921477763116) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1157540566109143108) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 129749620408342) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 15772115119) (lf 9371873833230728282170) (lf 15772115119) (lf 15772115119)) (node (lf 1695823) (lf 9076491713382424199176) (lf 1695823) (lf 1695823)) (node (lf 1153054011597586640) (lf 747687702794911780) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3416479))))) (node (node (node (node (node (lf 1597573) (lf 981891932693938220) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 5302214671) (lf 7748371176069194350600) (lf 5302214671) (lf 5302214671)) (node (lf 7852679251) (lf 7453367401470543560740) (lf 7852679251) (lf 7852679251))) (node (node (lf 25840603766799) (lf 6346391615862070296604) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482917) (lf 9372063002007264231514) (lf 1482917) (lf 1482917)) (node (lf 65426781003847) (lf 8707610877302113878028) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523849843) (lf 1062977062656868422) (lf 8523849843) (lf 8523849843))) (node (node (lf 1253401) (lf 9371927861033094037534) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 141302814277654) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7748515294555805351950) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 160532187676709) (lf 7600878309163263246382) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877828) (lf 141300800766022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135255501365414) (lf 1062960569982205974) (lf 135255501365414) (lf 135255501365414)) (lf 3490133))) (node (node (node (lf 91268995678343) (lf 6346382602065745772560) (lf 91268995678343) (lf 91268995678343)) (node (lf 130304007577765) (lf 9150548940839411433544) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965257) (lf 945830694041993224) (lf 7583965257) (lf 7583965257)) (node (lf 13724918087124272185396) (lf 9002956954059747770404) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 783713206245908614) (lf 9371864809538799108124) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 141296371548168) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 8707773006888699510796) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 9076897078030818508882) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107160603) (lf 7379535391378320605224) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 1157536165243994138) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 8560235084195285319694) (lf 17114587355) (lf 17114587355)) (lf 3162407)) (node (node (lf 161631833489447) (lf 8043744282121173909550) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081294923) (lf 1157554860700041298) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 7453223280784909303834) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260771))) (node (node (node (lf 110512261111941) (lf 7600959357463881646096) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703087) (lf 9372062994310682837068) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 8559928838321111941132) (lf 6107603027) (lf 6107603027)) (node (lf 69827109511223) (lf 9002920926362240368678) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316510998665) (lf 8043555122140730982430) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 1157554856002420748) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 945833992576483342) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 10537361549) (lf 9150548923247225389096) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 90170758578212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 1062934181702746134) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 22542605918217) (lf 9372026952319524274228) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 9002641686692668473352) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 7748515301152875118618) (lf 132507057873069) (lf 132507057873069)) (lf 3375473))) (node (node (node (lf 1207006483456327693) (lf 7526983234382605828120) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12550856885) (lf 9371909876321398472788) (lf 12550856885) (lf 12550856885)) (node (lf 119311307530437) (lf 7231817308207136849932) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028512710705334) (lf 8560199085085080240196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295670917) (lf 7600959365160463040542) (lf 14295670917) (lf 14295670917)) (node (lf 12685107381) (lf 1157560353694859278) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 738668408912248846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 7896107278036934131756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 909818389160312865) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1062940778772611094) (lf 1925315) (lf 1925315)) (lf 3260743)) (node (node (lf 128104447385737) (lf 9372080996614564446262) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1098953083653898248) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523472943) (lf 8560235090792355086362) (lf 8523472943) (lf 8523472943)) (lf 3424633)))) (node (node (node (node (lf 1122437) (lf 1144024269602144328) (lf 1122437) (lf 1122437)) (node (lf 11068316686594672459788) (lf 9150666026733141884986) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439694991) (lf 7231871349203642138632) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 909817289648947236) (lf 2007157) (lf 2007157))) (node (node (lf 1215997190170869775) (lf 9371657643955939688476) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16443154597) (lf 9372081032898448162936) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907479) (lf 8560172032700990390284) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389550139) (lf 8707809069770579001418) (lf 8389550139) (lf 8389550139))) (node (node (lf 10330573028833030774792) (lf 7379481348182792060968) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 141303619682326) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9076680867865308987406) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 99517145063557) (lf 7600959373956556062766) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 129753177489478) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 1062964968028782614) (lf 62129453998121) (lf 62129453998121)) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 7895909104260166680592) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 9371927884122838220872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 8560199052099731406856) (lf 16174948559) (lf 16174948559)) (node (lf 136905641205941) (lf 882796791127900198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 927837191354310790) (lf 8855419025868775440412) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639541) (lf 1157552656710696968) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 9002956940865608237068) (lf 8120901705) (lf 8120901705)) (lf 1153060609204256956)) (node (node (lf 120407194837147) (lf 7600959370658021179432) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 1157540563290570778) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 8707908115977032499214) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 127005338443943) (lf 8855419035764380090414) (lf 127005338443943) (lf 127005338443943)) (node (lf 181425459003467) (lf 1157559260223012968) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 9002749782979330211866) (lf 15906726091) (lf 15906726091)) (lf 3211625))) (node (node (node (lf 6198790635083801870468) (lf 8855364976076177129488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703081) (lf 9150548944137946316878) (lf 7583703081) (lf 7583703081)) (node (lf 12470512453668972429395) (lf 738667307118805004) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798732086666477846614) (lf 9002956955159259398182) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674638256168252833928) (lf 8855220868584682405918) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107355) (lf 725164211931660302) (lf 12685107355) (lf 12685107355)) (node (lf 6107586635) (lf 1107963581577740302) (lf 6107586635) (lf 6107586635)) (lf 2105585)) (node (node (lf 8117414157133615939724) (lf 9150566937645734903848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 945846092506480676) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 882795691481792534) (lf 1777873) (lf 1777873)) (lf 3506497)) (node (node (lf 57727112241161) (lf 9150485880549023481910) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 7231763262812585050120) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057627309) (lf 9076680874462378754074) (lf 132507057627309) (lf 132507057627309)) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 7379517368183718068248) (lf 95118293082253) (lf 95118293082253)) (node (lf 1523894) (lf 8855419057754612645974) (lf 1523894) (lf 1523894)) (node (lf 14832804051) (lf 8559982881516640485388) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393817) (lf 9076743947946906239044) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 116560313385092) (lf 8043699237328807100446) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058221) (lf 141298250317846) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 8707601871202370748430) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178765)) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 1044926383820439590) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 909834881834975254) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 8560118009301034123428) (lf 9298077849736501100602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 7231817306008113594376) (lf 130306960629901) (lf 130306960629901)) (node (lf 201219084238894) (lf 8707908122574102265882) (lf 201219084238894) (lf 201219084238894)) (lf 3539321)))) (node (node (node (node (lf 11074117765) (lf 981902379597906006) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 8043708267617806041160) (lf 11879686285) (lf 11879686285)) (node (lf 122059751022734) (lf 8707610875103090622472) (lf 122059751022734) (lf 122059751022734)) (node (lf 68727329415221) (lf 1107975676206039076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 87420906365063) (lf 9297942725255005323292) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512784544570728470) (lf 141303082745889) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804653068499) (lf 909804095509413900) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523571259) (lf 9003056054142271029322) (lf 8523571259) (lf 8523571259))) (node (node (lf 1269787) (lf 8855220874082240544808) (lf 1269787) (lf 1269787)) (node (lf 499761) (lf 738678859909857306) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 1062927584633339918) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 810742502202318980) (lf 9298077843139431333934) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107132035209) (lf 135250735710278) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598065704) (lf 1099005860212703254) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 7526983229984559317008) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154436111) (lf 9372062992111659581512) (lf 3154436111) (lf 3154436111)) (node (lf 14027432081) (lf 8707809033486695284744) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982748884) (lf 9002893904764476096550) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907356971112272592904) (lf 9298239962830412316700) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 88520081457164) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9076861010750892507148) (lf 14564384969) (lf 14564384969)) (lf 1040503)) (node (node (lf 119857371906203) (lf 9371846801737359360040) (lf 119857371906203) (lf 119857371906203)) (node (lf 1450145) (lf 1157554856941944858) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 9076897040647423164430) (lf 729169) (lf 729169)) (lf 3522857)) (node (node (lf 100617059360903) (lf 9372080992216517935150) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314784459) (lf 1157560360539963508) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 7453232287984164061210) (lf 68727060930637) (lf 68727060930637)) (lf 3195245))) (node (node (node (lf 7379454317793767399558) (lf 9371909838938003128336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702673) (lf 9150566958536455831630) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235458) (lf 909804095509020684) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204444672215) (lf 9076861025044543668262) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10537345157) (lf 7379517371482252951582) (lf 10537345157) (lf 10537345157)) (node (lf 12819325083) (lf 1157532865903755278) (lf 12819325083) (lf 12819325083)) (node (lf 104575551798932480008470554) (lf 693632412638461966) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3285391)) (node (node (lf 52228882915343) (lf 9372026945722454507560) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377215173) (lf 1157552658589745188) (lf 125908377215173) (lf 125908377215173)) (node (lf 1712289) (lf 1044925280483049494) (lf 1712289) (lf 1712289)) (lf 3195205)) (node (node (lf 92919941079177) (lf 9150512902146787754038) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 9076437670186895654920) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167084) (lf 1062934181703106586) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277173))) (node (node (node (lf 112711552966797) (lf 9371846792941266337816) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460931514421) (lf 9150666042126304673878) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14564368581) (lf 738667309400621068) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445145505848) (lf 1044946171204288582) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691192343) (lf 9150512888952648220702) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 10805100566) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 7453232281387094294542) (lf 6241820701) (lf 6241820701)) (lf 3326221)) (node (node (lf 1319065) (lf 9150539918246993887276) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 1107976778603741222) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906676901) (lf 111055641034774) (lf 15906676901) (lf 15906676901)) (lf 3244363)) (node (node (lf 8560118009301034107016) (lf 8855364999165921312826) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132620) (lf 8559982879317617229832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 9076861018447473901594) (lf 132507057856721) (lf 132507057856721)) (lf 3244411)))) (node (node (node (node (lf 13221798021) (lf 1144052856904466556) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 9371873840927309676616) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 8707745983091911983112) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 9002920925262728740900) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911367) (lf 9371783744745506291740) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819292327) (lf 725164211529007112) (lf 12819292327) (lf 12819292327)) (node (lf 135254427492562) (lf 1098955282677547020) (lf 135254427492562) (lf 135254427492562)) (node (lf 1702428836518117434) (lf 9003056058540317540434) (lf 1702428836518117434) (lf 1702428836518117434))) (node (node (lf 3959660571) (lf 7379517376979811090472) (lf 3959660571) (lf 3959660571)) (node (lf 1564861) (lf 1157532866709061658) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 8560199055398266290190) (lf 6376054815) (lf 6376054815)) (lf 3195173)) (node (node (lf 1026919682631049348) (lf 8855364992568851546158) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1044953874296242312) (lf 1157554860163170378) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108474212521) (lf 1108019656671526934) (lf 128108474212521) (lf 128108474212521)) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 8855220860888101011472) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 9371900864724097204300) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 639588114377064460) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 1098969576328708134) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 79724190736521) (lf 7600815249972386922526) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 141296639983628) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 747675606019391502) (lf 16711885013) (lf 16711885013)) (lf 140754602934462)) (node (node (lf 1286173) (lf 9298086847040151207976) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 747687708901818404) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 84667093172246) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 1035923583082487942) (lf 9371864822732938641460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173398212802) (lf 630578719320277000) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868428) (lf 9002758790178584969242) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3244399))) (node (node (node (lf 42333143965709) (lf 5829873772398985314328) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9298239990318203011150) (lf 16174686381) (lf 16174686381)) (node (lf 64327403610181) (lf 1098955282677153804) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 1062957271447289924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295670937) (lf 9371765731446508404766) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 1044923633766301710) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 8707556835206096961550) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 86441664369572614550798350) (lf 7822230229749414133804) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747289221) (lf 1157560355171254308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 882796790993436694) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 128105521160359) (lf 9371927874227233570870) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 882780298318888968) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 8560199061995336056858) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 9371900836136794882072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 9372081014206750490710) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 7231871351402665394188) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 1044950569250865222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447000599) (lf 9371909846634584522782) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 115459526115350) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 9002758783581515202574) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 1315079681447624741) (lf 9298276000423524368428) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 1157552660737228868) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 134148203790358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277139)) (node (node (lf 12483674284) (lf 8043744288718243676218) (lf 12483674284) (lf 12483674284)) (node (lf 44535523139655) (lf 6125057697579801018376) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011597390000) (lf 7453232293481722200100) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3441021))))) (node (node (node (node (node (lf 1597575) (lf 981891933230809140) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 9150566947541339553850) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 8560027915313891016712) (lf 5302181903) (lf 5302181903)) (node (lf 974963) (lf 7748515306650433257508) (lf 974963) (lf 974963))) (node (node (lf 43432789811215) (lf 6862900449926877265948) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 9298276037806919712880) (lf 16443154597) (lf 16443154597)) (node (lf 47834326425623) (lf 9002758782482003574796) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523849819) (lf 1108015258624950342) (lf 8523849819) (lf 8523849819))) (node (node (lf 10330573015638421454856) (lf 9298239963929923944478) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325179) (lf 129753177489430) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 8560172033800502018062) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 99517413531813) (lf 7896026214343152943150) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877768) (lf 141301337702470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1098989367538040854) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 1122313) (lf 6641530507245635469328) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9298122893429356281928) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965201) (lf 1098953083654291464) (lf 7583965201) (lf 7583965201)) (node (lf 13724936101522781667380) (lf 9076743930354720194596) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 927828394321764486) (lf 7896134290838605381660) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655833) (lf 1157536164036034568) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9002920912068589207564) (lf 5973401625) (lf 5973401625)) (lf 114852675792886373586534460)) (node (node (lf 50031738740763) (lf 7600896320263237877800) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 945840589646340122) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 8707809036785230168078) (lf 14967070879) (lf 14967070879)) (lf 3211559)) (node (node (lf 161631833538599) (lf 8855401021365870575662) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486237360290627659) (lf 1157559258746617938) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150634525732254580904) (lf 7748371185964799000602) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 9371846788543219826704) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 8707502790911056789516) (lf 7718215763) (lf 7718215763)) (node (lf 66528440148023) (lf 9076707902657212792870) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697043081) (lf 7379481342685233922078) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341787) (lf 1157559254048997388) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 1044913185855029262) (lf 1794139) (lf 1794139)) (lf 2105599)) (node (node (lf 12684861595) (lf 9298122875837170237480) (lf 12684861595) (lf 12684861595)) (node (lf 1459212463857270853) (lf 141298250596388) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 1098962979258581014) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 57727112241189) (lf 9372062981116543303732) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 639585915353808904) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 8560172040397571784730) (lf 130307900154029) (lf 130307900154029)) (lf 3408241))) (node (node (node (lf 1207006484530069517) (lf 8043492068447412797464) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12483739828) (lf 9371927890719907987540) (lf 12483739828) (lf 12483739828)) (node (lf 14564368595) (lf 693631313126834188) (lf 14564368595) (lf 14564368595)) (node (lf 1144050110474928310) (lf 9002920942854914785348) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 98966516727940) (lf 7896107270340352737310) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107373) (lf 88521021014038) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 7453223274187839537166) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761)) (node (node (lf 999903581619609742) (lf 9150485875051465343020) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670170696942895236) (lf 909818392851595302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128658297356482) (lf 1098969576328445974) (lf 128658297356482) (lf 128658297356482)) (lf 3293511)) (node (node (lf 128104984289417) (lf 8855337977568157040698) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 1107960283042856968) (lf 130306155323589) (lf 130306155323589)) (node (lf 201219084517454) (lf 8707809043382299934746) (lf 201219084517454) (lf 201219084517454)) (lf 3449251)))) (node (node (node (node (lf 11074084997) (lf 981896882039767116) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865974057410572) (lf 9372062984415078187066) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122059751022794) (lf 747672309632122888) (lf 122059751022794) (lf 122059751022794)) (node (lf 66528306159701) (lf 945846087204782116) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1216014782356914191) (lf 7379454319987958022172) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1499191) (lf 88520082333708) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8707745985290935238668) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389353531) (lf 9002956974950468698186) (lf 8389353531) (lf 8389353531))) (node (node (lf 12416393353) (lf 7600842277067709333544) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 135247849332758) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 909805195021041678) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 125906229469349) (lf 8855337970971087274030) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906181) (lf 141303082745926) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1098993765584617494) (lf 66527500509225) (lf 66527500509225)) (lf 3539291))) (node (node (node (lf 40134926082057) (lf 6198817656675055681552) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 9150666034429723279432) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 8707773004689676255240) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 7453367402570055188518) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 9150566931048665137180) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 1157554855733985288) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 9076743917160580661260) (lf 5973286937) (lf 5973286937)) (lf 1153060609204125884)) (node (node (lf 120409073885339) (lf 7896107275837910876200) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 1044923634571608090) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 9003056021156922195982) (lf 14966972575) (lf 14966972575)) (lf 3326247)) (node (node (lf 100616656707719) (lf 9298140893534214635566) (lf 100616656707719) (lf 100616656707719)) (node (lf 181425459019851) (lf 1157560359734657128) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941739) (lf 9076536759274302636058) (lf 1941739) (lf 1941739)) (lf 3309929))) (node (node (node (lf 7379382255801213173892) (lf 9150512881256066826256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 9298122896727891165262) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 747674506507763724) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086666477846582) (lf 9076743931454231822374) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 221207) (lf 9297942726354516951070) (lf 221207) (lf 221207)) (node (lf 12685107355) (lf 1157509776159227918) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 6051225688587089690638) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 1302559) (lf 9371927866530652176424) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 945846090358997028) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 90164651393046) (lf 2105561) (lf 2105561)) (lf 3522881)) (node (node (lf 57727112224777) (lf 9371846809433940754486) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 639585918575034376) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307497500845) (lf 909811792090808346) (lf 130307497500845) (lf 130307497500845)) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 7527091320773662916632) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 9150566962934502342742) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 8707556834106585333772) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 9076843027138708570180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 116560313417860) (lf 9371864810638310735902) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058205) (lf 91270269943830) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 9002749776382260445198) (lf 8389369947) (lf 8389369947)) (lf 3195149)) (node (node (lf 270353) (lf 8043708252224643252268) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157552658723962918) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 945863679390810134) (lf 15638241445) (lf 15638241445)) (lf 3539273)) (node (node (lf 8560081976655523119240) (lf 9371864826031473524794) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 693629114103578632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 9003056027753991962650) (lf 1974385) (lf 1974385)) (lf 3187075)))) (node (node (node (node (lf 13221601413) (lf 1144034165206794330) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 8855365006862502707272) (lf 15906250925) (lf 15906250925)) (node (lf 122059683872910) (lf 882780298453483528) (lf 122059683872910) (lf 122059683872910)) (node (lf 64329148440629) (lf 7748542328248197529636) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96216999387271) (lf 9371765730346996776988) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639143) (lf 141303619682337) (lf 12416639143) (lf 12416639143)) (node (lf 1108007568621101266) (lf 945832893065248780) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7718264891) (lf 9003074068540780544074) (lf 7718264891) (lf 7718264891))) (node (node (lf 2080612379) (lf 9150368779262130241576) (lf 2080612379) (lf 2080612379)) (node (lf 499745) (lf 747686059164614682) (lf 499745) (lf 499745)) (node (lf 8523604059) (lf 1098956382189174798) (lf 8523604059) (lf 8523604059)) (lf 3522845)) (node (node (lf 1026919682631073957) (lf 9371864819434403758126) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874766045380) (lf 141303753916486) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835915977) (lf 1108013059601661974) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 8043492064049366286352) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 9002956938666584981512) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982748852) (lf 909818389160575014) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 82209907429036952849072140) (lf 9372026939125384740892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 141296639590412) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9076897039547911536652) (lf 16711885015) (lf 16711885015)) (lf 140754603131102)) (node (node (lf 981886983952629915) (lf 9371864816135868874792) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 1157559254988521498) (lf 2105521) (lf 2105521)) (node (lf 663585) (lf 738675003700232214) (lf 663585) (lf 663585)) (lf 3391789)) (node (node (lf 127005875364007) (lf 9371765743541136310324) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300482) (lf 630578716099051528) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727060930605) (lf 7748380193164053757978) (lf 68727060930605) (lf 68727060930605)) (lf 3244397))) (node (node (node (lf 7379454317793767399556) (lf 9372026932528314974224) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686383) (lf 9298140911126400680014) (lf 16174686383) (lf 16174686383)) (node (lf 119861130453186) (lf 945832893064855564) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204444672183) (lf 9076897053841562697766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147990681) (lf 7527091324072197799966) (lf 12147990681) (lf 12147990681)) (node (lf 1532059) (lf 141296774201358) (lf 1532059) (lf 1532059)) (node (lf 121510733439179) (lf 7453178238191565750286) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 34636696838159) (lf 9298275998224501112872) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 1157554857613033508) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445732885817342951584) (lf 1062939679260966934) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227973)) (node (node (lf 128104447402149) (lf 9371873831031705026614) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323595) (lf 693629111150755848) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 1098962979258941466) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162487))) (node (node (node (lf 774704907479523460) (lf 8043699234030272217112) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716799950966136868) (lf 9372026971011221946454) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804037) (lf 7453223273088327909388) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955257345633878072) (lf 1062960569982206022) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838675991) (lf 9371873817837565493278) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 17247551510) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 7748380186566983991310) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 1319057) (lf 9298113870836938735660) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1157560355305472038) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 115454224416790) (lf 16443547845) (lf 16443547845)) (lf 3293515)) (node (node (lf 12550791341) (lf 9150512904345811009594) (lf 12550791341) (lf 12550791341)) (node (lf 8707854107422429315212) (lf 8707556831907562078216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 9076897047244492931098) (lf 132507057856689) (lf 132507057856689)) (lf 3277179)))) (node (node (node (node (lf 9597689991) (lf 5756068777307456864272) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 9371900862525073948744) (lf 15906349229) (lf 15906349229)) (node (lf 5436465169) (lf 9002893888271801679880) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 9076707901557701165092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124955783) (lf 9371846795140289593372) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577454263) (lf 1157516372826439688) (lf 16577454263) (lf 16577454263)) (node (lf 135254830153943) (lf 1107962482066505740) (lf 135254830153943) (lf 135254830153943)) (node (lf 1702429936029745210) (lf 9076843034835289964626) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 6107144219) (lf 8855256902879259574312) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 88521021374490) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 8707773007988211138574) (lf 6375989279) (lf 6375989279)) (lf 3227941)) (node (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045320) (lf 1157559258209747018) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789159081) (lf 6125057707475405668378) (lf 132506789159081) (lf 132506789159081)) (lf 3162467))) (node (node (node (lf 110512261111943) (lf 7379517363785671557136) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226767) (lf 9298140910026889052236) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 6124958620587021942796) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 7748542329347709157414) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97316511015049) (lf 6862963501421172195358) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622837) (lf 1157540562351046668) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 882783596853772302) (lf 14564368537) (lf 14564368537)) (lf 2105473)) (node (node (lf 10478164998020239958042) (lf 9371873823335123632168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 1157516374705487908) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 909811792090447894) (lf 1827025) (lf 1827025)) (lf 3506485)) (node (node (lf 1035927981128999046) (lf 9371873829932193398836) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 9076545766473557393434) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 7600761203478323494936) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9372026966613175435342) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731908) (lf 1107962482066112524) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371723990) (lf 1098986069003124804) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12147990661) (lf 8043618172535514284062) (lf 12147990661) (lf 12147990661)) (node (lf 8389107765) (lf 1157552657113350158) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 9002704740385986658318) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 122606218076303) (lf 9150395803058917769260) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840311429) (lf 1157532867514368038) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 91264163037206) (lf 1876163) (lf 1876163)) (lf 3162439)) (node (node (lf 128104447402121) (lf 9150666024534118629430) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 74771488489480) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751503) (lf 8707773014585280905242) (lf 8523751503) (lf 8523751503)) (lf 3277175))) (node (node (node (lf 918828892453707908) (lf 9372026936926361485336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058213) (lf 9150666044325327929434) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587159) (lf 747674508655378444) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 1062964968028782662) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691241495) (lf 8855419026968287068190) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 115457378631702) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9076545759876487626766) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 1315079681447624741) (lf 9372062976718496792620) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 1157554859760517188) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 135247849635862) (lf 16577798375) (lf 16577798375)) (lf 3293523)) (node (node (lf 15704899756) (lf 9150548933142830039098) (lf 15704899756) (lf 15704899756)) (node (lf 52232104534087) (lf 7231862342004387381256) (lf 52232104534087) (lf 52232104534087)) (node (lf 1153054011328954544) (lf 7748380198661611896868) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3506557))))) (node (node (node (node (node (lf 13020217476) (lf 1144021519950659638) (lf 13020217476) (lf 13020217476)) (node (lf 33538124849165) (lf 9298140900131284402234) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 8707601867903835865096) (lf 6375989263) (lf 6375989263)) (node (lf 7986896979) (lf 8707745998485074772004) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863553039) (lf 7526983236581629083676) (lf 43433863553039) (lf 43433863553039)) (node (lf 2007221) (lf 9372063014101892137072) (lf 2007221) (lf 2007221)) (node (lf 65426781003799) (lf 882782497476739084) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523849787) (lf 1108019656671526982) (lf 8523849787) (lf 8523849787))) (node (node (lf 10330573028833030774806) (lf 9372026940224896368670) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 141303082745878) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8707745986390446866446) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 95119098552453) (lf 9150404811357684154414) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485861384) (lf 127554154201158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1107996566926999574) (lf 66528037642313) (lf 66528037642313)) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 6715317483540607893520) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884133) (lf 9371909869724328706120) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 1107960283043250184) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 8707908128071660404772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837190414786694) (lf 8043708243428550230044) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639543) (lf 1157540562082611208) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 8560235083095773691916) (lf 8120901717) (lf 8120901717)) (lf 139104664527069)) (node (node (lf 6107389979) (lf 8855274917277769089064) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 945844442769276954) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 9002956941965119864846) (lf 14967038159) (lf 14967038159)) (lf 3227943)) (node (node (lf 100617059377319) (lf 9150548926545760272430) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 1157560358258262098) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052579047833768) (lf 8560027925209495666714) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 9371864802941729341456) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703085) (lf 8043744299713359953998) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 9002650696090946486284) (lf 6107619411) (lf 6107619411)) (node (lf 65428660084791) (lf 8560235097389424853030) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7674638256168252850316) (lf 7527055295275178770462) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1414164371881811994) (lf 88520215674894) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 51133398278219) (lf 1062927584632946702) (lf 51133398278219) (lf 51133398278219)) (lf 2105597)) (node (node (lf 12684861581) (lf 9371909852132142661672) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 1157536165915082788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 1107970178647539734) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 26940786663433) (lf 7896107283534492270646) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 5682236760618164142088) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 8707745992987516633114) (lf 139104396091597) (lf 139104396091597)) (lf 3441009))) (node (node (node (lf 1207006484530167821) (lf 7600815246673852039192) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1491124) (lf 9372026969911710318676) (lf 1491124) (lf 1491124)) (node (lf 121510330785989) (lf 7453178237092054122508) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 8707809066472044118084) (lf 2039929) (lf 2039929))) (node (node (lf 116558702772356) (lf 8043681222930297585694) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107357) (lf 141297579147286) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 7748371179367729233934) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211529)) (node (node (lf 1318945) (lf 9371846803936382615596) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1157536166049300518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1107976775717404694) (lf 15906709733) (lf 15906709733)) (lf 3342663)) (node (node (lf 128105521160329) (lf 9150485882748046737466) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 6051225685288554807304) (lf 114912724033677) (lf 114912724033677)) (node (lf 201219084517422) (lf 9002956948562189631514) (lf 201219084517422) (lf 201219084517422)) (lf 3473785)))) (node (node (node (node (lf 13221568645) (lf 1144026468625399884) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 9372080998813587701818) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 999913480378728590) (lf 7453232278088559411208) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528306159669) (lf 1062939679261245476) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1216014783430656015) (lf 7600833263271384809500) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424767508519) (lf 10805583894) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 9002893890470824935436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523767899) (lf 9076743951245441122378) (lf 8523767899) (lf 8523767899))) (node (node (lf 14563877001) (lf 7895990182247599030312) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 135248588226582) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 945833992576876558) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 125906229502117) (lf 9150485876150976970798) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 134151224066118) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098088) (lf 1108000964973576214) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3318163))) (node (node (node (lf 1188989886728896521) (lf 6346391609265000529936) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719399) (lf 9298239987019668127816) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 9002920909869565952008) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 7748515307749944885286) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 9298140883638609985564) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 1157559253780561928) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 8707908114877520871436) (lf 8120901657) (lf 8120901657)) (lf 1153060608667254972)) (node (node (lf 120409073901723) (lf 8043681228427855724584) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 1157552657918656538) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9003074035555431710734) (lf 17114587295) (lf 17114587295)) (lf 3424553)) (node (node (lf 127005875314855) (lf 9150666020136072118318) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416455883) (lf 1157559260491448428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 7231871359099246788634) (lf 1925323) (lf 1925323)) (lf 3342697))) (node (node (node (lf 7379454313395251101828) (lf 9371873810140984098832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702701) (lf 9371909873022863589454) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739748034) (lf 882782497342144524) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13798705064518622036022) (lf 9076843010646034153510) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 679959) (lf 9371729702649489375262) (lf 679959) (lf 679959)) (node (lf 1564859) (lf 1157515273717448718) (lf 1564859) (lf 1564859)) (node (lf 6107586587) (lf 6125012664882062114830) (lf 6107586587) (lf 6107586587)) (lf 3219847)) (node (node (lf 17044242358287) (lf 9150666016837537234984) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 1157540563961659428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 909817289648668694) (lf 1777825) (lf 1777825)) (lf 3547567)) (node (node (lf 89464347826477860678565896) (lf 9371864823832450269238) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 7453124191697502322696) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 945840589646643226) (lf 139104127393965) (lf 139104127393965)) (lf 3178869))) (node (node (node (lf 112711552868493) (lf 7896026202248525037592) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 9298140915524447191126) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916741) (lf 9002704739286475030540) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950943288) (lf 9076897070334237114436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954862087519273092) (lf 8043708244528061857822) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16980091061) (lf 141298384551958) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 7231871352502177021966) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 1319071) (lf 9298086849239174463532) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 1157554857747251238) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443613413) (lf 1098986069003108374) (lf 16443613413) (lf 16443613413)) (lf 3162443)) (node (node (lf 8560118005452542083208) (lf 7896134307331279798330) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8117504253868195217548) (lf 7453178234893030866952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194665) (lf 9076843004048964386842) (lf 7584194665) (lf 7584194665)) (lf 3195259)))) (node (node (node (node (lf 1351813) (lf 1144046259834699888) (lf 1351813) (lf 1351813)) (node (lf 11611185293) (lf 9150512912042392404040) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 7453367386077380771848) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 8560199067492894195748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431687) (lf 8043618171436002656284) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577405111) (lf 1157502079175065608) (lf 16577405111) (lf 16577405111)) (node (lf 122060287959250) (lf 1044912086343794700) (lf 122060287959250) (lf 122060287959250)) (node (lf 1702429936701030490) (lf 9076897073632771997770) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 32437673631771) (lf 9297942731852075089960) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 1157516374034399258) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1107963581578133518) (lf 6376087583) (lf 6376087583)) (lf 3359007)) (node (node (lf 1026915284316102788) (lf 7896134300734210031662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 972891882211803272) (lf 1157540566511796298) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 128108608430249) (lf 1099008059235991574) (lf 128108608430249) (lf 128108608430249)) (lf 3473761))) (node (node (node (lf 110510650499207) (lf 8855148803294062952464) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702671) (lf 8043708269816829296716) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 9076743914961557405704) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 945847186716409894) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849072136) (lf 9372062967922403770396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 725164211797442572) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 693632409685639182) (lf 14564384921) (lf 14564384921)) (lf 140754603131070)) (node (node (lf 119859250954395) (lf 8855364989270316662824) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105505) (lf 1107974029354909722) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 747682203089190934) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457325)) (node (node (lf 819750800968704134) (lf 8855337974269622157364) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1053955576194228418) (lf 5682227753418909384712) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129722466349) (lf 8560036932408750424090) (lf 62129722466349) (lf 62129722466349)) (lf 3342701))) (node (node (node (lf 1155085) (lf 9372062961325334003728) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9371927887421373104206) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1044912086343401484) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 909834881834991684) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295474329) (lf 7896026205547059920926) (lf 14295474329) (lf 14295474329)) (node (lf 4094124077) (lf 1157536164438687758) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 7748326143371455447054) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 52228882882575) (lf 9372062974519473537064) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571875973) (lf 1157559255659610148) (lf 125907571875973) (lf 125907571875973)) (node (lf 2900082) (lf 1098968476816801814) (lf 2900082) (lf 2900082)) (lf 3260741)) (node (node (lf 128104984289447) (lf 9371900852629469298742) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082829) (lf 738665108095549448) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368015970476) (lf 1107970178647900186) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211639))) (node (node (node (lf 918820095555379332) (lf 9371864807339775852568) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622757) (lf 9298276023513268551766) (lf 12416622757) (lf 12416622757)) (node (lf 16443416773) (lf 7748371178268217606156) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554793) (lf 1098989367538040902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30238650343447) (lf 8043735266125826129950) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 111061479538710) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 8560036925811680657422) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 1351717) (lf 9371909854331165917228) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 141300398080068) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 127550328717334) (lf 16443547813) (lf 16443547813)) (lf 3342667)) (node (node (lf 15772115117) (lf 9298086856935755857978) (lf 15772115117) (lf 15772115117)) (node (lf 8707854109071898083468) (lf 9002704737087451774984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 7231871364596804927524) (lf 132506789224625) (lf 132506789224625)) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 5829855753602429288464) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 8043744296414825070664) (lf 15906218125) (lf 15906218125)) (node (lf 7583965261) (lf 9076680864566774104072) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 8560235096289913225252) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 113811198697607) (lf 7600977378459460927516) (lf 113811198697607) (lf 113811198697607)) (node (lf 16577388711) (lf 1157532865501102088) (lf 16577388711) (lf 16577388711)) (node (lf 135254830145746) (lf 7748542315054057996300) (lf 135254830145746) (lf 135254830145746)) (node (lf 2072701) (lf 9003074072938827055186) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 9150404808059149271080) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 141297579507738) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 9002920913168100835342) (lf 14967070935) (lf 14967070935)) (lf 3309861)) (node (node (lf 30239724216359) (lf 9298086850338686091310) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 1157560357721391178) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 7231862351899992031258) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195235))) (node (node (node (lf 92918464454789) (lf 7896026197850478526480) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780697969049742) (lf 9371927886321861476428) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 63227757764691) (lf 639588117598289932) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 8560199068592405823526) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 7527046288075924013086) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 1044923633632083980) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 78070023372814) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 85837127663781805736280076) (lf 8043744278822639026216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 882795697723179044) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 945840589646282774) (lf 2105567) (lf 2105567)) (lf 3522871)) (node (node (lf 1035927981531652230) (lf 8855419039062914973748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 7748263089678137262088) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639371844329504812) (lf 882790194058133530) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3309935))) (node (node (node (lf 42334217805837) (lf 8043483061248158040088) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9372062995410194464846) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 6051225687487578062860) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371723958) (lf 1107993268392083524) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14295474309) (lf 9297996769550045495326) (lf 14295474309) (lf 14295474309)) (node (lf 8389107757) (lf 1157554856136638478) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 9076491716680959082510) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 855771900802187406) (lf 9297969755648862617644) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670172896167502018) (lf 91270270205990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 909818389160312854) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 97318121808009) (lf 9372026953419035902006) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629963) (lf 909801896485765128) (lf 130306960629963) (lf 130306960629963)) (node (lf 8523751471) (lf 9002920919765170602010) (lf 8523751471) (lf 8523751471)) (lf 3309943))) (node (node (node (lf 7527046286980976582788) (lf 9372062965723380514840) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548469) (lf 9298239996915272777818) (lf 1548469) (lf 1548469)) (node (lf 52232641470535) (lf 7453232280287582666764) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302006923448) (lf 1098993765584617542) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838725143) (lf 9150566932148176764958) (lf 5838725143) (lf 5838725143)) (node (lf 12819325111) (lf 141301337702422) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 882783596988366862) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 160531650773029) (lf 9372080991117006307372) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 1157559257807093828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 945866977925742614) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 15704998060) (lf 9298122885732774887482) (lf 15704998060) (lf 15704998060)) (node (lf 5302214727) (lf 738665110377365512) (lf 5302214727) (lf 5302214727)) (node (lf 7986913395) (lf 8560036937906308562980) (lf 7986913395) (lf 7986913395)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p32355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc36586c70b5a17441de85d304063e9c36286c913c2278c4eb834508e211bc5d58b7b0c323e4e7c1834c868b1b144eb86c913c20ef436389e30d9616842be85a906ea0d3c1a2826d0c3218d47c94345868a3bc45bf8fa59e721e747c5c6cd0e32060a1a2c3451f071d6c369cf19030508be36586c70b5a17441de85d304063e9c36288070d92070411786330c6a159422b846d04da061413582c30dae15fc2be8f830da52cf679881a28da72cf43698b5a9f0705ec38c871f0d9a1b543918759069a068c5ae47ef8e3e1c863c78758845f1b1436489e11f4a273425586cb13be108c0e086c70b5a17441de85d304063e9c4f18807045e26d40c2856504d60b0c3f7861713ae11bc06d88711f061b5e5a98b7b02fa1c8436b834c9f071b1c36286c913c20abc0b585ad0d96174c7d385b113be1af4198857f0d82009408587070db61f1c2f882431f151fbe5d5857f0afa2dc45d986d38346181439287290d9e1b4c3f787dd0d3a1944262847b08a908be36286c913c2273425586cb13be108c36385ad0ba2174c7d385b113c61af419a83230c320b741558bab0cea167c2bf87e10fc62dc436c86db0fee1f1c35285f109f208bc126889513122104039823f012a3e0a7d2c5ad0d8a201c7d28fa98b2e15927d2c6c5100e16b436586c70ba23ea47d386c913c2278c5d586191f4a26d27d4c6c90d8e15442a686330aca0d3c2cb83949f4f1b1436589df0d9227842c389cd0b1224842c285ad100e15442a682671f4a15c47d0839e9f4b1b2c36383350662174c0c28fa103e53e8e0c281ea9f4300f47cfc043000d3e765cc84cb17413e6e2ad8ee89f330e7c0f989cd005a24827cbc28303353e5627c81409f272ecc5bf86051f230d247c7c5570ea21fb43ce4f8d931217844ea4f838d8a201c19a833106560c8c003800b1f063d744384f8b83ea26227c4c2d504c93e1e3628f85900e001a7c1cac50d8a154419b83350662002c00b8aaf01963e0c4208027124207a411d8f629f072b843628551066e0cd455780c9015a21027c0c5771dd11b963f686e490df2e345b7833506620cac191801d012a2c1c5568f5d0a9a14fc19883230c7e1234148849d054221bc0d2883f00523c9e3968f2706e1259636586c70b5a1742360c257030a07a2288c6c10946144429b42a789461b0415382f90c8a0c6433989650e8d3dce2178f7292c7258c0a04f7f8a7e104a7bec3230a7e058a7bdc56b06cd3de639c82749eef05c417382ff06713dd62b681989ee70d3c1cb4f65867610a42908f6d1eca15541d784b906cd3dc629f854106713dbe1a7850307dd3db627d84fd06cd3dae1d7840e9ed31d1418c4f678bde17a27b2c429081d23167b28087010a23127b2c8e30106262a7b1c1e903e615fc0df4f6186760d927afc18503e53d3e7a7865e8f371b843cd49658db61f8a4b1c5370e1a1fe43c9420b8632082c3a287358ff21cd223ec96312ca1b0423e450b82e2142c039814a96831fe43bf4b3f96822cfc19c47378ad60d92388c7110e6d3d760b98f510a9a0ce27adc14104ea1c3c3f2873a9eb315fc2b24f5785d6095c19c4f4786763d1a7aac4bd1ea13d4e14180e4898305cc26081109ea305cc088415f82de0c0c0af46f78dee1fc43b84f4f8ac2160401180069e1b155c78681a09e9b024437c87609e970b847a547cb81221c9c37cc7db0df1120619e85af077511f6240847d0a6d1c463e587109e971afc27c831902821d143fc870c9e930c643e487cb0e913d1e23784529e8b1f6c3f94f43842e01d27a0c5770ac91ec63f687b09e7f1b343d885ba9e7b0a2c0cd4f3b8d961b1c3628a610bbe296a79cc6010aad24a619a832b0036005411549278aa20cdc19a806f018d248e36586c91252248c2c389269e433c841b74f378f1e1d9279ac01d01493cce0d081811e633bec3914f2f88de12742284a738d961b2453946d78dae1d6a796ced506dd3cae36b872c9e531cb41b98f278dae1d9a792c7f10ded3c8e2008ee49e431d943c7872a9e3f003c0034f1d802e001a4eec6cb0d92162c2c689dc94e7162c2c68a729e37003c7604ee59dca155a3b9c7db0ee53c6636b87209e171b2c3638f0a9e2f0cf400a83dd06cd3c4636586c71e213c5607180068efb1e3c3be4f1380ba2b0a3bdc7bd0ef53c4610c85d29e1f155c786c7250fe21e7a785c3db0ba13c260e281809e0f08cc0d24f05802a001a781c3c71de93c062ac86cb0d923bfe2a8854d072e16a277ec46d0c653bee3f687189df31fb43754ef7803211bc0764ef59dba0eaa779cead0ee53bc636486c708e218ca777c037019126c632489b09ddb1924775c64514bd3ba636486c71dcf0a1431a4ee58f4a3b7c1d64ee387860eac770cecf06913b7e3c78774968f2d1c0e28b989dbb1dd42ab86d50f493b6e5ab81c51755253e36586c90d8a255c4a785df12293b661ff83ad1daf0dcc76aceb90ee13b4e1e18ed187560d34767c76f1d9b1fb43a84ecb8522068a764c6c90d8e3b1e14386349d8b0024761c5631d8300740034ebf87860d3275ec55706e63aee3cf8eb98fe21d7a368c6d11d6f1e842ab49818d921b1c4c0899d0c32267a75ac6cf0e4a0692759cb9107fe2e72758ca570bbe2942757c4970cb93ab63ed87a09d571fc43924ea98d921b1c36286610cba098c2ac86349d4f0a7c752c5810cbd) (ReplayFast.packedGroup 6 0xaac4908871136a06140f98039000d0e0e2d9834316f9010e11786c50d92278436589df0d8e278c2a8854d008600941c189cf0b660f444eb8617175e19ac264839e8cd71b2436385750c650f4636286cb13be0e0c4e7841f0d8e278c2d984f50086009411786c913c21af42a8854d0cd60d041ce85850e622764420824d0be21f1436c877907a2016c44a80e108ee26d430c8bae93b31b1436589df008600942a88337066a032404a80971f191cc633583551f0d19ae02180250aa218f62a683968707010c012854d1ee61b1436589df0706248402180250d8e278c2a683310c7a16d44b08eff1082009c335463d8d8e1b144f186c913c2275c30b86cb13be0e0c4908589045e2ea45d784a38ad2236a1c1c043004a08bc36486c70aa2153419a83310706128c5d787310b0a0e7c0f9834f06a20a2c31e4731870608bc2518baf1752166c39888db8d921b1c3194731808600942a68f728cdb004400344a38086009436286c913c21b1c4f1854d0c2e3dcc4eb4383808600942a8854d07060e5a09fc6c70d8a278c17084f90d96277c212824d02da1b244f086bd066e04fa1c2c6c70d8a278c17084f90d96277c212824d02da1b244f086bd066e185c253813f8cea1f843f186d90db61c3437f8795027e02d429b811302a602047be88da87071b1436389e30cda1b244f086bd06820d3c4eb8617094e13c41c185850cea1f8436c877f08c10e0e36386c513c60d3c4eb86c913c2185c1a886cb13be010c01285b512c20cd419881f3030a18f42f78baa808708bc36286c913c21b2c4ef86c713c615442a6833506620e0c2c285891242010c556839f03e616d42d9857912c2273c0c2834f136a18f430c8aae80871b1436589df0d9227841c185891242010c01e8f8482b31b1c36289e30d7a14fc19b832309f20b8429b813f06320564089816111b50e0e11786c50d96277c36389e30aa2151c1c285b50b6625844e7866d09460e0c1fb805700de01cc420889502da093427c82e1062e1bf436c870d028119b636286c913c2153419882af0cda19ae7a8887089471b1436489e113ae1b1c4f1861709462aac55784c98ad218ca251c6c50d9227844eb84a70d8e278c30b86bd0cea1f9c36e87310fc61b6c37f86cb13be0e142d989cf0b6a258411785510a8e0cd419584c9062e0fdc1158351072205dc5d581cf0c7a0614490431780ae01bc420816d062d0e1611786c50d92278436589df0d8e278c35e8aad17520e44264866b0f8e1b6c3f1866d070a275c30b84a70ce90e1636286c913c208bc556866d17520e445be8b8d06ea115c1c284a313ab0dc43b4c34b0e133b343ae466d855a0abc490804910e10e161178aad17520e4436286cb13be132433587c70db61f8c3838a930d92278436389e30d7a19d43398619070a26d40848fae8cd708bc36286cb13be1af42a885470a7e17c420f841b084a273c4ea884107ee02ec20944c9849609344908047108112262a683311ea10e1631f822f0d8a153429f8b8d093a12344ec4383845e1b1436589df0d8e278c1a789cf0b662ab41c88ba8862f109405c422f8d8a15442a6822f0ae2159c18b839513990c5e36386c513c608bc2b8854d0ade151c36489e10ace3e9c5d5861713ae18644da80e1112a13e417086bd0ab2197c5d6866b0cda2a4406d8871062e042c38286d90e1a04f438486dd0ed61c1c36d879508f21b2c4ef8423070a14dc24484c913b211344ed43178d8a1b1c4f186c913c208bc2b38fa70ade2eac30b89d70c3226d42b8854d01b621c42b98551066a0cc40128f98845f16b436286c913c21b2c363854d0a8e17441178317094e12ac25789d7139a21c41a7847901b618d218bc22f0d961b1c2d685d11f4e1b1436489e113c615342a3853f062e182c30b861913ae26d423c80db01c20d041ed834f10e222544e6816b09f20b841c186d90e1a04f408984e313b61cbe267853389a22e5a1c1c6c50d96277c21186c913c20abc0b586bd0a9a14fc38287690fc2041c1c18673091a18fc24c89d8862f3e9c2d886c50d92278436589df0d8e278c35e8551066e0cd4299889502d213e417083450d4a0c5c15682af0fee1ff449088710db21b7c3e287130be20504211842500ae27344208049019514ce36586c70b5a17442e98fa70b621b1436489e113be1af429986750fc21f8c3f486d90db61b7c3fb87c70e161cbc438816b0216009477f8841049a10942f8472f8d8e1b144f186bd01ae03544eb89b509e214d616e86a48a670abc155887101aa26d21a2c2e109f219d435287e10ff21fda117c6c50d9227841178921055a10ec36586c70b5a17442e98fa713c61af47d689d7068a3ec429986750c3226d429a872f1dfe21040138faf81b621c277fc551066e0cd47d7472f8d961b24555846f1dfd14d636286cb13be092c36489e1055a3e9c2d886bd004a073c39787310db61b743e387090be214d4211842502162734420804510e114ce35e86c70d8a278c36489e11f4e10ec1178921055a3eb41a289d70d96277c12585ad0ba216c42a8854d0a6612ac2f889cd0f8e0d3c36d872f039e00941cb4fb18d8a1b2c4ef824b0d92278415686c70b5a17442e98fa70b621af42a88337066a1f8c3f386db0dba1f1c39885f1039e109401288411f5f01bc0654fad8c2e129c27886751f57117c5a087e0868b)) (q (ReplayFast.packedGroup 6 0x9c40c2896b0b6a0a2c5d742718d961b145208425049a05b4024805702ee1b2452186c7148a1af44dd82dd055609c443b82750e721cec36c86db0dfa1d1438780b506321b3c7ca88a28d9f020436486c70d8a0cdc0a180d71efa18dc4768151166909c636486c5148612bc15586c7148a0b743658a41084a09340b6804900ae05dc35e853f066e0c8c13a87390db21bf43828745016a041c18c808102aa0594476404982ee1b243628a430d96290413885870b12284449a86cf108e1ccc0b6876b030e06140c489bb0d921b1452182ab0d8e291416e86cb1482162449a8587142216a440782750e721b643828779004a012443b84af02151de62c285510a9a0e7c1b384770bde2eba3b6c5510a9a00f41ce476b8e661b143658a410b521b1c522896b0b6a2ebc2bb828b002e066a399c6c50d92290c3658a4104e2161c5088589126a1b3c42385a90d8e291430c8617137628ec0c2818b12d601fc07088a28d9f154419b8335008e032a138c6c504e20a0c4dd44ab8ada1b2c364857f03aa1682138c6c90d8e09b4399856d0c6a1b143638a450d92290c15582dd0c3209b4399856d02ee1af413887390db21f8433a866f0956284430280170aae06642cb879f0d9e1d7c39286c90d8a290c3638a450c322a5416e87330ada1b2c5208551066e0cd42d0859f0382078c0ea837501962dc442381a103460934153837117211cce2d486c50d8e29145d48f810e631a845d545db8aae3bcc1d445a98b5215bc4b245a98bb609b436386cb0486080c36286c91486291452085510a9a16a430b873112ca159c2b887330b0e0e54508473396a63e4c5bd47318d8e1b2c10c82428b53176c36386cb04861b143648a43148216a40c2818f126a17442c4855f0b422eaa2edc6c70d96090c36286c91486291452089bb0846186410c85a88baf008400345a98d8e1b2c121820316ae25942b3857117562dfc2c38589039f0d243f7817e817302e40e786fe88471b24363856f0c690f4636486c514861b1c52286190c2e26ec51d80e101b6228c43b816909f20b840a084af055e042c1c3c70d0ff21c121c2c02101910e0e4f6868d147d090e2ed855b0bad01fe09d82030b6a016403f8ac2845f16a42ac85a682b32a8c54f837b155504fe19a833103d607c4084c00d1d81010e36586c90d8e1b1435e89e313be278402189cd084612ac2c3813f10e205ac157810912c2091c2da85f10f8e1b6c383810b02b2015c362813f10e2010c4e68551066e0cd40128029019621020acc6c50d96277c02189cd08461b244f085870d8e278c08489610b6a1af412385f10f921b743cb87490f8e1b6c38387c50db21c341c2822f175e18644da813f10e20abc0b5838309560384083815911290426362813f10e20e0c36589df0d92278402189cd0b0e08bc36389e3100e154419b833506620cac1e88619136a04244e785b317520c5c11580e301c2090c0038077004a00b4064892100421b0218bc6cb0d92063c0c285a8848708bc36286cb13be1b1c4f185b3155a1b244f08043139a161c5d4813f10e20abc25584230d7a0cd419183170be2090c125824d1312248442081dd017608fa18bc16b0f8e073e36d87070215042636286c913c204fc43882af02d6010c4e684ab0d96277c2118731039e015c039806f112a210412683170dfa1bfc38086d90db61b7438687070e921e5c0ac8108839f1cc436286c913c21b1c4f183d10c3226d409f8871055e1b2c4ef8043139a161c2558423045e15442a3833506560fdc115834102ee06141c389210eda092c0e786e10e650f4636286c913c204fc43882af070a1b2c4ef8043139a161c2558423045e1b1c4f186bd0aa2151c5d786750b661f9c4e786dd0ed61cc41c383d106820fda398c6c5027e21c402189cd004a00a477f8840827f0e0c36286cb13be1b244f08043139a161c255822f0d8e278c35e833506561de439880db01ae26d444a82dd055619d409f87e104561b640bb8f788e630e0c36286c913c21b1c39889e28ef30e141c186c50d96277c36489e1045e1b1c4f189610b6a2ebc398c61901b626d236bc1e3032d0e161c186c50d96277c36489e1008627342c384230d8e278c35e860b070a15a431a86d712c2091c2da82df0be21f1436c87f70d4a13e407088948daf0e142b486c90d8e1b2c021859f0c6a15fc2d4860b070608bc362833506620cac3608185004a08ac7d783d180ae1b1436589df0d92278402189cd0b0e12ac21186bd055e19d43f186db027e05ac37f889500d6210412680b8827f015c36286cb13be1b244f08043139a161c25586c713c61af41a2813f0b66210403789ce870b182c1c184570d8a1b2c4ef86c913c2010c4e68587095608bc36389e30aa2151c5d485b50b6625844e7838507ee015c03780731082225409f82ad055624844da81850dad0e1623b83838d8a1b2c4ef86c913c2010c4e685870d8e278c40389d70c2e0e0c00c83650e6e15d45d543838d8e1b144f186c913c2275c30b86cb13be010c4e68587045e201c2a8854d0a8e0cc41c189cf07ee015c1e884a3175e16d44b0806f00e201cc4208895070a0ab4157892110e2001c264c0391ea10f462a38551045e1b1436389e30d96277c02189cd0706273c1fb80570d9227842c38807066a0cc45d485b512c201bc0388073108222541c282ad055e) (ReplayFast.packedGroup 6 0x1fc43eb44238846157476444238d9e0e1421187c38016001a211c0350d961b2436386c50aa215342a3853f066a0cc41cb88ed12421ccc5188a330f8615bc21185d10b560a2c0f98ef1126613842c48f9d14551f0e2a68551072e1f0c47686c90d8e0cd419887cd03e60a2c2bb86348e6705641c08732926b2e345d1848317612486476854d0aa20e5c01a86cb0d921b1419a8331153e2ddc5bd837f146228cc3e1858916fa24cc490842291db15342a883970d961b243638569045e3b9c26447c38d961b1c3628a350b6628c2024c6cb0d8e1b1402487c31511228e143842282f705ec3f7c7ef0695211e06588548f9b15442a6839f0d961b2436287cd17522a1c51888418b1a254a407c57703311f362a8854d073e1b243628ba916fa2ab41c0889514651b3e36787cd01ae211c1c2880f108200d419a833111da228c490c28b03e51f362b787cc91db00141c2880f108e1b3c06b8841006a0cd41988423114607cc0f881b11f363d02451c5510a9a0e7c362812902ae16cc3a08ba9112b162449940d78d921b1c06b80d50c6d21de2a8854d073e1b2c36486c510fa21fc3a0887290e300ac55548478cd61b3a420c6c70d8a1b2454586cb151215442a683970cd61d0451a480f803e203c2ac86c90d8e1b142a6853f06620c8c14382670c6e0a842388eae901f1f3436748078d921b1c3628a8b0c8a29ea3e6c6c90d8e18d407086328f8716dc4bf405d8d8e1b143658a890aa20cdc19a832b019608ac42c897f00ba16dc56146cf80021b3c14380ec8d9f000436486c50a9a14fc198832308e20a1c0728745092e1b3c2ac865d0542099a024c6cb0d8a01223a2c33506620cac191801f1eb91d062c3815916f61cce1be8b8882af1b2c364854d0aa20e5c11786c5146621fc4ab802d02b104a636586c9045e1b14543887d12a628c42c6802d155501262d985b912f100d636586c90d8e1b1440780490e6604a403f81570ad20e140038035045e168478086350c6600dc0708076806b00d403b866b8ad21b2436384a301c218d2264c6cb0d9215442a68335066207a41cb857f0b3d0e1623b866a82af1b14094880f0d92290c0038157055a132449a41578d961b1452086c7148a055c2da896b00fe1d040358847084a09340b6814300ae1ccc2c286c914861af429f833706460e1451d84a70c2e1c0c33a8b3513761f8c3f480d50db61b7c43b86ff0e16041c05a814f02c223b23a0c12900921b143658a410d8e2914407800700fe015c39986c914861af42a88337066a228c03b816909f20b840a0870d006a1b6449a822f0e8a092c01b80c9012a024c4ca88ed05fa0ab418c43858e66161436486c514861b1c52286bd01ae038443b89bb095e1c0a01ac551066e0cd41988035070a07a2381c61905ba09cc33a87390ff21f82264c6c90d8a290c2a68331055e132443b46e387220d8a351c34d07a31fbc0c042c78d961b242bf81dd0b41055e0ab81290d8a203c0034157858e0f44010815687a316a4556804916aa1b1419a83311081055e39985850d961b145208551066a0cdc0648847049a1af421285f10f921b743cb87490f8e1b6c3f185a915be2a4c3648a430d8e291429f833106560c8c5838f5d02ca21dc47684af055e055c0aa86750a6e1a8c18c42c780fe015c39985a90d921b1c01283d1175e15a4763407f82521ccc2c280490b521b1440786c7148a1b2c52086bd0a8e14fc19b833506560c8c115896b048e16d416f8a93100e211c03f8425114617c40a587c30f9a044c00386e30dbe1d043818871004a007405b8b0702ca0b5447689ed02aa0b1a438c129009216a436586c514821b1c522832b066a08ac4b585b5100e211c407800715862d541988aad015a2b7c010884183d22dbc0e18934900f1b1419a8129101e154419b87c581963b040634129809216a436286c7148a1b2c5208335065604a4008822b12d616d40058aac808300fc020822e825300440128331066a012436287c5126a07a400085a90d8e29143658a410aa2151c19b832b0456032c4b588470b6a2b0c02c80ad11462b7c0a5823b03f604a405147c5804a01242d486c50d8e29143658a410aa20cdc19a832b002208ac065896b108e16d45aa8ac302f201644dd80dd11451cce02486c90d8a290c3658a410f8a24d42c48b530b521ccc19583350456203c29f8337064600440038871022621045b681c3155600744034871809216a439986c5101e0cac19a822b0022001c3648a430d9629043e289350b1214fc19b8323165e050c16a80770262024c0b248418d921b1452186cb14821f1449a8589165e14fc19b83230042201e581816115ba053c47647e7804e2aaa3e2c0490b521ccc195833504561b14407833103e607ac3bcc01f0ed700240034733809216a4362880f0d92290c3638a450d96290419a833112d616d45d485870b12284449a876d1f3e07ca138cebb0aad012614186c90d8a290c3658a4104e224d42c4804900261b1c52289bb033218642bb856d17551b3e36486c70c6909c602480130d8a1b2452186c7148a09c430c8617137628ec0c280e100f909c6024801300ae05dc36486c514861b1c5228271108e1b3c451807d09f20b840c289bb055605a47ad46cf8092004c2d486c50d8e29143658a4100d625ac2da8baf0aee3cf2138c5a90d8a1b1c52286cb1482))) (q (q (ReplayFast.packedGroup 6 0x21440b68425049a17c43e486dd0f2e034c532845109c1056630c853481a713b428840b38e6605645bb837f16f5011636486c708ae011406986170166090438b854d0aa20e5c36586c5066a0cc45578b7f17220df451882a7062e24cc0f9856709910c5e36586c9038216241178baa854f1b144058f1c848302cc0698617008a184422b86c50aa215340058241072a0c5c5d58b7f17220dec405800684831b2436385670c66159c16383bd16fe2e44120857d087909061638b71152a161436586c90b3e16841ba81c103c62d5c1a487510eb21b3436a87230eba1c7c0d181a106e206040bf824105ba0a9a059c0d30c2e011422b86cb0d9202cc00f83fb0ace236c21e857d0836167a21ecb7116160cc419182a117660a44021441b807a16821fdc5510a9a0e541fd831511462eaa1fdc01f00020cd4198803903d60bde14180ea816702cc0698617008a115c36285510a9a14fc19b833506620c8c1cb80c905ee04ac18b8aaf17562b845bf8381062a21140f881a91efe059446243178d921b1c38b42f78aa20cd419b80b3019201142a680d30c22115c19885cd1ea20bda18ac6cb0d8a0c542c38840862b1b2c362889514610bde2a68551072e000436586c901d60bdc117831709910bde2a68551072e1b1443b815b02521d0442281571265056e19a83311ebd055e2c487e6816700040698617008a184422b86cb0d921b142a8854d0a8e0cdc19a833106560c8c040801d00420e5c7ae80e701d602cc1f780cb0b56055c3608129045e1d0442289330b122aac013887682af15342a883970d961b1c3628335066204ac2e981f10ade15cc0948aaf16e22d5c3a081c3126502ce19a832306560cc47ae854d0aa20e5c362805700e601b4095887703e204a43a08845084a02ca095c6cb0d921b1c2b3859f0abe174a059c16d094e185c36586c5055e04ac05980b500520934518412b82da13c436486bd0a9a14fc37e86ff0e021b6436d86dd0efe1fdc383879708be1a94085810708760b7c014849708f9034e022861109e2115c36586c90d8a15442a68a87103210f4069887f09520c5400080e701d60fec095805707c601cc036814312fa215c123815b003a008420d839702ae04fc2ad855f0b3d056e36486c50d7a154429f83371efa103c4848a5f0a3a021429b80b50f1a1e5a095c3fb0d921b1440c86bd0aa2151c19b833506560fbc0a585ab0226106c28980c70776297c42b812b025a2424506851d010a0bdc29b815b08ba1e42289c5511efd106e36486c510321b2c3638331003a00840ab813f0d82159c2e943fb8d8a1b243658a870aa20cdc19a841b084a0fec52f885707c6025c0634315862a002c36286c91032001a251c5370e0e1f943ca43158d8a1b2443f86cb0c22115c36385510a9a151c19b8335072e055c519851307de032c2d58857005205642b384a30ba6132455783170629144e36486c5103219b206cc45701cd034e21e86c90d8a2064022861109e2034c45b82e10a2618744e280d90dd6001a3c6c6dd0e011bae19a833106560c8c7ae86c50d921c5448488b70aa214fc00e87fb14be103c1d783e302661baa38ac54d0a7e0cdc19883231ea200740b246eb8aa2151c1f783a10d921b1437589090ffe297c1d78a830232145c58d813d08b21c5426986e10f191ffe19a833106560c8c7ae87fb8d8a1b243658a870066007401d803910ae28cc4ab822f010a162c56e46eb8a7e0cdc19181608a271b24362804501a6206422b86c70dd6036400385130e2f15bc31946eb8d921b1c36285510a9a18dc5bf8b9101da002c1cb8aaf06fa28ca069c6c90d8a206406980d701aa271430e80070a272e445bf85510a9a144c01d83968a271b2c36486c514660df41bd8aaf175600e4117443d8d921b140b4816b116e21fc06b80d5152a0c5630e89c4808b184422b86c90d8a154419b8335067600642b883e906ca0c5421e816b02da21fc42b8045019510f636486c5062a006419d84570ae20d942a68331087a12a443f8f510076001a22ec7ff0e2d10f618a861107b600641a0833b09e21af421e851308ba14da289c611067600641ed831508ae15c41b286eb0d921b142a8853f0a262a0c3fd89090a3a273e2068a5e8ff71534198812b000e039c01d8f508a271b2436285510a7e144c28b8a5f1212103c04e80068dd71b2436285470a7e1bac2738a828dd71b24362853f066e0c8c28b8161121111761fd8006887b13c436486c50a9a151c29f87930db21dfc22e843b09c22a0c21e849714f10fee36286c90d962a1c2a8853f0836109452f8857012e103a18ac4570ae218441f483db06820ef427886c90d8e1af430b84a708c21dfc3c086d90db61e4c3fd86a5062a0b8416f86330d7a2e445ce8ac507f60ea43b786cd0dd6019a1fdc3fb07fa14da308c4570c2226d619d89888c2326d436386cb0486108c01a86c50aa2153419a833112ca15742b98567072a184430b8b7f17560d0c2c4893303d607cc476c01f0f8518462a8854d072a080c36486c5066a0cc4195832311da28cc5bf8b7b167e162c308861d02fa273638c86cd13771e742ab49b5884600d422b86cb0d921b142a8854d102e2a1c30b898916fe0d0c51883950ace25924c4c57112c125fe339863f0939258600c8366924300647bd48ed8d921b142a8854d06820d0c1ca8a328f9b) (ReplayFast.packedGroup 6 0x205c336406d8d8a1b243658a87049221f415784af00ae1b1c5448817065601b418982e105ba0b7c45a89c312f2050c070850b00d600d442a84210172009401480271462254c3b681851242166c264406d8d8a1b243658a87049221f415784af00ae1b1c54486bd066e08a429884f909e213d445a8a67006a050c070807300da270c4bc88550c3209140948f7d120e055433a8585017200a40138a310eda254a05cc16b017105560b587e30fd21b6c36f86ff0e8e1c2c05a831902aa041a094c6c70d8a1b2c54486c9150e03844e1861910fa153400e80211ee604a4518866b00522aba114c6c50d921b2c543824910fa0abc25786bd0452007401081290b0a105c33986750c7e182c120845c882f1b1436486cb150e092443e82af095e05ac02b86c715121af42a6853f066e0c8c3f087e90db21b7c386870b0282041c45a814302c2241c07c8a75092e10ec7d687030747299c07089c2825315442a68335066207c41ce812884831b2c362854d0a7e0cc4191849d054229d407d804284531b1436486cb150e092443e84af02d6015c35e85510a9a151c29f83370646059448384170452106c07c8a75081e125c24e8a5d0c7e11f420f8511089a11bc54083ed006a0e8c1208b9b15ae258c0248085116a01ac42a45118002092436386c50d962a243648a8714ce039c30b8143166a053c570441f8d8a1b243658a87049221f415784af02d6015c3638a890d7a16c40158045004a107c533447d8aa2151c2118ef10ade15d41f6441b8d8a1b243658a87049221f415784af02d6015c3638a890a8e14fc57c81070e0a1b643868141116a050c2738ae709a22a02114c6c50d9614fc191833702ca241c3648a87049221f415784af02d61b1c54486bd08fa0f7420d8a7501f22b24083845d0e0a1c1c30586d90db608a43a388b5028601cc0368ae712f221540a882450631106e36286cb0a7e1b24543824910fa0abc25786bd0a9a125c24e843b0c7e106c30584710ce23eac53344ed8dbe1e0a20dc55108363dfc240441f821604ac3828619083d11f636286cb0a7e0c8c19b8165120e092443e88170d9e117407c8a750a26106c1da445d8d8a1b243658a87049221f415784af02d6015c3638a891616041c30b86190e0a299c20fc9c30db2038438681411169106e36286cb0a7e0c8c19b8165120e1b1c54486c9150e153424b844d09be299c30b8b3515c2053c58544178d8a1b2c29f8323066e059448386c715121b2454385510a9a145c28e851b1502297453a8497081e113426f83af14ce1b3c30b8b3502a62b8217ec6c70d8a1b2c54486c9150e185c30c8a6701b6270a125c6e10e7d092619a833106560c8c7ae800900ae1b2c36286c71512205c3648a87000e00e401d8715006600744a9822f062a241c42a82ad15222c0c56e824902aa053c7a58b2f028622d2123cf5110f908a635e85510a8e1c343fb81410d4a015c107c5b107ed055e5c88b0b0d961b142a6853f174a125c2428a7482570abc338810b0fd2034e3cc870a80571b2c36485510a9a00ac1cb80d30ace08bc09582190991034e2a6855100560e5c45180450d961b243628337066a02cc4058a31146628740698a91175618644dc80e101b6038c44e8877055e083c499824b02ae211406580c900ae3d2c0038093012a23a417e8990841f00ac059854d0aa20e5c36286c91466228c0698bab0c3226e436586c7066a0cc40f9815b0ae6083c2e940d38056228c2a686c50aa20e5c05986c91466202c36586c7066a0cc418a81f303e2005c2b980d3041e17442e98eff02b608a442289b90c322b1405685d715c1083e36280450a9a15440158397143a1b2451988a30a7e16ac2068a1b041e26e430c8eb2841f05dc36286cb14621b1c2a8854701c2061444e824312ce05a427c82e107de091c02b820f0e220502069c6c90d8a28cc5578619050626e2015c6cb0d921b142a8854d066e0cd4198833b003215c4069839d06c60f6c1f480cb00562a1c5198857062e255c0f8841b083e2a8c36486c50aa214fc20b89ce883f1b24362802910fe1d14003441b86620cd436486c50d962a1c2a8854d073a28cc19b80cb10ae0c5c4ab81f115562b0405685d715b90c5e2c58870805715c400c833b0aa21534069839d06c60f6c29f840d1146034c2a8854d073a15c400c833b06ca0cd419b836307d2032c18b83db0d961b243628331005607c41fd841b146217844c881ab034e107c1ff8b910cd2197c5ca441f8d921b145ce86690cbe2e7a20dc6cb0d8a161c42a84170d961b145c88aa30c3200a44e180db10f9105e1bf83ff15490fee5c483ff17310c5e36586c514362974427858715562eac014861910f2036c4de402b8aa215341ce86c5062a2e245558b9907fe286c49e802b109d034e2b886cb0d920cd419880d30b3e08bc2af857f1e2207a2153c99113420da44d440d38ae2011436486c50a9a034c1538a6881a7161402286cb0d8a1af42a8854d066e0cd419880d3062e16a41f48f730196299c5318851084a09342f887c70db61f8c20b841b055e0fea20dc6bd0a9a14fc4bf44178d8a153419884af07f73d4443d43178ae20ef44b2414185c20502069c0450b0a15c42a680d3054f3dcc4b242418d961b1420f841714b9034e23d833b0d961b1435e85510a8e14fc19b833514ce26241ed83e90196)) (q (ReplayFast.packedGroup 6 0x1b143658a890d922a1c2a88337066a0cc4195832301c6032c7ae885510fa00dc01a805b152e00a40138a3112a6108c5628619138601fc04ec24300922b0a03fc3350656056c0c2859b12ca08aa01bc6c50d921b2c543833506460cac19880e31eba21f415784af0aa20cdc03680cb10aa01fc3638a8905c213e401b861714ce044c7b78a310052027201bc0370aa201b403f854707de00641f985b10d8a1b243658a87066a0c8c195833101c63d7443e82af095e0cdc065885502761b1c54486bd155e0d145628029004e161402c8a3112a625e47b7815b01dd00de2a8806d00fe151c1f783f30ae216c436286c90d962a1c19a832306560cc401b80e31eba21f415784af066e032c42a86c715120b8427c81690d7a153429f860b04521a943fb86d90f261f84338863f093229d4243848b157a2a9c058853681c71b1c36286cb15120b8427c86c9150e00941078a67022604f443e84af01c502760b4809c827b044c03f86c70d8a1b2c54482e109f205a403686c9150e1af42a88547066a0cac17e80db138604f438787130db61b7c39d87fd04ea1a940bb85b10456107a089c07f00da1b2c36285510a8e14fc19b83230226058448381191502138c0ac887d05fa11f42378ac516fe2e741f783c50069083e03f86c50d96151c29f83370646083c0898161120e04642738a80841f1b1436486cb150e129c3638a890c2e01fc17084f902d201b435e85510a8e04f438787130db61b7c3c087fd08c21a941a083ef006a108c1e78ac481c705a4157809d82160e1c09e407f8d8a1b243658a8701c6299c25386c71512185c03f809d02260b8427c81690276205c35e800b027a001c073870d007200ec36c8953062a1f84156867481c701fc04e86cb0d8a090454084df022600dc3638a8905c213e40b4806d0d7a15442a6854701c611e43058423027a0fdc38985b10dbe1ff435240e38d961b1440b854d0a7e0cdc191800f000e00740b28497120e29d407c887d05fa11dc0ab407f8d961b1404e811301c601fc53340e38d8a1b243658a87066a0c8c19583311eba21f415784af0aa20cdc03680cb10aa1b1c54482e109f205a435e854d0c2e105c09e86d90e1e1c143f086db021619d43c080290b0a11845188341073d01fe36286cb066a0c8c1958331006e3d7443e8551066e01b40658855013a090454084df102e153429f80e3000e0b7c03f802712a61db42cb8497041e29d407c890680ff1b143658551066a0cdc03680cb10aa153454b805b1ee601fa16fc6c50d960cd4191832b06623d7443e8551066e01b406582df10a9038e36286cb066a0c8c1958331006e3d7443e8551066e01b40658855013a090454084df01c60b7e5188029019e2a9a155c7510699038e36486c70aa215342a38355073e11e407185690c690906262809d027604dc16a809c841f14fc191833702ca1b2c36486c50a9a1c54010887d092e197412041418032001a015c5b10055027603686cb0d8a14fc19b832302c2241c04e8a810232145c55c814110fa1b1436486cb150e0abc25786c715120b8427c816900da1af42a88337066a04f438686d90e0a1e4c0858537004a02c442341418d8a1b2c191853f066e058448381190d8e2a2417084f902d201b435e85510a8e0bf409e8b350e26108c36f87fd0d4a16c41c283f6813b1b1c36286cb15120b8427c816900da1af42a8854702820aac43e82fd027a2cd438984230dbe1ff4352809d041d0aae01b86c50d960c8c29f833702c203c448341598d8a1b2c191853f006e0cdc0b089070a8e03e453a844d09c905060668036813b151c29f85750452139201bc6c70d8a1b2c54482e109f205a440b86c9150e1af42a6854705be1b6438687f709e20aac2d881590d4a270c305861714ce0bf4071813d10fa12bc15781070e0e1b6c3ca814112f217142e6800708ba3c2c23c809d075e113452e8a750a3214dc20e841910aa28c401b802a813b13c436386c50d962a2417082df0db21fdc27c86bd055616c43648a8702b2270c352861714ce05a4386813d08ba038c40b8113028225e400385c5066e2a041dd8119120e02747be445d822601b436586c50aa2151c29f83ef09ce11bc3978a8082831b1c36286cb151213e40b482df0db21c3435e86c9150e1fdc15585b102b2270c17086a50282185c53380e300da205c2a88337066a016422e42ab80da2ad458386c50d9601b41958335055608ac4bc820915d513c6155806d0d961b1419a832b006a13c411589790092017c56144f1806a0b7c36c87f70e1a1b1c36286cb15120b8427c816900da205c3648a870d7a154419b83350b62056435289c30c2e299c071814100b611763e28854883f0fcc20dc04900690aae0bb82df0db21ce436386c50d962a2417086c9150e09d414189c284eb18641558274882f1b143658551066a0cdc03680cb10aa1fdc3bf870d0d8e2a2417084f902d21b2454386bd0a8e185c25386a50b620504230805b06820fdc03f42df8d8a1b2c0b486c9150e1c1416f887d095e0abc08342df8d8a1b2c16f89c305fa0a1c585431394ea191402142df8d8e1b143658a890d922a1c30c826d00da15442a38b0b0c6e108c23b88a307ed0b7636486c51d4d092636386c50d962a2427c84f1116a038453342298d921b1c77e41558fca1c1a05cc747063101b603686cb0d8a) (q (ReplayFast.packedGroup 6 0x1b1401583150d4a162c51946dd8e061acc36e472f819e2e8238bc54d0a7e127238ac00704ce0cd419881b70316002c7b142a78dfa1b2c36287130e220fe41b482a70bba2632389caef090a2da2388c1a50e561cb43c787430eca1f041b785e90b0e162c4a746fd8d961b2437e470f8b12162c4c7470d8d8e1b1448c89170d0a2442385c9af122616344c647078ac2137c22a47038d921b140158a790b12251a380c3af0ba11bfe3048ba68dfb269c487858913491bae20f86cb0d8a27cc2ef89f88dc7058405546e18f46155a36fc29115e91b7658880cf174d1b6636586c90db227744e4858913951b6e1488b028db31b2c364891d123e161c48d46d59e1e068a367c54d0a7e0cc4191849d05420e62366c9371272161c49546a58d921b1418a895687331b2436283988d231b2c364899d1336161c4c546758d8e25145398a248ce7293c2ef8a4887330e6433986430c822612339c6c50d920e640218645135119c61508f1504cd19ae3f887b88c7b3ca40d2462f8b0e250a308c5610be3153429f85c5893a11522d4ca6f0d0e29c22cbcf0f034914d63d385568a631e7c2ab4109973215845a381cb02122a9228eca8512a21634517451b8ac215442a683951e360e7228bc6930d1a0172289c3310646122a288c013032d14162ab84f58d221a2c02e44f18932295c271c68714a9129e20f86c51e761a1c52b44998d8e1b144f889f90d0a27da245c2a104d51226341855688fb1d7c1b744618bba20ec04288ca88bb0dec1a4442383a6065a20fc5e30bc200aa20ec6cb0d8a23d447885df119110662c38a52882f155c75d836e8747262c50d85df14290156462884280a701540008052873709640634399930e26c44d34387821a03aa1c2c33f027211542958164868b0e642a5839a862f0bd43574313884e3daa17ec42f09fa155217bc437018d0b8631785050d590b7e007856b0dc509d62b88362849314e429e83f2845312cc29384290aa904a625280f9020d044600b8f74816f0cfc238845280bb017405b801d0d8e1b1411440b78d8a1b1c2a88335066e0924065885902da1b24545854d0662044444082af095e02dc3f28707025228d4014810a82531544094863c816f1b143638551066a0cdc12480cb10b204a40158425049a05b402e80810a9a1bfc05b8029072e28d2124c6c70d8a206c0088007002204a402e86c70d8a1b2c36485510a9a0cd41988021072e28d4059822f03d215b410b8f968253006436386c5103604a400342479e4e068a094c337066201742a6801d02220084123856b0d961b2429f8335064604a4150857d0b4204f40f48497050611bc07541298d8a1b1c19b833100ba153400e81111102091c36489e302521b24362854d0a7e12742be865e848f1b1c36286c91516206c01585510a9a091c2c38589146a25647d0839c848f1b1c362881b0032001c02e86c70d8a0cdc2a8854d066a0cc400e802115560e740f88111146a25640168880841f08ec1004169802203aa077cae115ba19a457140dd8ae63c4202ec6c50d8e05a406e86c50d8e154419a8337041e032442c8019002e15342a883970d961b2436386c50a8e03bc11784c90ace0fdc02e8a4481bb037436386c5103619b2120c3dd00ed08a640d87c2841f002c36386c502d3037440d800681bb144c06e415b954602b455d40dd8d8e1b1406e8a6082b30cdc2a883351ddd037600086c70d8a00ac364854d0a7e0cd419185e1136608fc3a281b3003e22044f18f4f01b9055e19b8551066a032c00e80c6827b1b24362857d0cb9037624e80dc82572c0c2428ba08253198406e41258ad2044e2be856481df00ac36386c50aa2153419a833103e60e744ac83171469027636586c7013a00d2071c5750451037636386c5100e037453d40df9f222de206ec0fb1621035e1ad83f6816317bc5b74049809222c444d81251115012602488e10232282203fc28704d101b67a485f08093047c08b8902806f00ac36285ef0bc22ccc5cd84d114ad00ae36286cb0056002c40b80070d8a1b243658a87006e22d4058804901ae21f40b5802b004a1af4257812b0c7e153429f83310646007c150849d0625012601580b10a8e01b419583370d8a1b2c01b88b50296154429f83350646012400e80c715c2055c0b28855120e021452e840f05aa137c09c40498d8a1b2c015800b102e001a015c0b100da00ac03f8ac48057012403686c50d96151c3638a890d92154406e863708ee00ac1fb40dd8d961b140368547006e22d40708a67049203743648a8701ae21f415784af009202c43638a89102e1af42a8854d00560fdc1a0857508c20d943bf839d0db216143f0867481bb1b2436380dd01be18da03fc6c50d96154419a833700da032c42a80b10a9a2abc0568ae1091221f40148a3100fe00641cb407f8d8a1b2c2a88335066e01b4065885501622abc01b88b5091221f401389530092205c1988007004204a417b81e880931b143658551066a0cdc03680cb10aa02c42a6833108462abc0248953004e091a024c06d066e1b1436580b10aa20cd4065885500921b1c03f8a8881631b143658037116a1b1c54486c9150e185c30c83a280ff00ac036832b0d8a1b2c2118ac5006a205c19a8baf04560f3c00b818916fe0d9c2378156809300d403686cb0d8e1b144bc824300923c4a01bc06d0d8e) (ReplayFast.packedGroup 6 0x16a636383730ec21f6c3dd86750bd504262a880350a7e103419183370ac205842be851b027e157c0fe80ab0152121c0ab806b074616a41ff870d02122d9a06fc0350afa15842af85590d961b1c2a3853f09ca037c5b08b89170a2c7c30484cf027e146c3f185ef171a155c2e980dd0f3a080c5a287ed0fc1037e29f854709ca00d42a6853f092e037a33ac4e31d7919c62f78a5089c71a3c3418a5482571c34387870a81bf15f428d8561027e157c36486c50cc20a3406f848107720fe42718201033e08b4389812b08361f243b685170b0e1c5a271c6c50d921984146857d0abe156436586c704c63aa42718713025619c411681f5034a174c39687430f4e1f042f485ef0aae18245d14671864614fc19b81610abe0cac0fe87110a161b2436286710dfa177c02e8315150619d44e046fd8d961b243638a7f0fc626fc53e86758c322eaa338c645062a2cbc2678ba08c8b1b2c36385df0d0a14744828645116516a636586c50b5228a42ef8a2a8b531b142d48315113a23a4322c119165d16a636586c70bbe1a1451744e38d8a1b24330828d0afa157c2ac86cb0d8e0a9c11681f50ba618f45b68b6f0bde1cca153c6cb0d8a1bf45978ba1099e268c53885df14d5037e191853f066e05842a8840d09c61c4c153822d01be069439687430f821cac3c787750d92106c3fd85e90b0e162c49c42a78aa214fc206848707460fec20f82a687471b2c36283a289c7154429f840d087a12641fd8675062a29cc342893e89331b1c3628a4d149e1a1452344878ac2157c2ac81fd015602a4000801d1dfe0d8c059443d8d8e1b145138a1f0d0a289220dcf210349067e36386c50b52145c500868513fd037e1ff8b97090a2be204ec6c70bd6126428b84e280bf1f6c3dd4035806a010616a8512806b153429f8041092a1b142a384e5006a2e545c28b1f0d66133c2438a70806b14fc2a3804109ca067c2c185610abe156436586c70aa200d424083b9013e001c403867101be174c00c83f6806b01040cf853f0b06157c2ac86cb0d8e154420686710a2607d42e98035100e3b2421e40358d8a0cdc2a885470656052c1f9841b0d660ffc4b888a9013a017c01a419f8a9a14fc02084950abe156436486c70d8a151c10082c305aa13940cf8b95170a2c7c3598605099e29c4541869d0c8a1fcc02187db04c61e8431a87419e722e420cfc0410abe080416a85830a7e151c27281fd0a9a12542b088410ce21f1c359819f000e201c06f419f8d8a0cc4191801d05421d04133839900861b040cf894681bf15842af853f0a8e13941dc83bd09020fe410185591016037478580de8f8f1b143e340df8c0a1b2c364884701a22d3c06f83750aae08bc3ce81c10fda1c640bf48479656120c75e48418a9a14fc24a855106620c8c20687f705421d041cc841f0ce51fde36586c5173e2e9c1ff84cb0fed1dfe0e2892e8e2f162c4a546718efe2ce2020c5610a8e14fc38b845108aa010428982d50ce2139a41dc6050d661b42338c55f0d96160c2b086c90a9a0cd419883230ce2007404f82a1076e099c7b9822f050607a221ec22d0d66017421e86a110dd19c62b08331064619c206bc5510a8e035a40dceab0ea501062b0871708aa160c2af820105aa206c2af81fd0ac21564003880700822594405481b8ac21c5c2af81fd0b0611441988323003a0a8413386c108de3c0240cc6050d661a7240bcf8f0699106e5cf8b9b0d66106a020c5470a7e139c1d7804090170cd419589290456061c0068f00900f1584003833506623c14004801303d23c02020c55f03fa15842af86cb0d920edc05380411dfd1ffe0e0822e8ffb134477247fb965e2e643f4c4d107591f9e2af85510a8e14fc19a832315a22b543f3857d047e104c56e820105aa2b343fd84c50ffa1fa427247fd858615f456e86cb0d921b143308ea9051a2b8430085570f3e1e843f887db0ebe1c943f981a503461a7420f85df06de163452c47e98ab21b24363844d0fd218cc3008ae08ff715842af86cb0d8a0eec56b83ff09a21fde75889988fd311ec2af820105861b2c36484c50aae1e7c3d087f10fb61d7c39287f306e60dc434e841f0bba26bc2c681a08fcf2b5436285510a7e0cd41918ae30e2e1f9c56c8483047e104c3598673083e26a22d4c6c70d8a16a44fd47e78e2e2b8c30285610abe0cd41918455098a08fc10086b305861b4634e86d10fe51f8e36586c9145229f42c689488e171b2c364870a8fc31c640e2817e8f931584364813f0a36248c3b6858b0b12279a3e3cb69162e1acc24184cf14e11e463ed87bb0bd51e0e3a0879117291d063c187408f8b15842af84c509960eec56b46738d961b1433989968f871b24362802b14f2161c51347b993a21e8e3218a4a8f2f1c540d786fd0f061e465c28487890e2bd237ec3150dfa177c39947838906123457f47338d961cca38ac5610e291e065d080d1165d1dfe0688ba68dc7008419b853f06461b8a3b6c3150d961b2428e86871246282c2c689e48a3b1b2c36486c70a391d1e386870f0bd11d1636586c7033e177c4a8868512911d065d3848516211cee29f854d093a1b145c48bad16061814359848d005626a432885e10fbe1ce679b83728e6725045398a208dbb14fc2a6849d15ba2b8c56a8ac90d66123438146a58dba0c543598ba7162212145ca43158d92))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00346df880a2e22338c7b9149d141636f855f0a0a153429f86df0b0212542a880350102104c2bf855f0ab21b2c363854705aa1394240865b0e161c340fa85d30d4a1c0449a81090ce11c3636386c51342267c34289988e1714fc2a384e50d961b140848eb08db71b2436d46cd8d961b243664707924a16244fa45338a662dd2380cb89175a120c5d046e3880a2d8236fc53f0a9a125c01a853f0aa2020420985470abe0c8c19a823f04020b5427284810cb61b7c371870104662d82380c2330e251b8e08489988dbf14fc2a880810826196c33946db8e161c3c48a858712151a9636386c50a8e14fc5278a4d09321a1c27282d513dd14ce5b0848316d103be36480ef0a65196e2018405170519363508b908c5f1b7c5b045a9907e020c46b448787863bd2077c6c90e6629cc3174035806a16042bf855f0ab21b2c36486c7090e2b7457186050d6600ac2f78adf0ba603741018acf0a36155c136879f0c6a099c3f880ef051a1f5c3264487806a15842af8559066e154429f833506560c8c11d802103fa080400382d50dc6103424383af12ca0584051801700d208aa299c733144616244964487806a14fc2b084870b0215342e2451b939a060a243c0350abe151c29f848709ca0b54282c201036a09aa243c0350b02153429f84950d8a15442438ad508262b8c56c87c50d66120c5384487806a16042a6853f092a15fc11d80210e2a146c0d784870d4a2eb2243c715051a16042a6853f092a15fc3cb873a82af0104272412b8d66010c18a86db16d9042608485331655042626784cb1645037e36486c500562a0c2c4894c81af1b2c363802b14fe1a1c501409d8d961b1c015868514b500d62b0855f0d8e154429f87e7006a15f406b82d5040204fc28d809d17120c543e4876d0d0e177406f840d014216a409c409d8fce00d406b82d504d6196c146855f040208b42be851b02122db458181a50e561cb43c787430eea1f0404e87070e5d02762af8201045a07fc2ac85510a7e10341fd8b99013a13141d283bd12ca14145d483c316f5042616a826b0cb615f428d8561027e157c10086c70aa214fc18a87c90eda1a1c2ee80df081a0284084813881bf24ec2c58a1881af1f9c01a857d0ac2156436486c7066e14fc19180df027e146c06b8b6117120d9409584c50b520b0c243844d02c218cc0ab4487866e14fc1918161090d16a628d8561027e2e2418a8b610abe156436586c70f921db434385dd0bde2e342e880dd075e2d140e2893a890f13141618ea902af055c20ccb9107462e32095c57d1712146c2b0845508a6120432d82670b5204ac04f8f1482571b240954365862a2c7c36485510a8e14fc273840d170613443f185dd0832284a1a3c05f0ec1035e3f380df006a15f42ac86c90d8e0cdc2a3853f0646035c26284e7090e11ec32d844d04d6058431982c302ae0d1c5d483a317550d1e36485590d8e18cc28d8561027e0d1c3808b70868f1b242ac86c70c6619d41618347045a07d41b283a30aae1e7c3f8875f0e4a0dc40d0837b1db62dfc37ec01b032d0d962ac85610aae1e7c3f8875f0e4a0dc40d0837b038a2df45aa801b06c919d618a86010d062ebc2f7851c868f19d43cf87f10ebe0d1a33ac6fd0629055e2af85590d961b1c2e885d3043e0ebc0fa8156890f13142be855f0d921b1419b853f06461984146816102122db4243822d034a1cb439287430fe21e9c38d870d03fe09a4101826d0ce91c362be855f0ab21b2c36382c31d5207d45d585d307462ea2243c4c50afa157c2ac86cb0d8e07f410082c31d522eac1d18ba90ba2087c1d781578156055c05443a38c021a842ab869b1e8a1e82084c57d0a36158409f831502120e8c386876d0bba121a386c55f0ab21b2c3638ea903ea2dc42e9870196de17bc350851c890f146c2b0813f062a157c2ac86cb0d8e1f243b686870bde2dbc2e88f0b075e2d741bd8a18874715f428d8561027e0c542af85590d961b1c1008ea916e20e8c38585dd0bde1a443808b6e8747146c2b0813f062a157c2ac86cb0d8e107c2ef851d0d422dbc1d185d0821315f428d8561027e0c5436286c90cc20a342af85590d961b1c243822d034a1cb43a187a702123aa40fa85d30dfb1bf4244c4890a391bf62f78f39175d121e18a86c50d921984146857d0abe08041318ea9090e1c2c2ee8710890f157c0fe8315083e177c28e86830dfa0e8e1d7848707451bf62ac89650a0a1bf4350855716fe1e7c1bd847d8fe211f237ec6cb0d922ebc5be837b136e186451645058ac215644948362868f0dcc1b883f9090d042628287c881af00d42be80df0a36158409f855f0ab21b2c363845508a611ec32d845704d6099c136810909020ee41fc83bd0dfa08b40fa809f0ba6001c1ad80d7001202cc1b5875d0ec21fb43ed87510f760d1c5bd8f6716f91bf62b0855f077212041fc83230a7e0cdc0b0857d0d920cac0fe850b0dfa2db41b987610fb61eec3a38645862a177c32287e28dfb0cac2b0855f077207f4285848107f21b2436383730eba1d7c3b087ed0fe21f6c38c879f0f761bf438685eb0bd21c3c5978717091226b238bc6851126046446646fd840616a433acf3917563e040c18b528b530c543a286d88213037c01a856108aa11ec2be851b027e154429f840d021208b42d483fb062a17743f186850a39) (ReplayFast.packedGroup 6 0x1cb409f8743062a1e9c2ee848889171a0c28e4041833a0cc4191848b0aa214fc20680370aba06742a382d509ce01042298455010611ec06f865b07f60ffc5cf8ad70d6604fc18a40df833a0dcc3af87650fe21e3c3b8872b0ff60bec0e080870346035e14682668083067401b855d0a8e14fc27381090082196c1fd83ff173e2b5c359813f01bd01062a6853f092a154420686c70d8a1a9452b870109c61b2c36486c514ae294c52885890bbe3c3201bc0350082153436486c50cba14fc32f8497067e15942d78551081a16b4146819d006e0b5406b8b890112129c32d841f15aa069409f872d0eda1d0c1ca87a701c61d02253c02b0d961b1c2d340d78d92010401a86c50cba153429f8497067e159401b82d50aa216bc20685ad0d8e035c1fd8ba906a21bac79d84a70d4211343198baa81af1b2402080350d8a197c146865d0a9a14fc24b833f0aca00dc16a85af0aa210342d6819d01ae196c1ff85c517362b5c07185ef027e0e543b640d78d921b1401a865d08f6197c14686cb0d920dcc3af87650fe21e3c3cf872b0aae068c27a81c10e0e27ca01bc5510a7e00d4020854d0d921b1432e8497067e15942d7840d0b5a1b2c2a384e7006e2e2458f8b830112134452880d7083e07e44d540378a8e14fc2738551081a153436486c5006a197432f8497033a1b1c19a83310c8618d40718f8104c60e540f58037165e2e641fd84d109e100de01b83150bba1db2321c6c9006a1b1432f828d0b8a0d4401b8f3b0e622ea22e2c41f07fe06945ce85058e221cb201bc5470a7e139c36583511e7600dc2ef868514a113c636386c509e10106282819d0081169e4f9868714b51416282833f006a15342a3853f0aca16bc28bc4e70b89129e28b84a68a0b067402085a70b5a14142d4cb9517120224359802a8a0b151c29f85a70b5e13842d6854d092a0424282819f01ae1c042f789348a0b169c2d781090aa214fc206854709c216b42a684950d921b1c16181f90fee141413186350b52120c49a83a3174916a6339841f1345169e0ce85510a9a169c19d839506620c8c35e85470a7e0cf427086c50b522e543598109102916a62a3853f067a13842a8840d0a9a1254084880910220da440945a7806a1592282c53f0a8e13942a684950aa210343fb8399083e1c2a1c2c3370646137c16a838488c300d436486c50a9a14fc757435388b20d2a0bec1c5034a3cc40be4351806a1b24362865f0cba06c6146847b0c7906be3e581a4831b1e3c37d4187806a1b2c36485510a9a0cd419881e9030b0e5c2d34159891a0dca043c335066206340f540838aa215341a98394807b15442a68351072900d60438561066a0cc401a857f036206bc00382670316002c0f94035806a02041918335047e157c0fe85610a7e1544209803d0cb60edc493808304020b54230403d810600d4040855f06460cd411f81fd0a7e1544209808703821b1c36289a1133e056401e857d16ea1a0c786403d806a02041918335047e021c2b08559066207ac0f88ee9030a061c4c08007175600f43484159810600d40408323066a08fc0ac4083883e0cdc01a80810abe0c8c19a823f04020b547be81fd0a7e154420980870ac21b2c36483310a0a18442be81eb03e2085c0c380c7000e16a401e808304662db2041c6430106210c2c3884a8c8723c42c388e28c2308cc5ba450586460cc431f82a10a0916a647980831099141601a808106460cd411f855f03fa158429f85510826151c10082d50c7e141427383b7124e0cdc7be854d093a190436486c50b521e8c52745058c221412320c6c90d8a190477580428c83190432489d282b314fc2a880350102104c19883230c7e0a8432140898bde2e32043c1590a7e154401a8081082616042bf86e3010e2eb45ca840505f5021e0ac853f0aa200d404084130afe021c5c486df0d66022411681b50bd6010c3df8f370d99022601a857f0dbe14fc2a880810826157c362833704020b547be8b2f0eea23d2043c1590dc614fc2c0854d062a021c0da86d90c9212740774087866e00d4040855f0ac2141429f855108260bec32d87451efa0edc36581fd0db6249c0438089106e20c42c5882c8dc715fc2b085510a9a0e541ce86cf803e3c7a0acc03501020cd4191823f02b11b3636486c51dda0dca35ec2d5091519be334864e85f71b2c36682fb0b1a162450a42fb8d961b2452c858b142d0ab618a854d0a7e0cc4191849d05421c5c07741598d9e00d404085510a7e1cec0ac8b750afa104c371871316d905662af80350e761b3c10080810d961b2436286bd066e154429f82d51efa104c0ac85850afa08bc5ca8b3906ea10141b789a1133a2434464841b0ebe0bec156814f05261fc439f879f0e9e3ce43f5866e82b314fc2a880350102104c19b8f7d02b21b6c36f8b2f0eea10720acc53f0aa200d40408413066e3df42b0854d072a0e74007800702b2118438988c9165e1dd60a78b0288c30cdc01a80811efa1b2c362840508c22c7c57a814f119d1d1e0e581a28e8b137c1dd464393061b2436289a10c862672367c73b0c7e1b3a39dc53f0aa200d404084130abe080419b82d51efa1cec3718b17083a053c577473b846600d2399c7bd0fb91cbe3de87f48e2f192436c47158396091a389c6cb0d9224344ce858913351c463a187a71e711c3e35983148e1b)) (q (ReplayFast.packedGroup 6 0x13141ca83150aae07043d0879d0fb61fb43f987190d3a05fc161820303fd02c65c486c90d8a15442a68a5f06ca19a40588394815700dc01e80ab16c102c60718b90808b00f45c2803716c2154429f82dd172a16a430486b30b6216b402e85570f4a1e3c3ac80b108262b540c4833d076e0ef41ed8b77008a0d320c4cb850d8a151c29f8b8309c2196c2658a56816300f401b8b6105ba16a42d680ab866e154429f8323031208ec010820f081a02ac04ec2d502c100f601b85510a7e00f405885ad0b5e103436585470a7e0b745b68b6f16ce17bc1ff84a7013a0b542738a50854f08ec01080aa816300f401b83370aa214fc19a832305ba2bbc0588413047e2b440b28405083a053c58b813f85aa0802058c2a7007a1b2436280350cba00dc5b6833f0aca11ec09f82ad05f602c42ab879f0fe21d7c1b9837107f20dfc1bd83b7153a2d7400e835d000d02c618a86010d062dc428e856f01610bee2a8853f081a2d9c1ff82fa855b15442a68395073a0d5c76042a788c200f20c4c5af067a00d40c48564833f3b741d684c5033e063e19f845482c7003c1ce4109898a3b92020c6410d921b14338403d831e0a9c2d78041067e00d42a8854d0a7e15940c48413076e1d1424e803d067e11441ac86c50212058c2028ae315a60ab4359837b144d04265d68b030d66123408441638a7e0c8c19b816306ca1acc5718b3916222e040a7837b11c50d9636486c50056297c2c38a1a831300d411d8021040206ec16a8188854f16bc01b85510a9a0cd41988b6d16ea1acc01585ef16de03740f58315072a15c4785418f806e01042a8853f081a0a9c19f83370a9a151c191812b04d2127422a845109ce063c0b280e102610d462d6821f03fd0ab6571848d15910aae32d83ff15ad0a9e36486c50aa215345b68b7516ce1acc1ff802b14be19a42c38b711436038c1ca419f88f63af20c8c70906e1062619b853f066a0cc4191823b004207f4003818902c207cc01f80a2831f00d419b8551066a08ec01080a703f606ec0038069007e032a095c33f0a9a151c29f82d50a2d042636285510a9a00ac527840515ba1f0c2f78395007a3c2c56f40ef9daa0eb2020c04101bf16bc04140418f0600d40208083067a15942a6853f092a154406f8201047609ac20981a70d4a101436e40df867a15442a3853f066a0cac16a84e509020ee4209803d0476008415381fd031217341158071000d022611d8021037d020e2a6853f092a154420687830a8e14fc27086c50932067c1ff82d5173e04243598a708083153429f8495006e0cd41988b6d16ea14cc35980410e0619a40f58f8116e1010636486c70d8a151c29f8a7714f21a1c34289fd14da0b5427240378d9200dc01a86c50082037c32f828d0cba2e242ae855b033a153429f833506620c8c24b80830e5a1d0c3d3808903d604fc0c480b3847e07f2044c557171215442a68601172215bc0718089072a122c01540838aba156c0d281a31e0e08b40e281cb15aa07f45a28aa303223b02020c041006e15742ad819d006a1b24362833506560c8c041865f0cba0a3423d80ef04d207fc100818f045a08fc1a881a507f21cac1db878f0b9a1d94115837100e20f7476080b281df153401b86c90d8a00d4041865d0a7e197c24b847b051a0104363826301de04ac2268637175618042ab879f0fe21d7c3928373083e0692095c6c90d8a00d432e847b0aba156c24083b908a60fe41de835908ae0dcc5bd875d0fda0aaa077c6c9006e00d436280830cbe098c16a82c30a9a197429f849708f60a34020855d0ab6067436380ef0256113431b82ad06e60dc4202841f06f6069439687430f4e155c3008ae116fe04fc2b88674855b1d7c3b287f10f1e1e7c3958557034618040e08edb01ba19d2095c323010600dc29f833702c201042ae855b033a1544195848107720fe42098351027e08b4322850b03f903be36486c5006a197423d865f051a15742ad85510a9a0dd41ca803d048e15d42bc85710772071476d84c507462d52041c0370ab6020c16184f504d608042ab828d045a3ad43cf40878ed20dba041c0ef06ca131401b855d033a153429f833106461274150845104ce115c04180870c620ab40958bac855b0ab45d986010746155c5d887a50ae21e3c5c0875906f60d2a1b2c041006e15742ad819d0aa214fc24083b908a611541fc8413077a00f422b835908f604fc1b9875d0fda1d441a68b7b0e1e2e02077c19d06620c8c35e854d0a7e125402080370aba156c2a384e509020ee41fc803d0f021e0c077417d8e120d22077c373087a1d9c795855b033a0cd41988a7301de06840f5822d031207f2020c6c9006e00d4362804101be197c1468b890ab60d94134826d03fe0804101818f045a05f45a243658a9a00dc36486c5006a010406f865d0a7e125c5c18b890aba156c0ce8547066a0cc416182d509ce2c7c22984d101060d940f58f8101ba106206fcb89006e156c0ce85510a9a0cd41988b950b521acc06e857103d60e5418a4041806e1b2436280350082197423d865f051a156c0ce80df05aa0804134822d010e0d440d283fb0e561cb43c787430eca1e9c1b8855706ea13d43b6858b1245037e2a680370d921b1401a80410cba14fc32f849708f60a342a8840d0aba06742a384e708a6020c06f865b07f6107c1ff81a515ae) (ReplayFast.packedGroup 6 0x18461bf83708bfb0e045f645fb83a6064a2fcc6690c4517c62008ed7075117761ba8370899b0f0c2668ef48b8b130c07545b5819e35022d4c30902c9169e1e3858b815a01922c4c40102b1161e13686388aaf0df41b84551839a05fa2a6c0d11b4d151e06780d11a8114fe1e18ee1075114de3aa83bb0b8114ce19d80068a3b19a428bc5310f9a193a289c0d10a17033c69b44f58506099a278c0cf1ac9138e34f85ed0b7513262bc801b058d12ae1d48375077a0caa253c143026d12661e383a8892b09a4136851a89170ac4150448984d21186136818288ab10041b9445382860044076445188ee15d41ac43878d7e3eb20b5c00b070d04a60b58128889f0ae47ab40b582da02d2085c16b021504160b58104820f05ac083443d8f321e1a20fc7430de510763c786f088331e3c37444158fca1e12208c7f90f150fee3de87d287771f6c3da43b98fb61bba1dbc7f10f550ed63f886e687371fb43e743998fda1ea21c2c7a50aad0d9e3ca853686cb1e4c29b43198e960c621b1c74906310d8635985ea86bf0cec78243138a420c4a170c6c705c10c5e363831686bb05d41cd42f782ea0bda120c015048109d619d827486b30cec4b04357867624821aac33b1ed90cde15c86c0866b004c7a1433186761cda065c175019503260ba80c886570cec1b140c782ea031a0a5c17102950c8e19e83b682cb05bc0b2416182de058218ac6cb0bf90bee36585fa85bf1b2c2fc42dd86760d82163c33b06cd0ab619f845085570cfc22741ad86760d7a0d4c33f08a5062619e83ba830f0cf41da4185867a0ee20bdc6c90d01056e364867e82af1b2433e413d8d9219ea095c6c50d75038e36286b881bf1b1435b40dd8d8a1ad2058c6c70d5d02ae36386ac813b1b1c35540838d8e1aa202ec33b05bd011618c85370f361d3201ec1c5034500de2ab8ead0f7500d620a853d082100ae015803d067e00dc01a8045010616bc09285651722159c04e8601171a017416e8b6080bb017401a86c90d8a197c14685570f3e1e843f887db0e4a1ed40d2822d0bbe07f410185bc810700f416e804517061b2401e80350d8a00ac32f828d006e1b2c5b080830ab616b42cf85a1171a0dd40e081a30e561cb43c787430eb21e9c79c8b9101c62ddc1e18348810700ac01a80451706154429f840d067e00dc36385470aca15b42b3856b013a2e341f68b77030e002c1e18ec11472196c56a4045807a0b7401b8035005600f419f80830b5e15942b585670ada049436486c50cbe0a3409e847b0aa214fc19a8323030e002c7608413070a08fc1dd8201098a0b0c022840515be0e8c57040458a7e0cdc19181650089020e01e82dd0d9200f401a86c50056197c1468037027a11ec36586c70106156c2cf85a106ea07041238b6707fe0dcc3ae875f0fda1fc43a8879f1e722dc4071863316ba115c1a54083805600f401a85510a7e103436486c50cbe0a3401b813d08f60cfc19b8335064604942b2856d0ad6061c0058ec1047e059410082d5055601161b9841d0ebe1d943f8878f0f3e1cac0228f0715de053c58b40459e722b82020c14f11dd00f601580370d961b1c36283370aa214fc19a8045007a104c0208ad5172a1acc02e809d058e020c06480e317221a845c685ad0ba23c2c1f4865b02b6213a041c4ab006a1b2c36485a1058e1322020c037008a12ac015833f006a1b2c364854d0a7e01042ad85a1058e3cbc2644041805614fc2a8803d0826011419f8037006a1b2c364854d0a8e15942b3856b01060edc1fb80410022001c00f81ad0309010601b803500560cfc2b2856b0ace151c2a880830a7e00f420983b707ee011425586cb0d921534133826d0022001c00f8397093a08bc22881c10352115c0fe804104062d6c5c08ab106fa05ea041c02b007a0cfc19b854d0a8e14fc191812b04d212740b2845101c2115409884e6807b00dc0228035004208ec0dd81dd095600ac19f86cb0d92153429f8007093a00f4228855b0b3e0d54264404580560cfc01b803501062e54359805d013a15942d78044813b159c2b4864d1719020e02285af00560cfc01b8035066e15442a6853f066a0cc419185650ada15ac289818705aa002c003849d0542058400e8413047e01045718b3916221844202814f11910106020841f073101162a3853f06620c8c02286bd09cd0116015833f0be1010e75c871a8057118402280370d8a0cdc2a8854d0a7e0c8c5ca84950d660174015804301060cf42d7803d08262b541db80ab171a16d43c1816512ee293c47d8927010a214a01ec035066e154419a803c808701145ca86b3172a0cc419182a10c5e010a041c045172a1acc2a6853f092a2e14362854717061384265878314e1011601a86c90d8a153429f8eaf01be118401b8045095614fc2a8809d08260cdc2a3833506560c8c041833d076e0eec27282d503fe02ac115807302ca04c2055c0350d961b242a8854d0ace0f6c2cf82c7072d027601b8035066e154419a8083067a011401ec23b0042083c0fe81bb007a077400380a300d2032a022c083067a14fc2a3804502ae0eea022c3f9008a1e0c75e40458c0a1bfa01ec3370a7e0c8c04e4037807a00dc5b080450b5a0b742d44045807a00dc5b082dd007a02ac56a853f0aa2104c022833f171215345ca85a90c0a1acc06e8b450162196c1db83bb07b6))) (q (q (ReplayFast.packedGroup 6 0x5bc0b880a3015200041d780768173041c0aa80b892fb06f42a785410b02127248dc5690cee1692435c203030520f60ba8173123621ac013883c92f30e041bd8aa092ef0ae415881bc92cb0e04334834b12ca164a088c283022125c6165833892df099c24fc2e304d5126e24f853b093507c621084ef06cd069e1598251034e07c24b3c52f02c9089e2af81bf037a099c135830104a20ae41408338844b14042724223844e088c19c42218442089419c42e185de0b824b2c7210f59258e2c08564827b12d409e4961886e03224acc185085a108e290841285bf10ac16f41d383a6003400f856d0afe1d0c0cc842312af06f418382b10055254e27f80b0831700040c581ba929f08642b985d4929b085c10c83f6929716bc18783050401251e2d7830705fe080217ec51f05f925162f785be8a23004c10b8511128a066c17189468c5f0f14317834c929316bc48c81fd0602251e1288338928b085c00985110572066a4a1c0ad005d250621a8314927b140c2aa43f583aa15fc0cb800103790fc61fa854507e117ee00685fa9273197c33284b502f524de1be8348926b007c0ec81b691c7238c2c9492d8a42149c0c7492b84020b940fe47bf83ba1efa17ec4b305f90eb620183ac925313f41f74927843e004403c492583fa0bfc491c2b3122d2486100891703f9247e184852b02c91bde1d686f7012124761818164923316bc0ff491784ae0b9419c469d89a21a7248ac1d50afe1692485c021121524460ba8173003e0034488491382de05c416a81309223074c025490f82ea05bc485490d802e05c40b98f52921708ec0514909877a0d32483c37500a5241600c80e691eb05c40b980e68a13174c2ea82ef0a1202aa479c42b04aa0c52478c37b0b2223a61b788e39e6e1eb21c7c00b0ae211bc1ac8f61055a06a41c7851f05f9238625888db8a4e1552097c3030a4a04bc0b048d784a607f239ac6570e1d056e25a815a841b1cd410648cf8b5e08040fe82e504b208aa466c3db0f69232e14082648b37166c7d445c38b860bea36dc3e90db523260fe830103fd231627e850303511e1603e807704b20322015c02b0f090bf601582fc845300ac11448c380563d92227c02b089d22f60158f768aab00ac2aa433980560ce245bc31505be095445ac21503f922ce01581fd037606fc10a82b3067122c61de88af87f20c8a310c83f0c4122a626283a291032204480489982322262451c5af0ac90f461e8834a913b0f7402e484d909a14c2441c8a111d6045c4f4411f9106230c08f88bc9137132c77a489583960682449c605070922065038117115d21fe76f871e90fb3bec30089ba8bb70f142ed403786c2181401b47db85aa09aa325c6050fb6192a43dc14300f921e60ff818510ef0b0c262869a90e308b40fe486f877616fa230c20308c121667878f0690af070c123485589be0612429c68511c121461ee8322909f0fdc0c2484d876e1ab2425c4010f9d211e1de87ce86d711ec1b5484388de0ab2288c2170a2114762ff851c908308cc7864423801a108a325c6b30c9520fe1cd89ba906f11dc7b048318ae21fd2416c1c50341205600d8006902718041c2480b8bfe0e12404c21f07dd201e79587ae8ff715bc2b247f9851a1fde13682668feb16b42b247f386f6105a3f8c14f01211fb67c183488fd73cdc1b747e7840605fa337c5ff0cdd1f9611981a08fc7180c22c844a8fc316b410f81fc8fbb3e3c1a547db8e661b823ebcb3d02fd1f4e75581a28eb3099c75587588f9f3cb41d447c980420d7a3e3c96f0d0625c23e2c1d30f7d1f0e2d583e306451efe00f81ba8f770dec3dd47bd8e120dba3ddc17d06dd1ee62b985648f6b16ac19147ab856e056a3d4c14b05da03aa3d3c2e702951e9627d84e68f47006c19547a187763ada3cfc3750b451e7600b81968f37120c1b9479987fe0ea23cbcb0316020ce23cac41f0eed1e4e14182688f1f11ec3c5c45705591e1e6d780cd1ab51bae1e186ea8e9b12343a6478585d6093c19c478396562c9c19c47818cd218823bac25b05f51db675b83850ee63cdc25547658e661ca23a1c57f0e851d7e668837d178d1d6614681a28ea310041d4474f86fa2fca3a6c2910ca11d2e24183708e93140c1f9474383aa06ea3a0c28504cd1cfe0688cd08e7710cc1ae4737898a063c398c47b0cf51cb622b8ebe8cfb0e4433e4725819a368238ccda10e2f03346a647139b3e03346a5471199a2033465e470f856e055a385c3ad098a06a2383c46903511c0e6d28701819a3542255c40109551bfe6f180cd1b1112ae255836e8df708b40d246f3893a063a378c3c30ddf3adc1c287730e421bae1d586e9898a06a4373c45706991b8e23581a88dbf03346d746cb875a11ec36546dd89660ab236dc01506551b6623381a88d9b11b415646cb898a063a221ceb7070a1dcc39084428d93033c69a46c781a2367a362c3ff0bb51b0621882fa8d7b03446d046bb88560bea35cc01906551ade79b83708d6b033c6a646af819e32fa356c5ef0b211aae0678d688d53055c11746a58ad21592348c0d117d51a060e1817e8cff09c433d467d801e0cc233dc3ff06e519d60678d4a8ce70a440d2467186ea115c198465b84e20dc2326c457058d19161e185da8c8712d40ab4641867615ac2b2463180160142317cecf0751110e1a684430755) (ReplayFast.packedGroup 6 0x132c769468d82e605c4074468986fa070c1e8468787c21552329ccbf019a334a316c0cd19b518a666b8627819a330a2fcc0e51eaa03b22e7c0cf1975172614b82668b8f16b445945c38b5e21e20f8c2ff12e1049e2b9812682db05b40f845118aee203a27cc3010a2113de2ff878089e717fc2fc44eb87b6268a244c57d09110fce2be83f289d300844df44af8b561da20f7c575003220da0f6c1ef065a07b2256c01110f5125612785c287eb15b41fa44258ada2452210c2d50271101e19f874486c716bc0c2434f860a012218cc4bb0c590c5e18889ac85b30c444b341d39222074a162c4b50e690abe2b886da849b16bc10042458af21e8a106c50d062d04d619e88a2824f16b410c8195033600340fe81a704cd047e1c0834a822f1014119863c82170b244d540e38c0a1252069c4eb0a7213a205ac48d06e101b627f80aa809b34441ff8d1a8093148c09540298a820c842be80e2804b04d40128127004a04d408e8028808b2d043824029826a00940b7817102462212012c171004a225c09a816f1111009609a86f3005201141628024808b05d40b781350de6045c41a804d02e21b0c35f86931202171c2e488eb00f6016c54640298a820c84095817502de04d43798117106a0934349804d02e2091408f85c9095a1a22012c16f026a1bcc08b885f02e20ca42a48025094a12a425788f911ee1a1c329804911be189c055402582de04d4379811710be05c401282a5055e0aa446c868711a222b402488df0652152431480aa804b05d40b781350de6045c41a82d910be01342d8854f02ce05c42a98f690632034c01488e7041a02d41b1804509f213dc2798883021623dc2e38025069e1a4c1cf858500d90d8e040816f026a1bcc08b85410aa6101c20988ee816b059c37982d91ed208341b1878d02ea05bc09a8117106a01342a08171064202d402c805b023e220c2e7868d0d1108360ba816f026a1bcc08b883505b201342d881710842109444186930b96047c02c820c8de704d40b7811511b901b6126842500d91a4e0b781711156045c47e4687826a1a1c5024689826a05bc0b888808d0f05bc0b88864826b1504190868901c605bc0b881350a9e0cbc19483330d260fe424086871642132c37987828d2705bc0b88135009a16b43448b37040208b401b468b880600da344c04d02de05c409a85ad0a9e0cbc2a983330d1207fc10c8b130d162c8419e81850ed2173458c86930b0215f458a8b2d072a07ac58e837b0efd1a4e3fa804c8d171504190812b0d121a1c1d087b68d0f05bc0b88135009a0d4455b848116421a1c1ff8b1c8d0f01340ba81711092295c4f888a70d0e016402d8a5512da173c51b4689864205bc0b881350d1608b402685ad065e0ca419981730d262b2c10781ff162a086458986891642132c3c187b7131a2a6c0f4818f15ca2c740e1847b07fe219c45d80f70c791ede2a0855308191a260b78171026a01342d681ff04322c4c1078b150a820c840958481030a0fe458e85cf0f6e1a2434a868f141d1ede0ba81730a623c3475c81c103860dbc4838a9a8d270c8434583330102273c11f468b809a19662d68200892b1acc32843838b560f8c0c2409f88da06a2026c16f02e204d444c809f009a214c2a083290a920c84058849502560e0c51e8693148912562a0832113d604ac1c1c3830d0a1a1c4f444898ad219dc2cf43f38ad219dc2d043358cd6179a04fc549009a154c1f6817107e600540ba8075040605bc09a889916620cd45898853013e170424a816f02e204d4197832906660c8430286090d161a243418b370f061964504409f8f6e3c64244404d82de05c409a8899090216bc0c285af040215042a9804d162a08ec209404d8aa60ccc1de85af0402246419e85490642067411f809f009a20544a6404d833a080c19e817502e20ca41998b13045609040268b19153623fe4c3898890a72c84598817502e20ef44e883c300f60cd44e98b188d1b04ac256c4ad0d1a1a1c48144ad90a62372014c0d3095a00a2329c5410642194c07148ad8a820c8432a80e2805300a408548898242222232cc26b0cb2063a44cc541064204ac44c441586ce10542474865915a045c47f44f9822e13e4480485f82de05c40b98865022e217a44cc16f02e201242a483290162237c44c816f11ba05c408a889691bf05bc0b886930d0e220244cc16f02e21a1444c88de93a705d40b88329066608ac00a807693a32c8455b83c71661273e14f826a9397093c11549c9859609a24e2c39f086a10bc12149c3859209a24e0c37b0cb526fe11d81ba937b14040a549b98b5e0c8a316c2bd0c5a05ea3b4c3db03091bde20182330ded0db63b4836c884f0614213818884fb09f413449b7801e0b724d9c3b70e3526c616a8792935f0b5448c49ad8a5e038a4d5c23d046e0ce24d4c269056209aa491c3dd030d203e17f819b1246203a4d3c3ff0cf63b543f448e1884e23140c788e1035126960048ec0934723342908184933b15f4320499b847a02ec19c810d0095266675b805f1ecd265e104817e93230dd40e085a4931f154c2a486410aca159c1fb498d82ea05bc79a498b9e6205fa4c4c1c3039d261e58e837d1535166e54c81c315d101361978175066605cc004804b009a166c0f549858cee18d24c1c7730749260635086010f431e842e0497f82ea)) (q (ReplayFast.packedGroup 6 0x240a555c2b51ea124562ad891513852a9e14b827904cd2a961338269056622f2551c45701d517162b4847103520ab4514851f0b8a1272283c0e501d6141c0a54aa189f6148c2aa4a9f83863cca54eca9d099e13447304a9d9b86132c6e04a97952e36942658da2952f13442678e14952b0a5449a4a938b5e0cf44878564952316bc167823904010a664248298951b16bc0fe4a8b84ee1722544c4fd09cd2a1e1428577032929f653e80d2831708d40c54a85853e1604332448b84d6122c1344a8399da355c0a78daa950336a43508daa85ef0bdc0984a7f86aa139253ec4e509fa26e253dc25900d608aa53cc13103a30c24135418b83a2062a4fcc0a313f2029a32cc659045529de21c831494eb14bc0b0450d8a1a052a537c1b90abe07f20c5c21114de157c2ad818a94e70b540fd4a7184c2031a537c211046a07f2536c001050a099c535c51104d129a615680010aea0bf2533c30704aa0ce224ac1d50afe0fd424a81b8812f01dc21680970f091e0e2af8782853312c414c4a6589f612c428f855485fb0bf47b045c58b8a18e2531c3c507550bf616382fd03512986291818e927b3d8419584b11279297e292813694bb0f741954a5b8412060a3d1c1c30d021e8c0d0485786fa215a0ecc58103b127ce4fe89f2800715b400149858ad226124e8c58113a1291e2b48a4683c3005c0f044eb8b5613aa52cc00901760074027499b8012266a52bc1430261206e19e8006823f206c08f4a5587ee061a4a1c381039a250a492c4350ee9062e0ca818b032d243e010890f124922b62bf81dd1159294e7a8854302951d0e0058ec083c7078c00681988007000c0028742946f0cf42eb479f946e1e7a520cf67068e0dba4f1ce1719ca2904600479f9d723aac1b7879f0341277e1bd89df1e6e1c844f14a5186f607141234a4d8cce1692525c5ad0b5e3862524c5ad0b5e39d217dc43104be0bea3a1c57f0e85291e33b863293bf1c7c39589de948b15f409a4a439e56277a520c57f03ba13a251fc6b30d2d28e62d68a38947b0ef42ec4a3b8a5203723cfc1c10f3d28e610f83e30ba928de2f685e8946b3cac78347fb8b5a1fea4f0c26d13c218e22dfc5bf02fd28ce294812a8fcf1f9c0fd4a318d3e1a6a4f2c26d13c928be0a580e88b0f199c2c34a2d8dc228ae39980e2945319dc31c4a27845a0b0c1264a25845a3c32511c69f0c75288610b819a887b10f439e4a1f8cee197250ec4d10755286e37c808e94330ce44d58a1785a607ea4abc6051d1d135e343855509ae061a3a1c74303aa06644ab819682b718ec31982bd02b528563028d8e942718146f449f193e2159c2b68d54812308cc0484a11995615bc6544a0f840601640fe822d011528362018ee483b308d40ec49df838a277a0ecc23903b10ade15b817a94170c0c0b040ef880203bc22a4a09941215b42bb8d929413354c2b48d56940f28242b68a069413369c2b48daa940f15dc6f64a05940a15bc2b38d92935b0dec4d64a059b2215a46cb4a039b02159c6c14a019bba159c6ed49ff9e6e26b24fec5770aea367a4fdc5750ade3232369c2090da527e6296816093ef27dc2b385691be127de6f6856f1bd527d61e7820900cd27ce6d585791b91262e0e2898b1059279e4f389ba85ef0bc40ff405180960bdc02848538736214a4f8cd910ae6354a4f7cc4f0ae231624f5c3cf08b927a67a6836e93cf3b3422e47bd86fa1ef24f2c69f0b8122be1de88af06dd278e1b788b108b92786333859293bf05fc3d1882c837706fc15981ba93bb35bc2b58d92851302ec03a41e183c20a240c949db838a1ab2492c55b0ab208ec04484e9124a083a3dec7bd126d27661bd8c0493af06ec0df82b303e51cd60e6873491bf0df41b745bf91be16fa437c86f0ea9274e1be808693a30a7c04449cf853e198a4dfc48506e50c3618681608b6f0dec77d8ecd073205fc22e85b70b2126b62428370934714e42a1849692e30ce47b8854f092d25b60a180e692cf156c167826b060e080248ac2c905d607fa488c2bd02f5241e15d8903896e3d42480c41306450f461c081cd07a123f60b8817500e923e6191852109c923de14f81b891df0bac171891891cf06cc13548e18d421a6a2e0c1830b82237e1dd871c91bb33640668cc487d70b3c4a3826a829326ec1cd86a10c490316062807880fb00441f5814900f9051e0088147043601d246dc54b09391a1e1eb868691b30ba405548d1819a336245dc3c30d8922ce2688ef48533062421388da83b30ce414c81d8915b007c0de41d983b206f2455c3ff010d228e18681648a0705cc0b880e48557140c27e82aa8193094c064489984061b4a44bc30f0255222627f8082910b166432f4883831e149c20948818d621a6243dc2bf02f521e614f826690e3333c0668cba82130ffc08481a890cf0b0c1d1486586fa0d2a42fc6af1a1d214e33386228b9f173c67a484989f6140c0c24765838a0a440d187650cdd1a3622b868c906f1dfc693483589b212723c1c783030920561bd8370901f08b43f0470986961c243a547b786fa27523d1c20310e11e360678cca8f0723840c4478189760ab23bfc0cf19911da606880cf196d1d1616a82688e6b060430d85928e0b206c1a545b98dc214d440b83fb1e3218942dc81828de7033c66046db890a2702361c3c3102d1afe1bd87dc8d27) (q (ReplayFast.packedGroup 6 0x2402057c91302a50216237883c80e32a640058071025101ee01680ad015e02041368541065e0ca42a9833306422bdc042846f15e6103c4b8840102a6041402c805b00f61dbc77d890d03062ba2082cafb15ee2a3c2a0816702e215240b9885d114a11fc252810502aa0d9c26384e1114d054e57d80d115c9021657b80ad1532002c04080570a8205bc0b885530a922bc41f783c5025201c402c8887010a103c44f4129921a2ba203dc3a7098a0e7a016c02d002e140a016c8450b1601ec578883915660f3c58285ab077a2234563860b0a9e0cbc0ba83290a920ccc1908ae9005a140c0058a99015602b42ec85670f2e07cc4e286ed07d900b6422858b00f60ef4578883915660f3c58285ab0a9e1524305817302e22ba4074847910aa2b941e483cd111a2b1c3468a8f02ea059c101836313720fe4226850300162a64056802d02a60454412881d105609bc25284a3025100b6056817502de05cc046881f0dea3bec766817f005a0d2a03dc3bd15e205d40b88af7078a0f0c5598b05043e01ea2c5c88d0b162b1c346884515e205d40b785530a9220e455983ef0a060d34005875515320ee40568063117320cc08a891315c9162e4468ac70d1a2114578860b0a9e05c42a4817301d220e423c8ab30a060d3400587530eaa2a6479283b9015a162c03182030b5e07f4507822d022a023c57283f9080d2236346884515e205d40b785030002002c0528a9907f2274c579488b84063e92439c077004e23f2422c0190a0520e600885029013033c0668b26832f08640cb46ed865e0ca4199832115321e5c1c08af08d532b942468b368d4715040ba816f0aa62b5a2e6c1c30301172e3b187330cdd11f6016881e87670cf41d9898e87db073441c439f82de05c4099435b82e205cc237890484570f6c13a41cf86b606a20dcc57f0c8103e60e181a081ef03dc4e380f911a503de07d80f711c906d60668b20823707542bf81b8823310041b740299632033457840278682154c2a4894d04060ef40b78171004e00a409980d9001601c206ccae1162501c60b8817301b100a610183bd02e205cc014807101b3140c073826d08ae3e4a038c00b004d0156202837280530d042a98549129a0fb41d78ae90052033458940298b5e0362013c3ed067a0d042a98549129a080c1de8329066604641d78055045617342e58071036a009c570817502de242c3fa857f12f2073c1a481cd0eaa0ee423e402780e20ca4199822b067a0d042a7832f02de05c42a981e902361fd4013839f16a20e0456f88b9022a2232013c3410a9e05d42a981730afa00a45ac839716861acc1be8933108a009c439411b86660cbc0f48071065208ac19e82030d521fd426286ed0d46046a376c6a316d51aa61c08adf039d046e0b78171148a00a45b9883b0d66046c090888a8d470d04101817502de26240e1868107021f5c38f828d083a09ac13381f5015211f414386a888fb2afc2c58ada836b0d042a98549129a0fb408c83af00aa0ca4199822b0b9a0ef4571807180e2244c58940718d460ca4199822b067a244c55b820302ea05bc3fa807101522b2c2c586ed07720ed438e89430d022cb42bf8b1480e3080c0fa826b036a11f202ac3ed02320ebc1a085530a9225341de807100a9036620380cf16950156101817502de05c402a890b12fe07d4098847d15c62b7406c8ae088fb2c5454d88ff1625015623e80548d47244c54d447d867a001c0ce802281b320240b8817303860364351405580aa2a6448980cd153501564898055163a2b2c4c389370ea6101423e40558aa60d042a78397067a001c1018add11ce2b9c02a80cd158d2b9e0668af291cf07d44734ae1819a2ba256ecb5f126e1d6c78c8b3b03062026136850287db0d042a9854910120fb208cc02503ee0d042a98549129a080c570821f077a05bc0b8813302322b7241ec0d115f5046624083f9067a0d042a7832f02ea05bc2a983330642242c1cb81e915ce04645778aeb024a0a8441e837d16862bcc5c981c305221f5a41ec989107a2ba41488b5895df1ef45af4aeb95d61ef45a14aeb93120df45c58981171d2b860b7817102660d042a98549129a080c1de817506520ccc11585cd0b962b744858ae115cf2a6c571c0cd15312b86199832f03d2154c1a0854f072e0c8408c85a30d520fcc150892f850e099a08cc333065e07a42a983410a9e0e5c0b7817112f22b8456f81cf11722234497811916252b865a8898916d52b7e0e681cb16752b7656e84808d53153c19785530d512b762a08ad98aa6104a354c57d072e1aa2554c33d1d8125e64bc8aa906fa2e1a02ac40506fa05d40b7805495af1034052447388e611d42aa41e38ada078a56ac27704cd0c0e23b85750c71074618181d0893f0a7c24f887891ef160447b4ad3831e06a4258852709392b462c0829f0e0d2b3e28f81a88fb310142f54707837a09440df409d813a254c38380b0897b3d143ec42bb8576099a25bc4b7097a0ab2566cea5150a244625a8910959333cc1ff8cf08daf15b436b4ac5958637342678e709587132c2688dce832f15cc0cb4ac185d609a255ec25100952aee2ac855f0ba12ae617f82a0956b0bc40358ab50a8a052a55ac06b06b92ac6386823e955f26ac085827f04d129c60058ec2887310e45384a6b850a29aa556c2630352038409b4903856a) (ReplayFast.packedGroup 6 0xc4c16e8429081e14be15684d5017114460c78207840e06a2281c269135200aa27cc25312c10c461888a7489af0acc0474175803e05d20b1c2c702c606b2263c4b30159130e17f80f08983148c2704025804a1d02251c4710559097e12f859d128111fe16084c31ea111f601d84c088f3130c160815688e7124c0c7445b85c60c04047444f8c12226a20ec60909963b921f6c209078e17bc2df43cd920e039a1e4c00103020d2c1368aa2876723342b884af016608aa1d8c42907390e9e30382710e9508162368204873f0c9c18d823f03f50e560e28c0b06f630321c7cbff13b22ff2105c4b90db907260e181c904150dae3f7818286cf03446d4435d803211bc131435b8fb61d1416a813f04f207fc183802a8673053c3e5433585aa093401589ae86671494295818e865f14bc188812a85ef0b3417b4329842608d40fd43218bde0cd4298431588da098a094c01702510bf63048a1284c7098c156429986d60ab2012c02514d509be0128a6c84c7009417e4229804a2aba113c0251279088e0128472844300945334207804a0a62102c02514d107c6012878283b3009455041b5804a2992001c0250005062601284d682fb009450c4175804a07620b9c0250d0d042e012810a82e30094110416f804a07c20b3c0250445054e01289aa82a300944cd4129804a1442091c025044d0486012838e81fb009449040f3804a2522078c025122d036601284f8818f00942e3402b804a00aa05cc025045102ce01288c2815f009422740ad804a1552047c0250671023622c8ed08117031c1ae88d680ef15e437e402592260092032c00f1551016e13889be80b30ffc3f4405187b616ac2e8402d8c022382012c05b06b6244c01240298016206a012c02d019a0092013c00d0dad00960148025077a00b42a7816f0aa615240b98b1d00b20fdc0138b2d072a11741bd87531d720dc407f80f510c1009e032802507c616ac03b833302e60624045898d004e007c0ee800b00a1009e0148065004a16ac0138333064202ca045c029163a0194012898701161aa42be83b2811700a401283bd02fa0dc203bc0250aa6152402c83f7004a01941d783b1005a0cf42b3811315a62022032c5490aa600941f7805980b200a2031c471050e18ea02dc8090059009603280250052244c02c8ab6804b15042a4805b1226139c012802900ae0ca40b9807700ca2c841e2806304c6141c00086a280ef00b403b83c5036901de01681b50a821524273802500ee2b2c268808a80ef015c016832902e60334031807704c602b4283800b1535022e016816f02e623ac078887480b7244c045805b02ea05bc485405b811600b4066805a80f7002c554405b963a2c544dc83f900f61cac02d808c80c315f4332405b805a05d40b7817102e603f4079805b00c102360ba816f034a068c11680a3003a2a6c0e1890d01b101ee79b807b06e5022e2a08ad913710216104898080f700b40ba816f02e205cc07f80f510c6016e40f805b10b500a6489802880ef00b40ba816f02e620cc078882080e309b47c5876e80cb03340164063805a05bc0b9806111aa03c44364061805a05bc0b980fd01e6218a016c02d161205c40b9891315ca034457d828708e203a202cc01102ea05c4439402d82ea05c40168ab3002201dc47e802700c500b60948061158e00b413680570c160ca44898ae501a22bec1ad8af100e2222c2a98549066601ec04280590156048409183a300c902161fc8af315e20cfc2a98549077a0fdc2d583af0f762b4c5808567022501ee0ba816f131a02a40528a99045a008454f8aec80b30ca42a98549066602ac02c83cf00cb2c142d585d90486159c18a405982de05c4032888700b222fa038caf115ca015c2a0816f02e2154c2a48af707de0f140388887023a139c475407195ee0f14572854102e2152408a812309ce2282032c17502de05c4042406180c2018e578835b015d0186032806107f201c403d89130b5e26e457283bd004e07f41a6822d0ea61d5479283b901160454031407b8682015c0ba816f02e2154c2a48af707de0f1445c882880cb05c40b9845700ca2bec22c890515e1019622b806107f201c4016817502de05c40b9835b01ce2bc400b800b08b62ba454c891315ca019403d808590520454419407b878a0f3c57b87b516090196578805704da2a3c0ba816702e2154c2a48173077a009c1f783f7011a16ac1028207123207f4131822d00ca1bd40458151022a207441382a5017101960ba816f02e63be477d8ecd00c606041a4811508f90186486891302a601c4574802d04da060c38f841d00ca01ec572808515e20f3c5828061011d054e572807b15d201c41018209011e2c12082c5670fe9023e2d6802d08ae09b430583290a9207f411680ab0c02286c38e87550fa20604068862315f611bc578834d06960ef42c685d90ace2c0203dc071005a09b403d88f50002002c030891315ca2ba413680d115f60ab40468209160a16b40fe81ff045a098c04786f51df606040e0859b12fa2bb2046c17502de05c441781151045018657482030306244c38d871f15ca3c9420e808d022a018203dc17102e6005c073407182e205cc0568a990016039c03d80ad1532002c040807104060cf419983210b5e2ac40fe407180f602b404085410aa602bc2378af100e20ef41e78b050b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c31b8a10939307144b088c3138f1d9c16949c5819a31b24e1c56f137f033c62c49b393f632c42b88c8e93572f042b78bc28a6f3afc1e185369347063c4cdc57d00910b0614382c093331234491498f88f6248a4c6c27f1391262e1358aad04d126260668c6a930f329c2b38ca892ff0b0c3da497d8012206a4b0cf2b1e3217a2383c2cb13ee033450242cb8ab6259c165465780421c1a31bc5770ade15a414380b7094625840b4826704d2147c25b82e9093a195c31b497b8eb61baa4bcc01507ce0b724bbc55911491cee15c845a80df01bc39d497580662aaa4b9c2b30572099a4b8c55b0abe076c33c86630a52169424bc4b3092d24262b7863b0bb2115c484425d863e097215dc2b5057515262a4866c903b2074133496188de11c42bd495f859e2a9c047495d880a0562260c3ff02b10c5e18b813102721404260495b884e06141ef80ac9297102c056461983ca023a12ec25d13f1185e30b861912e618744bd46198c3618644ba461792be257430b895a8b3f08cc4cc41519e32290a0a3c1510176051a17dc94b02550a9e2d282fb0b3d04be2d78481054e04bc10743cd879a03b23d5c4d5015918d62ae88ec89c709fc4e1430b87863afc1a4845706ea138a024c6770fda198c1858048897718d431d84bb0f55228630088b2898721e414f88a08493070c38e41d9897207620cdc4fd0492139a0ccc19904d1044600b856d05061e4c08882670986066a4a7c6770ad215f41f985a5086a0e5a4a6c1cd03012526315891082a308dc0a84045895201124a1c29f1599095e12b8fa2800f005c00342c188ee0b02486c2d114f1207615c890c879300441e4428b894a2072094c28b025101462b8805086070a1c1814941802a297213ec2c904f924f62b48a2889870acc26142e985d2254a46cc4ff11b11efe2bf87be82a300740a849238c0a28b2490c6770ad218cc1778a288a53198c294865e848b08d44044141867605020cbc01b032e09120dac8b903692476332865f134622e429584b50159245e2d788508d030824340425384a6232411f4913860200aa486c2571ebd242e27e851f01592416129808e920303346f444e3948e138c24446b78d6e224a457c879053e1604450487584ce063c15688af0cca15f418c45038a3e12742a184e685970b5409f850303fd05160a282cb02610f361e682ac84f709ec140808e82d30a1c13484a308e202dc074816910ea14043d348ff819e355247ec605147d23d61ed8571045612e416348eb8ae20f6c46684eb11c9239e4dd85ef1e7d23961ac86b90852088a2cdc37b0b352386047817103bf077c0c940d98ae60d4406c87e08b9309ec2e448d786fe1fac44948d585aa1ed2469c01d017627e2461c75b1e321d4c75585e98346097e3fc8180832f16b40cb825f129d169e26e89228793050c03a4347868e0d8218ac48d0522045a186c4050fca08cc393805f0bd1040e3728efb1d9a00c408183c8814f1a3c2f540a5814a0c3405342a98aea0c52083c2090b4d0116154845f008a041a1cac1cd072909861308a76917f0c2404748b98a7a152c24b458b8b161dc245ac3d3015921b643687929163071438e48af84d60d3c33048a78c1226ea452c26711431c1c135489f840e0d7244dc4d90a7a14e420381870b560fda446c4d90a7a14e4288818f0b56149c52a488b8cc6197c1828a328e0f1c1c0df897708b5221e2b5835c90eb113409680e8907f17fc41f84f290e700642bc886d850606660cc82668c7311fc31c48638ab218e239cc385080a1ce2430c879053e09ac1a78acc85a70dec16988148a5b102419140a18a5a028445141cf8aea11b40d681cf1ec1217625b817290b70cfc3a1484b9e2e0f742ad8322908b136c239483d8a920c8a41cc401083902662168098800f0a0c3c9800704ce15740cc483390420a0c13482670bf2062c45e482f850e21e2415c1d714dd20a628f84e690471014520479d8c121814751430f8c02182473441ab90460c3c2ac81ab0f390c3e411830f104204ac51980df0a760a7c4e783f50e8205ea1a3c34706e5209e06680d11ad920960688d7490470c3c41081f50056099414f80de90430a5456a433584f20cd240fcaa7003e21e42c0829f15a209ac22d81be85cf0b9c096850c903b0a9407d8106901316b445a47ef897e055a001c56d00063d620ccc2ff0336066415980f08fdb15f450f47d186761b3a3dac2690f6a09aa3e5c7e1147223cc3e1447d83520ab426a849101590b062ba8639067600640f780eb058211f40034099813203223dac2b1049a24644a3802a8f530dfc2e3479787fe1eea3a7c37d17e917f62fe837b0e9d17f62fe8dd08f071cd45f4474b879e205a38ecb3d030117061e782090b811bbe1e286ee8dfb063c15684c508ae3b4a37ac133123a04da376c6a307091b76200819e8daf0e040e681810d5326cc2c946a39e6e1c841b882d388f61e2c1a542cd83fe07f416982cd0b191a361e1884a8d0f0ffc1e187ba8b8f0ffc20b45b7879e16da2dfca5b186516de10487ec8b3b3cdc390836f11620d222cdc53113ce3ae4457454980021522103c4df040e063a2c6c235011d162e75c867a83230dec0c8845c8aab1ea407342078ab6137c103455386f606444f5454f870207342db875d06e115260a180968a8308cc4c5440f82d228ba189c5210002) (ReplayFast.packedGroup 6 0x29761ae8d9e947f28fc52ac6c91b49290e0c7843f055928fe5218d9d147e18044178daa948736841bf81cb148611ec1238a41851a099c1438a409487128c520c6011b5528fe3028dac947315d41ae4a33816a34d2382c1a306f61c12517c08f03ae0a82026c04d080a100c73944c78a3e131a23fc47f01d522261ff85da8db3149c46d46659e52068a2ccc37f1e422252286c5991291020e04188890db10ade32e82b70cc90bd617a850c945b02644dc48f38bb223cc121447d88fa13640d44305860a04aa514c42b119923ce2b388f2817315d423686cd017206b2179c019108611bc05c82dc80a315c42d58051095e0bcc2ea44b985ba0b1c21484b8929710244a545d18baa1744179c2f300d9218e26a86d8886726e405983628163218c058863282c302a40e8816086230c4405440c988660322507c5ef141d0bbe3508d2681630bbc0584a1f803203b2299c00f0a65089e000822692e7005440d40f181e21ed2079c0ad109211f2078c97305920b3c07880f294372a440474a1989fe18ca508c57502b613fc04f4a0f912a22d6403898687cb3a4470b820919410f661ec88b4871706b4214832284eb0f941c5800f04e9282e1de844e92f7003c131458b8b161e6248ec77712f51fae1c284050fd50b6616c891c93ef121407749ef89be07c24f2c0cf1a7121be1e7886f069127660668db48f5713643d543df87be0f5405649c3819a2fe24dfc0cd1ad926ce06780d11a7126b66b689ab819a370a4c4c0cd1b1d261e0e585908cb30c1c17f831f063619640fd4965927a279452348538abe197442989ba91c7120c22a487d8bfe1e72297c2cb09c912e62ad892d081a12e429781a88973212425c80ac805708dc11e802b08b607fa199c333141502f60478153017908460e286050bd1077e006821103bd02f600e80bd13f118664b986189067071436a480b85360a543efc2350f8b0b2404743218c0a1acc190470984e202d22fdc5fb002e20ca2fdc5590f8a0a0c3c981f50bf5040e081870918951ee6081855d0ab2156c3dc87df1895172e2e588148fbf040c2ae85590ab61ee4384c0cd0596317a327cf191e56071412f803c8c630e6477d8381039a1cd44b245e9937614d477d8f2b0bd1186e302853489670a34491436d8e42224a169c2911245040e07b8103130e26fc2b38a18820703dc169836d0966040c50d89ef090a186c14f8cb30ae2324230dc97704ce007c1368a0f0c1b25341e8c0430c21040e259836d01ee0b4c4e1837b07a232ac65a829f18b625dc4d6801f0eba2f0c0e6810287a30db407b82d30c3632b414f897704ce007c1368bbf07a2253436b8efb0c1a26ea30dc58508b2033c62e829f12ee099c00f826d10f912ce1b680f705a6326464e8c950ade15c414f8c9b190e25dc1338459003e09b41e88bba86db03dc50880f70c3603dc16989c306f60db431884b318a918c622c8708896717fc334837b019e123405a81770ec62efc399801f11c6193a1b6ccab019e316a07bc2d301ee0db44e187df0e0e32c464d8cb506f6316c24686a30322275438f87ad077a115c15681a90a3e127425b84b3101607040e689ab003e18c2405c18102fe164413682030bda09a446c82428fbf03dc3ef8c5d019a0b2c63847df93ee159c1b687df18ae31441bd86a310151f7e06687df059631923efc0cd13ee159c1b682d3091a0b2c635837b0cd21a8c0bb87df176e19bc00f88e3851a25da1b6c0f705a626cc4f789d90ae2324464385671916123433481771772007c4bb828d0a3905de0e6837f11c6184207bc36d01ee32642b88c8681ef0b4c1b688af0042007c43c826d1366182c4f7817701ee32345e0856b195e07344a6837f0e363ae41da87cd06e200c407d8a1e81ef09b414f85670ae20d144a18c8b17720b640e6894d06fe1c6c75c83b506e200c423d80f686db0b4c40f836c90c303d4018436d85a60a7c43c849f04d60db421f847310c121f662b83d11769218616989c3053e09ac2ac89670256222c4a182bd0b32023c11a88f6887f11341a78a8486db0b4c457802110c20ab421f847b193231645e08c4506fa03341b68c6d0802081c651486193860d04169817708ae06a421f857b053e22bc24f88ad04d600041e6812d137910fe16985670352270c43042d385a6313406682cb18c10b4e4c4887d05a610fc64c4a11992a20260678c50887f10fc01e450585922024047443f8ade141464d42d3931221f401e872b1e6e1c8421f82d3087e262443e803d0e521ccc3958f3702ee26cc50f85711422313a50fc60b0b0a15742bd80191e8e11bc156847b0c220dcc1b8866f17820dd465989b70922242c1e98ca308023b04622443f931221f421f861b8c36286e64485711951186e06789ee887f00f439183991df61cac3908f2b038a270c1bd8a5103020d2c2c9861b195610fc29a487d90fa26264c489f692c325843b349898ace315c1658567131128660678c5690fb21f463e8c830ade32142b88c7b06f60b2c63080d11902284e30086ec938b16741c2487d851a07144e289c310fa284c38d87f7030121f664d826704da21f40c04a139d5606841db8eb906f60dbc2f08590938b27bc50982cb0ae22712509c9ef142303341658c62941f2f042b88bb8940b0a343eb49fb91860d2a4fbcc5913b303341658c6c939f115c4ea49c38c16)) (q (ReplayFast.packedGroup 6 0x1a841de864d0c490a16439879283b3070c29a86d51e320a343fb894c82b700ac100412782160b3c282411f939a1a02088c01906060a1c23b847e808709b4784400d801a033c69e401b83461fe42e6400d80863764088800d004a377c00d818f0f26048c2b988a91bb904466ec801b055a115c0c78bef024e0fd41e8828d1b6604446ed811f06d9049e00d8dd9031e010c6f08111024e377c2ff8dcd17de376c1bf87091a79049e2bb82850e8209a425d812705d1044608880428247005c43640438246368c00d8dcd1bb20ab40c7845707a236cc1fa828d0086376c0e2846f0e0a3702021cdd900360ab41b681230086377c0ad826d04d20b0c00d8dd9031e13141d1857d0b0a376419f8a010fea37720adcdd900360ab4091857d0086377c0ad8457031e10fc1ba839303b20d2c32e87570cce0fec3008622887f010c6ef86011bb2006c09183f5051a368c156818f07a236cc0218ddf0e3a07042be858508ae0cfc2dc8a010aca169432a885287eb063c135834f10e9010e6ec812300360ab40c783d11b66115c6d18dcd0d9a37044d1804282b73764091801b055a063c1e88da302b62fba1e8c29f087e09aa0adcdd900360ab422b8dcd1b660db40e188650d121d4c13687588247056c00d8dd9055a048c1b6c46f1b81048e6f08dd900360ab422b8dcd0246376c1bd836c824737841e88bef1b9a22b4146812287a30f446e08dd90036210a1e8cdcd1bb2006c156845706fa0db64ea848d1a79056e0ad8db2848f099c55c826882b737845328dcd0247266469e40439bb607141bd89fa8037048c00d829f0085048e1238ddf02b6048c6ed4247928a006c23d8dcd1b46091c6ed836d07ea18341e843f584da21e21e8c81f17dd0db61238ddb06da377c091c47b024614746f0436d86da37041238ddb1b46006c23d8dcd1bb20cfc236857507a21b3c5f743d182ee161c306436d88f6091c6ed8dcd06f637644ea84571425091e00d8043053e056e6e68043003615fc6ec815b03ba1f446e08247058a0db431a85a486db11ec1ba820b13aa127422b8ace848f17146ec415b9bb237840218bef1206091c6ef875508f6056a123c1691bb1048e146804384ce0a0c021411b8236244c1fa40439bb2099c136801b08f637346d180431b8226446ed860d17de007c4bb835c824308142ba846d024622bc0dc81208087368c133826d003611ec6e680431bbe091c6ed860d17de007c4578de10cd2192a123cda30086377c1358267003611ec6e6857f0cae3354300873883331404273415b9b9a17fc13885568087099c136801b08f637340218ddb0c1a2fbc00f8977115e37346ed837b1bb23784090845706da0d2a090c1a90bce056a021cdd9003611ec6e6857f115a2fbc1be80431bc2124c33b8a4680871adc6e6401b87a2010c6ed8db308f637640908da3003637040b8c57906b9006e6e6801b09e63784545837b048e0704141879309ea06640c982ff0ae605c46ee855318cd04866ec847b1b66010c6ed83d109e637842488dcd038a294401e82471b821c8c1ba837f1df62fbc2378f47024226dc6ee890b132e25e463344f39bb237343948da3003600946ef85cb0cde37043ea85790736098c0cc845704da13ca00dc00d00362fbc6e083810e291ca66ec8dcd038a294401e82471b821ca41bf873317de19bc00782a91bbd0f4614682670506373423d8db30086376c1468dd904ce20546e0897b1bb21d946f0849300860a346d9826708f6376c6e688151b82368c0e283d11222291a454c2c311511d9623d80431bb60a346d98dcd04ce20546e08da3038a0f446ef87651a790f466ec826704da37342ba846d04c6003c0c083d117dd205613688150eba3bec78482831b45010e0218dc11323221c6ec40438222010a0f1ceb91d560dc44c881a2808711ec6d981e30086368c6e6885717de045c66a885b1bb1010e1468dcd1b66368c133826d00862fbc6ef800b0c0237346d9804317de376419f87391d823352533c33f0209010e2ab80430b99078e0f1857d1bc211ec4918de114cb0a4469e49fd86e6178c0d2446988d229920f1c9fd1b4611ec2b48dd9067e15946e68285004a1d040f1826900360a345f78dc106fa091c0e081f7150d29961c980ac93fb37644fe8de109ff124c23884fe948f09ac182865e89ff291c27f81a893fb37644fe8dc108da18fc509c503035127f66ec8dcd08f627f45f785c5850e002c2e249fd90ae27ce146892e92f715641ae411f823e1d1a4a2c0170049208e0e285e88eab221c6e0470d8c0217a233ec1c30bd118ee2ba846d013e1b3431d85e78a3e13fe27f84e68b770e04507455d86f60eec6d58601070a1c842ae83531b4915761bd83bb142636aa1ddc3bb0c16281c2dd8a3f17ce27f46d0837b0ade36a42ae8c5f001226943868ccd1b3a08cc41145bb93fa19f46d18da10c16281c1bd855b13890eee2b78da913fa0f3c3058a070ab636844f587530eaa1c8433583bb070a17bc4a285bb040607f411686830bcd1a361bd868c8cfb19f43058a070ade36a44fe83c30f76368233ec3ff1b41191620186448c43072c42043e788f612141568da48337367c33e800f08f61884248849312f627cc2b881a910263cdc1b88375136e242c1f383d9033518866cf82631b5a18146d38d9f08f615d44f98571150219a431087f90a39) (ReplayFast.packedGroup 6 0x2ec0ff81fd03ca1cec5528074877f0a341c9c88b04d5078e0f38043072600341df83fd078611740f184970c022fdc1e1833f0dfa11ec00585f11d82337224bc1c3118624da0f1c6770ad213dc024847b0926078c1468a4688bb0cfc35b8677089613dc1048eab0092124c523828d1e0e068c0e185d487fb0efc3008df109fe01221dfc00d0de20eee19f8dd3070a19f43778f371dbe2fd463689a519b610043658454872736a46d0800d07860eec3008dab092e01220f3c0430c7e00340f383fd1b4a2c945948de31b9e0efc34f856f06f607142d688c308ba05441de83c50f5e31a42c8821f0725140e77d8f08891307142ed43fd80860cfc3fa83fd067e1fd43fd85b10eaa00342f48531038a3ae46e8867b0e0a11ec14683f487fb36842ae8da683cf299c6e7850307fe1a7c1fe86770b5a299c2b3837506fa12242d28bf10bda07040f3830d19ae049c0ff835104d209ac32c80ae87fb021c22b828712790efe0e289e70d7e270436a87f3077e0f0408084a107fa10523aac6b713921804383472d934a3362394c26d10d6142235bc6011ba90126024818e8d3f18046f3467186f6171a337c9bb1df616d4334c1c51e121fe436a4655819e351230fc6670c3d176e1bd83ff12c20dba29bc7971b41140e2b383ff0a62176c07b880f18d113de3a987b30615112e1e1896508ae14dc7c9869f04da261207bc66b0f3d010e07b844b0c46010a225c50b1b6903de07b80430c4619521abc09f0a061b3207bc0f709ee00341ab844b0c363cac76584f31a75112e0e285b486af03dc30384f7008600341ab84cb0dc21dec3248bed0032112a324ca0b00b9112e30384830d6e19c422543578c0e070c30d847f1e320604136828d0c0e1b843bd84cb04ca0b0c36886490896115c22783bd06ad195e0678bd48c6b181c33e439183de0e4408840f789ee010c31a80f70c4711bc3118f46839f070452641ad88da073c36681ad0a3e2a2231ac00d0c0a221c33744f78d92010c6d286571b4e18143428dab0cd21b841fd8709150213dc30f826d08ae099c156828d0c691c2619d88308d0b11b4366809f142220a232bcda5110e010a32ac5b91bd116ce0d4825f855a0236262847b1db1010e0068043011a372c2798dbe811b010c6e58daf0c0a00346cf8dbf011a37140e2861b0daa3c6412f408d811a370a1d2c4c11a71023619f8dcb0c0a14c475c81051b8e1cdc30283851dbe1b8439785310cd61acc1ff88fd0bca16cc1d24043801a010c21d82fd011a36b46eb81471bde270422086be828f10ec17e864f028e37ca327c4cb090d051e21d82fd1b7a19f45fc84cb070a3b7c5318c710dc21cbc2988eab0ace16b41a887e1043e2324161822d0d36068434f81c10ba6051c32a45058cfa2fe2046c0430a16193c021843b05fa003404686850c363cac6e881c51d9634ea046c00d00fb132c21d82fd0dc21a141c28edf14c61cbc4538ecd00fa14146e9856900fe0a1c36182c308ae288c34d407d98ca132c2b385ad0cae087c1a88dd500fa0b2404680ab14791a16370877b0996120c1d3844b0686113a32bc5ad18ca01fc143821f058628c44844651890619fa327c6c9008700340218dad1b7a37a46eb864f139237ba327cde90bff299c2bb8df28b97193c48e45298c0237d2021c0430c0a172c6db85311d7214a22e5c0430b9636d22f3c33f134a1bbc63045cb94ce36e42ff800c80870034021828d0b96369417e847f17e20e1476f89bb1d9a14c43e6861b1e56373c0d181c10bce37941e187510692335c1ba8a5918d2176c77a820906d21e8434286508bcf069411687e1111231a22e5c00d0bce195c384828d0c0a14c44dd83851d563b3476f86eb0b951c260068605051a1c162988eab0b620cfc37787f50f721bec3f046578c0a00342f38a67070a3b7c4dd8ecd0a623ae419f800d0dde1c1438486570e2b31b46a189a5091a115466d47098dd6374a382c28d08fe00345fa86578d86115c326c1a90c47140c15645e78c0a14c475c864d1b4e16266d0837b14650eee1c28edf13763b345338656808716240218da501ef378c0e2861b1e56188a021c00d0776010c30283851dbe14d478c833f04ce09b43778f090b9a31ac6e88deb17e626941e1875119b1010e00686050a6a3c642988eab0b620cfc3fa86ef01ee1f8411680430349147601e8bf28777369c30289bb070a3b3476f83bb0cae00321ddc33f04ce09b43fa83bb1b56179c28e878f107d162600685890d130bf4337cdcf0a623ae432ec4c11a7d19562fa823e8b13181432a800d14ce0e1476f89bb1d9a14d478c85311d72099c13685cd0cba1bac6e985891a85197637785311d720cfc2ea84c10cb9198e21c80528cbb32dc62489a517a9195632a8da48caf1bac6d44655801a193653385ff1b5114a66d8837b0a5118d623d851c8c473b2c69f40438522010c6a045ff8c0a1bc22f3c2911a6917566698bed134a31922e5c03d1bd516e60678d468b17033c69d4587819e350a2bbc3c30f32162c3b7847b1d9a1cb41564529816a34da282cdd31baa116436144f38906181c33f44bb838a230c22e449788f6162a021c04304cd11fe0e186d4844f160432f86630a52225c0df88b9092e089a21fca2b0ec50f464ff8384873314d44dd87dd1e320e6422b89e103010e4e2f685d486db09ec13443039302))) (q (q (ReplayFast.packedGroup 6 0x8ec14d825d13f2275c01f8047017602fc19587491ec1118e311810283af040c0eb82fd06ae0fb6302852883af075c00683ed08aa107466f8d471bd211762428738883b14c475c83ff083a19ea22ac58b1b9d10760ac84831a7d0fb6443810283b7055c38782bd04cd075e02184e9011208ec0ed81d707d90ff604782c9158207ea1f6c29b011e0b2413480af03f50ede33b822686b3106479b837f039a218430841f38aea11dc0f7835906ea211a081c1f313ca040a0f9c3b70206010c0f9829f0986099c135896f003e0e4c13682cf0cce0af43ef808f11ee07040eb81810bfa1aa42da43bb898600144b143b782060edc21d800d05fa19442dc40c78b5a008411d80890fc224ac32c80c6876f162c08143a5899628321a9c40308390cc641d89bb05863bec3f341f38d92040e021800d020607cc6e183311bc6373c338882f0d3d0cc60068dcf053e27444568cd717e20df408c8eb9072614c433b869e83e7040c02181f31b3e0cc46e2829f10f222bc1fa826d1b7e007c23d860d17d507ce0818331067e010c006829f10f222bc1fa826b04da007c010847b0bfa07cc1c98667057a24443ef87fb11ee07041a981810e363ae41db83710b2637421a9cda91b4e36843468ccc83e70c7418f830103e623da198c1030086097e14f849f04d60e4c1678679011e1f7c0eb88f68207097c0818de905fa378c1c28f371b86373c1bd80b51a7d040e12f81031b9637bc6eb837b1bae003432684571155040e00683310206097c006864d08ae0eec30286c30d7e374a081c00d02060cc21a5c3a51b7d040e006804304be0d4c2d8833f0c9a115c30287fb0fea1bbc3ee834b02061dac2fe43bb867e35046e8848d13aa181444985fd0dde3cdc63584550e590d4e6cf8da70c0a0e1479b85888697007c2fe85310a6a0e1435187dd076e3c646e88dd50e6a2fb212fc00d04be1a246f4425f801a097c6e583319b7e18142988eb907490b7e14688a484bf003412f85ff1bad097e0068a670c0a0cfc326845704be224c36186ef0fba3cdc38a874e84bf18143618dd282233cdc32e40499b4236b43028d3504e21302021c0490a16010a016c2c30059010e0888049008636d412f8dbb0c0236c46da833b001a00647a381991d8213147918cce84eb15c41ae425f808604444438330822301246ce825f0a1636bc0068db504ea36ec3008db106f614c475c81190222333a13ac33f1b5e00346d887fb0d0e36e212fc0490a16097a131c3ff0839097e0248db71b5e36d45338db91b6215dc00641e787fe067a0f1cf370e6d0766237825f1e8d04461bd853113761afc2f383b71df61e0a041c36f010e1d8422b87730e15012604181e30092010c08881d9001e0cec38485b504ea1b220ecc2c100910446021808303c6012400686c904c6044430485311d56076428e84cb051a2a9c13581e71271076630481d884c704441dd4199803211bc7a382ad079a124c0cc419b840a14ca041c1e30092010c0cd83530106378c6f381c50d3e1c2437086d51bca1cbc14686a1154e09ac49c82c31101020e0f1804300920cec041800f05be098c13acec104e90c3643f849884eb071413a85ef06961adc18683e78c0233721a5c5310daa0edc146858f0cce0e4a13acdf119b618044204263801e15c413a826308ce118c056849308e60ade29182b685bf37b46e886010a623ae42378f47055a11ec249837109ce0dd446289b68107003402481e303da0eec384808307ce07142f7834b17da2fdc1ff86a112760b7c4a8434b838a076435b837f06950f9e6f88bf50c0207621ddcded17e60e46300867c86a70cec00685750aca0cc46f187091bca04446e781c50bde0fb4186845d18d10d2e1ff88e90d590cc62ba82a9013e1b3400781ad092612441ce854509cd066e6d28da71a6a368451c8dab0c0214c475c834108de0ab41f3819b0c222f9a0f1c1e300921824364800d0cfa192432b42a787fe016a0f1c0490ad600341c888871b9e1a7c6f3853113760e1475c839b1dbe1c246f286a107fe0dbc24c837518d20054198832b08ae187c153404983c6012436486090cdd079e16186b10da1078e02489e50092010c364800d06960d4c265860903ce116434981e31ba50d4e4538ecd0f620c2c2c3434b801a0d2c26586090b16078c32a434b8ace19dc304858b070a17a479b81c10b4a0dd43ee844106e1079e304864f1be1078e1c287210efa0d4c77283690fc501260f180431b3e01246df8dc5038a00346e1833f0bd218046e487fb1b8e07142f783ff07da0c346318cd1134a2fac1bf88e913b501266e18d9f14ce371c0068dbf03ce18046e4867700920ffc23d8493092219ec52387610ece0a3414e87731e56068c0d28f07093207041168cd118c6234c4a741e7801a19f475b838517d61dcc79b833f07fe19ec24c847b18c6063c4d284c51e4633420f1c00d03ce078c1a58da51bc637941e184bb1b9d0d2e0f181e707fa0d2c00685770b9637421a5cdeb038a00341dd8dd30c020dec6f888c30696115c156847b13e629421fec00d1b520f0c29b8da683c700340f3804303c636946e78de507fa1a7c2b4844b09ee080c1048c6907860ffc07b87bd045a08cc5f881fd08bb3b1466b43fd87860e144dd87211dbe1ec449b83490ea20c2c5f8837519ae379c4c08203041231a40058ec514b2) (ReplayFast.packedGroup 6 0x16ec2f7822d0bc624c4499826106211b6e47886fd0bde292a361cdfb1bf21b0c3448dfd0c121c140a08dff1bf21b6c6fb47059bfa1c14670840500b63522382cdfd1bfe00745fd8d4906fe0f4236dc6db1a911bf63dd8087077a115c296847c8def0344088444b9b1208242254443878a110a378c0cf1abd1ba61e3844e8dcf133c41d46d18e86339230fc0cd1ac1142e6a7850b1abd145e410861e839f18143fe416f82de0db205fc5351e560a4476581cf0a2d029605f80a48027004c510469d8d661a72365c3c511651b261ad86c88c3f0a6c30f46c9819a0032361cd49019a367235fcdf30d6f0e8c6fa40dd9476298406e46a989be1442353c7b505720b0c262883a8d4703346af469f84da1d12349c55f06b51a2e0668d4e8d13081c4f781348d0f16ac2b246858fde168233dc14f09a21bda33cc6050c0234ca338c5ad06b519be3008e6e8cbf085c283409188060242230c74508c229ca326c2910c990c660df807f125e05a416883188cbb06fc05b8063131a254a32bc0cd1ab11956317819d0bb5193e0e2870c8c9b181442c46358c0a1842318c47108a5131e28b84c70da918be066807c814f100c3bb87c1014e0eb230fc18b04fa023a308c6011b3518360668d648bff03346dc45e78c02181472a45db85aa176c24581d114ad176e4d885d585aa1f6c32c848a804b004c01245cb878a28720dfc637037d097e2bf825e835b15d40d64433856628ba195c433065502c62ac80b080a30f6c028425d8592257a128c25104b9171e2d6815a8b73182434f43bb8b020eea1c5c3d3071508e611c87de8b6b16ac4ad40978002025a2d2c6091429167e2be8a668b2b18fc43e42b98b5e144212bc2b904ad06d622681b480c718dc03141c985e229ea0e3c1c70391164e41d8d668b2313443028a0c8b1f136c2c4c2d50e8a1f6c07085878b5204c22aecc51134a2f7207bc3ff01ed14de231892507e5024e52b8093079114ce0678bda888f14c47728eb9088e0dca294c0cf1ad5148e0678d7289873aac77d87a28037006c79b87210986155a00dc1c3003514760668d788a1719f45ef450586763c6a242c483090a35c207bc0f70a6113fe471860704e106be31e80ff035d06c62be81b0898f199c3ff4339880608cc19c87e4898711ec3c58864897f0df4041c3ff0105127e0668cc0892f11ec3b782ad1d9a1b9a244c3c30be211ec37e4477819a35da233c0cd1ae506c633b87ed0362197a231c57d12351156109808e8873101411980f6885f03346bf441d851a09b438e43b7819a354a1c6c56b071a25021ccc3f70a72104a1c0cd8d024a363a00dc71f0e56006a1b0c4050b3d013e0278439045d0d2e12981fc86330ad415042e98022206a059c01507ba21440c2856b01660caa14cc00f0765089e0668be083f303346ba411183f20444131800c84230ffc77241f98b160446006807d008e00fc6d281f9042236d42c08de90222224a108cde30ab212246e1821105821a7a108c4891b860e143d485c71dbe2fc41ba800f06560ef43cc41f980fa373a090c1211bad06f603e8a548207011c03e85b51bc501f601f807d0b02156408181bd0c0206fc6dd41bd807e15641ae803f020606f42ac8601037e37220dec1bd03f2040c01f800d091215640df86b683f3040c01f85590c0206fc6d5410380fa003401f8581037a07e441181e71b6101f600681bd008e01f41088dd70c020ffc6fa86850206372a108c60500f9040e1bd808280fb003403e81e71bad01f610881bd044e00fc2ac800d0a623ae403e835d069501f64dd855900fa36c414c8381039a18c408142998dde31942b0877917d9084601f81bd044e07142ac85e9042218040df8df48423089c10881bc844f36b430281f9801a06f401f85591b4219c452e41bd808e00fc2ac800d037a18040df8dec837b079c6e8417582a214d20a3c6e914c504862c08db082070e646ea407d86f60e1435f83ff1e6e115c14c4049905a140c3914047807e15fc2be8047009236f46d8800d09e636d2024c03f0afa011c006857f02060bf40248de9028e372c3248504809315f4081804905fa1072024c57d1bae373c03e81751b7d011e01f857d0afe00340238dbd1b6206f44494047809200fc0fc800d0afa048402382e9001a15f40fc8121008e067c00640478ac2375c35b867d17da003c7608cd30466011a0fcc00d0afa15640fc8227037e0ba66fa82658c02079a021c3ff0085089e00681f9033f0ffc302819e837f018c05b807f037e0ba20fcc57d0ac2375c6df86050dde3adc33e85d500be100c0ebc23306c1056e093815b04d1012601f857d009200320dfc063016e128c3538828837b3cdc2608d36811b02dc04684a282eb192431a8bec8243156423681ad013e1b341c485951432131a081cdad1b4a13cc6d040438c5e115c2d9403f8086040c01f81d7024204ae19d829f058e007c4bb81bf037a258c113823902ea07e4465826510f6250c29d812a858f0a7c261826704d60e4c00082bd06320b3c3ef88f701fa156c7b082c7085e12fc1ce41218086040c01f81d7053e21e41fa812112220e4a0fbc97112de09ac16781f70fbe20ac4af41d78086097c01f40c78ad60eda023c68b19a500fe0eb810300860034231803f008e375c6a38de919be132c4fb404785fa107422a403f804213a4063890f0112)) (q (ReplayFast.packedGroup 6 0x4fc49589f90812096403480cb152a023a0afc37d138905162d7821f07c61f84129892681ef0d8c24084270731037e0d281b104821c9a063ca7d090100a625c8145005238541ff8d5101be339c0638dfd046619ec08887db051a06ba063c0df006a0cec36780f70b020a7c1638709018e1f6c1358e211c462a5c43340f79aa238541ff8e250936123435989a7149e044416a831681bf354470a841b07fe037c6fe814f1c4a141460187db06b60a342d68e2102be03dc70f85ef073903de1ff818908f631dc00a835b0b5a38843a2826d0abe1f6c14682cb16922d340d984c51336388c30086e107460fec36a80f7060608c416b81c683670b54253418986b616b43ed828d06e618f43328f37045a07040e5881314e6387c29b8e2282bf0ffc24c83c71dbe1f3c409837503de388a0a7c48d052210fc0ac40df80420502014c145074206cc0c48ce701be00a46fe856b062a291471240df8b5e0cec54886cf01be160432082c681bf339c20285af1c4a126c06f848d0d660d1c116824d027e057c6d2814f11f506260d983a1028a06240148dfd0ad629147128261891a0b4a0c4c5af152608ec3e4890f0afe04fc0b18188836735440a2c0cf028a0fa20cdc57d087105160678144831316bc107823b00420b5413041458b5e0e8419d81450312016c2b58112831305142d7833b0d9e0b1c2b58962828b23ac06881b31ab20e840cd85af090634d46a4813f135e05040c483d1139632e404d814489f304fc4e589ae836716bc69a8a91027e050419a81b31f110e761bf839c89d715f42d143e984c6353a157c01507d20abc10f87e109f201e2028c8cd09d601445148412864f16bc18d8327047e24aa2cdc3ff080a33922ccc6050aaf123439c454d86fa1bb21a3c48d068d0b7e01089d11c3a1814246855713821d8c70b873305bd061e1a68373077a0fe40c3452789be06a40c784b1093a149c44d452b88f6273a16fc0e30afe0b7a272c27b04cd12e633a8e04895f0cf46aa89f10d0d06d613888de826706d424e852b026510de443805a88371c0408844178df23c943b0877109550e3620588e4871311bc4da42418d621e420c4c56b06760f7444e838d128209042a483890312102c2d343d38cee222a1e8c40504660d1a0ebc40503ad0b1e2c082c6876f10143cd424180320cf41ee81430a9209043c28851086e156c35c43b386fe1faa05cc3db10c602e21a8c36106a10ec61d882dc870712dc2328279081d058e1ed84af09d613942a185451092058a1b3c6b51c190d863e183e30fc20e0c10f834591b223ca188c9b90aaa12dc1ec42998f5607ee232847c817302e446640dd86f603744e0405b8d8600a40cd8e0b00b60344006405b9c2e016c701837b0c120f446a7405b9c2e0cec30481fb1802003c760805b19c907ee1bf81cb109a292c512813e80b7101402d8d4e833700a446a854d11aa00a435e86c311aa00a40cd86090b5e166c363419b833601940fd4261849a233c16789f883f70a640fd84050ed107ee30488ff06c2016c65c419b8c12066c1bf81cb109a09841fc81fa84c323341b341fb86fe105a0cdc0d117cd00a6361802906220cfc1a28e0b1c2e066c67282611c060dec16a835b0fb6292c14685ef073a30044d28c7513d621bc3a982031d561bec0fd439d916a1d1a130c50518020dfc0e5835b0fb6292c14686ad100e1d1a0cdc40504661664600839d1c36066c1308e02873b18041c5c20510b10d1601486890623235470a426186f6106c102c28d0fb500a6014868b001900a60148718817b0b3c05e41ed87ba005423784b9109502962368575071611f2014c7030d8608140a08205014a00a418841a18b061592014c0290342033465c83b717ad06865f38ccd147e1882052c0a5062103763c787dc814b0cf405281a10e8616ac28884d509b208ac10581ed01b908ae2d5894b07be0c8a0d0c33d0e860682052c33d04c208ac2bd8205034225f444687b505720bec09a82c9059e13542c180bd052e21d40da849108fa252c052422b867a08ac130c74303da0d1406ecd4b01ba2f5a115c205034225f40668d9f1b520dec62f85ef0aa621bc24682031b5a2a3448c85c9021506860f68345019a06845f3420580020984102822b07660e746d38ce91c5210141198813031a1fc46a9439d87a632e46ab839d1aa90f4e1e985c30c020d840668da88b8703346d543d399da0f4c675439d8c020d82115c261003a08ac102839d1c52389c1e9c6010dc21a8439787b510ee0ae21cec01d045608141ce8c09180e18042f786e113761a8439787b111ce16f41de82030b8508ae00088cd11ea0ec4115439d86fe0f4c06681cb040a00046ab8601109a0e741158d5487a7072c0008a3f109a0e741158da8873b007410583b1073a14f41e9843702c214b41168a0f1495098613085e1062116ee00085ba8bc3178438945bb8f6a0ae412e80c3042613642dd45e186f61784666840504661fcc520841a8bc30dec0668cb90b5e1014119859b083627a4300828d125e2a0a2ddc05310ba01e21dbc40504661662130c01d03da0984188c3b71b4d098600e834503422f9c0668bd683431c4c06ec1cb06fe0c4406e893303960dfc2dd82610bc6292c0d0859d0e5516ee0e585990bbe23c2188c1cb06fe1b6c1308a4b0b3a1cac3d688950bc2261a130c3f90396) (q (ReplayFast.packedGroup 6 0xc542068c54802b0b2c00a82d512ae1f6c4d484010536041c61b8ea1073a18046568ea3065205ba083c1f30b29005629a83850aae107c79b8edf186e3a847478107095600546564331822203342d283851dbe01646bf42f1855e01042d7834705e204ac19886288257267409542f18b5e0b544d7813f139623bc17b82f11f12297c2d443318b5e06e419881bb05f90cc61c28f3705b236246c78be1080a235a16cc0cd12ba37a2157c7d1055d05de68d8177179d0abe15781f7853e04ac0fb899c855f010415782d906621e3406788391b0d0cc602082af05b20cc4303856b070a3b7c1d38375019e1ae41de879919810cc602082af05b2033c303832189fe0e1479b83fc85b315fc2b58134855f01040678609055e2f946ca83b319950abe2418739074e2f141bf8cc48257160409540418082217a128c0cf197907362928164808f03346e74041855e00d40e6857f04a239c418882cd1d020a7c6ba82d90fb6011c0698ac500810b36302861b006e3b9478c822d08c22b12128c251055f07342d781b9087d09161a98d72839b07342c0812b087d073612281cd1cae0d4c72c425186a6148a0e6c245039a39ec7388e810c0a1acc2018531141a00dc3358ac5045a179409f85ef0b5a39f20e6c2450c121f440e683a51cf1073630482450a6a3c641a98e73184209440e68551055e080c190822d066229cc56242519ce6308464981cd0aa225340688997040609b40888a491f120a541664245887e09141288e80848b0cf412286050a6a3c643678347192a39ec6118051039a265c73e4245867a182436780cf0a6a3c6412289af1aee2f741018550848b034469d416381a22fb2028c5af152201440b1824505aa0db2245c22d08db080c539443f8d56396221bc0d10b15106e3ad89c6881b00543b6440997a2057c68144078cee18cc490809c87fb0edc6c3427184e20ff214cc2990a210f6e200837d0a7d0e261ed838887fb101446f43fb8ab60d721f4c33f0cd90f4620087e887772f3c5e284c117a50e7624c8795020d0e6623883cc871f12444a742af9cea0abc72b43519926082473a43478b5e0f741a3885503610d1e19e83dd122e1b3c2a485af067a0f7448b86cf12e6061404b852104490c7e19e8f5886371f2c2b780ca862f0f1472d4315820e107c29a4313844e2fc2169c57f05a50c462018d0e86071b4c48e42df819a35ea16bc18f0a5606a2169c33f0d490b1e2f685a284b307e46e74251819e35f211dcea1117639aa107c3ff0931076602c8c28837703342d241b7819e35ac2798d70805300a4706415d82ba1382044c23b00420764044855f0afe083c0fe892b059e27e412c808f052a24d440e81b68113076411d8021011213a40dd829b04a20ff213dc0d1007d099605d80090095058e2b88162847b03346eb41e9819a0bf20f1c6051d3907463028c36839718043ce417d8d0a168a071c6051959036e16a82690fb626a414e80da81bf0a3442c40db850209ec0a9821314e502be1618818811b0f8c493408385aa1f6c3a28aad14ae136c2d4406b8c0a0842034c02900d20e84035807d019a02340f1406b805201a403587db0e8a020c2d940a989b6161a041c58f155901ae03483ff0742072c014833f00d601f402c87711d7203346a588df0e862f5a035c1cb07420ffc06f806b00521d1419f85b301b6020c25f81e70086180463c89a51811020e01487db053a0d6c2d682d513521d140e582c7050209ec0a984bf010629cc1ba838f015e0964029406b805207641ad85ad0abe0b544d482cb067e122c2ea831b063e074411e890d134a07a40be842100d6136c054840d0d7610a436c85a3055a115c043837d071d037e01487450fb6072c0468aad1c121314300821080d301a402d82d301c6166c6728dfb0466353c13280cd0afa044416587db08720a3429880df0c02386a169c06900b6072c04080e31c060994014859f05a6197470d42d3867e18042a686d118010b1e140815314e602bc29b42659a9e37ec1308e1c81c701a402d858500520ae43da84df098a0b0c071857d0b3e291413282c7019a12ba163c3a3019a2822132cda90746281a071c06900521ed416182b9098a137c07186a70cad038e69a8dad1b3a12341488819097a038a129c6010a99090614f87da83df0e4c315894280d3072c034802903de33941208e1d053e353c3ed862e848318142ab8d4e83df00a42d782b90f6a137c26282c3069e07bc118c58104be0a7c43c8a85040b0eec4a4839283df07bc41d865683df20ec6d64069810227440348e1d1c0618146a7848d05be27044f141d984760d6c3ed874514e6157c14d80af09d1072e0ec8029086e072c01481ef06ba0b2c0d8862283df097c40f82c68397072c0ecc1d90051078e1328d568397072c21b8028839700a419f80190bad071e24381b383c60e12058c5af016102e62ce8892814b0f5c296409f813e16bc052409f8172027a0d8c01908de05044318f470626136448b8310825f02e402840cb8b5a0d4204fc575013d02c626f8407084e220a04fc46d013e1b34431813509b2127425a80b0805300a4065812f1c2a3544066811105aa0d6c03f85ad1c46388430088ba835f08140884189819a0442097c0cb1aa2033446a8da48197032c06783e88197034406788d51a6901a62d78a91004228dc11d812f151a) (ReplayFast.packedGroup 6 0x3404685889307fe3cdc0ac8cbc809f181468b4047802a007c023804f00fa32fc6658cc107fe073a027c6a71995011e00a862f003e010400a8047019a02e46684041808209d400a4041808202bc027801f002a32fc6658cc70c0a0ffc75b87730fd2126403e80831875013e00f8cc08083005413a804f00820052027c04f074218bc00a404f803e005402780af1a42347424686b30c0a248c75b828d1e8a09ac3ed82c306ae1a643508d1e815f005444f81b10029013e68680478d4e345a00fc01f048203840238015003e1a240f780551d7214c409981b6803f005400f819108f60a7c135887904da16040238393057a08e4097401f802a011c07080af02de101419f819f08f60ab40c78457098a1e94043850f0a760dd41bc837706f60df40df81db003e10ec0f38ed10c0a0f045868b0f0829007e5ef8d81003e1de40ee800b009d06de3028d86833f015475c81bf0c6a14c20b7c015008e038405786231ae2067c6b540af81c2011c00a80af08f6063c26282ad08ae10140b7808706f60df43da82c3107636540db8be482df038400a80af08f6063c26282ad0f6a0b0c41d846f1ae102be00a804701c202bc02a875d1e6e3b34202833f02de224c4768be482df0ae426c886503961ef2057c0e1008e005402a87611e6e3d140b782b90f6a35c426280ae82df00541c28893013e1842070c01501c221e4457829f103e0004135816f0322241c066807d024204b422680e683230a7c521826a82df05bc070412f91ee07040c0871b1d720152070c047002a0384097819103de1d1413687db053604cc16a84050e720dcc300875d03723a5a0f7c47b03c70ab42c7818e83230624097c0150d1203840238015032211ec1568457025e1ed40668405010e0dec1be8def036e2fe20c8c015008e038409782b90b5e136406684050e7218046fa82d31bde0dec0c8808703970ef422b89b9055a236c209412f81c200540e580cd1b9604bc6f941cb802a1ed416182b9098a03346e5809f0d6d04ce3ed813301dd06e677d836d030608d423641b78f7e202c45640fd8d261c22070c599008f03f402380e1036e100c00a83a100fa1fa43b78efb1afa21e440f825f04da2f744a68d7681c303f407080470742005431787db06b61d1414f85ad04da3a141818083193904ce262818f123e1082070c01501c203f40998d68836f09046be4133839635f207ec0150152011c1d080150b2201f2070c047002a038407e87db06b60a7c1fd8e5e81c3005409980a985aa1f6c3a2828d01c202a409b40e181c2263c1564133802a011c07ec3a10c5d011e00a80471ae61a9c15c87b50b5e0d3c1188d7c808f011c09980fd1cf221e42c0829f103e0e4c1368c210cce1b5c12f8e7281fb04cc07e8014824306dc0d440fd833a0ae43da84df019a04846eb8879053e03f2099c0150d4e18144dd8efb019a01f41ad87450b5a09b40c1808306a104ae26f8527031e06a425881430265011e023812b1ae6005415c87b50b5e0d3c6b48d7d150a06e443c8581053e0812095c0471ae61a9c00a4047802a011c0958e571cf2072e43c8581053e0e4c237888706ba2524156412b825600520dbc87908e6038437a412b819a1ed415c834f09be16bc0ce8dbf0242375c0dc813510f20a7c0f74047802a1a9c72b80cd00fa01061fd835a802b011c00a8cc3002a011c0208d19036e04ac694829f019a1f6c66b412b891a181433f4015802a06dc023804103960a7c6bf812b09a20844300882f1b19072e023801503e6363a00ac041008e00540db81f303ee033408882410ce20b541a08ea104760f6c34681cb03c630dc3ed874513520a043df829b0b1907de747829f0fb606220f9c1b7002a010402381f31afe100431f85a5006e2224322822d18aa1f846c541f38b3206de02381b71d0235d414f80cd0fb6373a0dbc047008206dc18882cc836f011c0208e70808f011c13181b6808f011c02086f2836f011c3574165850e1d12023c04704c6011c00a804102ca207c0678bdf0c1209c20b2c04702ca01046c3860908b9059606780470c0e18fc020832082571f6c0884047819e0914020c041008e00542d78d0f02de330c694848d06821814491840913820a344568d22814318046c640478142011c020816f1b1d0286050804700820054202863f0b4a00dc2d7815f0fe608b45f087bf1b1102860208d75008f0104023859911aa05bc4804047808216bc1ad80468083010400a80a10c12033c19e85af02be23b45e240b98b5e0cf41a08cdf017223b43af40a182de005402080d101420bf409540a18b5e2a4409f80a1046a13740b282f7011e0a5419a8f88825716bc19e8739090623b40af8bf8814316bc09f842101421202020c16f008103f61c982bd152216bc07e4041819e35f406785af06b61ed469d82c30dcd005602080150256340c0f9829f1ada1f6c4d5412b8256005414f87db136504ae0208015036e0054020812b1a0605bc0f9ce6b0c0a1ce42468d6c82570054128812b02df0a7c2c08a910b5e0e4c133826b057a03f611c80fd11ed04ae00a80410c12121439c40158fa20052083c601186901466bf84d11e4500561578041002a16b41ad85ad00a204ac19840518ae216b418f8050802b0abc02082f1002a34640fb8d2911263cdc2608cc2802b07dc19882cb002a16946c58be11afe))))) (q (q (q (ReplayFast.packedGroup 6 0x1814694418f871e268a0c3c7211e6e137c0c781a908f6115c0c340e38c12038a05bc07f050e018c23880b705ce03b20dfc2870c6206fa083c609020d088e07f8068842f18243028e6a8423180465842058a5239820fbc03d1a0907ce2be83d283df1d0c60c41e38576023a0f0c0cf0ab9077e0678be483bb08ac26a85b483b7181433741d98c02181474341cf867e11c4143863702d21d0c31c41cb93720d8c26a894a83730f1c18b41b7928e135a0cdc57304ee066c28441b185aa07fa0d7c2d50fb626a445f41a785aa04da0cfc13308e5052630081488337095422d41998ba60f5445b41938b5e0646300815e82ef0a7409c41758c022f8a09cc2d104d503fe3c9828304ce0bfc07f89b103be04e43e240c587ae03120b7c6bb0d8226e200fc10f0a86007a07fc017050605644d8826904ce0b2428382b501fd05660098217122a156c2b68193119207f413382b311c2069a07fc0ff0a0d04e600b8325021a197c0f041338a76147c15b412d847a35f207fca530bf103be1a58078802b00540b8801508de006419d81a906ba0ab4165851f01de3b041e6850109ce1ed40f687a681df005423781a9055a147c23d835d059615ac2b88559098a28e400c8041008e188c273807d154e12440cc850109fa05ec50f80e705ba09b401d837507d203bc2338477038a04b408f80fe825b060438f8edf07560f1c28e411f8c02326a07fc9bb0a0605da077c3710ec21d9c75c87731e5614c408f80ff01de0eac69583c71885047e1df803c81ff180474940fd87b214b204bc49d0555005614282c1002a03f42d7808586b616e43048065819a028200ac2c101fa16bc042809701fe03f4475833b010a00542d7811f00ca1d0c096411f992a39f408f812f8e86308a032c0ff01fa021400a85af0a6214d43e6816f00ca2f844ce8c370d661d32096c175032102ce39c810110b1021607e808501fe00542d788d502ea1bfa042c01901fa15ac19583bd0b5e02cc07f88eb002a06744ce8327025a14c475c866b010a3a046ba864d1a1d021604282d903ae363a042cd271a4a021462040ff858203fa04bc3dd122e0614032835f012e20f4205822481ff03f44758015003206740978065064e04cc096813901a203fa09cc5af133a034409c83851e6e033c6a383b7196d04e66698d3b0c9a375a099c5af07ba245c0c2832b0a42104c2a2852e825f006407e881b11d6005409981af0272056409780190b5e0d8c4dc852d0336102c29782230a860ec209cc019103616bc1ee8917030a04e404b840b033d06be07e88eb0266006440d8015033a0c9c0d7812d025e00641b189b906561484297854308ea0ec20d7c5af07ba245c0c2832b012e14840cfc5010a5d04ce00c80fd103623ac00a856b026604e40ac819b025f0ef4097419b86c626e42058a7e82b316bc09f812d01360bda09cc3dd071a245a099c5af0ad6067419380b306560ef4096812f81a219f45fb8bf5010a2eda096c5af09f103fe2d780cf0a6a05446a040fd858203f407f8609027103fe07e801500320cec07f8d7f0a623aac33e8c291d823464119864d105a3a3c744857d0ad6056207fc0ff00320cec76080cf1982210429881c51d7236042b58d7303360ff207fc0cf033a142a07ec01500320cec0cf8609014203f4760812b01fe045e3008e7e81ff100c11980ff0b720ce43f881c5082e15ac09740ff85961f6c20b828d012203fc08b40fd820e070c0d7812b0c0206c416582d501fa04cc0968e9f041232aa0d8c0cd0b7106be0e1823306722a7c34f85b8833f00540d781b7067600647608eb7137614c43b9839b1d7206c41ff805906de04441ba82cb05aa1a4c3b68f611a4e115c13487f504da067c31241b1862206c41d481c5077a017473d41b7802a06bc19d81b71d6e26ec33e87731df6308c0ec8bf105960b54349813304d21fd45df826d0b7d06de0ce8023028106be19d8019036e3b0400a8eb70c9214c43b98eab019e132c1d68cbf198a01640d7803c836f005433e80cf04c62f720d8c8411a1d067e1778d2483233a64618811f194d05de7418f03192d05be78c8f2b0f4505761ad827a82b310e473841398c023a32099c019094e295c1aa815c825f180474d412d940a09aa095c6011a4d04862c1813481c30c941c140b98b560d82057c01d04c902a6008896c811337f4026c08900010106020804c805b0ae43da84c5005901060548041005102a603486b4808301a40208d4d06ba0b2c3924047913e06c2020c06900821a2438c404180d2382c7008d4d0082383c32e8e110c021912020c5ad06b61c9200fc4650aa9000600080471a9a007c02380010e4a000402080a91c2501360348ce28083011c14f858100820004706826b0322124c553882f04be0c1449c4047800201a2020c43b003f000400ac06906cd000600a8041053e09ac4578001103e064400f8121089a04b41e6401f8082160414f801504d6222c43c8191057a08e447b850d0382007c333847b04da060438f8edf026a01f402380cd00b232fa023c81f1a1a097c0bb4041803e005402380410152332a020c015003e0104023812b067e02bc05c804d1a420b543ed82cb0d26078c1ff87f508f6247c1b98d3102721d841e184c51305013624688930c0a3cdc2a689c102b20eec02684b3115902e600a801f008e02a468b40af99fe) (ReplayFast.packedGroup 6 0xddc1bc8e3f004e0524136834d079609a416183a30d3214541b284110d46134a013c0471c5a38d419f8457009e0df41a18c0f1302080c0138dfb041231fc3368d5f019a003405480330791013e300804b808e38b43768e34808f0d742ad8298800b00144d24035826e0734098400780ba38f2002c035000a001a01fc0691bf100d6002803d0096013c01a80bb008e27e4015c5630056042c1344035867a158401f8035019a0cfc4124035867a0cfc0698561007e033419f833d01a2330c6bf840109a200d4408404f809609ac4b78267000a158c00482cf011e030c109807503fa035455e404b84f20cb419e8561007a00fc19f80050012099c1348297056a0acc027804b0082034c0358051099e201440081791005014619f833d019a330c2d280511ae901ae10f80e480bb0f0c724404f809e0ad415980ae809f0bfc00488bd011e0b941444047800a0c1c18480a280870a5c047403d8ac60d6a012c3070271003e30482248007003c2e74001867e00f4001857d0002010c3fd823c800300f400180010b3e331c3168001000600f42cf86011a26235444380831a3a341c4448c44800300f4443803d0006009400081d502350096007804701fe09a4133804105860a3430086a1004a26ec75b85310daa1ec47a28eab02f21a6403581a4800701dc1d0803d0006027c07f810500fa02e40278043114213441de83a300ba0b0c0238268820b02e401e8003013e003c02780430e8a005402340b980ee0e840278679007a03fc2988eb9067e02e4082869300fa033403b804f0cf2079c65f40b99a2634c42608cc680ef000c01e809f001e013c0218077028a19e475b8f45005a1ed405c8140828b34846868261198101de01e888700ee050401e80ff067e05140828693093e01f20a2c03d009e000c045c567067e16ac2b287b50572022c46c85f307aa2aea0a0cd310d4e347203bc03d0006027c03b800e813f074c0004077809e19e42988eab0086067407f80470082099c14686d5034a013c021804704d20b0c33c8eb71e8a26ec3d880250d4205e434c806b8bbe16f2027c0030b8a00f2001c003009e003a001c03d00022084035857f03aa000c2b6817d013e10941058435072e125403b829b02ce1dd204fc6430f02055a027c04f0cf2027c07f80410cfa2f3204fc04f0cf203fc020867d17a61a9c0f38bce809f03fc020803d0ad2013c33e8eb7070a2f345e9877300be1acc04f8bcb0bd21bb40e083750d4e00f45e68bcf00b20ffc03e85e50d260b1a04fcbcd013e05145e7404f81fe010402781410386006c0b886051a1505c6366809f08f605c4136871d03020a3438d87db1d7217740d641718e8a18ea0a0c60517a500f60a0800f002a00f20a0c001050a00f601e800f000213d401e800f0a2e0002035c0010a2e1d0201ec03d0ca603fc0208d11038a01aa01ec0ff008200f468281c500d61c4401ec0ff0082272466288d102ca050414681ab0a623aac1c281b3038e344401e8187010605c20e3c0ff106601020d9c0ff03ee01020d5c601008500f607f80410a623aac01e88dc82e303fc02089bb1df619a46828c430dde346a0a0c0ff0082010c30089bb1df61f6c33488dc82130fa405b406b81fe01043ed841d0e89010e03580430002005467d406b8efe349c0b880439a2a20dc6848cc901fe000467d804304c234ca021ccc900d608c434480831a3e010c623406b800233ec02083850e423b7c4e48d2d0b3e34bc06686eb19ba1a2468f404784da009600786010d42204c0a485351d6e3cdc22b8f2b1e8a06a415684c508f60e8c34b82c304d60a3401289fd19fd00960a48457055a06a426283a3058609ac48f828d0d42180475b8f450d2e11ec29a8f2b10263cdc07f80410b8200b44fe8c3f1a1a295c1e188a100f9003e012800f0d4e33f2012ccf319e2003c67e8605036633cc678800f00d633f2007c00f004600940a08cee804b00940238cf8804b04240078bc919e206ac67b802508f6128a012c5530a9e30f40128040835716c40848cf1001e2f2419f81250ad2101c2d784571592274a084ccf1001e2f241298cfa801f04240078cef10e2011c67c8cf10d1233cc11e8cfb0c02071a084c00f19de011c67c8cf119ee0dec65d82d7098a3b8c67980cd0d12333a023c5ad06b621c2007c00f055233ec3008cf106ba15ac023846f021233ca08dc821115e0a7c43c88f704de09ac0d5811b1285048e2fd8122855f35740678e36855735740668db0853b033c71e42998d92357a13ec9f30fad062e026818b04fa208450d41c982a2106a0cdc0151ad506560ca8a870335022e288808b052a1eaa072c1c901c90a56078820b096e014a140c01518290996005835b02b60c94132412784f6049c10e8153049909ee546810b1231099613c826484ef38e41048c7c84e303345ec4113867e044a132c10d0a0d097e186868084ab033c5ec42458c0a2622120c61f1b6908f62388569080d04ce23e81fb08d604cc0564185830a108c191417387ae07ec0b981338f5611ca07ec8f90309011e2d7835d1e8e011c14c85590266152c07e41459e6e1cc436640998fc20f8c3e18927028a02ec04c423b84ba01fa11cc0ff0ded045e30481168257182409542358c6a03341f640b7925e02dc0b484a30016240a118c3e7019a1804664417582ea03343008bf6844b)) (q (ReplayFast.packedGroup 6 0xc01c801104c6009a001c003058200ea001c0030032010a001c047007e007c0258e2f0c0200e40088027000e027c0014007808e00fc00f804b1c5e18042828c111ac200fc00f8007011200e40088027070a3cdc1ac8e4701361304726404b8682010e01f803a800f0044013803f003e00e400380470c021b1201fc0470c0600e40088027088e00e400880ba8077007c0524039855e007e00f803901b231f201cc039050a004401380570072007c6fc803b1c7209dc1e3835d1e8e138c16584c5137a0eac0388ef6807709d401cc011004e007c715803918fa35740668db113620d6c3a28df90b5a09b41818e388073007c06c40238ea2125c2f8401f803e011c0088032803f180405c8011814600440a0801f0b5e008c26f88550086109c1fb85430071008e0c580a30022050401185af016e011c085805d019a01ac6ae40238022007c05181410b5e216c07b84c50046062c00587b501da0b0c02383a30bfe358a01cc133012e02b2011c85b01610046051803902d200e40c5801f0146004401f80950046216c02885af008e00ec23280e701d60bb402581fd11920a5407089048097062c023803b01462ad414a403b81461b84397807907d6062c051801f047e093416182b9005a131441d8e528073028c01f804b00460fa40f685af021e00ec01c804f08f201cc03cc213018a1eac15c40738316007c0b7822f0b0615ec09a404f8a2220d4251403f8146062c025802310b616bc28881730266032c26c832705f626e42148213026e16bc28881b7007e07ac12b816b057e1134330403f822615f4442402381460fa40c58023014601cc1b184d5003e062c027821b0406012c00885af039614b401f813300f214d404ac0ed0bcd01e623280511e32060c13684b7081d01ce0c580a3009e080c00881ed003e16bc1de807302e60e6402385e7130238c471c815f1825013e008805107d216bc0fe88c9012a01e41f0804f0045025604a80c91459032e0088173026626e42168078814705140c580a2808714e429e84dd109d007e0a2818b0146007c0c58099016d007e074801f0316051c02386010b5e00fc28d826d01e6044c09a80cb042a08743da82cf0086099a079c01f01e6062c09040f381d2062c02386010292051c01f851b0dc21cbc07989b909020ef426288170c3a25fc34d40f38b5e007c09e815710aa061407981ca82af0ebc15c413d87aa17cc2e8842681d3007c0c58047029218042d7820303fa07fc18080e5077a0f5440b845701d204d415681a913de242c46c85d30bea08fc079c0e102b503a6101801f019604d2072c16706c5032e2d781ff03e2059c46c8198803f062c02381490c020e143908147019616bc2b3820701e6055c0728543096e0564262801f08ca0ab409e817101d2080c0ff816705860ef41a485fd019a164a074c51b04da03a420782f5043a185a0b8c18b007d059e4dc85af03fa0d140ff415988ca06a20abc4d9125a1202072c0f30ace062c0238601029214d478c8389028e16d40ee83df09aa1eac0208327137210ac216842901560fe41218203042a05fc0e0818b008e1314300849d055a115c3ee815701ca014a0abc18b072a00dc72740f38ace15640c585af0a22067c26a815701e608ac19380ab07be26e42158243042a09743da41578a9607ea0a4c18b071216bc3548786828f16bc10c81ff03fa15cc0788194828b062c3da82d50a25050e1e287770eb6051a0a0c01910c63d1c1fd846f113e13642aa84b707b20bcc191401f8016007a070c54301c104a60948318818b0024062413981fe06f2094c07f125e04a402641378b760fa2098c5ad036100de01b8a271075046e07f8e0c81db11c40318287041a03b2085cd5b11aa1b7a082c66309d503964b381e28097005c025406d85c201b40d440d980a20aaa061c5d90ba610c449440bb87fe009a05cc1e7004d02be2cf840681530bac171839e8027181434e4007804e0ef40038e2f0af213240cb84571c920f1c6408013015209b40a48046800f009c1e2800701b23202054c3bd08a1029671b8e2f014a011c03f82d50481029630080a3004e0e1476f88891902014402c8db48147358406688d51b69027e1c28edf07a21db41658db481370e1476f857d01362914013809f1c5e1c247248059041e36d40288c80813f03346da80511112320204dc2cb13b101f62d785ad07e10146028814305aa069c03e8a570a4a0934174809b1145024e44c853481070e84028807d82860b540d38a570a4a138427d84fd08a612b413f8213035d01460a1890d067e19b4028808280ef1164301881680eb29cc16582210b4501ae13880b70326011a02ecdb103222fa2028c98d0e8a0b5413c84550125013e27182b90b5e02943d580e1011e084c13d40479c7618346dd82cb008e38cc1ae84f11c95011e0238027009e392c30482a71ac9013e3068dbb0d260b2c0238027067e1fd42bb8e50808f13c40238e4a80970a0c0ac40478b5e1aa43068dba804f1bc471e80471c5a38d40198d5f00960a7406e80271c7d012e3008e42804f011c71680331c8638d41c2854d1e6e303c6af86ed06ea0334006885b131a000c0138e410ace25747228aa70afa05dc04786190bea168a023c6f1008e38f2019c1bf016d009e300804b008e38b430086e10e5e0e1439086a11c6a10ec5b28b6306f6) (ReplayFast.packedGroup 6 0x122c2cb402383ce004200eca390045002e00883a100b6002c00e812903b5007600883a100660072011c18f0ad2268c057846309261244234401d8016016c001801900220e8407f833f0c0239742d980cd02221d143ed884504da3c5414685890492007460e400b8006006400883a101fe067419f80330016008c0008743019a0444041835b05aa1d143ed85db023e16b44d4826d051a08a418188b1005a3a0a011c00b00220e8407f818900220e84019800301061f6c08f828d146a050a005c011074200cc001801901fe0cfc4e4801b004e00d40058ec10002008c0668038806b180461c40278006006400d8027154e138c00883a100660cfc2cf80230002054c3a18175005b15f455384e300220e8401980190006067416587450fb605dc539826d011e080c19b825b0b4616841ba82c50f160daa011c011074200cc07f848900460f14066821101060442013c0110742000c07f8654803f3cac0534019800603fc00883a100d200540198e011c2218041c28edf003231cc2e58a630272131416a898a803303fc03480110742020c38b8110802303fc0248069003e000c01a80150022138c04e80630dc21cbc2988eab1d7216bc3da82c30a2213141ad8049067e0064025802d008e02d43398291091a0dd411684c7151a009c3ba4047819a1afa016c4e3013a018c3da82c30b5e1444262883b1b3600b46cc4019803e00d42d7851109b21ed418280490032000420285311d72000c1b9847b01be21d2008c0350f6a000c0ce8099016e0044099825d07aa08540724011803e012401a85af0a2213142988eab1d72017421d804701ba0044001819d006a026405b80350b5e0d6c0018049067e013c3a180010116015478381011b29013e4e18be4808f00d42d7801f0006005428884c50f6a0b0c0ce8099016e017429a833f02a220ec60f8e6d0e86022a013c5f702dd007e01a85af009e144403687b511b2012401d84d909aa1a2400182fb002a097400c8333000201cc0a5801f0c0201d40668d6f18b601c4202806f02261c1c10483cf004e011a03ac601003e000c01a806d002a013c3da825d00e6006400085af0a22136417d88d90d1201246e48c6f080a01c403781130e0e08241e78047075e1f1a023c96b0d0625a2013c3af004d007e3008203000600d40368015009e1ed412e807300ea16142d781130e0e1a2400c8001008e07d428884d905f62364024801f18de08cc20283cf00f20ebc4c986831329007e1018003006a01b400a804f0f6a097403980750b0a16bc089870700921a2400c8001008e07d428884d50076052c19984d905f623640668c5b079e08cc202801f075e01e64cf86831341011e300804713b901d6027803500320004001806d0d121504037c06f019a18046c940738426032a036c0350b5e013c19f81250076018c05b831b0139013e02780350b5e0d6c11a404f806a16bc0b484b7009d00d602480ff00d2000c039806d011201e40368035009203fc19f808d00b6398c300853100163b04000818900ea000a046c0030c9e00d2044c015182d01e6036819b000501b603980030092272403c853100da02243358eb9011a2f7c002800100aa21640eb847b051a0fd46c3408d800603fc0398049139201e4298806d011201440c440898092000c07f833f19422ef40058ec118a60004066811100eb0b2c349843880db012400180790dda0dd42f481c10a6a3c6427189c900e600d407f8057000e022413682790306080c03683e51b060334088869300ea1f6a036c0790a6a3c6403980030092272401a8007011209b40c182030066138c036805701fe16b41ad8111019a0d046c08a030e52030c2ec85f30dc60fba044c05701fe1d1408880cd1b06360413482cf0e8a099c2718003033a167c5ef800b0a0e043415040798c0200d2039c0350722000a02dc015000500d60198003009200d474989c9002a399201ac0030066016c3a287db04da0a341248c2f06b616b474a874504da1f6c16a82cb000603fc0ce833f002a138c02887431cca329432c85db006a16dc30c80d506ea041202dc03301fe04440668d848093012400180ff1c1600540198e571cee180402d835b00a229240038c9280b7012407f8072809316bc28887b5059201240b4892f00c602dc08484b712ea02344a9404980b616bc1ad804905be3752024c0030f6a0b0c2d78511098a0d6c03c800101122a9c099854b0466000c2d7851109aa1ed416480ab01e202542c281c5009205ec786860f0c26255204ac7b5058616bc28884c506b6025406683a31ba2167c6e940959aee167c1d18d78811320ec09640798f6a0b0c2d78511098a000c19f87430032180433e883b184d00662d7851109b20d6c3da825d003204ca02dc7b5058616bc28884c5000603fc0ce804100b6073c41d8e111c260e8c2cf8e0e80bb0174001407388ce0442038c1c9000501be3008dec80d718245f8405d9376130c298404b81fe06742bd81a0808f03346e440438b5e000c0ce834b00de25644dc403f8826031a00cc54b05721354060801880770b243da40398ce20442013c8c1022a223a00fc8c7022a224200cc23712960582008c5af000618141c2859d1d6e3d1401b88fd07f20da44dc89230c960ef41478387102d001e4dd8efb04120f3c3a581830c3a1e82001c0070246000a003c04d0007))) (q (q (ReplayFast.packedGroup 6 0xc07f800700f60104008803b0b5e277c00688d500320e142ce83750046151c01040238f6a0b3c001807b0b5e0cf40ce8125050e24bc021824708660434029402180021bfa00cc00111aa182430286ff000223542d7833d024a07a4000860b0b5e0cf41c0400d800216bc0428001000e000c07f807b008216bc00889df1d6e017c00680d1019a362466188590466075c39c87d9051a363c23d8018801b000400380ff00f6010400985af001a033c6a28077077a03f429c8545007d0036000800301fe01ec02080110026335c0598d3e800f001c3048001000e041c0b28001000e089c035400780020034189800101fe003460182d500a201fc5df8c35000e19c4619401d85aa000c07f8041033a26bc1268203049e146c028823f04da19647c4401393763bec0138002801b008c4dd8efb0026003406780251769003607f8c01177a0344006835b0e8a16b41368a5b1859004e07f801100d2004c07f802c80331ac40304009802203fc034802100320df400181c3003a237c0da87bd0eba1d9c27786e51df63cac01885cd02fe068c25482a50c2a0b6c004401d8006008400c802f0e361734136801d01ae215a00ec37d00660d2427785310e36173400e81c30202068c395841910c1007630a81c3008a00c420c86e50e561d7407c81a306e20be415186470942146400e402f86fa000c00c802100660d240e18eb9076a3aac1b88031005e068c250851901f600d40b68155051500d60008afc8067070c1be87530eb61c8475c83b51d563c641c283710062068c2e6817f0c2a128428c80fb054a191c16d848f087a09ca010c01906fa000c11187b703861f7443280870ea614641da8eab006203e40d184a501f60a9417c8647003b123c149824b0f1100661be80190fba00641be844913a90066222837d0882196a009c82300050046001801500020044009805104b1004600980ff002203440288110802700640098809086e235421b801d0886148a00ec00102ca045a009c01d0002004c738401d8002325400c801d00020e840018c95003203fc08b86051d020084531876f1df63b343d880331cfa16b41ad81f9022100ce000811b132e0c2c0e28e7a8043000400c8c95078a131456186950d1e108416a835b00fa0cbc4f6401d80020f141d0811b01fe1b2c75b8ef502220ee426281a7027627d40338e7d040604c200cc001087d005e0018019002e0004010801d042e1414019401d8042007401a8001184630dc1ff814f17c100d600080050a0a322472c86c5078e00e473340218002007407f80211d02308c0028605192a1b2c014c01b02210086000801d01fe00a400080210066001407183c50c0a1e643b78efb006a09a44d4826d0b8e296c7504035800203fc16a81bb022100ce00081d0804303fc0008eb70ee600840198889177d00ce028805902210086000800500360444444874309a2158c24382651951007600080ff1852255c70a80050a0a327c7308eb7077229c400d874304ca04440698e8b07e20f3c4fa811d1019006600b80210032005400e8c168033006427980210032181c01980350a0a321c2658037007316b4132403783723bd201ac021050100ce02b8005182a0cec0f04021802e00640108005006601440b140338c0e03fc24189c1005b034402881028043005c00c860701fe00840168c210906270406883a71856040c1ba82cb0d2602fc5ef402d89e62eec012c3c5089d008600b80190c0e0074328800100362b1475b877314c6319426687431932158c132401d81a2003400dc03d0e85006607f8017010200642b0856302b90066067801c802f005c00c807b03bd0066000833d0e8630da00bc0210036005c067804d00f62f6200bc019002e2aa412a401b80020cf403d801b182100860108025005a181c19e85af0e861acc75b805f1e8a00cc1fc80370bd6133c116813f17d900ce24089b9098a0ef440c8077058601fc612402d80020cf409740258002009419e874304c22f82012c33d0e86008e06780d111aa2f52010c003002a0084000833d03dd008619e87430a65006e02680211e39006600b8a368027235412c401191aa10da005c0ff02210026139845f09da1cf2000c0010026002c0018011074200540198d6e8003000c00480190026002c008833f003619f436e8001004600b200dc011074200cc012800100260024005801900060cfc00d802d8e862f8a012c003001200644e480130016004424480231b2e18d42cf8d92804700441d0803280271804009401d99961d0c5f2401380460026004800b0006006400883a11aee0714019870d1af50026001801d00260054008800301fe0e840128111001600640ce8d7d1ad2181426888b30dde11fc24383bd18a22f746bc80050012087c2d680ee804b002c0018019033a1d143ed826d056235f41508605004a024c50b4013803a00441d0801300660762009c01101fe0e8414687db022209ac16186e10e5e002c00880131af9007600e828d0b3e002c00883a101fe1f6c1358d7902220b0c26883a303e635ea00ec0190016000c008801d08fe2f7442c8cbf0a0a00146b486ef18a100762cf800b000600446bc86011af628e400e8d6903821f4c27b400b800603fc00883a10016033408889bb1df614c475580190e8a1f6c136828d0306122c0d240278e8a1f6c136828d0306) (ReplayFast.packedGroup 4 0x85c33e40178002000c0e180051cce19f4104827d061d003e00080070006001407f800f1c0a322433e8217061e036c4d6400f800e0044006c0030c12002633e8222800f005c00480070e85002600080170006001407f8009002a2a9c60c8bfd1772171c3048c1b041214d40688f1917d61a7c0c140098002000c002801500a21a4460c4007954e158c00d802b125602f410040058012001407f8069002100160088007001a03fc00286f70036003a002c001000e00340078005003235fa002c007001a003c00b8001000a0d0407f801918aa0f1401080d3022213443a18aa7101a171c1f8402180020f14001801306b602842d684bb0896362a00cc0ff019a00a2007c0190c1203fc00781110042000412240218002006430480ff001e044403280010032182407f800f022210bc00080190c1203fc007811100420f443b880cd1d7204641ba837b1b12118c0f2823a80430004313400f80021824001819d05aa0d6c3a287db135216b413680a9051a22c438e81c1004604ac00780211a45008e00087db051a000c011801f1d11008e00086010c0a1f6c146835b0b5a0b544d48003003e3a340108e8e803f08cc00f8f0680430fcc29b822114e5006600180ff002600640688823020500661c28edf002603fc08880cd0002330c1e88d7e801b)) (q (ReplayFast.packedGroup 3 0xc008800500b60c3c00483a1070a063476f800d1a060f44791800b098a10840a68090801b001402d80110012001c41c825080130004004800500b60812004c001000e001402d830f003a209c00080051366370a003c05b0002001c0088005001e003400b85ad00120d6c0ad80d3153a0c7419685c909ca126c15982b50002000c00280ff00d2070c00c893f10d203d46b640098002000c002830f0011005e000800501fe006c00b8e051c061ba4703401b81fe01a40008005000600647308e6707fe097a00cc07f05aa08e200bc00100060014187867c801b0044003800f001a000400180ff00d2001400b8127154e) (q (ReplayFast.packedGroup 2 0x1400080ff000e01040098238800b0004003800511aa1cfc004800301be24ba000c001000a002c73088d5000226b2005c001000e001468183a1001a0044007800a8023000c3ed828d003d003e0008005137d00360008007000a340c1d08011001a2a74791400d8002001c0028d030716000a004c001000e) (ReplayFast.packedGroup 0 0xc00a80010c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32355 : (runProg 6 (evenMask 217) (s32355,get4 s32355 0) p32355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h69 h74 h75 h85 h89 h99 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32355 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4296,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5742,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1990,Z6798,Z1990,Z1990⟩,⟨(R u61 (R u49 Z2898 49) 61),(R Z7522 u99 99),(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨Z300,Z5056,Z300,Z300⟩,⟨(R u89 Z1340 89),Z5865,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2202,Z6964,Z2202,Z2202⟩,⟨Z3104,(R Z7780 u99 99),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z528 9),Z5305,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1600 96),(R Z6270 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z7129,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5513,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z7371 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5775,Z1133,Z1133⟩,⟨(R u48 Z2045 48),(R Z6848 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2968 u50 50),Z7547,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z346,Z5160,Z346,Z346⟩,⟨(R Z1411 u75 75),(R Z5994 u99 99),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2243 48),Z7010,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3163 61),Z7825,(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨(R u9 Z630 9),Z5362,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),Z6318,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z7150,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3496⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5565,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,⟨Z2676,(R Z7402 u99 99),Z2676,Z2676⟩,Z3769⟩⟩,⟨⟨⟨Z180,Z4848,Z180,Z180⟩,⟨(R u32 Z1203 32),Z5813,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u9 Z2087 9),Z6894,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3005,Z7607,Z3005,Z3005⟩⟩,⟨⟨Z389,Z5214,Z389,Z389⟩,⟨(R u96 Z1458 96),Z6080,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z7060 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z697 u10 10),Z5404,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6364,Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R Z7301 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨Z989,Z5646,Z989,Z989⟩,⟨Z1929,Z6726,Z1929,Z1929⟩,⟨(R (R Z2759 u50 50) u53 53),Z7445,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4927,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5837,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u10 10),Z6933,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3048 u121 121),Z7741,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z5267,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z6160,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u125 125),Z7082,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3339⟩,⟨⟨(R Z773 u75 75),Z5453,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1760,(R Z6416 u99 99),Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z7325 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩,⟨⟨Z1029,Z5706,Z1029,Z1029⟩,⟨Z1959,(R Z6772 u75 75),Z1959,Z1959⟩,⟨(R u55 Z2797 55),Z7466,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5746,Z1114,Z1114⟩,⟨Z2007,Z6803,Z2007,Z2007⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7528,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨Z320,Z5068,Z320,Z320⟩,⟨(R u74 Z1347 74),Z5871,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2206,Z6994,Z2206,Z2206⟩,⟨(R u61 Z3111 61),Z7797,(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨Z590,Z5311,Z590,Z590⟩,⟨(R u96 Z1604 96),(R Z6282 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7134,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩,⟨⟨Z922,Z5531,Z922,Z922⟩,⟨Z1856,(R Z6580 u99 99),Z1856,Z1856⟩,⟨Z2646,(R Z7377 u75 75),Z2646,Z2646⟩,Z3724⟩⟩,⟨⟨⟨Z159,Z4759,Z159,Z159⟩,⟨Z1140,Z5779,Z1140,Z1140⟩,⟨(R u112 Z2061 112),Z6856,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7554,Z2985,Z2985⟩⟩,⟨⟨(R Z350 u69 69),Z5171,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),Z6006,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7017,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3205 u125 125)⟩,⟨⟨Z647,Z5370,Z647,Z647⟩,⟨(R u96 Z1650 96),Z6323,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z7156,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3503⟩,⟨⟨Z968,Z5576,Z968,Z968⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6656,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2680,Z7406,Z2680,Z2680⟩,Z3793⟩⟩,⟨⟨⟨Z187,Z4878,Z187,Z187⟩,⟨(R u32 Z1218 32),Z5824,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2099 9),(R Z6917 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3018,Z7613,Z3018,Z3018⟩⟩,⟨⟨Z404,Z5227,Z404,Z404⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z6108 u75 75),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u61 Z2311 61),(R Z7065 u75 75),(R u61 Z2311 61),(R u61 Z2311 61)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z715 74),Z5408,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6373,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z7307 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3617⟩,⟨⟨Z997,Z5668,Z997,Z997⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨Z2775,Z7450,Z2775,Z2775⟩,Z3829⟩⟩,⟨⟨⟨Z285,Z4947,Z285,Z285⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5851,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2168,Z6939,Z2168,Z2168⟩,⟨Z3054,Z7751,Z3054,Z3054⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5276,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6238 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u125 125),Z7089,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5479,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z6424,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7353 u75 75) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩,⟨⟨Z1036,Z5720,Z1036,Z1036⟩,⟨Z1969,Z6780,Z1969,Z1969⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7472,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4632,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1122 85),Z5760,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6811,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2952,(R Z7536 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5106,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1380,Z5930,Z1380,Z1380⟩,⟨Z2218,Z6999,Z2218,Z2218⟩,⟨(R u61 Z3118 61),Z7803,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨(R Z616 u75 75),Z5335,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1608 96),(R Z6288 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R Z7139 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨Z928,Z5550,Z928,Z928⟩,⟨Z1860,(R Z6592 u99 99),Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7383 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4774,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u55 Z1166 55),Z5785,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u112 Z2070 112),Z6863,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2992,Z7592,Z2992,Z2992⟩⟩,⟨⟨Z366,Z5186,Z366,Z366⟩,⟨(R u96 Z1440 96),Z6024,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z7028,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3211⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5378,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z6330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z7165,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3512⟩,⟨⟨Z972,Z5585,Z972,Z972⟩,⟨Z1900,Z6684,Z1900,Z1900⟩,⟨Z2734,(R Z7414 u99 99),Z2734,Z2734⟩,Z3810⟩⟩,⟨⟨⟨Z191,Z4888,Z191,Z191⟩,⟨(R u96 Z1232 96),Z5828,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6923 u75 75) u99 99),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3025 u51 51),Z7624,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5242,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1504 89),Z6120,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u61 Z2315 61),Z7072,(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3322⟩,⟨⟨Z738,Z5413,Z738,Z738⟩,⟨Z1750,Z6378,Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R Z7313 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3632⟩,⟨⟨Z1016,Z5681,Z1016,Z1016⟩,⟨Z1950,Z6741,Z1950,Z1950⟩,⟨Z2781,(R Z7455 u99 99),Z2781,Z2781⟩,Z3845⟩⟩,⟨⟨⟨Z292,Z5001,Z292,Z292⟩,⟨(R Z1329 u25 25),Z5856,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u74 Z2172 74),Z6944,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,(R Z7769 u99 99),Z3075,Z3075⟩⟩,⟨⟨(R u9 Z513 9),Z5288,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1559 96),(R Z6254 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z7098 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5487,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6440,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2554 113),(R Z7360 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3663⟩,⟨⟨Z1040,Z5727,Z1040,Z1040⟩,⟨Z1973,Z6786,Z1973,Z1973⟩,⟨Z2866,Z7480,Z2866,Z2866⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4728,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1128 85),Z5766,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2035 48),Z6841,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z7541,Z2959,Z2959⟩⟩,⟨⟨Z336,Z5146,Z336,Z336⟩,⟨Z1395,(R Z5966 u75 75),Z1395,Z1395⟩,⟨(R Z2238 u75 75),(R Z7004 u99 99),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u61 (R Z3127 u53 53) 61),Z7818,(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨Z622,Z5339,Z622,Z622⟩,⟨(R u32 Z1642 32),Z6310,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z7145,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩,⟨⟨(R Z933 u81 81),Z5561,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1867 u99 99),Z6608,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2669,(R Z7390 u75 75),Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨Z175,Z4789,Z175,Z175⟩,⟨(R u85 Z1185 85),Z5794,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),Z6871,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u121 121),(R Z7600 u99 99),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z379,Z5198,Z379,Z379⟩,⟨(R u96 Z1450 96),Z6044,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z7054 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5394,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z6344,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R Z7297 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨(R Z984 u81 81),Z5616,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1922 u69 69),Z6721,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2754,Z7418,Z2754,Z2754⟩,Z3820⟩⟩,⟨⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5832,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R Z6927 u75 75),Z2144,Z2144⟩,⟨Z3044,(R Z7734 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z499 74),Z5253,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1522 32),Z6144,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z7076,Z2332,Z2332⟩,Z3331⟩,⟨⟨Z743,Z5417,Z743,Z743⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7318 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨Z1023,Z5697,Z1023,Z1023⟩,⟨Z1955,(R Z6766 u75 75),Z1955,Z1955⟩,⟨Z2785,Z7461,Z2785,Z2785⟩,Z3853⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5035,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5861,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2183,Z6956,Z2183,Z2183⟩,⟨Z3087,(R Z7774 u99 99),Z3087,Z3087⟩⟩,⟨⟨Z519,Z5298,Z519,Z519⟩,⟨(R u32 Z1577 32),(R Z6264 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z7102,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,⟨Z1820,Z6544,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z7365 u75 75) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨(R u85 Z1083 85),Z5731,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1977,Z6791,Z1977,Z1977⟩,⟨(R Z2887 u119 119),(R Z7492 u99 99),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5743,Z1095,Z1095⟩,⟨(R u55 Z1993 55),Z6799,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u49 Z2901 49),Z7523,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z308,Z5058,Z308,Z308⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5867,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2203,Z6966,Z2203,Z2203⟩,⟨(R u61 Z3106 61),(R Z7782 u99 99),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨Z565,Z5306,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6272 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z7130,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5524,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1839,(R Z6572 u99 99),Z1839,Z1839⟩,⟨(R (R Z2626 u99 99) u119 119),(R Z7372 u75 75),(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z4753,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1134,Z5776,Z1134,Z1134⟩,⟨(R u48 Z2047 48),(R Z6849 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2970 u50 50),Z7549,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z347 u69 69),Z5164,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1414 32),(R Z5996 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z7011,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3177,Z7830,Z3177,Z3177⟩⟩,⟨⟨(R u9 Z631 9),Z5363,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),Z6320,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z7152,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3498⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5572,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z6636,Z1873,Z1873⟩,⟨Z2677,Z7403,Z2677,Z2677⟩,Z3771⟩⟩,⟨⟨⟨Z183,Z4860,Z183,Z183⟩,⟨(R u32 Z1210 32),Z5815,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u9 Z2090 9),Z6895,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3006,Z7609,Z3006,Z3006⟩⟩,⟨⟨Z391,Z5217,Z391,Z391⟩,⟨Z1466,Z6084,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z7061 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z702 74),Z5405,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1723,(R Z6366 u99 99),Z1723,Z1723⟩,⟨(R u112 Z2477 112),(R Z7302 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨Z992,Z5649,Z992,Z992⟩,⟨Z1930,Z6728,Z1930,Z1930⟩,⟨Z2764,Z7446,Z2764,Z2764⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4928,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z5842,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2164,Z6936,Z2164,Z2164⟩,⟨(R Z3049 u121 121),Z7742,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z5269,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1546 96),Z6164,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R Z7086 u99 99),Z2343,Z2343⟩,Z3341⟩,⟨⟨Z774,Z5467,Z774,Z774⟩,⟨Z1761,Z6417,Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R Z7327 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩,⟨⟨Z1031,Z5707,Z1031,Z1031⟩,⟨Z1960,(R Z6776 u75 75),Z1960,Z1960⟩,⟨(R u55 Z2807 55),Z7468,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4588,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1116 u21 21),Z5747,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2018,Z6808,Z2018,Z2018⟩,⟨Z2946,(R Z7531 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5072,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u74 Z1353 74),Z5872,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2208,Z6995,Z2208,Z2208⟩,⟨(R u61 Z3112 61),Z7798,(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨(R Z591 u10 10),Z5330,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),(R Z6284 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z7135,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩,⟨⟨Z923,Z5543,Z923,Z923⟩,⟨Z1857,(R Z6582 u99 99),Z1857,Z1857⟩,⟨Z2647,(R Z7378 u75 75),Z2647,Z2647⟩,Z3735⟩⟩,⟨⟨⟨Z160,Z4762,Z160,Z160⟩,⟨Z1147,Z5782,Z1147,Z1147⟩,⟨(R u112 Z2064 112),Z6857,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2987,(R Z7588 u99 99),Z2987,Z2987⟩⟩,⟨⟨(R Z352 u69 69),Z5183,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),Z6008,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z7019,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3206 u125 125)⟩,⟨⟨Z648,Z5374,Z648,Z648⟩,⟨(R u96 Z1651 96),Z6324,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z7158,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3505⟩,⟨⟨Z969,Z5577,Z969,Z969⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6664,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z7408,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩⟩,⟨⟨⟨Z188,Z4879,Z188,Z188⟩,⟨(R u32 Z1219 32),Z5825,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2104 u33 33),(R Z6918 u75 75),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3020 u51 51),Z7615,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z405,Z5231,Z405,Z405⟩,⟨(R u89 Z1498 89),Z6110,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u61 Z2312 61),(R Z7066 u75 75),(R u61 Z2312 61),(R u61 Z2312 61)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z721,Z5409,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6374,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7310 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3618⟩,⟨⟨Z999,Z5669,Z999,Z999⟩,⟨Z1941,Z6738,Z1941,Z1941⟩,⟨Z2776,Z7451,Z2776,Z2776⟩,Z3830⟩⟩,⟨⟨⟨Z287,Z4992,Z287,Z287⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5853,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u74 Z2169 74),Z6940,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3055,Z7752,Z3055,Z3055⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5280,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6240 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2347 u125 125),Z7090,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6426,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R Z7354 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨Z1037,Z5723,Z1037,Z1037⟩,⟨Z1970,Z6783,Z1970,Z1970⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7474,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1124 85),Z5763,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6813,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2953,(R Z7537 u99 99),Z2953,Z2953⟩⟩,⟨⟨Z331,Z5113,Z331,Z331⟩,⟨(R Z1383 u25 25),Z5934,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2227,(R Z7001 u99 99),Z2227,Z2227⟩,⟨(R u61 Z3121 61),Z7805,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z618,Z5336,Z618,Z618⟩,⟨(R u32 Z1633 32),Z6294,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R Z7140 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩,⟨⟨(R Z930 u81 81),Z5557,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1863,(R Z6594 u99 99),Z1863,Z1863⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7385 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3759⟩⟩,⟨⟨⟨Z172,Z4775,Z172,Z172⟩,⟨(R u55 Z1167 55),Z5787,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2071 112),Z6864,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u121 121),Z7594,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z375,Z5188,Z375,Z375⟩,⟨(R u96 Z1444 96),(R Z6038 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z7029,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u61 (R u55 Z3222 55) 61)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5381,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6332,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z7170,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3515⟩,⟨⟨Z979,Z5586,Z979,Z979⟩,⟨Z1905,Z6704,Z1905,Z1905⟩,⟨Z2748,Z7415,Z2748,Z2748⟩,Z3811⟩⟩,⟨⟨⟨Z192,Z4893,Z192,Z192⟩,⟨(R u96 Z1235 96),Z5829,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6924 u75 75),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3031,Z7625,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z496 74),Z5248,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1506 85),Z6132,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2317,(R Z7073 u99 99),Z2317,Z2317⟩,Z3324⟩,⟨⟨Z739,Z5414,Z739,Z739⟩,⟨Z1752,Z6380,Z1752,Z1752⟩,⟨(R u112 Z2485 112),(R Z7314 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3633⟩,⟨⟨Z1018,Z5684,Z1018,Z1018⟩,⟨Z1951,Z6746,Z1951,Z1951⟩,⟨Z2782,(R Z7456 u99 99),Z2782,Z2782⟩,Z3847⟩⟩,⟨⟨⟨Z293,Z5020,Z293,Z293⟩,⟨(R (R Z1330 u10 10) u25 25),Z5857,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u74 Z2177 74),(R Z6950 u99 99),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3077,(R Z7770 u99 99),Z3077,Z3077⟩⟩,⟨⟨(R u9 Z515 9),Z5289,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1560 96),(R (R Z6258 u75 75) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z7099,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5491,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6442,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2555 113),(R (R Z7362 u75 75) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3665⟩,⟨⟨Z1041,Z5728,Z1041,Z1041⟩,⟨Z1974,Z6787,Z1974,Z1974⟩,⟨Z2878,Z7481,Z2878,Z2878⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1129 85),Z5767,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),Z6843,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,Z7543,Z2962,Z2962⟩⟩,⟨⟨Z343,Z5147,Z343,Z343⟩,⟨(R u89 Z1397 89),Z5970,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z7006 u99 99),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R u61 (R Z3130 u53 53) 61),Z7820,(R u61 (R Z3130 u53 53) 61),(R u61 (R Z3130 u53 53) 61)⟩⟩,⟨⟨(R u9 Z624 9),Z5353,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1643 96),Z6312,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7146,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489⟩,⟨⟨(R Z934 u81 81),Z5562,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1868 u99 99),Z6612,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2670,(R Z7395 u75 75),Z2670,Z2670⟩,Z3764⟩⟩,⟨⟨⟨Z176,Z4822,Z176,Z176⟩,⟨(R u85 Z1186 85),Z5801,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R Z6885 u75 75),Z2083,Z2083⟩,⟨(R Z2997 u121 121),(R Z7602 u99 99),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z380,Z5200,Z380,Z380⟩,⟨(R u96 Z1451 96),(R Z6068 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z7055 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z671,Z5395,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z7298 u75 75) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨(R Z985 u81 81),Z5624,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1923 u69 69),(R Z6722 u99 99),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7420,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3821⟩⟩,⟨⟨⟨Z262,Z4904,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5833,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2150,(R Z6929 u75 75),Z2150,Z2150⟩,⟨Z3045,(R Z7736 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u74 Z501 74),Z5257,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1530 32),Z6146,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,Z7077,Z2334,Z2334⟩,Z3333⟩,⟨⟨Z748,Z5436,Z748,Z748⟩,⟨Z1756,Z6396,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z7322 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z1024,Z5701,Z1024,Z1024⟩,⟨Z1956,(R Z6769 u75 75),Z1956,Z1956⟩,⟨Z2786,Z7462,Z2786,Z2786⟩,Z3854⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5041,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1337 89),Z5862,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2189,Z6961,Z2189,Z2189⟩,⟨Z3099,(R Z7776 u99 99),Z3099,Z3099⟩⟩,⟨⟨Z522,Z5302,Z522,Z522⟩,⟨(R u32 Z1579 32),(R Z6266 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7104,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3388⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5506,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1821,Z6548,Z1821,Z1821⟩,⟨Z2574,(R (R Z7367 u75 75) u99 99),Z2574,Z2574⟩,Z3703⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5738,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1978,Z6793,Z1978,Z1978⟩,⟨(R Z2890 u119 119),Z7493,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5744,Z1107,Z1107⟩,⟨(R u55 Z1996 55),Z6800,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7524,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨Z309,Z5062,Z309,Z309⟩,⟨(R u89 Z1342 89),Z5869,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2204,Z6968,Z2204,Z2204⟩,⟨(R u61 Z3108 61),(R Z7789 u99 99),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R Z587 u10 10),Z5308,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1602 96),(R Z6274 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z7131,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3433⟩,⟨⟨Z920,Z5526,Z920,Z920⟩,⟨Z1843,(R Z6576 u99 99),Z1843,Z1843⟩,⟨Z2628,(R Z7374 u75 75),Z2628,Z2628⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4755,Z141,Z141⟩,⟨Z1138,Z5777,Z1138,Z1138⟩,⟨(R u48 Z2050 48),(R Z6853 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2971 u50 50),Z7550,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z348 u69 69),Z5166,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1419 32),Z6000,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7013,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3184⟩,⟨⟨Z634,Z5365,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6321,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z7153,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3500⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5573,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6644,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2678,Z7404,Z2678,Z2678⟩,Z3773⟩⟩,⟨⟨⟨Z185,Z4867,Z185,Z185⟩,⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2093 9),Z6896,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3009,Z7610,Z3009,Z3009⟩⟩,⟨⟨Z392,Z5225,Z392,Z392⟩,⟨(R u61 Z1482 61),Z6092,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2295,(R Z7062 u75 75),Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z703 74),Z5406,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6368 u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z7304 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨Z993,Z5651,Z993,Z993⟩,⟨Z1931,(R Z6732 u75 75),Z1931,Z1931⟩,⟨Z2770,Z7447,Z2770,Z2770⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4932,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5846,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u74 Z2166 74),(R Z6937 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3051 u121 121),Z7745,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5271,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6234 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u125 125),Z7087,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩,⟨⟨(R Z775 u75 75),Z5470,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1762,Z6419,Z1762,Z1762⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7329 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3649⟩,⟨⟨Z1034,Z5713,Z1034,Z1034⟩,⟨Z1962,(R Z6777 u75 75),Z1962,Z1962⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7469,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4604,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u21 21),Z5751,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6809 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2949,(R Z7532 u99 99),Z2949,Z2949⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5078,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5879,Z1360,Z1360⟩,⟨Z2209,Z6996,Z2209,Z2209⟩,⟨(R u61 Z3115 61),Z7800,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R u74 Z605 74),Z5332,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z6285 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R Z7137 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z924,Z5547,Z924,Z924⟩,⟨Z1858,(R Z6584 u99 99),Z1858,Z1858⟩,⟨Z2648,(R Z7380 u75 75),Z2648,Z2648⟩,Z3741⟩⟩,⟨⟨⟨Z161,Z4768,Z161,Z161⟩,⟨Z1148,Z5783,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6858,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,Z7589,Z2988,Z2988⟩⟩,⟨⟨Z354,Z5184,Z354,Z354⟩,⟨(R u32 Z1431 32),Z6012,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z7020,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3207 u125 125)⟩,⟨⟨Z654,Z5376,Z654,Z654⟩,⟨(R u96 Z1652 96),Z6326,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7160,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3506⟩,⟨⟨Z970,Z5579,Z970,Z970⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6668,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7409,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3799⟩⟩,⟨⟨⟨Z189,Z4880,Z189,Z189⟩,⟨(R u32 Z1221 32),Z5826,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6919 u75 75),Z2110,Z2110⟩,⟨(R Z3021 u51 51),Z7616,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5233,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u85 Z1500 85),Z6112,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2313,Z7068,Z2313,Z2313⟩,Z3318⟩,⟨⟨Z724,Z5411,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6375,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7311 u75 75) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3619⟩,⟨⟨Z1005,Z5671,Z1005,Z1005⟩,⟨Z1942,(R Z6739 u99 99),Z1942,Z1942⟩,⟨Z2779,(R Z7453 u99 99),Z2779,Z2779⟩,Z3831⟩⟩,⟨⟨⟨Z288,Z4993,Z288,Z288⟩,⟨Z1307,Z5854,Z1307,Z1307⟩,⟨Z2170,Z6941,Z2170,Z2170⟩,⟨Z3056,Z7757,Z3056,Z3056⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5284,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R Z6242 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),Z7092,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3373⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5483,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6428,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7355 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3660⟩,⟨⟨Z1038,Z5724,Z1038,Z1038⟩,⟨Z1971,(R Z6784 u99 99),Z1971,Z1971⟩,⟨Z2840,Z7476,Z2840,Z2840⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1125 85),Z5764,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6839 u99 99),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2956,Z7539,Z2956,Z2956⟩⟩,⟨⟨Z332,Z5137,Z332,Z332⟩,⟨(R u89 Z1388 89),Z5942,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2236 u99 99),(R Z7002 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u61 Z3124 61),Z7809,(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨(R u9 Z619 9),Z5337,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1634 32),Z6298,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2404 48),(R Z7142 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3458⟩,⟨⟨(R Z931 u81 81),Z5558,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1865 u99 99),(R Z6596 u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2662,(R Z7386 u75 75),Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨Z173,Z4779,Z173,Z173⟩,⟨(R u85 Z1175 85),Z5788,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2073 112),Z6866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2994 u121 121),(R Z7597 u99 99),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z377,Z5189,Z377,Z377⟩,⟨(R u96 Z1445 96),(R Z6040 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z7034,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨(R Z667 u73 73),Z5389,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1656 96),Z6340,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2469 48),(R Z7293 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3528⟩,⟨⟨Z980,Z5597,Z980,Z980⟩,⟨(R Z1919 u69 69),(R Z6715 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2749,Z7416,Z2749,Z2749⟩,Z3813⟩⟩,⟨⟨⟨Z193,Z4900,Z193,Z193⟩,⟨(R u96 Z1236 96),Z5830,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6925 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3032,Z7630,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z497 74),Z5249,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z6136 u99 99),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2326,Z7074,Z2326,Z2326⟩,Z3326⟩,⟨⟨Z741,Z5415,Z741,Z741⟩,⟨Z1753,Z6384,Z1753,Z1753⟩,⟨(R u112 Z2487 112),(R Z7315 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3635⟩,⟨⟨Z1019,Z5686,Z1019,Z1019⟩,⟨Z1953,(R Z6764 u75 75),Z1953,Z1953⟩,⟨Z2783,(R Z7458 u99 99),Z2783,Z2783⟩,Z3850⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5024,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1333 u10 10),Z5859,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2180 74),Z6951,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3078,(R Z7771 u99 99),Z3078,Z3078⟩⟩,⟨⟨(R u9 Z516 9),Z5291,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1561 96),(R (R Z6260 u75 75) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z7100,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3382⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5492,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z7363 u75 75) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3668⟩,⟨⟨(R u85 Z1070 85),Z5729,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1975,Z6788,Z1975,Z1975⟩,⟨Z2879,Z7486,Z2879,Z2879⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1130 85),Z5773,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2039 48),Z6845,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,Z7544,Z2965,Z2965⟩⟩,⟨⟨Z344,Z5156,Z344,Z344⟩,⟨(R u89 Z1399 89),Z5980,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z7007 u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R u61 (R Z3131 u53 53) 61),Z7821,(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨(R u9 Z625 9),Z5359,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),(R Z6314 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z7147,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3491⟩,⟨⟨Z936,Z5563,Z936,Z936⟩,⟨(R Z1869 u99 99),Z6620,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2673,Z7398,Z2673,Z2673⟩,Z3765⟩⟩,⟨⟨⟨Z177,Z4839,Z177,Z177⟩,⟨(R u85 Z1188 85),Z5809,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2084,Z6888,Z2084,Z2084⟩,⟨Z2998,Z7605,Z2998,Z2998⟩⟩,⟨⟨Z385,Z5211,Z385,Z385⟩,⟨(R u96 Z1452 96),Z6076,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z7058 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3264⟩,⟨⟨(R Z694 u10 10),Z5396,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7299 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3569⟩,⟨⟨(R Z986 u81 81),Z5631,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1924,Z6723,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),Z7421,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3823⟩⟩,⟨⟨⟨Z263,Z4913,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5834,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2158 u10 10),(R Z6930 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3046 u121 121),(R Z7738 u99 99),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z502 74),Z5263,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1532 32),Z6148,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,Z7079,Z2336,Z2336⟩,Z3335⟩,⟨⟨Z765,Z5440,Z765,Z765⟩,⟨Z1757,Z6412,Z1757,Z1757⟩,⟨(R u113 Z2509 113),(R (R Z7323 u75 75) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩,⟨⟨Z1025,Z5702,Z1025,Z1025⟩,⟨Z1957,(R (R Z6770 u75 75) u99 99),Z1957,Z1957⟩,⟨(R u55 Z2795 55),Z7463,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3855⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5053,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1338 89),Z5863,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2193,(R Z6962 u99 99),Z2193,Z2193⟩,⟨Z3101,(R Z7777 u99 99),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z524 9),Z5303,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1580 32),(R Z6267 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7105,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5507,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z6552,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z7368 u75 75) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3704⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5740,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1988,Z6796,Z1988,Z1988⟩,⟨(R Z2891 u119 119),Z7494,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4512,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1112,Z5745,Z1112,Z1112⟩,⟨(R u55 Z1997 55),Z6801,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u49 Z2907 49),Z7526,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z310,Z5064,Z310,Z310⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5870,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2205,(R Z6992 u99 99),Z2205,Z2205⟩,⟨(R u61 Z3109 61),(R Z7794 u99 99),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R Z588 u10 10),Z5309,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),(R Z6276 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z7132,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩,⟨⟨Z921,Z5529,Z921,Z921⟩,⟨Z1844,(R Z6578 u99 99),Z1844,Z1844⟩,⟨Z2645,(R Z7375 u75 75),Z2645,Z2645⟩,Z3722⟩⟩,⟨⟨⟨Z158,Z4756,Z158,Z158⟩,⟨Z1139,Z5778,Z1139,Z1139⟩,⟨(R u112 Z2058 112),(R Z6854 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7552,Z2984,Z2984⟩⟩,⟨⟨(R Z349 u69 69),Z5167,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),Z6004,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z7016,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3201⟩,⟨⟨(R u9 Z637 9),Z5369,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),Z6322,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z7155,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3501⟩,⟨⟨Z967,Z5574,Z967,Z967⟩,⟨(R (R Z1893 u5 5) u33 33),Z6648,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2679,Z7405,Z2679,Z2679⟩,Z3774⟩⟩,⟨⟨⟨Z186,Z4875,Z186,Z186⟩,⟨(R u32 Z1216 32),Z5823,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2096 9),Z6898,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3015,Z7612,Z3015,Z3015⟩⟩,⟨⟨Z403,Z5226,Z403,Z403⟩,⟨(R (R Z1487 u21 21) u25 25),(R Z6106 u75 75),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2300,(R Z7063 u75 75),Z2300,Z2300⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z714 74),Z5407,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6372,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2479 112),(R Z7305 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨Z995,Z5666,Z995,Z995⟩,⟨Z1934,Z6733,Z1934,Z1934⟩,⟨Z2774,Z7448,Z2774,Z2774⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4944,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5849,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,Z6938,Z2167,Z2167⟩,⟨Z3052,Z7749,Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5272,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6236 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u125 125),Z7088,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3352⟩,⟨⟨Z777,Z5472,Z777,Z777⟩,⟨Z1763,Z6420,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z7330 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩,⟨⟨Z1035,Z5714,Z1035,Z1035⟩,⟨Z1963,Z6779,Z1963,Z1963⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7471,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z5752,Z1121,Z1121⟩,⟨(R Z2025 u99 99),Z6810,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2950,(R Z7534 u99 99),Z2950,Z2950⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5094,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1369,(R Z5891 u75 75),Z1369,Z1369⟩,⟨Z2212,Z6998,Z2212,Z2212⟩,⟨(R u61 Z3117 61),Z7801,(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨(R u74 Z606 74),Z5334,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1607 96),(R Z6287 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R Z7138 u99 99),Z2401,Z2401⟩,Z3454⟩,⟨⟨Z927,Z5548,Z927,Z927⟩,⟨Z1859,(R Z6590 u99 99),Z1859,Z1859⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7381 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4769,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u55 Z1155 55),Z5784,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u112 Z2067 112),Z6860,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z7590,Z2991,Z2991⟩⟩,⟨⟨Z357,Z5185,Z357,Z357⟩,⟨(R u32 Z1432 32),Z6020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7022,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3208 u125 125)⟩,⟨⟨Z660,Z5377,Z660,Z660⟩,⟨(R u96 Z1653 96),Z6328,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z7164,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3510⟩,⟨⟨Z971,Z5581,Z971,Z971⟩,⟨Z1899,Z6680,Z1899,Z1899⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7413,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3800⟩⟩,⟨⟨⟨Z190,Z4882,Z190,Z190⟩,⟨(R u96 Z1229 96),Z5827,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u121 121),(R Z6922 u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3023 u51 51),Z7621,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5234,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6116,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u61 Z2314 61),Z7069,(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z3320⟩,⟨⟨Z735,Z5412,Z735,Z735⟩,⟨Z1749,Z6376,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z7312 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3620⟩,⟨⟨Z1015,Z5679,Z1015,Z1015⟩,⟨Z1943,Z6740,Z1943,Z1943⟩,⟨Z2780,(R Z7454 u99 99),Z2780,Z2780⟩,Z3842⟩⟩,⟨⟨⟨Z289,Z4996,Z289,Z289⟩,⟨Z1322,Z5855,Z1322,Z1322⟩,⟨(R u74 Z2171 74),Z6943,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3074,Z7766,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z511 74),Z5287,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1558 96),(R Z6244 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z7097,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5486,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6432,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2553 113),(R Z7359 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3661⟩,⟨⟨Z1039,Z5726,Z1039,Z1039⟩,⟨Z1972,Z6785,Z1972,Z1972⟩,⟨(R u55 Z2841 55),Z7477,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4720,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1127 85),Z5765,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2032 48),Z6840,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7540,Z2958,Z2958⟩⟩,⟨⟨Z333,Z5143,Z333,Z333⟩,⟨(R u89 Z1390 89),Z5956,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7003 u99 99),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R u61 (R Z3126 u53 53) 61),Z7815,(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨Z621,Z5338,Z621,Z621⟩,⟨(R u32 Z1636 32),Z6300,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z7143 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3460⟩,⟨⟨(R Z932 u81 81),Z5560,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1866 u99 99),Z6604,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2664,(R Z7389 u75 75),Z2664,Z2664⟩,Z3761⟩⟩,⟨⟨⟨Z174,Z4780,Z174,Z174⟩,⟨(R u85 Z1177 85),Z5791,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),Z6867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2995 u121 121),(R Z7598 u99 99),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z378,Z5191,Z378,Z378⟩,⟨(R u96 Z1446 96),Z6042,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7053 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5393,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6342,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z7294 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3531⟩,⟨⟨(R Z983 u81 81),Z5613,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1920 u69 69),Z6716,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2750,Z7417,Z2750,Z2750⟩,Z3817⟩⟩,⟨⟨⟨Z247,Z4902,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5831,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z6926 u75 75),Z2136,Z2136⟩,⟨Z3035,(R Z7733 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z498 74),Z5252,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1521 32),Z6140,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z7075,Z2330,Z2330⟩,Z3328⟩,⟨⟨Z742,Z5416,Z742,Z742⟩,⟨Z1754,Z6392,Z1754,Z1754⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7317 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3637⟩,⟨⟨Z1022,Z5692,Z1022,Z1022⟩,⟨Z1954,(R Z6765 u75 75),Z1954,Z1954⟩,⟨Z2784,(R Z7459 u99 99),Z2784,Z2784⟩,Z3852⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5028,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1335 89),Z5860,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u74 Z2182 74),Z6952,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3080,(R Z7773 u99 99),Z3080,Z3080⟩⟩,⟨⟨Z518,Z5293,Z518,Z518⟩,⟨(R u32 Z1575 32),(R Z6262 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z7101,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨Z883,Z5498,Z883,Z883⟩,⟨Z1819,(R Z6536 u99 99),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z7364 u75 75) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3670⟩,⟨⟨(R u85 Z1077 85),Z5730,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1976,Z6790,Z1976,Z1976⟩,⟨Z2885,Z7491,Z2885,Z2885⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4734,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1131 85),Z5774,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2044 48),Z6846,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2967 u50 50),Z7546,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z345,Z5157,Z345,Z345⟩,⟨(R u89 Z1401 89),Z5992,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2241 u75 75) u99 99),Z7009,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3158,Z7824,Z3158,Z3158⟩⟩,⟨⟨Z628,Z5360,Z628,Z628⟩,⟨(R u96 Z1645 96),(R Z6316 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z7149,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3495⟩,⟨⟨Z941,Z5564,Z941,Z941⟩,⟨Z1870,Z6624,Z1870,Z1870⟩,⟨Z2675,Z7401,Z2675,Z2675⟩,Z3767⟩⟩,⟨⟨⟨Z179,Z4843,Z179,Z179⟩,⟨(R Z1199 u119 119),Z5810,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2086,(R Z6892 u99 99),Z2086,Z2086⟩,⟨Z2999,Z7606,Z2999,Z2999⟩⟩,⟨⟨Z386,Z5213,Z386,Z386⟩,⟨(R u96 Z1457 96),Z6078,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z7059 u75 75) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z695,Z5403,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7300 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3579⟩,⟨⟨(R Z988 u81 81),Z5643,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1925,Z6724,Z1925,Z1925⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7444 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3824⟩⟩,⟨⟨⟨Z267,Z4916,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5836,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),Z6932,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3047 u121 121),(R Z7739 u99 99),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 Z503 74),Z5266,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1534 32),Z6152,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,Z7080,Z2339,Z2339⟩,Z3337⟩,⟨⟨(R Z771 u75 75),Z5441,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1759,(R Z6414 u99 99),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z7324 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨Z1027,Z5704,Z1027,Z1027⟩,⟨Z1958,(R Z6771 u75 75),Z1958,Z1958⟩,⟨(R u55 Z2796 55),Z7465,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3856⟩⟩,⟨⟨⟨Z299,Z5055,Z299,Z299⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5864,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2200,Z6963,Z2200,Z2200⟩,⟨Z3103,(R Z7779 u99 99),Z3103,Z3103⟩⟩,⟨⟨(R u9 Z525 9),Z5304,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1599 96),(R Z6268 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R Z7128 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5508,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z6560,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z7370 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5741,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u55 Z1989 55),(R Z6797 u99 99),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2895 49),Z7495,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32355 ok32355)
