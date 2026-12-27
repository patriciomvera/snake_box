import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31540 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7600959357463881646096) (lf 134154512793682) (lf 2113540)) (node (lf 8781505959783715618958) (lf 9298113876334496874550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605361377491) (lf 1126008769299300422) (lf 133605361377491) (lf 133605361377491)) (node (lf 1711438235534573660) (lf 8781343811501069385742) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 13892837519) (lf 7526983236581629083676) (lf 1098993769208496170) (lf 13892837519)) (node (lf 16711622839) (lf 725164211797442572) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 909801896485748744) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178773) (lf 91270471270420) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 6420223629252828135454) (lf 14698373275) (lf 14698373275)) (node (lf 499761) (lf 115457378631700) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 909801899438981128) (lf 14967038111) (lf 14967038111)) (node (lf 3162443) (lf 945846091768283158) (lf 3162443) (lf 3162443))) (node (node (lf 101716168335525) (lf 8855364989270316662824) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1157533967026012198) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 7305658327697637818380) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391869) (lf 9224137733462011756570) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152083657170948) (lf 9371927853336512643088) (lf 9224137740059081523238) (lf 9740205152083657170948)) (node (lf 11879686289) (lf 9371900854828492554298) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848402) (lf 141301337997394) (lf 134154915848402) (lf 134154915848402)) (node (lf 115457138711701987074490430) (lf 7453232281387094294542) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7674638256168252833928) (lf 6862963500321660567580) (lf 1071967769371164722) (lf 7674638256168252833928)) (node (lf 138001394393243) (lf 1071945231396356108) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245066955) (lf 7453178234893030866952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 134151558971412) (lf 3391773) (lf 3391773))) (node (node (lf 52228882915351) (lf 8043591150937750011934) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 88520753332246) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 7305550241306580729868) (lf 1810641) (lf 1810641)) (node (lf 3424597) (lf 7453250300183650320406) (lf 3424597) (lf 3424597))) (node (node (lf 163830319906859) (lf 8043618180232095678508) (lf 163830319906859) (lf 163830319906859)) (node (lf 61028197556295) (lf 891806195512819754) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 909804095509250060) (lf 16846332147) (lf 16846332147)) (node (lf 6715299469142098378768) (lf 1098989370088177690) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 1400987) (lf 7822131139562495524888) (lf 1098989370893484070) (lf 1400987)) (node (lf 1098981675520925860) (lf 9371909873022863589454) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748167) (lf 5239505895649074839560) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 945833992576712718) (lf 2105585) (lf 2105585))) (node (node (lf 1252047979033067543) (lf 7896026204447548293148) (lf 1098989373040967750) (lf 1252047979033067543)) (node (lf 4094009373) (lf 765690004797399054) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 747672308289945608) (lf 8389369947) (lf 8389369947)) (node (lf 3195179) (lf 7919255572) (lf 3195179) (lf 3195179))) (node (node (lf 270361) (lf 7600977379558972555294) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 945844442769276954) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1071933684510261260) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 9224281846451064619030) (lf 3514795) (lf 3514795))) (node (node (lf 12684992683) (lf 9298059828740921819182) (lf 12684992683) (lf 12684992683)) (node (lf 8191291231262545068174) (lf 1157562554597195818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 9224281840953506480140) (lf 69827109511223) (lf 69827109511223)) (node (lf 6198817656675055681552) (lf 945847192219435046) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 13758734477) (lf 8043618169236979400728) (lf 1071950177184923690) (lf 13758734477)) (node (lf 104465954168982) (lf 725164211529007112) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973385241) (lf 738668413341253640) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 1099009160492466190) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320454294) (lf 7822347314543632957468) (lf 9224317903835385970762) (lf 972878685320454294)) (node (lf 4228243487) (lf 1157562552718147598) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 891787497708077064) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 1126030756914511892) (lf 3375425) (lf 3375425))) (node (node (lf 161631296618535) (lf 7822203205952626606120) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101460473106039095304) (lf 111061681578058) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16980517037) (lf 8781343810401557757964) (lf 16980517037) (lf 16980517037)) (node (lf 3277175) (lf 1125990077131866138) (lf 3277175) (lf 3277175))) (node (node (lf 61026049810447) (lf 9371765743541136310324) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448521) (lf 17248976946) (lf 14027448521) (lf 14027448521)) (node (lf 69827243499579) (lf 1071934784021889038) (lf 69827243499579) (lf 69827243499579)) (node (lf 7822203192758487072784) (lf 130852890460210) (lf 7822203192758487072784) (lf 7822203192758487072784))))) (node (node (node (node (lf 1409392645) (lf 8855337954478412857360) (lf 130852890525806) (lf 1409392645)) (node (lf 3288719401) (lf 9371909859828724056118) (lf 3288719401) (lf 3288719401)) (node (lf 133055538430163) (lf 1157555959674814538) (lf 133055538430163) (lf 133055538430163)) (node (lf 1711438235534327868) (lf 765702106136264718) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1187857) (lf 8043492070646436053020) (lf 1071950177722286122) (lf 1187857)) (node (lf 12416524441) (lf 747686058225090572) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 74774709698568) (lf 67626341195803) (lf 67626341195803)) (node (lf 3277079) (lf 111061680865300) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069845) (lf 7895963155152276619294) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056817) (lf 137447141023764) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 945830696458010632) (lf 778333) (lf 778333)) (node (lf 3293515) (lf 1125990076863430678) (lf 3293515) (lf 3293515))) (node (node (lf 12416524455) (lf 8855392010868080934952) (lf 12416524455) (lf 12416524455)) (node (lf 6241755149) (lf 1157540564095877158) (lf 6241755149) (lf 6241755149)) (node (lf 1144046262788341966) (lf 1098969577939058700) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3506557) (lf 1071941381091901466) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92369178460297) (lf 5829873772398985314328) (lf 1071947978161668134) (lf 92369178460297)) (node (lf 1378133375436881971) (lf 9371927876426256826426) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 48934106587207) (lf 134156391817326) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061709118554334) (lf 747675611388231694) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 29138736029701) (lf 7600842270470639566876) (lf 1071972167417741362) (lf 29138736029701)) (node (lf 855787295844155546) (lf 1125988426924900364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003407855819) (lf 9224065665972369047560) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408159) (lf 891806189405683732) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614550798350) (lf 7896026205547059920926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 747686059164614682) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 1098956383799328780) (lf 2105561) (lf 2105561)) (node (lf 3359063) (lf 765694407944257558) (lf 3359063) (lf 3359063))) (node (node (lf 11745468587) (lf 6863008546213539004462) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1157536166317735978) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 76973733199884) (lf 139104933028083) (lf 139104933028083)) (node (lf 7822104113566684741648) (lf 945840592062660634) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 1155085) (lf 9297915701458217795608) (lf 1098993768940060710) (lf 1155085)) (node (lf 65424767508519) (lf 8855419057754612645974) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976631447) (lf 738667313829609480) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 1125977980355887118) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 7527109337371195686940) (lf 1098993771087544390) (lf 118209782210711)) (node (lf 12685107373) (lf 141296774037518) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 8781397851398063046664) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 108859570569236) (lf 3326251) (lf 3326251))) (node (node (lf 1319065) (lf 8855364983772758523934) (lf 1319065) (lf 1319065)) (node (lf 179226167279687) (lf 134151224377370) (lf 179226167279687) (lf 179226167279687)) (node (lf 16711999657) (lf 738672811656265740) (lf 16711999657) (lf 16711999657)) (node (lf 3285391) (lf 134150485884950) (lf 3285391) (lf 3285391))) (node (node (lf 11879686285) (lf 9298086850338686091310) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092016033906830) (lf 141300532297778) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1684415537923153974) (lf 9224317869750525509644) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 7526983229984559317008) (lf 1125991177314582566) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 1171471) (lf 9298059816646293913624) (lf 7453376411968333201450) (lf 1171471)) (node (lf 3825655849) (lf 88519813251080) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 7305550239107557474312) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 1125977980356444174) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 8043735265026314502172) (lf 134153975545930) (lf 32437673631771)) (node (lf 12819325103) (lf 17248321556) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 134149545803784) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 6125012669280108625942) (lf 3506497) (lf 3506497))) (node (node (lf 100067236446375) (lf 7822239234749645635624) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027399305) (lf 16375906337) (lf 14027399305) (lf 14027399305)) (node (lf 16913399980) (lf 747687707492532236) (lf 16913399980) (lf 16913399980)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633))) (node (node (lf 131403519221927) (lf 7822257256844736544822) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 141304022384690) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140467) (lf 5682272792713718054926) (lf 140204713140467) (lf 140204713140467)) (node (lf 6862999522521609830416) (lf 909835987386449990) (lf 6862999522521609830416) (lf 6862999522521609830416))))) (node (node (node (node (lf 40133315338245) (lf 8043708236831480463376) (lf 137449960325238) (lf 40133315338245)) (node (lf 3288670225) (lf 9372062982216054931510) (lf 3288670225) (lf 3288670225)) (node (lf 5973385237) (lf 141300801126474) (lf 5973385237) (lf 5973385237)) (node (lf 16980598973) (lf 945846091231412238) (lf 16980598973) (lf 16980598973))) (node (node (lf 44531361898505) (lf 9371657643955939688476) (lf 1125993373519233066) (lf 44531361898505)) (node (lf 33539064487979) (lf 1157518572118163468) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 6272568599774962565128) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424537) (lf 11006820372) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 6862963501421172195358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 90170759233558) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 9224443968341068857352) (lf 663585) (lf 663585)) (node (lf 3457359) (lf 7453232285785140805654) (lf 3457359) (lf 3457359))) (node (node (lf 101716168319113) (lf 9298122875837170237480) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980237) (lf 141303620091942) (lf 13758980237) (lf 13758980237)) (node (lf 1144045712428351662) (lf 7305676342096147333132) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3408255) (lf 7453376403172240179226) (lf 3408255) (lf 3408255)))) (node (node (node (lf 900812294652559497) (lf 7822122132363240767512) (lf 7453376409769309945894) (lf 900812294652559497)) (node (lf 1482805) (lf 8855392028460266979400) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1157562559160598638) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105473) (lf 7453250295785603809294) (lf 2105473) (lf 2105473))) (node (node (lf 10182981059645284720644) (lf 9371729701549977747484) (lf 134156391399474) (lf 10182981059645284720644)) (node (lf 1126003273486385306) (lf 725162012908371982) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675210) (lf 891802895300214792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 134151827439636) (lf 3211559) (lf 3211559))) (node (node (lf 122606218043535) (lf 8855274911780210950174) (lf 122606218043535) (lf 122606218043535)) (node (lf 5704851461) (lf 1157518573057687578) (lf 5704851461) (lf 5704851461)) (node (lf 9445732885817342951584) (lf 693631310173995020) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490139) (lf 134150485327894) (lf 3490139) (lf 3490139))) (node (node (lf 33538124898317) (lf 7600896323561772761134) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609439695047) (lf 1071950180607967274) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028021) (lf 8781541968785162420236) (lf 139104933028021) (lf 139104933028021)) (node (lf 5829873768000938803216) (lf 9224443978236673507354) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 42334217805837) (lf 6863008534118911098904) (lf 1071947978699030566) (lf 42334217805837)) (node (lf 65424633258023) (lf 9372026973210245202010) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917878962176150) (lf 7453115184498247565320) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3318163) (lf 9224263827654508593166) (lf 3318163) (lf 3318163))) (node (node (lf 963870386419859607) (lf 9150422815860589019164) (lf 1071965570885075014) (lf 963870386419859607)) (node (lf 16980091053) (lf 1157536164438687758) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 765686706799460360) (lf 14832853197) (lf 14832853197)) (node (lf 3195187) (lf 134153975185428) (lf 3195187) (lf 3195187))) (node (node (lf 98967590600869) (lf 8855419026968287068190) (lf 98967590600869) (lf 98967590600869)) (node (lf 126458200129735) (lf 1157562553523453978) (lf 126458200129735) (lf 126458200129735)) (node (lf 16174882985) (lf 675616917838544908) (lf 16174882985) (lf 16174882985)) (node (lf 3408241) (lf 765702106941571098) (lf 3408241) (lf 3408241))) (node (node (lf 12684992653) (lf 9298113871936450363438) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 115459526115378) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756377656) (lf 134149814796300) (lf 1693423836756377656) (lf 1693423836756377656)) (node (lf 7600815242275805528080) (lf 945849391242690602) (lf 7600815242275805528080) (lf 7600815242275805528080)))) (node (node (node (lf 43433863667727) (lf 9298239960631389061144) (lf 891806192627138602) (lf 43433863667727)) (node (lf 3825639449) (lf 134151224229896) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 1098956383530893320) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 1071939182068416532) (lf 3244303) (lf 3244303))) (node (node (lf 1270046982769180699) (lf 8855419025868775440412) (lf 1071972167954841682) (lf 1270046982769180699)) (node (lf 12819292319) (lf 93469293232148) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 7748524298456525225992) (lf 6375989279) (lf 6375989279)) (node (lf 3342661) (lf 8781343815899115896854) (lf 3342661) (lf 3342661))) (node (node (lf 126456052433063) (lf 8043618178033072422952) (lf 126456052433063) (lf 126456052433063)) (node (lf 1486237360290627659) (lf 11007172726) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1957999) (lf 909817294078165004) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 747682208457998362) (lf 3187075) (lf 3187075))) (node (node (lf 131403384971407) (lf 7896107283534492270646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1157540566243360838) (lf 1728595) (lf 1728595)) (node (lf 140204578857147) (lf 8781325797102559870990) (lf 140204578857147) (lf 140204578857147)) (node (lf 7896026197850478526480) (lf 108862657970246) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 40134926082057) (lf 8855391997673941401616) (lf 7748398214159633039398) (lf 40134926082057)) (node (lf 11879702697) (lf 8043699252721969889338) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 1157555960211685458) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243729007) (lf 1125990076326559758) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 82209907429036952849055752) (lf 7822176177757792567324) (lf 134153706717234) (lf 82209907429036952849055752)) (node (lf 32439015923739) (lf 945832893064945676) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 738675010411118600) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277083) (lf 891803990382395412) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 7600842271570151194654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 891801246972297238) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 738668413609689100) (lf 1827025) (lf 1827025)) (node (lf 3293523) (lf 747680009434742806) (lf 3293523) (lf 3293523))) (node (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 93469293297706) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 1098971776962347020) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3539327) (lf 891797396534116378) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1663117) (lf 6420178589958019465240) (lf 891803993603883046) (lf 1663117)) (node (lf 1387141674337476628) (lf 9372026963314640552008) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 52232641372183) (lf 17248977014) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056881) (lf 765690009897746446) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 6863008536317934354460) (lf 137455329034290) (lf 47830836387863)) (node (lf 4094124061) (lf 1157509776159227918) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 134151425556488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 111055640870932) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843072142) (lf 7600959365160463040542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 630789) (lf 141297579343898) (lf 630789) (lf 630789)) (node (lf 1892551) (lf 76969169551372) (lf 1892551) (lf 1892551)) (node (lf 3408225) (lf 9224263832052555104278) (lf 3408225) (lf 3408225))) (node (node (lf 11879686315) (lf 9297996778346138517550) (lf 11879686315) (lf 11879686315)) (node (lf 131406606491847) (lf 93469293854762) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135043461982863540) (lf 7748542315054057996300) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 7822122127965194256400) (lf 765703207124287526) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 9887797121271134789636) (lf 9371765728147973521432) (lf 1125991174495977510) (lf 9887797121271134789636)) (node (lf 93696104730989123407757334) (lf 1157502079175065608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 630578722541502472) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 9224281842053018107918) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210772) (lf 9298059818845317169180) (lf 1126008766682021958) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 134151224279054) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 8781415865796572561416) (lf 16980353237) (lf 16980353237)) (node (lf 3326259) (lf 115456640434196) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 9298239963929923944478) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 11007172658) (lf 4899528713) (lf 4899528713)) (node (lf 131956832010408) (lf 6272586616372495335436) (lf 131956832010408) (lf 131956832010408)) (node (lf 3506545) (lf 945846092036718618) (lf 3506545) (lf 3506545))) (node (node (lf 61026184060967) (lf 9371927869829187059758) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 141303216980018) (lf 7583965257) (lf 7583965257)) (node (lf 2056315) (lf 747675606019375118) (lf 2056315) (lf 2056315)) (node (lf 7600833256674315042832) (lf 1125993376337838122) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 1216014783430770703) (lf 6346391615862070296604) (lf 1098989371161919530) (lf 1216014783430770703)) (node (lf 8120639513) (lf 1157503178955145228) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 747672307484491784) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 84665750994964) (lf 3440913) (lf 3440913))) (node (node (lf 14698127515) (lf 9298239962830412316700) (lf 134156391465070) (lf 14698127515)) (node (lf 17114325151) (lf 108862456250388) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 9224263824355973709832) (lf 17114587355) (lf 17114587355)) (node (lf 3293511) (lf 765702106673135638) (lf 3293511) (lf 3293511))) (node (node (lf 1333096279248805926) (lf 8855337967672552390696) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 120410416455883) (lf 765703206922960934) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438094895) (lf 90169349685260) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277179) (lf 7748398207562563272730) (lf 3277179) (lf 3277179))) (node (node (lf 7010555477762724118670) (lf 8855364996966898057270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 185823505580115) (lf 108862456643654) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144052860663316666) (lf 6125012664882062114830) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 7822257235954015617040) (lf 134153975922762) (lf 7822257235954015617040) (lf 7822257235954015617040)))))) (node (node (node (node (node (lf 872488965) (lf 7822320286348798918672) (lf 115459727736914) (lf 872488965)) (node (lf 8781505959233624260750) (lf 9371900852629469298742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954121427) (lf 1126008767151816774) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1711438235534573628) (lf 1098962981003411470) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 13892968591) (lf 7600770212876601507868) (lf 945849388155682858) (lf 13892968591)) (node (lf 12416622761) (lf 1157509776025010188) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 945830694041583624) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227925) (lf 93469494558740) (lf 3227925) (lf 3227925))) (node (node (lf 981886983952629915) (lf 7379454321087469649950) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 16375881748) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 9224281838754483224584) (lf 17114587343) (lf 17114587343)) (node (lf 3195211) (lf 1071946881334886422) (lf 3195211) (lf 3195211))) (node (node (lf 92919941079177) (lf 9298086847040151207976) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241755211) (lf 909818394999078950) (lf 6241755211) (lf 6241755211)) (node (lf 140203907735783) (lf 7453232280287582666764) (lf 140203907735783) (lf 140203907735783)) (node (lf 3416479) (lf 891797393312727066) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 9298239956233342550032) (lf 891803990382493734) (lf 92919001391241)) (node (lf 16174686353) (lf 8855419042361449857082) (lf 16174686353) (lf 16174686353)) (node (lf 134155184283858) (lf 1126015363751493665) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204578824415) (lf 7748380186566983991310) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15944596496389) (lf 8043555121041219354652) (lf 134153975185458) (lf 15944596496389)) (node (lf 138001528610987) (lf 134151224262668) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003676356819) (lf 8781343808202534502408) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473693) (lf 91267384262676) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915343) (lf 6863008537417445982238) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 1125988427595989014) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 7453124193896525578252) (lf 2105565) (lf 2105565)) (node (lf 3473749) (lf 7748398205363540017174) (lf 3473749) (lf 3473749))) (node (node (lf 163831125213227) (lf 9371783753541599313964) (lf 163831125213227) (lf 163831125213227)) (node (lf 43435743043599) (lf 1157533967294447658) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 945832893065084940) (lf 16443662547) (lf 16443662547)) (node (lf 6862873421732043227152) (lf 909811795043631130) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 1663131) (lf 8043492068447412797464) (lf 909818392113397798) (lf 1663131)) (node (lf 134153036562613) (lf 9298239990318203011150) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 630578715964833800) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 1071934784022134798) (lf 3162371) (lf 3162371))) (node (node (lf 1252047979033116695) (lf 8855256896282189807644) (lf 909835984299442246) (lf 1252047979033116695)) (node (lf 8389107757) (lf 765700456868823054) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 7305658325498614562824) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 137447141163028) (lf 3244331) (lf 3244331))) (node (node (lf 270353) (lf 8043699237328807100446) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157540563290570778) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081639) (lf 134149813993484) (lf 16712081639) (lf 16712081639)) (node (lf 3539297) (lf 1099009161029337110) (lf 3539297) (lf 3539297))) (node (node (lf 11611234445) (lf 7896134300734210031662) (lf 11611234445) (lf 11611234445)) (node (lf 8781587041621250719886) (lf 108856349179937) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440148023) (lf 8781596011980690964492) (lf 66528440148023) (lf 66528440148023)) (node (lf 6346391609265000529936) (lf 1071947981786038310) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 112711552868493) (lf 7822320290746845429784) (lf 134151827505194) (lf 112711552868493)) (node (lf 101167352037526) (lf 747686057956655112) (lf 101167352037526) (lf 101167352037526)) (node (lf 8120901705) (lf 6124958618387998687240) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 1071934784559497230) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576584) (lf 8855364982673246896156) (lf 1099009164518998090) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 88520752545812) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 909801896485994504) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 16375529492) (lf 3408193) (lf 3408193))) (node (node (lf 161631833489447) (lf 9297942731852075089960) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399367) (lf 141300801503306) (lf 14027399367) (lf 14027399367)) (node (lf 16174915757) (lf 1098962980869193740) (lf 16174915757) (lf 16174915757)) (node (lf 3309943) (lf 6272640667264605274138) (lf 3309943) (lf 3309943))) (node (node (lf 34637770711055) (lf 8043618184630142189620) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 17247944754) (lf 16174948559) (lf 16174948559)) (node (lf 1702429936701104186) (lf 134149948211214) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 8043564121643404345360) (lf 16375906354) (lf 8043564121643404345360) (lf 8043564121643404345360))))) (node (node (node (node (lf 106501) (lf 9298059812248247402512) (lf 1126030759733182574) (lf 106501)) (node (lf 3288719377) (lf 9150666024534118629430) (lf 3288719377) (lf 3288719377)) (node (lf 133055538446547) (lf 134153975898186) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980599029) (lf 90169483345934) (lf 16980599029) (lf 16980599029))) (node (node (lf 9346855575561) (lf 8855148809891132719132) (lf 9224443987032766529578) (lf 9346855575561)) (node (lf 16711622825) (lf 1157516373094875148) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694859) (lf 1125974681820758024) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293463) (lf 115459727441940) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025421) (lf 8043537107742221467678) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 137449758998548) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 9224317867551502254088) (lf 778329) (lf 778329)) (node (lf 3342667) (lf 6272640665065582018582) (lf 3342667) (lf 3342667))) (node (node (lf 11342766217) (lf 9298113868637915480104) (lf 11342766217) (lf 11342766217)) (node (lf 12249052440094493458444) (lf 1071947981584711718) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1144046262788341934) (lf 747674511876603916) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539325) (lf 134150753763354) (lf 3539325) (lf 3539325)))) (node (node (node (lf 109961364504713) (lf 6715317487938654404632) (lf 134151559069734) (lf 109961364504713)) (node (lf 168228903354419) (lf 9372026955618059157562) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426915254343) (lf 141303620681838) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153061709118423230) (lf 9224119712466432475150) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 46732801155093) (lf 7822203199355556839452) (lf 134154512121906) (lf 46732801155093)) (node (lf 1126004373065261226) (lf 1125976881314611212) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 120410684874907) (lf 747687707224096776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473695) (lf 909820588183601172) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614550765582) (lf 7527109338470707314718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 630857) (lf 1157516374034399258) (lf 630857) (lf 630857)) (node (lf 1777825) (lf 639588120819515404) (lf 1777825) (lf 1777825)) (node (lf 3424599) (lf 9224137731262988501014) (lf 3424599) (lf 3424599))) (node (node (lf 102266259734699) (lf 7379517380278345973806) (lf 102266259734699) (lf 102266259734699)) (node (lf 100949364644900102929432590) (lf 945849385739436065) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320629) (lf 1125976880844259340) (lf 136905641320629) (lf 136905641320629)) (node (lf 7895891089861657165840) (lf 9224317877447106904090) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 24740957921293) (lf 7600842268271616311320) (lf 945847189132427302) (lf 24740957921293)) (node (lf 34638307680295) (lf 9150666042126304673878) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 6272523563778688778248) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 8781541969884674048014) (lf 3260675) (lf 3260675))) (node (node (lf 100066162573463) (lf 7822257242551085383708) (lf 945864781318471750) (lf 100066162573463)) (node (lf 12685058221) (lf 891801246435426318) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1098969577670623240) (lf 8389369933) (lf 8389369933)) (node (lf 3391789) (lf 1126008766681628692) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 9371873817837565493278) (lf 1319057) (lf 1319057)) (node (lf 179226167328839) (lf 141303619993626) (lf 179226167328839) (lf 179226167328839)) (node (lf 15503794345) (lf 6124994649384040972300) (lf 15503794345) (lf 15503794345)) (node (lf 3309935) (lf 1126034057328541718) (lf 3309935) (lf 3309935))) (node (node (lf 103915460010125) (lf 9371873826633658515502) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 111061479538738) (lf 1712209) (lf 1712209)) (node (lf 1684412239320891446) (lf 1099009160358248460) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 7600770206279531741200) (lf 93469494624298) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 25840603766799) (lf 8855364980474223640600) (lf 7748524317148222898218) (lf 25840603766799)) (node (lf 3825655833) (lf 891801246032773128) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 7453124191697502322696) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 747680004065902612) (lf 3326221) (lf 3326221))) (node (node (lf 50029859676187) (lf 8855392004271011168284) (lf 1126034060818202698) (lf 50029859676187)) (node (lf 12819325087) (lf 91270269943828) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 74774709944328) (lf 8523604055) (lf 8523604055)) (node (lf 3522881) (lf 6272586621870053474326) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981531660455) (lf 8855256902879259574312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 16375906465) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16107798700) (lf 765702106002046988) (lf 16107798700) (lf 16107798700)) (node (lf 3449251) (lf 7748380193164053757978) (lf 3449251) (lf 3449251))) (node (node (lf 131403519221903) (lf 8043618185729653817398) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 909835987185123398) (lf 14027432081) (lf 14027432081)) (node (lf 139105067229403) (lf 738672811790483470) (lf 139105067229403) (lf 139105067229403)) (node (lf 8043591143241168617488) (lf 945864784405479494) (lf 8043591143241168617488) (lf 8043591143241168617488))))) (node (node (node (node (lf 22541666230281) (lf 9298086833846011674640) (lf 765703199473877030) (lf 22541666230281)) (node (lf 7583703081) (lf 9372080996614564446262) (lf 7583703081) (lf 7583703081)) (node (lf 6241820693) (lf 1126010968322555978) (lf 6241820693) (lf 6241820693)) (node (lf 16980353213) (lf 1071946880798015502) (lf 16980353213) (lf 16980353213))) (node (node (lf 44531361882121) (lf 6715371533333206204444) (lf 909835981346619442) (lf 44531361882121)) (node (lf 67624059232283) (lf 88520081686540) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 7453160220494521352200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 137449960325140) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 7527046288075924013086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 747686058896179222) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 134149546360840) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195219) (lf 7748380190965030502422) (lf 3195219) (lf 3195219))) (node (node (lf 12416524453) (lf 9371909852132142661672) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 141298385207334) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 7453250294686092181516) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 7748524308352129875994) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1171597) (lf 7895909108658213191704) (lf 7748524314949199642662) (lf 1171597)) (node (lf 31339638579221) (lf 9298113886230101524552) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 16375529505) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056895) (lf 7748398200965493506062) (lf 1056895) (lf 1056895))) (node (node (lf 10182981059645553156100) (lf 6862999529118679597084) (lf 130849803452466) (lf 10182981059645553156100)) (node (lf 1126004372998013082) (lf 693632410155433998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8191345281055680184474) (lf 909817293809729544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227943) (lf 93466407550996) (lf 3227943) (lf 3227943))) (node (node (lf 7010483411371519295630) (lf 9150422816960100646942) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 598021) (lf 84665751052314) (lf 598021) (lf 598021)) (node (lf 1990887) (lf 90169348882444) (lf 1990887) (lf 1990887)) (node (lf 3539291) (lf 82471291338774) (lf 3539291) (lf 3539291))) (node (node (lf 11068316686594672508940) (lf 8043618181331607306286) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405532717255) (lf 1157555957527330858) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641074869) (lf 1098987170125365260) (lf 136905641074869) (lf 136905641074869)) (node (lf 6420169578360718196752) (lf 134150754320410) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 9887652997286160605188) (lf 7379517368183718068248) (lf 9224443984833743274022) (lf 9887652997286160605188)) (node (lf 65424633258007) (lf 9372063014101892137072) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962077846) (lf 7748263089678137262088) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326211) (lf 7748542316153569624078) (lf 3326211) (lf 3326211))) (node (node (lf 117659959279767) (lf 9297996768450533867548) (lf 9224444002425929318470) (lf 117659959279767)) (node (lf 1564735) (lf 945844441963970574) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 7305676339897124077576) (lf 16980353243) (lf 16980353243)) (node (lf 3227955) (lf 111058593857556) (lf 3227955) (lf 3227955))) (node (node (lf 11544101029) (lf 9150566932148176764958) (lf 11544101029) (lf 11544101029)) (node (lf 126458200178887) (lf 91270472278054) (lf 126458200178887) (lf 126458200178887)) (node (lf 16711753897) (lf 9224047653772882788364) (lf 16711753897) (lf 16711753897)) (node (lf 3441009) (lf 90170288652314) (lf 3441009) (lf 3441009))) (node (node (lf 6936768500368374268044) (lf 9371900848231422787630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465169) (lf 115457378631730) (lf 5436465169) (lf 5436465169)) (node (lf 16712114393) (lf 1126034056657453068) (lf 16712114393) (lf 16712114393)) (node (lf 8855193839290336739344) (lf 1071950180809293866) (lf 8855193839290336739344) (lf 8855193839290336739344)))) (node (node (node (lf 1215997190170869775) (lf 9372026936926361485336) (lf 9224263843047671382058) (lf 1215997190170869775)) (node (lf 8120639541) (lf 88519813808136) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 639585921796259848) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 90170288455700) (lf 3293455) (lf 3293455))) (node (node (lf 1270064574955225115) (lf 9150566931048665137180) (lf 9224444009022999085138) (lf 1270064574955225115)) (node (lf 17114325175) (lf 3355713556) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 8781541966586139164680) (lf 8523603999) (lf 8523603999)) (node (lf 3211591) (lf 693636813906198550) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 9371783751342576058408) (lf 1384489) (lf 1384489)) (node (lf 181424653697099) (lf 17248321654) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826572574799) (lf 945846091097194508) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195259) (lf 9224119719063502241818) (lf 3195259) (lf 3195259))) (node (node (lf 105015105872015) (lf 9371846809433940754486) (lf 105015105872015) (lf 105015105872015)) (node (lf 50033618231379) (lf 1071965573770756166) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204578660539) (lf 1098960781980123150) (lf 140204578660539) (lf 140204578660539)) (node (lf 9297978747454954586128) (lf 1126008769500627014) (lf 9297978747454954586128) (lf 9297978747454954586128))))) (node (node (node (node (lf 9740061028098951421956) (lf 9298113855443775946768) (lf 8781415882289246978086) (lf 9740061028098951421956)) (node (lf 11879702673) (lf 8043708259921224646714) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 134154512121889) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243728991) (lf 6272640660667535507470) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 79724190736521) (lf 8043537106642709839900) (lf 108859570569266) (lf 79724190736521)) (node (lf 67623924949035) (lf 945844441829752844) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 6272586614173472079880) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293467) (lf 909818389160312852) (lf 3293467) (lf 3293467))) (node (node (lf 990895282853224588) (lf 8043564129339985739806) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105533) (lf 909815645481811990) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 6124958620587021942796) (lf 2105567) (lf 2105567)) (node (lf 3342675) (lf 9224119716864478986262) (lf 3342675) (lf 3342675))) (node (node (lf 1400875) (lf 9372080988917983051816) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 93467145814058) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974511) (lf 765688910386118668) (lf 1974511) (lf 1974511)) (node (lf 5756068777307456864272) (lf 9224263834251578359834) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 1269903) (lf 6862900447727854010392) (lf 9224263840848648126502) (lf 1269903)) (node (lf 134702591025317) (lf 8855392031758801862734) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 137455329353850) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 9224137726864941989902) (lf 2105599) (lf 2105599))) (node (node (lf 47832447000599) (lf 7527091322972686172188) (lf 137447141720114) (lf 47832447000599)) (node (lf 8389107771) (lf 90170759168014) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 90169081249800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424553) (lf 115454224252948) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 7896107270340352737310) (lf 1318945) (lf 1318945)) (node (lf 696325) (lf 891801247240732698) (lf 696325) (lf 696325)) (node (lf 1892519) (lf 891789696731086860) (lf 1892519) (lf 1892519)) (node (lf 3440993) (lf 8781559988681230073878) (lf 3440993) (lf 3440993))) (node (node (lf 103915460059301) (lf 9371783754641110941742) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439662223) (lf 141298653642794) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135041812513849524) (lf 8781559983183671934988) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 8043483056850111528976) (lf 91270471368742) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 11611021453) (lf 7527109335172172431384) (lf 891806189405749290) (lf 11611021453)) (node (lf 101717107859607) (lf 725157614459142152) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 9224002615577585745928) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 8781596013080202592270) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107210760) (lf 7822338307344378200092) (lf 8781596046065551425610) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 88520216461326) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1098971776693911560) (lf 16980353229) (lf 16980353229)) (node (lf 3391797) (lf 1126015363751493652) (lf 3391797) (lf 3391797))) (node (node (lf 30239724216359) (lf 9372026940224896368670) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 17248321586) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878521512) (lf 693631311784656908) (lf 136354878521512) (lf 136354878521512)) (node (lf 3539313) (lf 1071946881603321882) (lf 3539313) (lf 3539313))) (node (node (lf 34637770743847) (lf 9298239972726016966702) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436416017) (lf 16374972449) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979483) (lf 765690004797292558) (lf 69827377979483) (lf 69827377979483)) (node (lf 7379481334988652527632) (lf 108862657577010) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 13892722831) (lf 6641539521041959993372) (lf 909820591136653354) (lf 13892722831)) (node (lf 12416639157) (lf 88520081440780) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 765686706262409224) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 891797393312530452) (lf 3457297) (lf 3457297))) (node (node (lf 120409073885339) (lf 9372026939125384740892) (lf 1126034063234121838) (lf 120409073885339)) (node (lf 9371806279240076607646) (lf 111061479538708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 7748542312855034740744) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 90170020216854) (lf 3342663) (lf 3342663))) (node (node (lf 10920724719606218145800) (lf 9298059825442386935848) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893214411) (lf 1157518573862993958) (lf 13893214411) (lf 13893214411)) (node (lf 1648386740367253582) (lf 1125990076192342028) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3309947) (lf 8781415875692177211418) (lf 3309947) (lf 3309947))) (node (node (lf 8781505959783715651750) (lf 9150512902146787754038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 185823505596499) (lf 108860309160006) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135045111048782010) (lf 6272586617472006963214) (lf 1135045111048782010) (lf 1135045111048782010)) (node (lf 8043618164838932889616) (lf 111061681225802) (lf 8043618164838932889616) (lf 8043618164838932889616)))))) (node (node (node (node (node (lf 1409359877) (lf 7896107262643771342864) (lf 1126015366570393682) (lf 1409359877)) (node (lf 1450033) (lf 8855401025763917086774) (lf 1450033) (lf 1450033)) (node (lf 119861130461395) (lf 1157562556476244038) (lf 119861130461395) (lf 119861130461395)) (node (lf 14020102025499227422780) (lf 9224065669270903930894) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 113811198828687) (lf 7822131141761518780444) (lf 9224317886243199926314) (lf 113811198828687)) (node (lf 12416622745) (lf 90170759151628) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978075) (lf 1071931485487005704) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277077) (lf 11006263316) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 7600815249972386922526) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 17248976916) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 8781596009781667708936) (lf 14966972575) (lf 14966972575)) (node (lf 3244363) (lf 134151425671190) (lf 3244363) (lf 3244363))) (node (node (lf 11342766245) (lf 9371873823335123632168) (lf 11342766245) (lf 11342766245)) (node (lf 5167996941) (lf 909818392851595302) (lf 5167996941) (lf 5167996941)) (node (lf 132507191861423) (lf 7748380185467472363532) (lf 132507191861423) (lf 132507191861423)) (node (lf 3441021) (lf 909811792090644506) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187435657) (lf 9372026932528314974224) (lf 909818389160411174) (lf 110511187435657)) (node (lf 32439284441139) (lf 9150566947541339553850) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184308437) (lf 1126015364221583442) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204578824383) (lf 8781397854696597929998) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29139004497941) (lf 9297933718055750565916) (lf 111058593857586) (lf 29139004497941)) (node (lf 138001528610971) (lf 141303619878924) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356811) (lf 1098962980600758280) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490077) (lf 1125991174495322132) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431771) (lf 7379517371482252951582) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 90170759266330) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 7748272099076415275020) (lf 1810593) (lf 1810593)) (node (lf 3490133) (lf 8781415873493153955862) (lf 3490133) (lf 3490133))) (node (node (lf 163831125229611) (lf 7822338316140471222316) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197556239) (lf 909820588183601185) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 1071933684510507020) (lf 16846315731) (lf 16846315731)) (node (lf 7379382255796850196496) (lf 9224281848650087874586) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 1663147) (lf 9297870665461944008728) (lf 9224281855247157641254) (lf 1663147)) (node (lf 1499191) (lf 9372062995410194464846) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 5534653800828964536328) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 134149948456974) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 9297978754052024352796) (lf 9224281872839343685702) (lf 118208171548823)) (node (lf 8389107741) (lf 1157518572252381198) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 7453232278088559411208) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 909835981346619412) (lf 3260715) (lf 3260715))) (node (node (lf 1319071) (lf 7896134291938117009438) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 1071945232335880218) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175128745) (lf 76973732954124) (lf 16175128745) (lf 16175128745)) (node (lf 3211631) (lf 1071939182606008342) (lf 3211631) (lf 3211631))) (node (node (lf 97318390243469) (lf 8043708253324154880046) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 108862456250418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826975031351) (lf 1098993767195230220) (lf 69826975031351) (lf 69826975031351)) (node (lf 6862900443329807499280) (lf 134151560003622) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 112711552966797) (lf 7896107267041817853976) (lf 93466407616554) (lf 112711552966797)) (node (lf 855785096552431766) (lf 765686706262515720) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973286937) (lf 6272532570977943535624) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 9224443971639603740686) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320454280) (lf 9371873816738053865500) (lf 1071967769908330570) (lf 972878685320454280)) (node (lf 8523341855) (lf 88521021014036) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 945830694041829384) (lf 8523604059) (lf 8523604059)) (node (lf 3440961) (lf 137447141720084) (lf 3440961) (lf 3440961))) (node (node (lf 161631833538599) (lf 9371729708147047514152) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270279) (lf 115459728089170) (lf 14564270279) (lf 14564270279)) (node (lf 16980222125) (lf 693631316348059660) (lf 16980222125) (lf 16980222125)) (node (lf 3342711) (lf 747682203894595610) (lf 3342711) (lf 3342711))) (node (node (lf 61026049777679) (lf 9371783757939645825076) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 137449758998578) (lf 14027448465) (lf 14027448465)) (node (lf 1702428837122097210) (lf 78073244581902) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 8855220860888101011472) (lf 11006820402) (lf 8855220860888101011472) (lf 8855220860888101011472))))) (node (node (node (node (lf 172037) (lf 7600977371862391160848) (lf 16375906422) (lf 172037)) (node (lf 7583703087) (lf 9298239977124063477814) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 134153975636042) (lf 1744981) (lf 1744981)) (node (lf 139105067245757) (lf 891802895702867982) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26939175854093) (lf 9150296715071022415900) (lf 134151828062250) (lf 26939175854093)) (node (lf 16711622809) (lf 765688905285771276) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 738672811387830280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 130852890460180) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069837) (lf 8855193846986918133790) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 137447611514900) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 1099009160089813000) (lf 778273) (lf 778273)) (node (lf 3391821) (lf 747680004871340054) (lf 3391821) (lf 3391821))) (node (node (lf 97318121808009) (lf 9371900844932887904296) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432139) (lf 1157555957258895398) (lf 14027432139) (lf 14027432139)) (node (lf 1080995317645164718) (lf 9224119711366920847372) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3359103) (lf 84670314594330) (lf 3359103) (lf 3359103)))) (node (node (node (lf 109962438246537) (lf 6862891440528599253016) (lf 91267384360998) (lf 109962438246537)) (node (lf 168229171789875) (lf 8855365006862502707272) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426915254295) (lf 130852689199214) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099197104318) (lf 765690005334343694) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 46732801187861) (lf 8855220867485170778140) (lf 115456640434226) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 1157562552583929868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 765702105733611528) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490079) (lf 945849385739436052) (lf 3490079) (lf 3490079))) (node (node (lf 87421577519247) (lf 7822257243650597011486) (lf 87421577519247) (lf 87421577519247)) (node (lf 5167980549) (lf 765696601867165722) (lf 5167980549) (lf 5167980549)) (node (lf 2105553) (lf 9224011624975863758860) (lf 2105553) (lf 2105553)) (node (lf 3473751) (lf 909809593067388950) (lf 3473751) (lf 3473751))) (node (node (lf 1417261) (lf 7600878309163263246382) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 945849391041364010) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664576181) (lf 7453376395475658784780) (lf 139104664576181) (lf 139104664576181)) (node (lf 8043465042451602014224) (lf 1099009161297772570) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 42333143965709) (lf 8855220865286147522584) (lf 9224317884044176670758) (lf 42333143965709)) (node (lf 65425170161715) (lf 9298239994716249522262) (lf 65425170161715) (lf 65425170161715)) (node (lf 122609976533143) (lf 630578717978099720) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 1098987170259582990) (lf 3285391) (lf 3285391))) (node (node (lf 117658348617879) (lf 8043618171436002656284) (lf 9224317901636362715206) (lf 117658348617879)) (node (lf 16980091061) (lf 1157533965415399438) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 747672312853348360) (lf 8389369885) (lf 8389369885)) (node (lf 3457325) (lf 945866977925742612) (lf 3457325) (lf 3457325))) (node (node (lf 99517413531813) (lf 8855392005370522796062) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 88521021767706) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16712081609) (lf 675616913275142156) (lf 16712081609) (lf 16712081609)) (node (lf 3342703) (lf 1125982378402955286) (lf 3342703) (lf 3342703))) (node (node (lf 12684992677) (lf 8043735274921919152174) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 141300800766002) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537855774774) (lf 1071933685047869452) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 8043492064049366286352) (lf 891806195714146346) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 43432789811215) (lf 8855401009271242670104) (lf 8781541985277836836906) (lf 43432789811215)) (node (lf 8120639543) (lf 909815644542287880) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 7748272096877392019464) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 765694402843820052) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 9371900838335818137628) (lf 1126010965705277514) (lf 50031738724379)) (node (lf 17114325179) (lf 141298384551956) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1125974681821003784) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 693636809342795798) (lf 3547567) (lf 3547567))) (node (node (lf 126455515512999) (lf 9297978760649094119464) (lf 126455515512999) (lf 126455515512999)) (node (lf 1663051) (lf 16375906433) (lf 1663051) (lf 1663051)) (node (lf 16913105068) (lf 90169349128204) (lf 16913105068) (lf 16913105068)) (node (lf 3473785) (lf 8781397861293667696666) (lf 3473785) (lf 3473785))) (node (node (lf 105015105904807) (lf 9371783759039157452854) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027399313) (lf 1157536168196784198) (lf 14027399313) (lf 14027399313)) (node (lf 139105067229371) (lf 6124994650483552600078) (lf 139105067229371) (lf 139105067229371)) (node (lf 7379517363785671557136) (lf 1071965573972082758) (lf 7379517363785671557136) (lf 7379517363785671557136))))) (node (node (node (node (lf 40133852274697) (lf 9371873810140984098832) (lf 7305676356389798494246) (lf 40133852274697)) (node (lf 7583703057) (lf 7822320309438543102010) (lf 7583703057) (lf 7583703057)) (node (lf 12544200349672429731860) (lf 1126010966175072330) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445872513900345000124) (lf 134151425605646) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 82209907429036952849072140) (lf 6862945485923151052828) (lf 945864778902454322) (lf 82209907429036952849072140)) (node (lf 34638576115755) (lf 891801246301208588) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357895706) (lf 8781325793804024987656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522841) (lf 765703198936973332) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 8043555122140730982430) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105535) (lf 765700457405693974) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1126034056389017608) (lf 1827037) (lf 1827037)) (node (lf 3227987) (lf 8781397859094644441110) (lf 3227987) (lf 3227987))) (node (node (lf 11342749833) (lf 9371927866530652176424) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 1157562554328760358) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723024) (lf 7748398199865981878284) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3473791) (lf 8781541976481743814682) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1269901) (lf 8043483061248158040088) (lf 8781541983078813581350) (lf 1269901)) (node (lf 33538661834773) (lf 8855401035659521736776) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 16375881846) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056893) (lf 8781415869095107444750) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 7822230220953321111580) (lf 1126030756914511922) (lf 1237015)) (node (lf 4094124085) (lf 725164211931660302) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 945846090828759048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 1125993373518610452) (lf 3260711) (lf 3260711))) (node (node (lf 8191075032088930599054) (lf 9297996769550045495326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 696397) (lf 88521021210650) (lf 696397) (lf 696397)) (node (lf 1982694) (lf 747674506507747340) (lf 1982694) (lf 1982694)) (node (lf 3318163) (lf 1125982378402398230) (lf 3318163) (lf 3318163))) (node (node (lf 1351112876781576204) (lf 8855274920576303972398) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 113813078204559) (lf 134151828414506) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 891789699952721932) (lf 139104664330421) (lf 139104664330421)) (node (lf 6862891436130552741904) (lf 1126034057596977178) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 9887797112474236461060) (lf 8855256894083166552088) (lf 134151559626790) (lf 9887797112474236461060)) (node (lf 65425170161703) (lf 9372081028500401651824) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 8781280757807751200776) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 1098989369282871310) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 9371783744745506291740) (lf 134153707110470) (lf 1253401)) (node (lf 4228341815) (lf 1071945231530573838) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 7453250292487068925960) (lf 14832853149) (lf 14832853149)) (node (lf 3277107) (lf 1126010965704917012) (lf 3277107) (lf 3277107))) (node (node (lf 12080971941) (lf 9298140884738121613342) (lf 12080971941) (lf 12080971941)) (node (lf 1646665) (lf 141298385584166) (lf 1646665) (lf 1646665)) (node (lf 136355549855944) (lf 738675010679554060) (lf 136355549855944) (lf 136355549855944)) (node (lf 3457393) (lf 891802896508174362) (lf 3457393) (lf 3457393))) (node (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 141301337702450) (lf 5436448841) (lf 5436448841)) (node (lf 16712114361) (lf 1125976880844816396) (lf 16712114361) (lf 16712114361)) (node (lf 9371702673355143708688) (lf 134151828439082) (lf 9371702673355143708688) (lf 9371702673355143708688)))) (node (node (node (lf 1216014782356914191) (lf 9372080980121890029592) (lf 7748542331546732412970) (lf 1216014782356914191)) (node (lf 3825541145) (lf 1125988426656464904) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 9224011622776840503304) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 747682203089190932) (lf 3375377) (lf 3375377))) (node (node (lf 1270064576834273307) (lf 9298140883638609985564) (lf 134154512416850) (lf 1270064576834273307)) (node (lf 12819226783) (lf 10804936724) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 1098987169856929800) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 9224065673668950442006) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663433) (lf 7600959370658021179432) (lf 26940786663433) (lf 26940786663433)) (node (lf 181425459003467) (lf 137449960644730) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826572574767) (lf 1071946880663797772) (lf 69826572574767) (lf 69826572574767)) (node (lf 3219847) (lf 765696602404110362) (lf 3219847) (lf 3219847))) (node (node (lf 131404458746023) (lf 7896134305132256542774) (lf 131404458746023) (lf 131404458746023)) (node (lf 1522266157846528083) (lf 1157555959406379078) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052860663513306) (lf 675618017350172686) (lf 1144052860663513306) (lf 1144052860663513306)) (node (lf 9371765723749927010320) (lf 945866983428735050) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 9740205143287027277828) (lf 9298122862643030704144) (lf 1098971778707177510) (lf 9740205143287027277828)) (node (lf 16174686383) (lf 9371873833230728282170) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315090) (lf 134154512506962) (lf 120960776315090) (lf 120960776315090)) (node (lf 115457138711704186634616894) (lf 747675606824828942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 114908697043081) (lf 9297915703657241051164) (lf 1126008766681628722) (lf 114908697043081)) (node (lf 67623924949019) (lf 945832896219463692) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 693629112761401352) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326235) (lf 945847186716147732) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 1071945232067444758) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 6272532573176966791180) (lf 1826977) (lf 1826977)) (node (lf 3375445) (lf 765694403380854806) (lf 3375445) (lf 3375445))) (node (node (lf 32438747504683) (lf 7527055302971760164908) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 141298653085738) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974481) (lf 9224137725765430362124) (lf 1974481) (lf 1974481)) (node (lf 5829855753602429288464) (lf 7748542322750639390746) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 1400975) (lf 7379409281792660979736) (lf 7748542329347709157414) (lf 1400975)) (node (lf 134702859460773) (lf 8855401038958056620110) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 141304023384186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105597) (lf 891790796242960398) (lf 2105597) (lf 2105597))) (node (node (lf 47832447049751) (lf 7600878299267658596380) (lf 7748542346939895201862) (lf 47832447049751)) (node (lf 4094074909) (lf 747686058359308302) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 1125990075923906568) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 130849266090004) (lf 3457321) (lf 3457321))) (node (node (lf 270367) (lf 8855337962174994251806) (lf 270367) (lf 270367)) (node (lf 1459212463857270788) (lf 909815645750247450) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16040911047) (lf 909804095509004300) (lf 16040911047) (lf 16040911047)) (node (lf 3473761) (lf 1098989369819742230) (lf 3473761) (lf 3473761))) (node (node (lf 95119232770189) (lf 7600959373956556062766) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1125993373518610465) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982617780) (lf 1098989369148653580) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 8855139796094808195088) (lf 891803996690890790) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 13758505101) (lf 7822257240352062128152) (lf 909820588183666730) (lf 13758505101)) (node (lf 105015642742935) (lf 88519813005320) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 639585915219591176) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 1098993767329447950) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107194376) (lf 7896125283639350624284) (lf 1098993771355979850) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 141296774594574) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 765686711362863112) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 134156391399444) (lf 3522871) (lf 3522871))) (node (node (lf 1324087980348211239) (lf 6715398561528040243240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436416009) (lf 108862658322502) (lf 5436416009) (lf 5436416009)) (node (lf 136355549610152) (lf 7305604284502109274124) (lf 136355549610152) (lf 136355549610152)) (node (lf 3211639) (lf 134151425703962) (lf 3211639) (lf 3211639))) (node (node (lf 25841409253391) (lf 9372026949020989390894) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 16375881778) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979451) (lf 78068681179150) (lf 69827377979451) (lf 69827377979451)) (node (lf 7527055287578597376016) (lf 111061680865330) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 113811198713999) (lf 6715326497336932417564) (lf 9224281857446180896810) (lf 113811198713999)) (node (lf 12416639145) (lf 725162012774154252) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 74770146295816) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 909811792090447892) (lf 3490065) (lf 3490065))) (node (node (lf 14698143899) (lf 9372062967922403770396) (lf 1126030756914577518) (lf 14698143899)) (node (lf 516145) (lf 115454224113684) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 8781559980984648679432) (lf 14967038159) (lf 14967038159)) (node (lf 3490121) (lf 891802896239738902) (lf 3490121) (lf 3490121))) (node (node (lf 1333096279248805896) (lf 7822347321140702724136) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 14698520779) (lf 91270270042150) (lf 14698520779) (lf 14698520779)) (node (lf 1648386740367253550) (lf 6272640659568023879692) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3342715) (lf 1098971777901871130) (lf 3342715) (lf 3342715))) (node (node (lf 8781442908838841073806) (lf 9298086854736732602422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120410953392339) (lf 141300532691014) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052310303523002) (lf 693632411296284686) (lf 1144052310303523002) (lf 1144052310303523002)) (node (lf 9297996761853464100880) (lf 1126010968523882570) (lf 9297996761853464100880) (lf 9297996761853464100880)))))) (node (node (node (node (node (lf 73733) (lf 8043681215233716191248) (lf 134156391841902) (lf 73733)) (node (lf 3288719405) (lf 9298122883533751631926) (lf 3288719405) (lf 3288719405)) (node (lf 133055269994707) (lf 1071967772794011722) (lf 133055269994707) (lf 133055269994707)) (node (lf 14020102025499227422780) (lf 747687707626749966) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 927837191354318991) (lf 7895918118056491204636) (lf 1099009162371514410) (lf 927837191354318991)) (node (lf 16711622837) (lf 141298251169804) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195851) (lf 134149545558024) (lf 67626341195851) (lf 67626341195851)) (node (lf 3211543) (lf 108862657576980) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 7822176178857304195102) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 10805493780) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 1098993766926794760) (lf 17114587295) (lf 17114587295)) (node (lf 3260747) (lf 90170020773910) (lf 3260747) (lf 3260747))) (node (node (lf 11879653543) (lf 7896161319033439420456) (lf 11879653543) (lf 11879653543)) (node (lf 5436448781) (lf 1157536166049300518) (lf 5436448781) (lf 5436448781)) (node (lf 131407143362735) (lf 8781397853597086302220) (lf 131407143362735) (lf 131407143362735)) (node (lf 3473789) (lf 945840589646479386) (lf 3473789) (lf 3473789)))) (node (node (node (lf 110512261243017) (lf 9372080975723843518480) (lf 945847186716246054) (lf 110512261243017)) (node (lf 1378133375436881971) (lf 9298140900131284402234) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1761367) (lf 1157562557281550418) (lf 1761367) (lf 1761367)) (node (lf 140204578693311) (lf 1098969578073276430) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 46731190542357) (lf 7527055294175667142684) (lf 1126010965704917042) (lf 46731190542357)) (node (lf 138001260044443) (lf 88520082243596) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356763) (lf 693629117324804104) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359007) (lf 93461844148244) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798358) (lf 7600878300367170224158) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 141298251284506) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 8781289767206029213708) (lf 1777873) (lf 1777873)) (node (lf 3539285) (lf 1098971777633435670) (lf 3539285) (lf 3539285))) (node (node (lf 102816082665643) (lf 9372026947921477763116) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197523471) (lf 909820594022334506) (lf 61028197523471) (lf 61028197523471)) (node (lf 137455330025682) (lf 134149814239244) (lf 137455330025682) (lf 137455330025682)) (node (lf 7600743184681767469072) (lf 1098993768134754330) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 909820593553129612) (lf 8855193843688383250456) (lf 8781596026274342125606) (lf 909820593553129612)) (node (lf 31339772796967) (lf 9298239993616737894484) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 5682227753418909384712) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 78073244827662) (lf 3219847) (lf 3219847))) (node (node (lf 118209782161559) (lf 9371765730346996776988) (lf 8781596043866528170054) (lf 118209782161559)) (node (lf 12685107381) (lf 88520215904270) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 7748380183268449107976) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 134153706717204) (lf 3309867) (lf 3309867))) (node (node (lf 1319069) (lf 8043708244528061857822) (lf 1319069) (lf 1319069)) (node (lf 179225630408775) (lf 1157555956453589018) (lf 179225630408775) (lf 179225630408775)) (node (lf 16711999689) (lf 1125976880844013580) (lf 16711999689) (lf 16711999689)) (node (lf 3244399) (lf 9224443976037650251798) (lf 3244399) (lf 3244399))) (node (node (lf 11879686309) (lf 9150512897748741242926) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125265038) (lf 108860308766770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1684415537923154006) (lf 945832895481266188) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7379409277394614468624) (lf 91270471925798) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 918828892453732493) (lf 8855337958876459368472) (lf 1125993373518676010) (lf 918828892453732493)) (node (lf 104465886920854) (lf 765700456466169864) (lf 104465886920854) (lf 104465886920854)) (node (lf 8120901657) (lf 639585917232857096) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 134149949014030) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 7896161312436369653788) (lf 9224444004624952574026) (lf 1269787)) (node (lf 12819325111) (lf 11007172628) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1071931485487251464) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 738675011350642710) (lf 3473729) (lf 3473729))) (node (node (lf 100617059377319) (lf 7379517376979811090472) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 141303217422446) (lf 13490512009) (lf 13490512009)) (node (lf 16913400012) (lf 9224065668171392303116) (lf 16913400012) (lf 16913400012)) (node (lf 3408249) (lf 7305658335394219212826) (lf 3408249) (lf 3408249))) (node (node (lf 97318524477583) (lf 9372026952319524274228) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 137447611514930) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936633724986) (lf 1125977980355641358) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 9297942718657935556624) (lf 137449960325170) (lf 9297942718657935556624) (lf 9297942718657935556624))))) (node (node (node (node (lf 1122313) (lf 7822338300747308433424) (lf 137455329378426) (lf 1122313)) (node (lf 3288702993) (lf 9372026953419035902006) (lf 3288702993) (lf 3288702993)) (node (lf 5704933397) (lf 111061479899210) (lf 5704933397) (lf 5704933397)) (node (lf 16980599005) (lf 909817294212382734) (lf 16980599005) (lf 16980599005))) (node (node (lf 26939175854089) (lf 9297870667660967264284) (lf 1126034058670719018) (lf 26939175854089)) (node (lf 1531963) (lf 765700456734605324) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 6124994647185017716744) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408153) (lf 16375906324) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280084) (lf 9297915704756752678942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 725164212468531222) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1071931486024613896) (lf 729169) (lf 729169)) (node (lf 3359055) (lf 7305658333195195957270) (lf 3359055) (lf 3359055))) (node (node (lf 11879653541) (lf 8855401018067335692328) (lf 11879653541) (lf 11879653541)) (node (lf 14832738507) (lf 134151559979046) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788145326) (lf 765688905822715916) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3383707) (lf 1125984577425653786) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109962438312073) (lf 7526974227183351070744) (lf 1125991174495420454) (lf 109962438312073)) (node (lf 168229171806259) (lf 9298086864632337252424) (lf 168229171806259) (lf 168229171806259)) (node (lf 52232641470535) (lf 141303217045614) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708313116862) (lf 7305676343195658960910) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10182981046451145187332) (lf 9297942725255005323292) (lf 1126015363751493682) (lf 10182981046451145187332)) (node (lf 9224227824150619963546) (lf 88520215658510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 90169080692744) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522847) (lf 1071950177184858132) (lf 3522847) (lf 3522847))) (node (node (lf 105014032031895) (lf 8043618172535514284062) (lf 105014032031895) (lf 105014032031895)) (node (lf 696393) (lf 765700457674129434) (lf 696393) (lf 696393)) (node (lf 1712289) (lf 675616911396077580) (lf 1712289) (lf 1712289)) (node (lf 3391835) (lf 1071939182068645910) (lf 3391835) (lf 3391835))) (node (node (lf 26941055131661) (lf 9371765740242601426990) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858267791) (lf 945849388893880362) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028053) (lf 7748524300655548481548) (lf 139104933028053) (lf 139104933028053)) (node (lf 9297843639466133225488) (lf 1071941381629263898) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 42334217707533) (lf 9297942723055982067736) (lf 1099009162103078950) (lf 42334217707533)) (node (lf 30239992635415) (lf 9372026971011221946454) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176198) (lf 7305541231908302716936) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293443) (lf 891790799464349710) (lf 3293443) (lf 3293443))) (node (node (lf 117659959230615) (lf 8855274910680699322396) (lf 1099009164250562630) (lf 117659959230615)) (node (lf 12684992669) (lf 909815644944941070) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 9224119709167897591816) (lf 14832853205) (lf 14832853205)) (node (lf 3506477) (lf 1071967769371164692) (lf 3506477) (lf 3506477))) (node (node (lf 98967590600869) (lf 8043744273325080887326) (lf 98967590600869) (lf 98967590600869)) (node (lf 126457663258823) (lf 1125988427864424474) (lf 126457663258823) (lf 126457663258823)) (node (lf 16712081577) (lf 8781325796003048243212) (lf 16712081577) (lf 16712081577)) (node (lf 3375473) (lf 747687708432056346) (lf 3375473) (lf 3375473))) (node (node (lf 11611185293) (lf 8855392014166615818286) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 115454224252961) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 9224443970540092112908) (lf 2039929) (lf 2039929)) (node (lf 7379454313390888255504) (lf 909820594223661098) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 43433863553039) (lf 9298122867041077215256) (lf 1098987172138631210) (lf 43433863553039)) (node (lf 3825639465) (lf 1071945231127920648) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 8781289765007005958152) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 891795194289242132) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 8855401011470265925660) (lf 1099009165055869010) (lf 50031738740763)) (node (lf 12819292335) (lf 93461307203604) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 7453376393276635529224) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 7453178242589612261398) (lf 3178821) (lf 3178821))) (node (node (lf 126456052383911) (lf 9371765736944066543656) (lf 126456052383911) (lf 126456052383911)) (node (lf 50033081294923) (lf 17248977060) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554572898476) (lf 891802895568650252) (lf 138554572898476) (lf 138554572898476)) (node (lf 3506553) (lf 1098969578878582810) (lf 3506553) (lf 3506553))) (node (node (lf 131403384971431) (lf 7527172402059630149686) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 945864784204152902) (lf 16174948497) (lf 16174948497)) (node (lf 140204578857179) (lf 6272568603073497448462) (lf 140204578857179) (lf 140204578857179)) (node (lf 7600878292670588829712) (lf 134153707487302) (lf 7600878292670588829712) (lf 7600878292670588829712))))) (node (node (node (node (lf 40134926016521) (lf 8043735258429244735504) (lf 7453250308979743342630) (lf 40134926016521)) (node (lf 11879702701) (lf 8043681238323460374586) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 1157562556744679498) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 90169483902990) (lf 2089087) (lf 2089087))) (node (node (lf 82209907429036952849072136) (lf 7600815248872875294748) (lf 1071965570347876402) (lf 82209907429036952849072136)) (node (lf 67624193450027) (lf 909815644810723340) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733439179) (lf 9224047651573859532808) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 91262820859924) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853224602) (lf 7379481342685233922078) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 88520752775190) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1125974681821560840) (lf 1827033) (lf 1827033)) (node (lf 3277139) (lf 1098969578610147350) (lf 3277139) (lf 3277139))) (node (node (lf 12416524425) (lf 9298239969427482083368) (lf 12416524425) (lf 12416524425)) (node (lf 990906280989769868) (lf 93461844148257) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161132323012656) (lf 8781415867995595816972) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3506559) (lf 1098987171064889370) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1400973) (lf 8855139800492854706200) (lf 1098987171870195750) (lf 1400973)) (node (lf 11363464596172608782356) (lf 9298239987019668127816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65427317907527) (lf 16375619702) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056889) (lf 1098971777096564750) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 8043591149838238384156) (lf 16375529522) (lf 30238650343447)) (node (lf 4094124077) (lf 693632416597884942) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1071946880395362312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 108856349179924) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104910) (lf 9371783745845017919518) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5704884229) (lf 84671052791834) (lf 5704884229) (lf 5704884229)) (node (lf 1958119) (lf 765688905285664780) (lf 1958119) (lf 1958119)) (node (lf 3375457) (lf 1098987170796453910) (lf 3375457) (lf 3375457))) (node (node (lf 97318390292645) (lf 9150422825756193669166) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532717199) (lf 141303620124714) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863572) (lf 9224263826554996965388) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 7600761199080276983824) (lf 1125984577426210842) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 9887797121270329483268) (lf 9297978751853001097240) (lf 1126034058402283558) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 725156514947497992) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1098955284019249160) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 909805197973864462) (lf 3416479) (lf 3416479))) (node (node (lf 13745439023113) (lf 8855337961075482624028) (lf 1126034060549767238) (lf 13745439023113)) (node (lf 4228341791) (lf 1157555955648282638) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 7748398197666958622728) (lf 14832804045) (lf 14832804045)) (node (lf 3309875) (lf 1071972167417741332) (lf 3309875) (lf 3309875))) (node (node (lf 12081004709) (lf 9371927861033094037534) (lf 12081004709) (lf 12081004709)) (node (lf 5436416071) (lf 93469494558753) (lf 5436416071) (lf 5436416071)) (node (lf 136355549855912) (lf 6125012663782550487052) (lf 136355549855912) (lf 136355549855912)) (node (lf 3482023) (lf 909817295017689114) (lf 3482023) (lf 3482023))) (node (node (lf 26941189349415) (lf 8855419035764380090414) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 130852689133618) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410180837560) (lf 90169483100174) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 6420241635954756255760) (lf 93469495181354) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 1216014783430656015) (lf 6198817663272125448220) (lf 8781559999676346351658) (lf 1216014783430656015)) (node (lf 8120639529) (lf 725157614727577612) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 90169080446984) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 765696601867108372) (lf 3408145) (lf 3408145))) (node (node (lf 1270064576834289691) (lf 9371927859933582409756) (lf 1126015363751788626) (lf 1270064576834289691)) (node (lf 17114325167) (lf 8657453076) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 891787500929466376) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 747687708163620886) (lf 3260743) (lf 3260743))) (node (node (lf 31338833174537) (lf 7896107275837910876200) (lf 31338833174537) (lf 31338833174537)) (node (lf 181425459019851) (lf 141304022728826) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129856700463) (lf 134151425589260) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244411) (lf 7305676349792728727578) (lf 3244411) (lf 3244411))) (node (node (lf 131403384938639) (lf 8043708257722201391158) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823237144659) (lf 141303620354118) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144052860663513274) (lf 738675010813771790) (lf 1144052860663513274) (lf 1144052860663513274)) (node (lf 7527109330774125920272) (lf 1071967772995338314) (lf 7527109330774125920272) (lf 7527109330774125920272))))) (node (node (node (node (lf 9740205152083120300036) (lf 9298140877041540218896) (lf 765703204037279782) (lf 9740205152083120300036)) (node (lf 11879686313) (lf 8043735281518988918842) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 141303620452434) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 115457138711704186097745982) (lf 7305658328797149446158) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7674638256168252850316) (lf 9371702679952213475356) (lf 945866977925742642) (lf 7674638256168252850316)) (node (lf 67623924883483) (lf 1157540562351046668) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139035) (lf 7305604282303086018568) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375389) (lf 1071947978161569812) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 7822230222052832739358) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 134151224344598) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 639588116256112652) (lf 1810649) (lf 1810649)) (node (lf 3391829) (lf 7305676347593705472022) (lf 3391829) (lf 3391829))) (node (node (lf 1342104577880981547) (lf 7527109346167288709164) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 52232104534087) (lf 891806189405683745) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974449) (lf 891789696731332620) (lf 1974449) (lf 1974449)) (node (lf 6420151563962208682000) (lf 8781559990880253329434) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 1663119) (lf 7600770210677578252312) (lf 8781559997477323096102) (lf 1663119)) (node (lf 103366442524836) (lf 9150548944137946316878) (lf 103366442524836) (lf 103366442524836)) (node (lf 103367511432038939215052822) (lf 141304022384758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 909805195020877838) (lf 2105593) (lf 2105593))) (node (node (lf 1252030385236410391) (lf 7822239228152575868956) (lf 8781560015069509140550) (lf 1252030385236410391)) (node (lf 8389107765) (lf 1157516373229092878) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 6272640657369000624136) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 16374972436) (lf 3522857) (lf 3522857))) (node (node (lf 270365) (lf 9298059819944828796958) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 945832893064839180) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 909809596020375574) (lf 3490145) (lf 3490145))) (node (node (lf 11611234469) (lf 8855337970971087274030) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 1125993376136511530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511255) (lf 909804098462236684) (lf 69827109511255) (lf 69827109511255)) (node (lf 9297861653864642740240) (lf 909818395200405542) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 11611119757) (lf 7896044216647034552344) (lf 945849385739501610) (lf 11611119757)) (node (lf 104465954168998) (lf 725162012505718792) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901717) (lf 5682236760618164142088) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 9224317870850037137422) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 8043699236229295472668) (lf 945866980341727306) (lf 101715094462601)) (node (lf 8523341879) (lf 1125988427059118094) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 9224137723566407106568) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 130849803452436) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 7379481348182792060968) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5973286921) (lf 141300533067846) (lf 5973286921) (lf 5973286921)) (node (lf 16980517069) (lf 7748326142271943819276) (lf 16980517069) (lf 16980517069)) (node (lf 3252619) (lf 90170289209370) (lf 3252619) (lf 3252619))) (node (node (lf 61026049810471) (lf 9372080992216517935150) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 16375619634) (lf 14027448525) (lf 14027448525)) (node (lf 68727731871803) (lf 909805195020632078) (lf 68727731871803) (lf 68727731871803)) (node (lf 7600842263873569800208) (lf 115459727441970) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 11745353871) (lf 6862900449926877265948) (lf 8781596028473365381162) (lf 11745353871)) (node (lf 12416639129) (lf 1157507577001721868) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978131) (lf 891787497707831304) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522833) (lf 1125984577425457172) (lf 3522833) (lf 3522833))) (node (node (lf 120409073901723) (lf 9372080982320913285148) (lf 137455329034358) (lf 120409073901723)) (node (lf 516129) (lf 115459526115348) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 1098989368880218120) (lf 17114587351) (lf 17114587351)) (node (lf 3539273) (lf 909817294749253654) (lf 3539273) (lf 3539273))) (node (node (lf 97318121824421) (lf 7896134297435675148328) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593524939) (lf 891803996489564198) (lf 119860593524939) (lf 119860593524939)) (node (lf 1648379043718479918) (lf 747674507313201164) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375485) (lf 765696606967513114) (lf 3375485) (lf 3375485))) (node (node (lf 8781505959783715651726) (lf 8855392018564662329398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 133605092925651) (lf 1126008766681628705) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 7748326143371455447054) (lf 2072701) (lf 2072701)) (node (lf 9371783738148436525072) (lf 1071972171041849426) (lf 9371783738148436525072) (lf 9371783738148436525072)))))))
set_option maxRecDepth 524288 in
private def p31540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a45098631064a0c5415f82730ba2155429d85370ece1da45c88c2b0cae19643c087530c12166426681d9118e26bc0328aa503f5152e31d831b062a475c2a585350b4a476461e91cea3b3190431e856903862a928ebc5a323ab152c29a51d38ed61e1234ac65f0d2947461098598a39f0aac4f651cd81da177c5a84c3d987a2edc14d8be0a397190431e8568954b01045a58aa50c76148c18d83270232231c0838b04a39330141d08c30a38f0a6c89f51c587f61c5e00087170e92192a61cc53d06a51dc600080210c86198e3b886628d731ae461c8348a387093c5ea51c188960d4a8dfc48b07f146f614d822c914b18ec2818530843f087c0a6819885870b0c15d82b711490b0e45082c311a546ee31b845909c2144a8dcc3150a3604da49cc939096520e6037806d107146de2d08534a36b1bcc1a4516b83ba45aa8d9c25304ae35fa574c4d7072d2b9e5748ae7065146c641f806b109546be371830aa35b1b2461c8346937b07740b04939880a101c2d284b6922f24e4037806d122d24e649c806b137946ae29d8170a343468418551a9853608ba8d3c65f0e85257632c876885c725bc171895ca34b1e0c36551a3828e137403281188e3f1e0c38f473f8cba1cfc28951a18dc21e363c7878c8d0f1dd4343519fa00a12347fe46db8f061b6a8cec3f9233703dc543c7150d2f1d7c34b4a85950e2a141944b77843e0b2c0a681d296eb2dd45bb8328848305341658240a333150429a4aed87460d1a575caeb15da0ca28cbcb9d17320ca28cac6250b15464e5bc8b7b0651464629d8534a31f1d24362518d87020dd28c5c38106e546261b991270345461e29f853481c705240714133828a0bac09951858e0a1c528c1c69b23031cd43bd517f800a000c6a2517d8a7a14d28bdc75f0ce1188631984eb0c41191e1a386f30c8e1c0c1b951798c6618828bbc6390b2e45d618587550eae1b9a326c0f70d3219343838376a2e71e0c3a851718e2a1dde3af87768e531e3c394516f8e9e1c3e3c7870ea2db449c1ba511983ba44640d0516ba2324592344c7490d1145a60ef81e51589459e2968327064a018c04f46f98e6a1be28b2c1dd0349458e0049161a2a200048adca450d2d195632a86c88ca31b1c327c0010ca2193a8a7c377224e069289bc6550d7144d635c834b1873195437d466f8eea19ba5ead13702c91c6622580d28d631c64320863b22b62f5438c86410c7a18ec35885f90bea0a3c29985a10b16075461c910f84a244d45044c218c8218fc2aa855706aa05cc1a3816117ef1be439a86b68d630e645ea87190c8218fc23d914f09520ecc5fb86b11842443c32386f3068e0d5429b8554a21f18fc31e871307f2103461c85a10b6d1ac6320863f0c7a18ec12886b10c8e1b44117828f0bee14cc2c581d502ca1adc32886f9221e0d1a358c6410c7e1ac43798163068e05cc1aa855c97ef1c64320863f17fa09445fb8a090da2191c29b85570d6245125fbc63d0c760a3c2fb85a117ed453e38c85230a36457c2594bd58e32453c5ea915f8b4a456629b8534a29f2f8c38c915d229e0fc4291851b08f64564259515d8c8218ec8adc5370b1145661cc83b31792455e218915586960fec8a9c6f30eea1c4a8a7c7190c8218f431d831b062a17e42fa82a90a66069c2c547058ebe1c1238cc63d0c761c642fc85f50b420c6c18a82a9164e2dba504c251045d1c6650487190a6a16845f05141855217da504c71914122f825f8c10700120162593c6410c7a4502504cb270a6618f431f85b70a52148c20e46818ee21a0238ccb2708f618f431d8a090a6617dc147914f0e32307c5f882511841454608380f497e314cc31e863f0b7208c411386d10c8e1ac43798bf093f315e42ba89f897e30564190831504be2fc238cc5330c7e18f438c83fb07f210342db8c39086214e45fb47198a6618fc31e87190ca21b5c117822d04a208c42dc8c38a29f18fc31e8c19185616dc2dc840d04624536116913d07f1452e39a8718834f069c2b451498e921c5a8a0c1bf0ad12fc6320863f0c7614e45f8816302ca05cc2ae8355068e15dc2bc8a0e94132c9c29a85a11412307a505c6410c7e18ec5088a0b0ae627ea504c159062a0c8412f85230a3612cc23d86410c7a45045a58c2b0ace15a41bc8a09228e44fc14c8b6f037e2eda504cc390c8218ec294851b089e2fdc2188a05141215cc4fa5147884e0d4a8a2c17302c5450e0ef81a0a283094461c513f87f608bc89ec7190e6a1b5a89dc1e502c944a6083800901652c9e2d284a90c7a18ec2fb8b27225144e60b191378d62191c368822e964f11ec593513582ca441c368513384561b4432386b102c52d8e29c83be964f190431e8b270ad206fc5b14b27851e190431e8b270702159a593c3750e0e193434c86410c7e18f4190831b0ad206fc0e1823f0b722c9c07a8b05020e2a92333c7710ccd44c6320863d0acd44be3a486d4a25b0dd4895c0010e0a29163af86488b87170c522512986360c5415451278d8e449639a8708a2470e84890c377223f0d2c88ed1130e051bbe3b886eea23706b40d051198d82191c3588160a22f190431d89d713b215cc1bb51158d8e0692889c7750de51b0e3af86c2a223112c205510f86aa1552886c1df2206442e0b291098d82441e3ba86b0a20b0e841a5510383be0692880c1df02c9) (ReplayFast.packedGroup 6 0x11660e984588cff19fc37686fe8f131d6433ec7410cf91e0610a83dd01291b8e22580cc8d5313341628609021e1a963c487410d491a8629c83528d1f190431f91dc8cef0c8418d86a08cbf168432b426d84da23dc46a80ef112109b6136893701d628a232bc5390a69118e2d1911082d3118c0b4829d053e2e720b4cbc105322fa2012c025007e05a2318c0ef16a1181631e863b0bf1143e32f86ae88c72cc45a8829b167111661cb856e804b00948e542fda2ea1662012c02504ef01140b4426d81da03a44ab41698a5a0236291805d872e44c2012c3250636074c3fa80250a460c6c1938119062a0c9415480470c8218f42b3837d0c7617e41bd808d03fe03f44f0814d00ba056c5bd8b8d03c22afa02ec5bd0a5a0c94193809f0c762ddc02e87d481fb18ec07e88b0822f0a7c0d1405d864a0c5418d8025008e190431e856706f602340ff863b06fa0aa42fc8b7700ba2784089c54102d90236320863b0a7a162202ec14d004608541ee81430a460c6c1938119064a0c8418a81ff02d2017404680fd02262cac0838aea822718f431d815b22d226544cd89730bbe30c207ec63d0c76277c4ec91cd1375038e0768b50811b18ec53c8a8b15222ab454181dd053e26ea012c02522610176011863f0c7a18ec47e88ff11aa2394458826d05760b542bb9176804b010c291852d072d008e320863b0a460c9c18d805d0046046c47d40238c7a18ec3208a550c7e294c31880230a1e21ca011c023016a474a011c6410c76008c32b87810c7a295416284cd0c621822011c63b0c8218fc52986310ece008c439846704f21742011c529064e0c84070805d0c7618fc320852d064e0c9404688250142008c012855c811b18ec31f864114a6038c527808d13ce044c08b827701fa266208bc63b0c82038c527863b0c8218c43b3863f14a611642e840fd864e0c8429480e5001e18ec31f864114a6116439c86770c7a2954266813f0c62009c51c83db0a2646ec04b84ed14a201a44ad80fd2371038e31d86410dc618f452a82c5027e18fc5298631018a031c4ad814d04da0b74185863b0c8202344f3863f0a520c9c19080e501c6044c41280230ab9044e02e86410c760844107820b1332269c4ee81a916ed038e320863b004a009c41282111331023637186a90d1e18f431d864114aa0b1409f805d0c7e294c318852d064e0c94139811310e6045c285845908c6293c51c91d3018a031c4ad814d05ba0c2c0958069013e209430286410c7614a419082fd042202344cc812b004e256c06280e28c0b18ec320863f14a6045c2318a3908b2293c285868f022621cc13986e30d5218f452a82c5027e01743188a7f018a031c4ad814d05ba0c2c0958211011e26640138a58822f18ec320863f14a609cc42c411384e604fc23380a501b1017631e863b0c82295431f8a5300921814439814108ce09e402e89e713e6045c08949f38c7619044f9895b0c0a21cc1908315016a02dc130814c80bb0174190831b0fea08fa348c76b0d211a8611f85bc822723ec26680a502261a8406c49f3864e00cc4f9405d8c8218f431d8327064a0c5401b8033006a476c0fc91b913ba256c035882500ba016c2b751dd8a72155a8edc63d0c76190452a85230a360c6c18a8037006600d401c8abf0d620abc25b8ae11456177c52851d986ce00aa8ebc5290a5a0daa392c6910ed619e232ec65d0e491b7632f86dc8c0b474c05a80490c8218ec193831b062a00dc01980350072045c8dc88fb12b647640a680c7149e13b48eb86048cc307845c646058c7a18ec3208a55058a133409f863106360c54088869f0d4a198432e86a70f12049c30282d70bb20abc51551d98c7a18ec3208a55058a133409f86310a46146c16e91d902221a7c35286610cba1a9c3c481270c0a139c2ec84b714a1476631d864106360c548ebc0e9055228aa08bc523064e0c6c08b51d3864e0c8429480e08d271d0434951cf841a1662089c2c50225471e61e87368cf71a443b5873a8cb7196c33d47338cbe1cca8b9c74f187b1e3c3534aa58a6e162a508d1d30e41283e2e686d10ebb1dd43ae4a0387ee44f411549f3806a46e24f0c321062a097a4b7c48b238d231e28985d112ba1cea3b4c6410c7e14ec0c585568dcb197c33f45bd8c7e18f429485230b7216f42d1841c8d9745cc3654117806a045a32cc30b0dca19643b485d090b318c43b385d08feb190431f853b030a155a3a9c25f0d7f09440a646a18d421e0c34746bd8cb61d52287c46704f2090222fc65f0d7d053631d863f142214a4291814d0a1e117c20e8a028a9708541ee8598857f0afc304450f8c8218f42b385690c76148c193831b0a1e231c032811a8a1f18ec31f8a110c82283c31e8a130c6214a41938321099a0b1430482410f020c0c13b82790cae25bc42c875101ca166401383d913e5090616284cd0ba218243b381d98f061e020a6c63b0c82283c0a6896f042618fc50882770c6214a4193832103b2174428784670b3221643a980e50cb2003c35d817c83b318ec3208a0f042618fc50882770c7a159c2b486310a5a0c9c19287690eda196432d87530d7a16640be83dd001e1fd403180a0829b190431e85690c7e0c8418d81d90b4616e40a6823e83b318ec2a586410c7a15a419081d9048227820ecc63b0c7e28444f984630c82283c1ec863d0ace)) (q (ReplayFast.packedGroup 6 0x2fa461f82510ef12a0e2968a4f0a360efc011852906420c545c68b93170e2e541d0825f0b86113c48dc5a50a69170e2e1863f0c76246a384c5e723021c2253fca0707422b424fcc4010a69192e32580008ef3053461886410c7e14b428d83bf182e27e48e4877893e71ac44f94a7997b209446174a59811601da51fc63d0c760a9c51f85f894a7008c6104a4f804618ec320858b03e214b42c4851b008a0f02525c48f07f1291601185348ce71cd43394a4188760d2a4fdc48f07f524a6494806d0fe1271e5c981e5185d252e4a5806b1029170e31f863b138e170c0a649c78b7e17144fd46498c9200023bcc77900b91cb638887570e5917064d6863f0c76272c2e089c68ef316fc4fd47618e921d82157c7490ef105a60b482ae947f12bc358491b92362902046c069062a0c94100851b0a5a0f1c294844f0d4e270c1d3808c943b28fc5c94a07943a281c5fa46618cc207740f28bb28cc319845bd4a3f970210c45c44a3d869628e688986c0943b0e941d38bec940f0e8c60446bf8d7e2b824dbc9b70de91d1e3af874693e727cc8e48c16940b122c4fad12b06ed27ce61f8c2716a2305c4f3c48d22ad277e1a0833c93b318642f349d789220dda4e1c3150642097c31e8c31171a30bc5ec8c1904a210c40a68a070bba176c89f46a7862a0c8412f8bf5180a2ff45c086a7179126e630c89b78ebe1d1c2c0499582ca252632786b6811b190431d808d1385246e4fa85c1147d2036320863f1496170450247538002069436186488e8b10cc2ba46c98bce45c41fd46bf862a0c8412f8ad7157e2b7456486a78c321afa318c12d01a5163e36485e70dbe1df22bac34b064f000437987750c890abe320863f0c7626c44dd89b7136a26a42e08573185d04663ba91b482032eec192831506420c6c8c98753232d03f630c858081c710ec12989f4811b29042ba8a3c80ff1dd43a2405f87320dda02ed13502c9008e29986410c7a18ec01185f513be008c08086b113722032011c023008614b401a808c8047190431e856900fe01a413b86410c7a008c4ec858e8047279c18d8277062a0abc193807f00d246e4192899503fe017431e8523004600e408c805f01fa1a9c07189491392271431889b08d4f18f46188a450d4d038e07e864101c615cc4eb405f84ee265403f891b00b9008e18d8277062a0abc192807f00d226540ff89b900ba3024023805f0045279e320863d0a46146c25b89df86fa159a4cac07f00d209dc320863d13be27644ca49b98c8218f42b4827700fe01a41b689df00ba190431e81ad0ace0e044f389b906e5279e13b807f00d20db44ef83a5074614e45fa49b98e121cd436381a1123707840ee853b171918c62ee863080ff01fc4dc89e7007600fc4f98b870d62246a4f9c52d0a3614fc2a083be9237279c01f80330a4609dc18d803b00fe26e459f83270232020431d851b062a0abc25b8c1704da14dc48d8c0893cf01fc4dc86410c7a2b444ecc37b0acd26e6296851b06da14dc5b1458f8a5a146c4ef83c480ff190431e89d913e615a401f803b035a163c03f86b1101901fe01f8c0900762cfc291831b064e00cc08c827700ba18ec28d8315055e12dc60b802300fe279a011cb3f182e0a7c291851b096e246c01146a79366176c4dc40238c76008c07e85771439163e13b805d0c8218ec29f858f170e30440ea86b1182e1a9c5e649f393b209dc4ca8ad715a2010c55c83272372148c18d8039023209dc29986410c7a18ec18a856706fa17d457082af04da186456e49d98c8218f42b48a39006600d44ec86b113e5276651c8033006a2ae429b836d04ee0174291851b06360c5415784b715c2276414f8491143528e629b81ad04ee017429986410c7a18ec2b383811472293c2fb85f5051e11ec528d16d0345293e19282770a6e0c54527853b03f5293e291803b063609dc18a82af064e0464320863d0ace0e0429b81ad14a21c2439a86c7149d29461b685230a3612dc1ba837314a2038e07185790aee008a071c64101fa15cc4da88ad0bc2038a528cb47092230c2527c27700ba05a40d14a45968e0a7c6184a3995ae28e41b983a10a722b3251cc27700ba1c2439a86c7034245a44f9c53b157d203629d8b868fbb1f7440680710f91279e136891b8c3230423f1c91b0f9a01c43f1491b80da01bc48d49d98c760c9418a8ad715722b841d08491159a15041008add0c32008c2bb89d89293190431d894b129215d448c4277806e09da080c5330c7a18ec2fb81010be9277e296851b132a14f41e049dd922e200202ec63b0a5a146c192832106360c5429b85390a7607ec5d98ba323262eec4ef805d175200fc0218ac5078e45a435883a713b90176296852306da01724efcbb30c7614b428d8039006600d45d483c5158a45a435883a513bb272c30c8bc0934f047c338c0790002291433849958c8218ec19283150b1e162429f81f892e718e48e8495b8442027a4abc57f126f0dcc892874a91fb13e4317478f89fe113a353c2510536059433ad109033d0c0609486a70f1e19d434f8095060204422cbc6390b2d23de2da84d90c29046e0a3811a91630b143034891987a1dfa439c50705f218ba42cc0c704fe0382412c13d079a01c4399c513238e04aa357c12709261ccc35747d58002456c078467b8a2619ec06c40e188da038237fc6b902c5) (ReplayFast.packedGroup 6 0x18ec2c55217842a0f743ac8598a42b050c39c87370cb61a4404b830301b911b628f851708e611b449c5213899e12da908c1fd03fe08640b7520f85ea04da144c02705120392906c5a5095a1022193c327068d482e1aa8558a413173c2e552078112015a53cc1d514f148161d08372a407077c5c8520182a605540d682310b852e4614c8b90a3ff10d457051fd8cd61c2a8fdc0d3019611b407251f98ca2068a02cc10700b247de3348648a3eb01bc04b51f383ba2f528f8c42723df12b461f51ed84a608ba8f5c1ad166147a61cc91c0a3cf192c34c80f296870b2c10b8328953f14f41a74a9b953e2a6c1944b4196862d04194519583ea46528f2c2510455478e32881a0a3c3113c06651cd887647328efc23102a947763b086b4a39f14ec8e7495d92ba17428edc1ad02a5474e218834887c70f8c1a751d1832a0d9c59c51cf830a05b28d0d1a10c3d473612b8ae0a397064c8e4c23b02a9468e21a91a2a38f1b1c36b8872a37706541b38558a3730d542138350a36b097c0654ba997521c2a8d8c9c302e1469e2138ae0a347094c570519786a6463e21385cca31b0a643535181800e32aa8bbc6550e9945d629c834ea2db112c8e0835107c245b28b8c0070c9145b61a88c3f06ca128a8add12f0c9531de003800d18ed455e2fd85f705e623f28aac2810bad44c61d68363069d170e0d182678b8608b2131c267061e098a88fc2991411445e0068e84a21711ec8c646af89ce1aba646c47b084e30fa0cbc1970bad128e24c84a30a6130fe2d2840a985f06240b64c218a763082613c6450cca0072610c18904b605ba60cc0050c95305e1d083730e063046889910498130ddc602d18507f12e765ce837297fb14ec0f48bed830e05b25e6c5d70ab919ce33986c697931c5c1fb4ba98caa06825cecb9d0e0d2e8e0f081a0973b45241fb434387420d0a5c9c25702c92e4612886a68a37146c1ba4b8988f60dda5c3c25102c92e060ee816496f7442c0d047118e221ce2145c5590aaa0a2c23585d696c707643a84b518012193a5a3c47b06e92cfe0ee81a09673026c0164b3182e6054a0a7c183029d1836150860c96570e8c88f837295d70d24574d15307ed2b8606b800515bb0304344864a95a3193c36b822a959b194c564c70b06e50a96002865285430a84152460d8b4217f42fd86250c1a0ca20c0c23b03020552562c22b01560fda152c2a506512ae611881568c47188c2c44a9182fe05b2545c0050c9d2a0e0038c8c94ff10c421a8efc94f309140b84a4f86ee28fe2138a1d87320d4a505c48d069e0d441cc842706ee46143a449f783ee05b24f9c1d50341271e246874905321c5489f86c3048a06940ea817092b7022c00186490cd2015a458c2990dc121ce14c8839845a068c412c2310f0706b40ab47758a7a46da3b5c2e11049046608c86448ebf123414c83770eaf08bc36c870a8b8f185c2e34749891a0fea3a1c3a306950c0609f83008d5f04f435742418c6a09023a0c57114fd1cf631d88728d5304fc354473b907246c239ac63511610afe31b82be8e6318e48e745d18c6e1742088c13f0221043e09f810e8c3b18cc30e461f8c66187a301c6350c0502660a18098812b050c04a45958c7216522ccc6390b3103760a080dc81b3050406c40db8282036a304c6350c11180631a86008c0f18d430346fd8e821cc236fc7410df91ab63a086ac8ca71b7c32946d98dbe1b6234ec6df0d391a3636f868c8cd71b7c335469b8e6a1a6a345c7350d151c463ab87108d9b1d5c366472b8ed61caa390c76b0e411cbe3c1872e8e1b1e0c38646998e921a62342c7490d0919a63af86688ccb1dd433245138e86144a39cc73d0a251cde39d85128dd31ce428946e78e6e144a185c6e90615190e373830a8003190c00046538ca60002322c6450001049e09e8126825304f409440978286025a095c13d02550f661ec897291fb18ec47e48f78c7a23da42cc14b12b503860a480e08f03050c3c0454b8c72152a10fc283043d1bce1f38ae88143052c050409f8296027a08ac147022904e60a2813881cb0524072462f8c7618ba2ebc63f0bad04d60a28134826f051409b462d8c7618b2315c63b0c5518a631d86288c2b18f430a46ed82922162375c2cf23451aee3b586ba8dc308bc2e181a28dab0c2c28991a70dd51afe370830a8d630c2c37686ea8d4f08bc0d285c3a31e1b522e0c53d077a0d4a2dfc3770a3746141fd43c98862122c8aa43c383ca078480a4203879214641e141fd83fa0c44101408d811a008c48d8769149e1a9c022852d149e146c1df808d00460c9418a803d04021afc50385bf0b8227e4527852d0a360efc18a8321007a097c35f8a070b85170618a832104be18f431d86b10ef2170c213834b0de61dd438185c11822271c4e591170bb627222e0c0230b8207945c8880d8b4614d22e1c0230b862e4c4e38c208ef329e45c646b18c7a05344fe85db13ed16fe18a832104be1de2046c7690a52146c227808d149e14b4190831504be27cc5fa8bc917fa2e0412886b1029a28fc1df85c3141615cc2df880c93e7011404685d9149e2a0c02089f2811b1da4527808d0d4d270e122822e8eab0f74289873d0eae1d542a5408d811a1da601186410c7e14b429485550ed20daa046c51b149e00f4294844f13861afc04683a7143a07945294779972a))) (q (q (ReplayFast.packedGroup 6 0x24cc07588d08f2b05140a38794905b05140a38149105a03ac41d49538f02041c06c48f391e603a44a9495581d213344aa4843828a051c0a4884301d220d2918c145028e17842ee8604926b05140a385db0f2b1e5449a522f853a12444eb86190e1148b62078e8e80a704fc0a18052850b0a14915c47301c948a60f0857e8a2718ac4e6862e89bb115c274851280cb019426e43e186a20f841a95227859608fa192c3250349466e4fd848f233548962d0860b0bf548761d289f48a0f141c3155219881e0fe290bc18502dd483e18f8145062605248da4945886a44fa41fc145029220fc05d894494c30d540b9855a8dc72cec1ac8a608d3f05140a486e2821f043c0938c3d0d3d2b4e2078ad2a3bf0c7c18c83230626103c54d4ae786320c7c191831315cd46c6295851d0a82114a113c0a5044d45b618f831906460c4c54243e58cca191210dc3e5043545a6141827b02dd459e16582cd0ad945760e7815690b30d9c1a745ab8aae156423a82870b56175a1f6c029005e0fb442c5115874615d2618c27b02a91c963928096985701ac170812a898b0f5c2628736826704cc1758137089213ec20541cd88de11a41a841cb839a071c19441c5838a072c1944c1f859a23da4fbc53f13ed302629d855897eb09740b84be988660fda5f1c1830a76473c0aa802517c305bc177827b00452f6603b917b0dea0d1a5e0cbc117b20e941d3909297b342841d190969783390c71e83a11c7d06a60c281530352473a5ddc53b030a0a040b74bb7837e15aa5d9c195175306fc0a9421b843601f404f42f38a060bca5cac1bf0ad91406280920e971b122c6044b758a7a163226ec4dd02352dce0ab828302a519b6333866c8d3b1a743854b6f83062d7a5b3c53f03ee05c25afc1530596055218bc1850a7605ba0ddc1bb062e0c340d5803d02a606141004b5b8a8205c25aac48b0b7d2d2e2548c3e9687062c0b64b27874a0dda282c4d1072d04e62078e8481930bc42828203078a04e42a083e101920d42582c4910bcd2b5e0c2853b0ab52afe5888a5f155b052c0a481830051294e2b4856b059a136c30a4a458a820d3a503c1ef0a7e05c24f0c50102691a3634686fa93a7093c33049cd8a6e46da0bcc45f0d62092c0bc447989fe0bce179862a851b11e414680e48143088c05049bb8952169420449b58b3614dc4d882f70b1126c629b89158b361632443c39510fb166c2b548338cde1a1c03c8a3f0185008e0118b429057008c8b6460d80461832251c02309450a8601182a08a63008c298432980460ca2159c29b053e39e2158c2b1061a0aca3fad14b07f11f860f28bd48c0b18144aa479581d6234a3bcd1eb033d1da68ad822e8e831e542cb46fd82e60552364cc19017f1a2405f468f910e02dc419467790fa02e4415467390f2245407689108c8301b403583208137026c015463f83aa46c231ec1d50d4d18ee14f81a48c0b289c07488f48b7b0a6c353458f89220a7c8a7452d891a0fe2294c6190d910c96339807886370e8c32343158a1e144a13bc25100b900960c18152804709dc01281d50046190431f852d0a520c9418a85570aaa0c6c3b4836b03f606548ae839916aa294c5af45239516445218dc27706361fd45b7827706361fd433b445983860e5a20dc17323bd0c865d483728637009401186410c760c9418a81fb03f20ef42c4421f8b1e06920b4c26102dd057e01f81fe829b07940b04025804a2912080d12506e902360ec86e8804b0094320863d0ad2159c046863b0a52148c18d831502020db41c8815f043e2c9c0b485d90b4a106c0a68379076a17e48b382a901ce046c19089d3139e22ac4e687e10986485c27286fd09290c8660f840f160905360b4821f164e057c080802508b20c6c18a814d00860aa20a6c605095e0c840a689b086432edc5f08299169505a610f8b2702be18f43208567020248640b4414d8c8218ec0a689ba82d31fd418a832104be0dec18d83150556010c0b4421f804a2dba0afc63d0c82159c0808391004a11642b4803f043e0c9418d81d30fea057a10fc1bf16dd057e192832106360c548b48abf232505362b989b4820318f432085670a5a148c1cb80610ad10096320863d0ad2159c2968523004a0e5c0e78676804b18f432085670722168422c8569035a0234011863f004a09140b8868f0aaa0d9c10f85bc804b00945f18be916b618643fa89e102990096192832106360c540128aad16ea1a3c3fa800b164e05cc5ca8bc103be25240af4025804a486c080402596e618640124101964e2eec30c87f502011166320863d0ad206b490c802308b22f645b38c2b164e46dc5d9921b1861116690c8023048a05c43bc408da43a023422c451b8916146a330c94902c502363a09219243a2fd43b48b8d011a00cc56b408d811a281c33052238742191a3a0d21d0e8211628ebc0030ca519863308a52957f07840ef8abe88b318fc32080230aae1554046852d0a520dac0ca84588e8318fc32080230aae155490e808d23ae0654019922322d21d045af52238c82008c31f85550aae1da48eb819516a928e651c81a08e83294c0198740a443000c32747958d7a1e5290fc18302d91166320863d0a5a148c192831b08b1487604680230c8218fc31e852d0a520c9418d85550ad2159c2ab836b072206540e9521b85361b8290cc0230c82) (ReplayFast.packedGroup 6 0x51c18980991086042c08686390c5609b416c87e90f7608542a582370eb61d440ec85f905760ad42a988f48fd318e408788430296051409d80e905721f3410a854b0eb61d4435881d904e224842d8858b12aa18222fcc13b028e180c35888f504e2154e2d888b6846f05140a3810f244a0484136888905ae210c09d829324620a742d785b111d222dc13880ab235e1b6c11b410b81320804912810a821b05140a388f101d22542085c145028e043c28e83130c5609b4421814b0292166c2a7854d0062042c2fc80130032201a085c145028e226c074890a81330804912810f028a051c090826d01321fa45114099828a24bc0a3810f04024894090826d09e618cc499814b0ff6052443088cd027608541ee854b0eb21d6c33e810b12e2154c50b801508ca0264086873e8217004c13a809902161ac23f4c14b0ff60524430859b0a9e15344b886058062004c2fcca7514e6186453745df821e177c512458b821e05140a386048403080461d83190a4a1854087851d028a051c1898bdd053a162c2b8859b0bf224d42fec62b04d917e60a58147119a1fec5138a23058a1334304821507ba2d8c2cb458b9876043c28e8145028e0c4c3168c2904da186461a420196d6043c5ee8c35063e14ac2eb83130bfa14cc100859b0aae05cc0c2825f171e09442c5816305321ad45da912f037e2ae41154201863e14ac2eb85fd0a66147418c83130c5e17e410081850aae15843d6c24302a108065ee8c35021e0c7c189825f171e09442c58299176a06fc10045fd8a3a0c4c2fe420186460c4c0d5803d04011aae0df81aa8bfb17f48ac862e8d4b44a4351c6810001177e0a2814711e5162e0878145028e27ac49180eb117104462cd9159024617a42b3410f828a051c081810f244a2d22087c145028e040c088810f165104460a2814702062d3c5a6851d062618ac0888b2f029614bc01e8ab50b1607540228123168a0f1430c85df1295162e0a2814702060444597803d0a3a0c4c315858b03de048a2c5c145028e040c55a851d062618ac5a68111165e00dc5408b4f029614bc5a286190bbe03f43a591250b162cf41e28373102a013447245df874a011459e410f828a051c081810f156a05140a38103022200f4597410f82b21474189862b028a051c0818b4f0b16043c2ef853303ca45645a245df8a662d348ac8b3d00d21474297832306262d1410083c50c320e944e5410f828a051c0818b4f0b162cf428e83130c560c7c18c83230d46122c5a086a50a6a2d340ac8b4f0a3a0c4c315831f063214942d18615166a097c12881650d6a44bc08785e10bbe284a351c145028e040c28e83130c561a8c352c1d503ca048c5a246a3828a051c081858b167a0444597803715022c940df815302e6058435b91250c830e141ba45dd8b3616222c5c145028e040c0888045165d0c060a58145128e204403589c4845318ac091c59b154904460908111028a051c0818b4882431474189862a822304840a2814702062d3c0a48123045214cc59a8b4d053624bc4308a2902220b94279861914462d141ee85870b161d3c0ea8c3d024e02dc3534229828a051c0818b4f03360484091853504520c022edc323062607e429f81fe8b0f08542cb4301828a24bc51484f305ca0444511821507ba0c0409486ab0d7a1662180c145125e0c8c189806900da01ac50d89b30b0e07fa088c147119a0c044d085610ac6289c50c84cd058a01340884301828e23340a281030f5a0b04025855f144e1334088c6090d4a0442114c29b1669048e0a281470206048c59a42278c321732091c145028e040c5a781210536048c18081a30d862b940048648821f2d348f6831f028a051c18981491652097c1288851124627b411488b9044e139c17282bd0986043a180c29b028a051c0818a810602073c59243019502052c0a2814713462284488806709e60b94261838107222cf48c4864107a60c02091c145028e040c5a7829b024206b410787ad02462a041c88b3d0906176c16081110d461b340da45db828a051c0818b4f11aa176c46987ff1649048e0a2814702061eb40d681230092012c59288d50bb6234c4138b3d0bba10242da81568f5b06b40a5814700ce2a0402787a380962322091c145028e040c18f831906460c4c2d18b3516820a6c2458b3d024606b42ee856d164a16b40ab45dd86260c6418f8323168214ac0a3852507222a04025841d15ca103c4654123828a051c081829b169a05140a486e1048a094c0658b0e824305140a38103169e048c59a814b028a051c081814905361e8c3da81210fd1048e18c8145028e040c5a7814b0bba1ff40a488f7166a0a6c3d187b502461fe22eec145028e040c5a7814b063205243dd87ad0ff620842ee881f0fd623dc09188168fd705240a587ad028e1eec0a2810302421faa413c52f0a4a0db41cb47ff8632149430a8145028e040c5a7831f02960c8c189806722ba0e4447b85ad167a122c2048b408ffb1ff42ef85db0ffd1ff63fe85e1104d1e060ca81528e832ba41a54693886209da092c3a503c20c82091c0a715c904860528ae482131d0430f40d982420f7410a86d506160424086867d0d261e0408f80d882430854092812302420c2c33e869312a524ce0a2892f028e0b9416e826d13d614ac28e83130a264552468c7370e5610f241dc145028e)) (q (ReplayFast.packedGroup 6 0x282a413d14b0ec5208614c9102903f047c8ce4817849e44ea40ac29d20e5201e0ef8bd48fff0e8c4fa47fd874644823fdc18b13ed1fe614d81a48fd71c8420a47e98ca60e8c56447cd8e1648123e2c00b1ae11eee00587ba8e3f047c38f47bb801a34ca3dac5d122a62fa2354c64f05321aa23cac00b1ad51e26005800d1a8d1dbe2078eb08edb103c6a1476782f6117c3ad47558cde01d239ac0f70d361b5a04dc46f08e6026a38fc43b01851c360068e808dff0e9c0f0811f06491b36044802c8d531b1c0d146958d8e2cfa339d17b00f1196614c81a28c8705bc0b6863d848a18f2316c2510dfd18260b980288c0b0d641a3460384a6283a2fec6d90ef917e621981188bbf12341eb45d188660d222dac431069511a6234841c8b630e5429845af89ee484a2d5c4270571165e60283748b17112c1a84587884e130a212c4690849159689e83f682d30c4418e818702d10ec61d884470d41158e1ac83488abf062c0b744898912397228bc5150a2e10922a9c4fb0269153e2208365051115360e881c90651141e24682992299139e246837489bb18642e444d3853e440a222c365088a0d42221c443080d132e0ea8160898b0e6415b44c386ce0d42211c48d22591086211851f0841130614e848f227d12d625a809289770a74247914c89730ecc15b4489881e378a233c43317910f5e38b83f882f309a40bc438b8c721d5217cc5330b550b9629c882a846f0f3c26e420f8a6e08da106c215041d042e106810a84fb09f461842cf8c6a1aa2161c53f23290b0629c91ba857b14f489842bb899a1cd2032c2cf00c90ae62a08352856f14e442c429385f2141a144c54106a109e65568be284e311ac8aa40a187de0282136c4770511090623d8427081508de2cd8556843308f40a8405d874e079402e420f87ba02543c48586840312ec28a84b8836710ec1a441678e8e1aca09dc4d30c29048610b81f8821f050413891ae821b073c0a9410b8aee165a076c21905de059c0fc40d98a3a0c4c29b862e81331334304409384020264076810b01260b0415e82c51342278c51385b50aca287c19a8a18812702640a2810b125e051c0878201244a048413682e50126177c0a4886104f2119c0a587fb0c6e04ec06c89a1041e196206cc099021604ec0878145125e052c3fd80ed0292218404985df0c6e09e40a38201244a048413682e508ce036451184f30ac2158c2c58a19099a18241eb808c821703b404980990bbe043c421846704f2042c120858a8217043c04c813b0126177c07682b9108609e40a5814501d21f340a38201244a048413682d90216043431b855f0ac2250c3398067009a083c5548643053e1b340d9410b8c6e08541ee82fc81db024c04c85df0c6e0804912810f0296051409d8147029223343dd88351112119c13c812104da13cc07682b705760ad445188f5116e15942da88df11d2257426240ed821605140a380991112043c1009225024209b427988cd05ae024c2ef8149106a09e4233814b0f7618dc09d8237041e085407688a3021a162c2b1860311be07641eb84cb0dd108de31b813b0cb1042e0a28147021e08049128099024209b4466888905ae024c2ef8149106a09e4233863702760a4c918865901db051c0a587bb119a043c107821511461584086409984024894087851d028a051c189809901da17842fe40ed821e026407681450292051c07788290126223413c84670c6e052c3d88201244a147409d8313021622041eb84bf0ba21db43b786bd0e7e152c272888b04da166c316410b828a05240a38829111a09e423385d1028e052c0a287b10ece1db40ec86bd0586223c2af854b11150266049810f0296051c416883b08ce09e404c87b5021608dc46485d10ece1db40ec86bd0a96233c2af8795058713043004237828a051c43f84e702961ed4416827908ce18dc09d83d7097e231a085c145028e026443f84e702961ed4087882d012620ec13c84670c6e04ec242810b11920f5c463410b821e12140a28147013221fc273814b0f6a20b4049883b08ce18dc09d810b0ece1dbc0ec873f07ba233c2af85630f2a0b0c304410b821e20b4049883b04f2119c2e84099821e20b4049883b04f2119c31b814b028a04ec07584c30f8a02643ca810b0922122411b892b0abe1d54498423787ae0134374870d0715042e0a2814b0f8a0804912810f028e17443b686bd0a9624c42af856100ce24ac339804f15510266087882d012620ec13c84670481024e1009225021e05140a38099021620b411b80eb024209b404989350a9a24b40538b0a8a9b05142d9891d014a2c2a049c145028e043c912810b046e03ac090826d09ca18cc0a587c5098620b409d85af0b6224b448e8461014e09c40494237821e042c41692250296051409d81470f6a21fc09084e704da18cc11b85af0b62232c45984bd08c209c40558093961612442478afb082a00e4393871f14f61a54374809301b908de0a2814710fe0b94273814b0f6a20b40a48795126a1304300877f0f0e1e3435e861f0ae2152c467854f0a9a181444a410ba44a043c0a58145028e052407680ef0f6220a4090826d0bc2139416c810b111e0aec301877f0f0e1e3435e861f0ae2152c445854f0a9a181443b410b828a05240a388290b5e16c4442887b01562c2a04cc201244a043c28e814b028a) (q (ReplayFast.packedGroup 6 0x30c4f74a7f8a76293c29a8a7f0b423fba94bc0371add4a56061900ca5270a648b244b989723fba93bcc4914ae231a527c53b056e130c1b3818b09fa156c2358450906b293c14c88a3106a123c8764a4fa48a41ea496ce69149e31ca474c53b236d20ae49682991f99161e8db8ea48663003405a82631d4614e4006824f06623acc14c91b701ce0fc4158820113d6123c24690ec8663093c003800d0b0e0cdc198837b19110ed629c83b5203e0a644749043091a20d44158ccc91d30a6429c88e9091e46dc82c48e9905a20d471488e919990ed68a283b524ee103444d876904620a742dd9090876b451429c83b5236e42421dad145049e123c14e84c1105a109c1da8e38a5230754928c3991361451e81c80e724a2103444d876904620a742dd90d88b0f14e41278eb3053222e411786d72296451c1fb85871a1d49de8a29276a50f40e47f8907119ee093c14c91da93df40e48a2907086f70adc1b3837b13dd12e665c84b9250d474687485df081e3b8a40fc48f053a207c52589450e361b64117824f1c523f1c6c591d119994a367fd928d1ff94a3e82a914521194a3614e892c94ff02d453f8ff2a51706540aa528983aa473a943cfd51f8a22e48035285801a3b528a3c3b3228e0fda941c0072289207e14e848f103d0ed61da8352a503182c2b6527f84a22e0293ec59b0aa949ee0c58558a4f310c446583f6a4ef177c83d45838ace160c2fa5275837e49ce3058568a4e310c47eb526fa4063fc28f2d1e518622822905d113220e0d1c90581608b7716842dd525d881e2f222fcd25d086617e45e4526d84ae2e02935cdb5021a3fc2498c24f24d60a64496822f1fe233dc36981950d8624c40a9526ba0e225447e64565886215941fb87130e36441c36c8c3123c949a62e583550b9e156a2d4c5a90ad1499e0eb86d48ef304fc3bc4c31846208946184779828202ba2b2c4310aca282233ac675046208b436886d3220e1b0c3bc81608ceb05540ab8173035a19d40b05265848a157e29d855ea4c706546714a19943236a2930cd6d00723f7292fc6330c6a178a31fc53b0c7d0ede1db89b0a4bb0cec19987b4a4b70abc32552599fae45746cd51db8dc223960ca91da918f14ec47242afa25e0abc11688c70bc929fe7f88a7f04a613024a2c253128917e619785f8a4af10c45e45255832a0432929c48f091a4312928cf990bbe430a927c60b0acd209e21a8826a49b0e14273524b881e177a924c48d06ed491e4598fbea48b194c43b524387020cf2920c4ff0c5148fe90c923d854a1c6a413c257104d48ee2459218a473186410f510d854a122c8865237835a47e22fec5fd0bcd48d68ad8a08a46710348945231a2b6447a905c1732415487e0c282990c8518fe327863ea3c7077472d51bba2ba0434899c23102e644ca8cec28f141146568db8e14a2f31c5c5255153853a1da28a2c2990ed11fd619a87f4818710d4129864b238a1a2489780c301de47b289fc1c3072215aa89ec253086a130289dc00b0ca544c62078a4b186a1c6a890c64f0e95280e12984351405233e2cd88cea21b1c6c90c4de3929244ea543ca8722a1234e30588d3244916ee30585ba9877094489d4c35801a194a618d14502a920ce08f883292a310d44a883f6980b07544d84951849e2542413c48b044e209c1fd4be981ae03025f1c29d149644f4504456f8aa215ba5f0c36f0679252e32786b70dae252a5eec47b24492e3e259809296eb06140a94b6f884e2f225b5d14b24312d8e0e7888695d306140aa4995849e077c4ca4aa5800e193a53ac11f01ed139e2468c0509cd1da612787688c7f1b5c36382990c7d293e14e848f106b45c432591c50d2e44bc41a4a2783c20692512c48b1447194c8e2870b149d287e12788069437109c8e24a1982e6043250bc29b0ed1284e2bc85e6900f0a6c4034a0f89160a6c8a747298e5210fa4fbd12b13ad27ce24689f491430a6c45049e38916272e38b9218938b077c4d9c29b0ea521662458858896b0c4c2928319055a12d24d3c1bf02ad268e245921c934312348224971853e45924a1c11f1286192a4aad08b0b42421a4a9c48f053a20b608f882d0c952546389871b220e1b644a5c163083647924a3c00b0c9d250e34480c2926b078431d49338d8624c60d68658925f07843a948738c96193c439492d886a15948f64217955a085a495d1790256143e2878798923b077c32786b70d8e2472465c71511961c6a490c1df123b06848f5816092231684806490b853e22ca47bc49106e923d612882268c7f18fc0d2421796de487c0c1802502de055410b82ef22d20ca2479c3bd056d23c614d8f7291d30ed415b48e5a39e06140aa8be102a5237e12b816290e744bc363887291a717d4317c2ed0c5d233e1de81f716e9233611e815691971b0c36c8872918f17fc46348c985320a747ec48c7846216ea45cc299049e443245bc24f13290eee1d283ba9167194488148a3853212344e3842706a60e643af8a79229d228632891649137093c5684895801635ca447c47b01e922360ea8889848a2d6a43fc11f05320c922d8c3930b610eee0f089a6875f0eec1d785308e6b1cd4117487b835a27ca43bc48d0e361c2c527874890c3123442cc37710a3461490c48438d6e058a34ac64f0d2920ee0f091e2906b03dc05e822e905b1a6407b482b86ce) (ReplayFast.packedGroup 6 0x17bc03481210a5e14941cb81108963147418c852506260aac25880928bdf249c537853d035a0c4c01d920f02422b0c55e8ac71562093c29a86e124360a3c56f80930bde048a537c03b15a91ff628e83190a4a0c4c3fe49278a7229b449381ad0076483c5618abd158e2ac40ef824f16f529b6189851d063214941548093096e246c2594609955e077c0d086c1220e1b1c0a5814915164a743048a5a94c71474292803523a9249e28e852f0ae201a41e2852b241e14e429a89270b4a11441a949278a3a0c6429283130556024c258840106a520fe23d8b268fc72c845898251162d15fe18f831906460c4c0f081e52325158608f837d828a20fc4934301829605143f1830083330c8c18c81d300c200cc01a92bf257214d42ed81ad063e2d848ac8bcd0a76036423d81990ac217dc2b3828f0b2614e4295851d0a5e0f041b58a6d14de298c96183770e061c2c03f86550afe07941be52c387420e9456545618c16158295cd2bf0a3a14942d291d589664ad25b0c14b006a4afc0a4802b005215448ea85670bd64ad2536cbeb159e147429783c10a560c7c191831306d629b41ac8b6103fe176c4e685d724f92f3619191590a3a0c7c95c85350a76036446981990bea15862b08bcca58300ac8ea8028a57f147429284b725712e3e0c580288ffb0aa45c744598ffa2f12030c061008a0184297852508b10f1e28e852f0a7214dc1e34bcd8a560c7c2978bcca57b00643d4437d83462b0a030c5250a5e01841cb83190626010c1be92ae96c3052c0a28b6094c72dfc53189dd15792f3629c836b17994aee006800b14f501860e78060a573024c18c8313055527761d3835913b929be297851d078e14ac1b5814b028a2fcc5378ad506b22d8648b89dd0fb601c43e349dd829605144ee406180c20e445b040618a5e14941b68061072d4ade23d828f01254ad618c8313012600d415452b386b2191a958c1df07420c82957c2a901254ab627e8450a5571a341a4421b843600c2954c47522a94a9e7108e250742387a952c29f05363d4a288c035007212da178c2f1019e04d2286c3df092b0e5c26d856886c30dbc25f86e90e5e1252183c34106c10bfe1a083aa8213144418382ff0a1a15cc084495d8b3614dc2ac43ef87d20e5a15fc2bf12ba1e12111c3ef044506360c681528d0719a434152a3881e1de2950c541042d4a1620c9284a53f002432242678532099c32c529d83be0582548c1e715214a6e30592250bee13e426784b297eb07d45fa430b89e20c2c35681268c5b10c4316418783d2061c0b5519fa33e3d847ac848b1ead467e8cf8491091e3fd294cd00b1eb612447fb5295a0a63db4248903e934326848268f6b092240f24d0c9a1091e122c7b449a193423dca947cf03201210ec7f6528d8e064a1e03f80fc8f333d7c30c8f5a8dbb3a842079048836f109c3fe417f82fe06da137c2b504dd1afe36e879884df09bc35f42238446027a0dbc1b702a54a162d18408a4ef0bbc10e83288c4714f41dc8622a4d7035c00280b0a4a7166c2b5856705a2136430a521fa2b608b28e8c29d20410f8e1b183e30aa9470e0ee81e520c129668bd8a58a3770a6c8a64915a3760dec48a800b001e00340218d30a3772454007800b228f00e40218d5482bb05740d6817302a124568998914a27b010c73b513393a6106c44d49158bf224523b5c4f10ed505a629d81688717050c1c5410b87a2042a222c5390889130e29c84c29873010c0228f628fe3022c3f84915987244cc01f913d0a7a0ecc45b81d5122944f64ca88b703ba384a899c00f1cc3010c7aa4c39801e29fe02280431ea127be0f288b692a707c44d84951884e0d541a640958cfa02524a2c1df1cc124c60ab913302a524b60ea86aa906b07bc29f816c903f07748e145878b42466225cc2c905510cc630585f481870ecc61c400f8bf2003c061800b001a001c19d833909ce3b141988539236e003c061800b000e0cec19c84e7001a3b149469285091e0a7440f8945181e231a198cdbd1ff204340ca8cfe81870cc4061853b125a46dc41580b507e2293c29d800f0972161c247829d128a20d468044b98a7602d401e84b91ffa254c707492d81860cc4474800f1056494c86190c5053a25122c3c53b20fa487c7fe40c38662161c29c91b7018620ae2ef83350845030e00780c3208644f482240c3801e030c3b4829d21d9161e198800f0186451a2adc3670ab512e60c291cf02de0bbc25c4331801e030c8e8400f8bf20cc400785870016001c01c92768b0f003c198853b0b0e23a4022803f018624b44a99011243e42422c3c3310a7602d494a8185239e05bc1778261063e231a25cc26122d206fc0a843b5830a0432198c5f9001e0ed4005800d000e0cec25c8045126220ac29c8331103e25442c3482b989e0dec66143b5808a0ed441549318072312225ccc57199632e41bdc24f2375003e05a83f1001e09e453f40e191d23fba007c045016a12e40ca815502a606b44f7800b001a0cec1998339001e4724070926b12a23a62007c0b504c6003c498837b1dc524c6498903693df08c40ca80b5113620ac8e489ef01c314e4261836701c200ba4f7c9ef202a094c458482b81864a3a25cc0b504c6011400784b925320cec199833910560cc41bdc25306f520ae4159286a533003c02284b9076b4a6406183b4a533))))) (q (q (q (ReplayFast.packedGroup 6 0x29605281b701d600dc54940eb836e0294075803d158d03ae05281b701d6010459a40eb81d602945e5851d0a4a039c259847b028a052422c80cc81d702945e581b7028a05240208b350f662df401e80cd158e109c075869f17a212343a487150e0a1f2c5eb81ef06020e6492447cb874a4922075c0a50f662df40db803d158e010459a8bcb0a3a14bc5e283c1074603ac0458a69155a2d623d9c159241d03ae0a58145028e1edc3e580eb102106de0db80a516b106de0db80a316ea483a1e3c3c70a691eb64b1898300e2243a0dbc1b707fd1946328863a895f000c3524121829605140a381210fba12bc4ce804b114d12be035806f128112ae23d837506ee0e6409043f5916245920dbc1b707ea12ac257837c87eb02940db8035152611ec0a2814917960e141ba8707229200ec0668ac7084e0fd422cc427014a1a7c22c43f597a22bd420783f4836f06dc3fe8039014a2a4c00581b717a211ec0a28149143603320dbc0a51732147429281b715261ecc05184b70b4a0c7c18c852f0a4a0e5c5ac85350ada15ac30585450f591ece0528b3509522f9414f8b3508f6458c57a41b7814a1a7c5e2847b028a052401c8033019a2f2c0db8ac6896b12a41ffc4b5012502961ff80a5063e05141898149019a032c200919104bd182602284b68bdf07745c8457f8146019a1ffc31f028a0c64189814901260ffc15691b5014a107e2d2919087ff0c7c0a283130292032c12f853b0292051405280cd0082107c1ff85348ac314ac0a5852f02922e3c1b544b586320c4c0218560883f0c6418980930812169415543bf8b9e2b5a1b8d11d06e10296052852b0a3a05140a491e0814b029490785870961029658183bf028a052405280351546032c0668009048a109c20783f70e361b64117828f012611ec8e240a9881e0fda052cb490a4a14ac20f83bf028a0c641898149096a02a405280ad020e210455180e9006e0aa442e40a98a4a14ac20f814706320c4c0a4840f106202a41eb847b091a024c6058561808a0aa225ac319063e090c292852b083e103c0a28147116a247c07580e922990efe0a28149077e091406543bf877e2bfa258c34b00820df21dfd20f096208ac11883be896300348ad43bf95d22d921bec34b008612c21a5c51d09690d1600486528243052c0a28121068a0d2c02887c300e21f5a1a5c14b028a051c3d980710f610d160a28147009e01b402688788243048402685ee8243052c0a387d900a21eda071ca5706b22a52051c0e3014600ec95f40a3824216948c880a283f705140a481fb10a620f405e886483f707ec4f880b9124907ee05d80b712750486071803b0ff903b61d281e101f9038e0cc80a3239e06b40a2814903aa0d140fd86c101c6032c076869f03422e82071c0e306962c52076c5db09620c8c8db831303fe03b409041fb868a0c8c18981ff01c6028c295831f028a0524337837d17d62c6c34f80cb096203b40fd437d868a0754071819901462ab40d6814502920d2c5d08ac3162a299c34f80cd14c62eb42138a8f0116000c4ad807706de47121a5c1d5035a068436385db01c60664051834b01da055418f8319048614d42d085a30961048618f852b02410d2e0a2814901962afc5458ae2868b176c0518199063e0c4c1a28261242d0d160ea819901462ab40d681450292032c0668245084e0d2c6078a7317722b6c1d181a10d82444c1ac83448697109c0ea819901462ab40d6834b0d821c0c1be83bf03422e9a1dfc1ad07461d0c37a917b00ee0684533808b151e2e2495a437d83422b0a1a5d1130eba172c2e7834906aa2b5a0fdc5870243175c10740e38332028c18f8313016a098407191cf155a29a45cc81ad03aa06843638a8b15e9038e0cc80a3155a038c0fd812102222b2a0fdc19901462ab40d68a7317f22ee45ad81d503421b1c5458b06824302d40cc80a3155a06b4295851d04a604848d88451084e07ec5788ae114cd07ee370828f13f2024a090c2530332028c55680e3035a052c0888ba114d61b84147829b0532024c6008b3b095a00d45f78a95086a1fc2088c541242d038e05a852b0a3a052c0a2852f067e0f04229811101c60e8c6078253087624a2071c52b016a147419f8453029605241be856101c629cc5a68035154e022c3d380b70fdd044652d8adb04a610ec5708aae8147028c088851d0a5e0c4c29b81fb02420f044d841fb807629b2051c111035a18240a2814901460334537842717062de45c58b7f0e8615fc51c40a38296051428e852f077e0c8c18981fb010e182456a8abd01460d2c0ee81e117150d2e0a581450292068442587df12321b04889834706960d5400a80b90056297a051c323062607ec0a3814917e60f0c57c88a91096028c41d4ad595aa2fac9618bf295ab0e8c1d38c06957b0c8c18981fb0a3a14bc1df8145028e05245d38bb117422c5457883a30afe22a44258919014602e42ba4a6f828a052406580cd048a109c4938bb100ba2e82493cb3f116344245c046098296051428e852f077e0c8c18981fb010e2af456a8609158517be0a28147115201ac441411182224afc49381ad0ffa169429a853d17622e2c5eb8c2d168a09444584111924e06b42f7811117622e2c5eb81dd03421b04883927f1859044618985ef00d2048428e853d022214d42d28228822306640e784b10626) (ReplayFast.packedGroup 6 0x28c2d287fc8147028c292852f00560e5c01992bf06320c4c054860b236e03648a040a9803a302c5da8b4915b229c400383bb22b230a2051c02b0a4a14bc1cb8035006e4ae422c406782e64462026c01d0c961a64078402b8056013495d814b028e0662026c02b001600e42bf402b803a0c64189804d0086019c05180b7015200ac154809308f603a4083801d15ea003c57f402b896a00aa054c0a3005601340218b2f015212a4049828f00860482054c04d00860c7c18c832306262d04329871b028a02a45724121a46e04820a2c01d086a2d3205bc04d008602dc01f8ab4816f019c015804d007e12d405b81450a56149420e4145803a0294295851d028a051c0a48aaf020e20c444280b908a2239a05bcad3155d028e022804c80cf00ac0268067063e0c6419183130ca61c6c1ff847b09522a6c90c8a7a80cf00e4026c14b028e013405b806703322a02033c041016e00ac0a581470146019c9408aa284cb08c456840b7809a00ac05b8385167a01040519281181502de026802b016e00f4051803b02434a045a440b78056013405b86530e1609940519281176a302c1b98375073211ec090809303aa0cde147875284cb0074026864f0dae194c385804104ca024c1478b3523da2d32132cb47167902de55a804101464a0456c404d80560074052831f028a051c1898149066e192434b83e5007a17fc1c285db009a2abc0838881105e2b6405c80b7236e237445d91b104c9013600e811f0ac206fc02645ff803a2bec567810701e3047c07892b701d1176e55d801d028a051c08f8881020e2b9a2b0c14b028a051c2b0888100961f222b0c14b028a051c028804f0f610f9601580a325020cdc605913b0e16039c18c83130bfe190219bc14b028e0cdc2ed80a30ac2019c54b814b028e019c07383190626182453b85ff07c91826073801d06320c4c41685ff88f64aba2edc337003a00dc32786d70bb62a4a19bc02b051e17fc2b086090296051c19b916d003a1914883803715121aac0ea8b93154d18262b0803d051e024c28e852501ce12cc2d2847b006e2a5c53b921d230e2a822ffc14b028e066c14c80a300ce2a4a2bfc00d14f515860a581470afe2a3a288c48b225912c6248912c8957124441643e58296051432987530e1607541bb8399010d01360a58145028e244c43c804d0f850df61c28acc81d3047c8f3402b8056010407443378386019a155ca590c9103a61898319055a00ac28e85250c12024a015c37d06320c4c155809308f6147429280e9008600ec288802b00160cdc1a28bca866f028c049847b066e0d145d34337812611ec19b8c13068b0e1489643378296051c14d8337159e0e144cf87a30fed0cde14d801d0126193c32486c70dae1c140d291ed03aa12ac607402b86320c4c15580930296052454b8a7715262aa4547833714ae00ac95d829b003a193c3b486c70dae2a240d291a9111a158219bc29b003a11ec5528007243a1b1c36b8769154206948d48a890a7e29e2074c31906260aac95f834507ca03a401c8a8e81d303a419b803915010cde19b803915510cde00e80930296051c19b81ad00ce12c436b85dba3da2a9a258c47b003a1a6c53a803f14ed0cde00e809308f6052408b86e10d8e1a6c07b80b7017a193c42d885f066e0ff442e43e5a57e00e4549434586320c4c155809308f60d145f28b99166a002c14f916115e90d1695f809308f600741a28bbf165e002c14e882d007e2b0a1a2c09308f603a41a28b4f00160f942ff85e50c9e1dea1f2c00b246e15b21a2c04901260f940d68345022e251c36343e581d2024c23d856d0bfe0f94024834487cb17944a3877a878f0a6437f434581d211ec3c48b4f22c22c2a074c29905362d3a00ec0a501d22c6c00e83810296051c1c28a7d0333019c0e7819881d3029458f80e90b46168425840e9814a00fc5588045162a00e453e801d07020c6419185350bb603a409081d3068a0f9455f85410ac22c744ee8b18868b029453e87b3162624748ac8b1c81d300fc1e3401d814a007458e87cb15620d1453e87b301d22c6c32786b7008a02945908b1507ca2c4c93f8b1687cb029458f853f236e20341be401d814a1f2c55880e9163600740f0804516290076052834514fa1ecc3e58ab10fae2c64324917b00021bbc33386630fb2297c045805500ee0e641f28355067a1a7c00e43e5814a0d1453e87b3148a2c4c1f28de28fb3052c0a491d88faf1ecc052814b02920e9c32786530c921adc37d917b068e01dc1aa808b14be00c40b9816103162c4a3e5c0a501d200fc58d47b3814a0024571474986b20c9a1a2c0a501d200e458d40e9814a2c7c1a291b70f6602943a48b1506da1f5c01a8033161e2ac43e583730e16195429b80a5156214740a281470a5e2c741e281e1123222a407481a48faf00cc2ed47b3814a0d143a4836d01462c7c29785250c160e5c2b643458e920c6418983450556024a1a2c0a50a3a149423d83750e16144453e80a5068a2b8a3a4c0a50e922c8c3d983750e1630d457147cb814a0e8c1d28b190a7a2c723d9c0a5092201045874749814a2c440528b1f0c160db42978525006e0e5c5ca46b9a3ee015234fc0a715c506660e1819888b3052c0a492c087cb02943f141b7814a2c3c21d8b4c803f0f9400f40a5836e011405243018d720592075c94902c1)) (q (ReplayFast.packedGroup 6 0x188626884f502910c7e19892250c4e0c7a05dc73b0f4e1e74038879e814b029433b80bd017620a221ec5c5087a1882421c4e9079e18d404648418c1615a42d085b70a8646da41ec5430a6920be246921c8bfb17f48f64811944e078494386c09007123c5438a4a8ffb0d641d083268fef001c0058c8f1a96495477b47f184a2058a3f7c43b04ae017235fc5e10b0109662e282df04d602ec31086bf04b118862e286208fd722fc47385c511d90eae17083aa8fb3082400991f485c713a4275898485b70b8c16f82db12c91dbe3b792bd10051dbe00b801310c519ee3b790808c430b7c310443d8cf610f23aac4ff06611ae632f8cda8663168419845dd8a6e17721c9c1cf07264a02336c351255a0d3a03ac7d90d722e940a1813d0fde1fac3368ac100ea19bc381832b06e519b63aa8a650fde0d543368a8d167206545ab47ef8c8a444c1a387eb8d722e943368a8d074600cc56047558fb205040a18359184d1ae63368039151919b6005813f028619b456080010cce01541c2803f174919b63f5800b0eaa0e643f7866d174a1a8c5d5813f02860ff41bf83810d711fae005866d174a1fc459686a317562d2c5de87eb172d1d560a1813d0ea91fc6336804317491fbe3368ba50016010c5968b970d462eac3f589bb177919b6005813f028604f41c283a300aa19b403a47eb827e04f414e87d4875b0ee41d647e388620fda3efc3f70fbb109c26146a38fb22bbc35192a28fb3003457747d7891646ea3e5c5410d4205b412281d523191f2619c833b09cd1f0e14d85c28aff31dc2bf83b50f6515fe006800718f21ecc63b8007001a073c63e857f12611cae1d1872a8f6b063c0a947b3801a002c0038c428f63098418682428f4700340038c828f27022c3aac7550c891d9e08e842701a51cfe20584f7880e0d4c1f084f7099e07340a4451f8a4e147c1cb46078c0e284420a473989ee0f7c0a4447588ea175a39bc89101311a9600486a48e570ce4199864681532a2c0544725823e10cc8cd46ff97460e9c8d646e3874a1b861c283728d4315040b7467b8e561e4a2d7d1f11ff913ce001864a87b716441a98617231d02fe05f864a84170f6c10542ff879e0bfa232c1410992029c33d42b58c660ad42f091a087b30f6400b8766875713cc03885791255042e085807105c216ba16ec3d10aee042c8b783aa81b70b74278812a802b0054135846501b51a7e27b83c48d1f0bdc31545259ab214946b3430984a22b42182d215060a0c2406ec72501b919e600583d68cc719e432d86910e720c1406d4099858a0262306c4ef079e1cfa046c13f099a023415d412985ae04a2105c06b0416025a1e9c13d07a601b42f5c4f10e650f9e1f3814885ff13a417f413b8a6a17ac09d4609857a153c0a4844707721a82301c007001631222ffc60323d9176e2f381a50c2e07542c845b189160a6c5c683f90e2a1b0c3bb8a13034916be8b9812a8aff0944644456f853a0a6466f45619e1e3c642188f128a1f0a5427982990536049c287861c8a9b0a6414d8fb68a6342447bf852f853a487a1d6c3ad02910bc61788136862348b480042bf8d8e1a6c07a427384e60afa164c3cd06de0ea20e9c2c905520c440e9452b8a4a36ac14c8d668a4b0a7c14d8d5a8a3b13841f984550fd61cda1b0c4e3079a0d8225ac2ef0045128e27b86a088b3150415c83e109ee052206cc0cd01a611cc06c43af825a0332150c5392382444422582a1088a13dc1d783e109360522228c6d10e262b12201c3a5251a0dda200c619053e077c10f43ff853e087a1f2c24523510ebe20385af08150e46122822680b71e040ca805b06f30d9c016436b9f560a6c7c3434b86b21ed2194c47b08090c8e89a8160863f0b1c0a3401d803a49da18cc01d0b610c4e00e88c685cb00741d742ad803a15320e2c01d0389072e00e81ca8047007401142a1803a0b920fdc01d0c1906de00e84a283330074150414b803a22920a4c01d0a61051e00e8328828b457408681cf183e15ba090c3a3064d03c62188b2a81d304b431880e3819a036613f80e4816f193c054c6d723d9029634788c081470e8c1b940938b4a100a030c3a113ad0136245837480574494902401d8146010c051802b06320c4c00e8539009a14d403085a5055a024c1bc840106990186026801d0a720294295851d08a20d42026c0a3003a14e401f804d00c22b62026c355014600ac1c892bb070202a400e86530de20cf429c804d016e041c8ef880d154502de00e853900c22c0a054c01d0a722d24030c535236e168c1a5401d8056018405b8153016e028c015839101522a540b98185003a2fe205bc0a916b9007600e8b7f128e095c42140a9814600ac1c8801d00c2052c0a492bb0ca6191437d910701521e0405b8355006205cc0c58b7111be2d4a05bc01d03662dc2054c0a9016e028c0158391257614bc295836b0146029428e845301b20d6452e8107009a00fc52d40d9803a029418f831304c207ea05bc01d014600ac1c892bb0ca61bec05b80e303662a9a05bc0a300560e440158061063e0c6419183130f022a12054c0a300560e4459d80a9036e02dc5568b24816f028c01583911502002c00e814b02922ca408c8355006205cc4e98b3481532a040058b3b0dc606dc08c40a381461494297802b006a0e5a051c52f0a4a00ac1cb8037257e) (ReplayFast.packedGroup 6 0x456417485470cae050c00a85d90c4213d42f980fb0796113c22983f1241a02d409981b9041a081426481c7018a088420a87270e461b9435e89731046276c3ec88708443118422e8868838f021c0e342059466291c500881b042a27420e3c13f0992071c109814b0eb2197420a845d13820b6c40541c792b228dc41189db14aa0b84036845d0c6617aa0dcc0b5099a0aec3bf87850f0e30f439086bd037225cc03784150a16117440489bf185624f2037ca3b129a27fc037881883730bac0a381b9097104ce05a81c7018a0bac099814700d208140e488e311f223ec46b87bd11d620dc277845d002e131c18241c98b321d3c3ac87510f1a19f40ec822110b6072410642218f721dbc04b41c991fe231416f84ef0ae6187a0e3c087013e066410687bf11f20b6c45741998c02216c28488eb11c222ac0858884813f1dfc3c38c3d0d7a25cc47188c311161ef4037c06d01b501ae2d0860b0b6e16ec14388410ace042401180630a6a14ec8ac82e90bb201bc04f83cb0a320e3446985f301f601ac0e387eb10b61e1c35e8939033208142cc88fb1186171447741c78c16159c2d081091082018c8ac809f071a146446981c700dd01ae30585670b4216dc2e9810901ba16ec143884100c645641e988d30a6a14ec1748657028600541c08ea300d6071e16780e7127101ae043806b1c9e430c86881e5074a22a2035c087038e439473183a300d5071e0e38e570742488c3db88e3117a085445441c783ca0e9c454409f9082182c2b3809f021216842db85d30292129425381b70b760a1c42584b2813f182c2b385a10b6e174c08485bb050e21040a4809f063e07240e381b90c16159c2d085b70ba6042406e85bb050e21040118063010e14d48ac8547028606b401687b31bae3a3441d8e82811b04fc31a808d10ba115c518409f8b42456439e84fb0661018e1f5822100c6027c01f839680df16ec2d0860b0b6e0a1c42080230a6a14ec8ac82e90a8e159c2e9810901ba050c00a820d055a052426f806e855b182c2b385a10b6e174c08480dd0b7621040a180150a6a151c143853b22b20ba4011820d0cae0f2c28c838d11a60f4c2f98087055229344ed8a0d12b2295405e85c507550aa610982ad0b321d6436f82a8841b28bc4fe89c910260854521406f8b42182c2db85350a8e159c2e9810901ba050c00a820d146e208c5268a4713b611741e78017042201bc183867f012d08362d0860b0b7616dc14385350a76456417485470cae159c2e9810901ba050c00a820d05590aa615482db8aee01bc6f042ad901620743f987e70682056c2bb9034841b084c0a587590dbe1d3c38783d1041a0aa64e889d51382115400b8306841b0f442bb806f075208341b682a884d717ec27c85f682970f442cc41438a9246da084c5a122b20f7206ec3df0e72052c19840158b42182c2db85d30ace16ec42082cb050e176406e85350cae456429d854705d20f740a185f70662008c07d862109ea0f2c1f58453016a042406282eb028e081400a82ad1316266c4bd896d113a2124319845d04d6260c2778464855b216c04c8898802b1e143c386910d7a16644bc88470fa600544b541438bb21cf417b84ff0f1e0524229920d07960fac05a86eb0213042428481430ea20764300898309e2243a0a1c14309e21f442a589808287243439889008213042444b89750fa226044be8983099a11741c54109828604244cb89630216243a0a1c90712c2042c4c441098286216c414877f08ba30f4481895f18561f3a06ec5a10c1616dc06e85470a69037606e85a10c1616ec2db8287181225741748567108217641e9867707960fac08482f702860ab44bf890912ee261c4c884f10f350ab615684e909da2412156c2ad10ba260c4cb897b12c61eb41a082dc855b25a4483896112fa1cec4c44143827a050c3e041098cee0f2c156895d07a6168430585bb0b6e0a1c60482e90ace21042ec85f7004603ec16d810905c6187431386350f3a171444989670a3a25a23cec863131904264bf899312ee261c4c8898f021213bc3cdc45d105119de4ae860b0ace0f742d085bb0b6e0a1c420884b072d189e4cd85c512d90ab64ae860b0ace0f742d085bb0b6e0a1c4208331244a234c176851905590f762d0879c87a7182c2b385a10e7a101c33b42e9a2ae0b9c12f402385d2008a154c049072d03762d0860b0b6e174c2b385bb10820b2c1c6838f008605242528331244a011431382a881730504274882911f2276c26480a700de0c12038c4c9014e01c44048a35146e28b44df893d0c6a0b8405c83d280e318e406e87db10021f1c1e882e100e220140a084e901721cca06ec21304ea004c48b83dd01b91e5e43480a714651e463de80a710311ab615d80a7148d0f663d5879b0f4e1e9442187ae81f703ec3754215842a0f6230ec61d130e25a448380bd10bd1876431861d0f221e5c0ec86ad10b626444b6890f0f5a260c05e80da90c7264c4cd89851332227c22a863507a2023242fc98d120e25841d5897c80d7220c3db806b1151217622a88288a3b117404644bd897a147242dc4c70c0120a631a84c7105112ce26884b310a714641cb484b8596073c11f48298dd20764300479d8a2a1344469473b817a042a17bc2f700450ab6156839687b309a40ad83d88cef182c2d085f70662134427d80ff0965))) (q (q (ReplayFast.packedGroup 6 0x39f48db8fa509920a0412d820f1dde3e7c266c435071513262508185062e473c1778f850a8246dc7d282450396054410c8231003a051c115855717fa1b442e78f9f0eba13721c5c38b044d131e0c5836712b912fe0d6887c89670e642d544a78862158a191c95d2552083a160c3a703ca0c8a03dc2511295016e0ca82b700b60b041bc807b04451296218835915d6103c73e44999eae126413c84a19eae3e147d18f6904a239f4006894a893312647ce91910b463e8224ccf851f463da46508007093205cc4a487f089333e147d18f6904a232840038f851eae125e132815488f310ec0d9868d17d111968899107069229840b1434f8b4613dc23142e585ca0d3a230c1bf1261117e88283a1136d117607f85dd0b9e171a22cc499250911561fe8468880b112c202445384a2093c79f443f88ae10fa228cd4f1b6210ec6e642e588820b92227c29d212110fe274834105fe1cb421f443d8a0618a220ac29b1f610fd66f78f1f07463c821f5c29911e10f9e24584911f0d0f7e1d089f485e30bc406643dd8a7e20321ecd185237d0f567e88ef922223f321e9c0fd147e089a1e8c44b01c50f3e1ea88d087970a741164131889204c406c40e381c6034a1d9c1b701250eae26884d708090ea630c85fc871b0e3482d88151eed0e361d4838d053e42721d4cf8305363e6a1c7c40b080a168c28b438d853a0a64839438b8ec61a2c5f4434d8a72246a145c5390b3a0a2a18fc1d501b90c1e2d28149036e11242054305a222112c299835282fb1504203817d08150c0e0058007188106e625081b885ef0e3c1c6814885c70a6c40f42e184ae2e4c8ee85cc85bf095c4a142dd800e32d216dc7b5028d0b4e1a78353089a0f9a061c3b30a7226c42ee859b01861a3c8be85e90ace0e341c7917506ca0522061c09f01850b3e11e8146859709c4140847506a1012e02587b9009e236a025c04b00a2203a164c15302aa06b411887c2858b10c43a142bf88f20bcc1a942bb874e28f451342ad87460f22154c25105360fd209fc13d027e03ca08ac11509aa4a12151c4f1024d09d64d8887d0732462a137c1dd01d509ae1d281e1229d09a60f08a2710661b0212cc35507320d3211fc43115d508861d38326842b09447484213853a458a108c0451fa1030622880c0841b0a7c4084209849e094c7e34205873216020f6c1e110fd0766004864a839b22248d441c983da051a0e3cc190d0a49aa0dcc4970291066620680130cf5061e29585251b1e0a746ce417d899e073422c41418282198a0bdd29b0025050e2a088a2826f13ac21e413384f61ec2085c0030f25042613d823e81ff14dc93e40fb8a76061a07cc3bd153d037629d8b4281b714fc5fa40bd8d462eaa03ac075173d02ee29d81890baa155a05cc1d50ff1029e14c82bf0349029614c8752813f13f427f8588813309441298f1480e3138c0384097874e02361d08e0e802b13a400a4071859212fc388406f8ac201bc81c8433209501be21a843b206501b679882511e9101ae7bb84311ef1019661e826e80c7004c7714047801a3a42011c1b7187d005e2078ea8802b115c1a083cf0e521b9a009c0130b42182c41e85b6802716ec42085a10c1616dc14385d90ace174c08480dd0286005429a865722b214ec2a382e9002617ec2fb826b0e7a0bdc47e814900c60b4c1e580230f1e114c1f8920d016a1bac04f806f027e019405381330176011c04682bb060609a43c380170f41011e106884510e2011c427406589920194106806b082a1c743918c3d0d7a25cc4ac8a0d01b601b4411406b8a16117449f8a3702162702032c4c9027e023416282bb04d2181c3bf850b08ba30f43f68925185626aa011c5a10c1616ec2db82870a6a14ec8ac82e90ace04242e9801304d605242fd83cb0bee23f4169884101ba0bdc031873d0a8e195c0a180150bb204cc043806b0046050413a8065011a08341028221014e01c41548019104602e4526408d8c6a0b1415d87870f161af43588973041208443f24065814a027a011c0bb00460192035c0f90dd5008e0118211002e1e1c42d809910610196106884510e2215c437884f017a011e278810a80470f643d584550f51004e2d0860b0b7616dc143884100260bb40dc40178cb61af404b8973002e219a009c0470b76168430585b7050e2104035884b0ace174c08480dd00c614d429d915905d2151c0a18015066204cc00983cb026e0522009c065050e008c2ec808d042625cc07d875b0ea201a422f81d901fe02ec13a817d0ede0064009885b101504de2528396811b023410882090f221e7a099c02d051903fe27d82eb01fe04da046c1c7011a0664456408d84d2056c04688ef11c623ec41b857904b1023609987850d7605ec3b780a710da21c443584e90119071e42a89ff014e230a023c5bb0b42182c2db82871082212c2b385d30212037403191590cae0314198862109ea0e34227920d008e06e60e592268333273c053884c82671ab404c887081f718e40e48973027e1d643a881d90132083410287970442029c264860d10e9011e01182a305d6021c023406f840a0aec3bf8787187a1af44b9806e813f027c0cc88d90f7e23e445782151189031627f862e80d716848ac806b018a0cc427f88d2818b01ac2d0860b0b6e16ec14388410596159c2e9810901ba008c03185350a76) (ReplayFast.packedGroup 6 0xf12076c0ed06da18242bc872d0a821cc42a083bb0ae638621ddc29906da194c41683bb0c9e029438592990d8e0754394472d81da0db430485790532381c7e484ab1ded1826076872d0a821cec3044743874a204239dc6530ae61c2c70c86e30e7300d46bd47318ae63c22304c5410ae6402c304849b201d1cb67038fc90536194c3a9864f125e1c2c0ea86c71f861ca627181a28313175c8aa81890d411c9e14d892f142e094c714472188e203fa24dc49b250903b6076844b0a720d3c7f140db8a9e036c1d640ed9c163bec7dd8fe70e423d4c7f2872701da3f82393c60909364a147f147238732176a390c29f095503b689080ec8e3b00dc44a40c18dee444c34480c0886b10d4127889b15ba02ac5e4471195322a748d744a587321292345c1ad051e1a2a384cebf081e42aa35dc6bb21510b9629c844705c91bce84b865f21611bae26b841c8dcb16cc10746df936242a2366d15919b118868ac8cfc8bf70e84310929c8beb17d406285fa8d7b46dc87a41d38a7249120bdc5a102f6074c93946bb881e3af20f5c1eb028d1ab61cc871507021b0c34946a387320e04349c9b110f621f2348c94924fd1a3694092730702164c4ab468ba44a442c94044bf8746166c29b81dd24161b0438181a1097e0dca33fc0130c161bcc2b3467da44a031419846778b2648a2338c60b22ad16ce2d980128c5f0e941b945478742151a310cbf70c090a8685f82a11e750b060a682c10d6e109c892883f0815187661d8f288c1b456483045bfa2b2428227bc3670a72282a1bcc1dd13ea18d40778752813b0adc261837909fa02741e2445d8b4205ea1eac40f1da10c060068e8680bb00e401f87bb07aa010c6fb85bf008613dc7aa8a7f03ba12a42d2840b084e3d4c7af825124fe09dc02e83010d6a0e647ad83550ec2117227bc5bf14fe077402185a50952444477388b71ea50f5630683d50c5e13da306c3d50c4213da1eac7bb07aa193c35b85bf008a382430e867087ab1eec27b860d0f760f5227bc7bb0b7e457c2df84a90b4a13dc20584271c16198c7f044f78b7e0d347ed43d58b7e169425484f7008a102c70483d5084e0b7c7eb4671a2be3f4a331c3a70ae916fe01f84f70b7e010c7ac44f7807213da32ecf7701863dea2f6cf8301863e2227bc0430bda3554005865d0ca61c6c27b87e31ebd197602185ed1eaa197c7ae465b83be1a4a31cc2571bc518d60ee86708bdb0fc42f64627a4063c1a306c64f24621b1c410860c8bdb00fc2dfc0390b7e17b4313862f8c5217bc30f462980163462313c5bf0bda188614c864f0d8e48c48b28e168bdb17b402287948c3f002c6bc45ed808a17b432786b71c1218747e989cd1fa91876324917b0ca61bec0a683a703ca05cc193860500ee0d543668cac8bdb00e43dd85ec8c2f193c14c86c722c917b62df85ed0c26193c363804525261802309ce0d0186384a306cff101864022303cd6f018635d2300cfcd01863f4a2f6c5bf0bda17ce14c88b28bdb16fc02285ec8be3244432b8ff08bdb38246f182511fad17ae2068013062117a62078e828ba700346eb45bf8b7e01242e7c36d24c117360068e8a8b8f10340098fd48b7f16fc7ef8d6d22761c6c7f287e3081a004c7f145c59ade002474345bf9fb616ee32f8fe28b6f022401845aba2b2339a2cac2511bc5100e0f284028b13079407e4579855a14e47aa84990a6e3d6c1d08e73001a0c9c2adc32b09f513b61c284fa894b0e0432343df89160f7a1e4c59b0ad1079e0f38bec834f069c29a42ad894a13b40f884991ebe156c7b082ad09920f246fb8f5b073207dc4d8455b886213dc1fb87132226129c1629105193237dc3fd8f5a896727d425991c489a30e140d6895a894b13b47aa855b03e20fc424c803d1bee13447b0919f094a3d6c1d28b8d067648722adcf5309323d440f883f109a208041588f61233e0a6c2bc84c70afe156a2bccf610f32142c514839924820ae22b9c29b0ab515868ac8f888ab7285c53c87528a9715fc2a4c55f0c7a03722a3c575191a27d2295c39906aa1172169c3ad05a514960c5855a8587168c32b41ab84a62b420d3c59b17fa07bc0d382c3185e06ac0e081468a3b2a9436b44a5894a281a28bc253142d036e5fe859b1842036c22581470756184c2b3450b8e120dda172c14906c60b92284c717237d140619d812089f7194c3e644f9801a39ca27bc40d00263d72278c431238913be4a488de89930e841e4446592924a720cbc95d032e03fa1a2c75d08c90b8626487f083e307c47af42a38bba26c41a9809f0d1d087e1de895283e3134427683f1040212647a78f61233e0d147aa83c9055a10c41cd83a11bee3d6c1cc8f610b3626c42ee81d503e2185c149868f1ea20b8404f821f1492253c14b859522e60a8a1a2cf6109de3d441a28c9909860adc21383990b7d0d160038037068a3552277cf5304a24a944b782a90d4e109c6fb81df0b823d6a276cf59101a3d72275c1d509c706b413a44df83aa05cc091820f0c2e173c2e444dd88960d3a26ac9b90d651196904846485cb0b941a844bf870212fa268d1b71eb913260b9895c834f166c2f885ed034e048a252c1ef05e7048c17989b08197032c28080ce894308c48de44999f423e8c7ab84c91f22128424c8279094a3282264cfa309423d5c9508ca10a8212640c28317048a)) (q (ReplayFast.packedGroup 6 0xd42bc8ffb006e480c7e74757869a02643ab87c50f063f747fe80990a823fec0208579053a02dc3c3ceff09ba3fe23c1c757069a1e0a3c2d1c105360e64408478381321f147fb877f9fba383c7e78ffd0edf0a6c4974759853a193c36b91ed1ff51d5e01a8579069a026401b87570eb20ae41cc8ff71ff6383c7e7820d1ff91d662258efe8eaf02642a08ff71fba3fec4648e0f04d23f3a3a8c5a523311d3e0068e888e7f0a64134c25304d11cee24884008e67003473a4731801a3a7a02fc05f056d1cb60038cb681330d3404c472798de318c62f88b918c91bf60068e8c8dc3094437041ed874a07b2370c927035a24c2286cd471a8a0aa469b409981321432192c1dd05321a9c0d282450d8e1c6434d811d01ee0c94182c47b07320c1204cc0990c9b112c2614585801a3a0a227c007195d02662c2844f1bd6161404c462b800e319a04cc44f01320db431480350af218ac7038e0b1c32385c14e8a0906721b5c89288f68c570db404c862b089e18a401a85791c16386470b829d092217f430c84c71c2518ae227809918c200146eb461d801636a230bc00719d518260038cc08b1f45fc62c80091911113e227858580b614362bf8098889f02642278efb0a1a3c2478382a91df2002c01b8d488a1b3bdc1b68a830016352401b80351df215e4271c18b0f95113e04c9117089e0264271800d1d25138e1b687bb006a15e408f829d0922138c3268253074a4022227c44f01320034742853d0a0220347ea82e3201d140601b87ba89c7047c1dcc29d0771113e04c844f09ab131c2bf444f8e1a02621dcc4910e6907c61288930829b0a3c8814099858605340f8809906da1a7c6f941f1829a026429e891b22fa168c09d8df282c71adc3638920813302640a681f122660b0c722415d837a24c20a6c34d06da058c34f816302ba02640f883b91e663cd479783a503ca03f43a5874d224a44dc0a68173021a1b8c6a643b982c6057404c82c31e863d2c1688f48875b187479241638a7a20340b1853d02ba04ec79841638a7a20340b14365837e00dc2868bb682c702640f8815d0c9e1adc29e813b1e9201b493f84611e4d057604c836502ba07c4329870b0c9e1adc0b1825721661b8c50c814c82c7058c0b281731752470a0aec09903e2193c35b889b0462093c6f1846102ba01ec84443ab8d2a47ac137436581320eac1d68365216d0eae04c81f107560ee430b83ad089e1da21dcc89b0462269a1d5c0990a7a07c41d583b90a690eee8d3873e8773026432786b7049e168c1d68b81211905760ee815d0d290eb632787630d6e0ee21d5c53d101a226c118864f0d6e0eac0208fb287571bf446f41f1869a07c21b2c5a322f907c629c880d0a7207c2168c3a503ca135461d41f183e204ec8e0836d08960eea09dd1c1088a112c2cd83ad075621f4929856705a204ec20241f19e0a3f8c1b280991c2a093c1b684e31bc6193c35b926d0ed205648058fd3053a01040f843659e0a0d947f143b984ae2e4c26f88de86cb026432786b7049e274c0b2817303aa2574107812313620d942eb83b9061e18aa271cde321f1133e1298942865349646cd8231045a00d414e8f7e8503103419440db8506459c121409986da036c04c80c980b60614088827b0a7205b42a780c88133026429c880d2055026606d805b0a720db404c81850a9e04440b6827b019330848e084dd07a2175c06485850aad09ee0888539030a05b4177816904c209ec1408151041e06fc0ff4099869a02620a2c92f1e29026606d84cf09c614e404c858b238213741cc8acd13ea0e041c2847b080a05146c440998c921b0c329870b1e3637b478c829b142e1fe449781a309d60262271c6530e16133c06d853909c6140401b858f1a3638ac27a8df88a03408478585011ec5163e329870b0a7214d40df85a31ede415c29c89d711ee0e641d28381238221f478a4501a38213961cc89d689c714e40208f0b238200d41cc86e11af9133e06d805b099e192436186530e16138c1298a1709ca38aa271d05905361fe439381a303aa138c82844e5942e2b44667823122ba055c2688d8c899f133c27290211c3618247b144e58c9644bc329870b0c8a036c29c8037101a3dbc2728e2b1a3613d61c288f689cb1394304905889cb094c8f68833051e24b2267c0db00b6010470d8cbf203e094c568823122ba35f41c2878312b5036e1a680da80e30f3403842b585b20ad20d3c53b034d0d8e197850085170d8c14544a389ea128a22ac4cf08a90f6e29e83da85d309ec17442b589ca0ad209ec13d0e65126e00387fc85cb3f142d1829d092214e44fa839906a60b9420c925a8883168c24d873f05cb110417244ab848a0d3e14e875713ad036e06d834f05863f121a7c53906da163c2bc84ab08960d4c1cc834f13ee403a255c72d0e6212ac7058deb1c32385c709829d075312441d444ab8e5a1cc432b85a3201e12447f1829d0956487478147318a7207bc50382bf0245149629c85248e5b14e4396844b06a60e644fb8fd88e5b3f2c4648fd91c1212ac77c4609853a12aa2c7c0410b1d0f8e29c83e28b1f195c076c5a31fa9036e07680db0c1107364eb858f0e0e075489781cc87770f841dd40db8896150415c83e106da036c1dd460981da0db430485790a7247041cc89f71f911a7e225853907c247041ddc69f071e) (q (ReplayFast.packedGroup 6 0x32404c8df9069a381450f80451bf5047e03680c90132030c134811f1c8638741a68e4900b618ac48580451c59047e03680c90132030c0a28e251be202640618039023e349c71a800b2289051603680c9013205141068df51bda480c0228dee841b09a402d806d0132030c02280e70e4e06ac7148a1f1c7106ae14e851d23d9051603680c9013205141a68e2b1172011471d41459bea37b4901811f1bdd04d630c85fe80db0264022806c823f011404c406d80da04d408f834d013206ac021814505863e2a0a2c099008600e4061820d028a0b7c1618fb285bf09441548fb104f6359a0a2cf7f1ef605146ac427b8016378a106cf711ee63d8c7b6829b03c248e41828810835719f47798ef51dda3bac1548ee880db04d41a68099018600e40d5827b00da40b485d861d23861942036c34d026a01b40d5827b013200e406182df23860b8c106863b1b4a1b1c5a88ebc85c7026406181ab069a04d4036827b05be026413480391b56002c061891d21690b7e814902f041b0a7c106427b8586418a0d5c06d013200e41a680c3026a06ac13d832520a2362c0f0800b014909ee14c85ef04f6083429c809901861374827427b8586415a0d5c06d03561c6484641ab80da026401c834d026a030c0d5827b246a0034005850c84f714e426e901c8357039c14e81872042422c0a2c00b0b2901b61a680e705620264061813503fa047c1348263028a3c3478e8f3523860a7c4d482c300d905160fe81ab0532051478c81dd0ce9051614c85ef0fee05120d5cf0b1e523c94795825103ca0a744d44135862609a208fc67d069a0264061827b023e04d47b88faf1efe3edc50f8f8c826b0d3413d811f0132030c09a90b320ca40b485d829f116600e430e41358132030c09a864f0d6e06ac8a9881721f906ae8288783203d04d633e8099001604d412782df030e47cc6cd41358072362a08fc33f01320d3413d867d023e04d40d58f650c7217b20d5c1ab116e07940ee865c83573dcc28b8f62826b002c01c82e2823f09ec1a680990186047c32786b7026a06ac8e18b928357404c8148797205d04d61298791016e0a643cc9020823f047c0d5834d04f6002c05a82630cfa0b7c34f81350aa60e3a16fc039013106ae1a680990186490405a867d13c2109c19f827b04c607f401c82df03563e3c7b285ed04ae470c30c89ae835702d433e809904d200e4061834d04f6098c21389e105be0b8c00582b1248207f417d81ab046205540ab819303950b8e6ab8d5b1ace0b8c6ac42df823e1a7c0058947099e0b7c3639013205224d4817469f8562061c8d989228cfb010c04c427b816a032613d8268813302640648539101a395209dd1ef095a19f2064c0c904d21d5c09d415d853a48d209dc15d01920d3429c869f0f0a137409d478581323cfa34fc15d01921e841a6853901321a7c3d38785055241e234fc69f02bb03243d0834d04d2016c29c809902ba1d5e01b82a18b3606fc5db82bd09290576150815d05c6203483c42a1a0fa340c85381dd000e22da064c0c901320cfc3ab82a10b46438a3abc0c90eae14e404c8f3f09ba43a23abc7a103ca1d5c29c809902ba094461d86b30d6a1d1c3b083d28eaf032434fc34d0a7202643ab40c98a720264064815d901a428a064c0c9013209a402d87a10d3e057467e800722a61e2e020849882bb093c40b815d0d6e1e7432740c9813209a402d80c9069a340c85380070f151a7e3d280990a721a7c3d3cf2d09ba428a34fc0990f420d343d285390f4e1ea4154869f1e7d1ea604c869f1e811e9e79084dd20f11e9604c826900b60d343d087a50f4e001c3d490a10c7242923d4c2e3132a439a3d3cd0305c6338a3d2d07719aa417400389ee8f43026413480c90586410206dd15d01b604323c2c53d09ba1e141548f208f3f00340058d3c8f3b001c0058c508f37002c6bd47999bc6422a3cbc29f125d1e1e01b87c489ab001c6f14269813209a40618fdd04d2030c29e809909aa1e1a3c2c0c30a7a1d5e7a084dd21d5135626a8269018602641a68ffd0e7e1d5a3acc0411f9d1d5e06180411f9e145c7fd473f806a1f1226ac269018602642bc84d51f7e0d347fe874f22a51356061834d1ffa13543ac47198a721372134c26905863f8a134c2690eae0d3419f87190c26402c7e1804520120aa430047198e321cfc3c281e50f2e010c0228f5105523d7a3cbc29d17aa094402280390c3e1e4e4508fd68f0b1e143c98ef7008a010c7dc8f4f1f8e0a6c106c1e1041a0c1491c47939f8e1e440218f4e8f230a7405b4785801600e46b4473f9f9201140218fd91ec217bc808471985863852134c2692332168c7f142f588ea155a134c54104d20bd46f584dd1c290bd6134854105ea3c0c26e900685eb09a42a08757069a011402180390e7e0bd453f8ee70f0a3d7a17ac541053a1e440f08a270d4e1b1c122817124220bd438c89471a911e462a08ef909ba3f5239fcf0909ba403a134c2692332168c70a42698eae0d3439f8269067e011401c90090c02181c005851684d3011401c826914fe451c14d800b125d09a614e82690ede02dc7eb42698a821e54134861e8f070a64497473f8a820114021900b20223f6439f8f608eaf1d5c04c87830f8a3fdc7ee8e0f1f7e1e3e2ca8ffa8f1b01042bc478ba08a27bc87347838eae02647fb8fdd1f7e) (ReplayFast.packedGroup 6 0x4ce326805e8257095c1c5411f8b2615ea03ec18b01ba1bb403e40a984a2118202fc05f013300f4036405f80da0d340a280a900be0d3485d9065013240b429c90b30256185c4858f8d023e42da095c05b1fc902a629c806d01520ef42e0891b026502a602f812b1e3a02a479680991e1a14e4797834d1e6a3cc408f873b1dd9052e358875b029504ae036834d028a04ac02f834d015214e40cf81ab214e42840ef8b9321461acc08f86c309a612620d5c53900be02641a6812b033e02a412b8263035642d40dc8ce7000e42c42d1811f0ac20ac414f84910ca627ac38584a3242623dc19a89e88373016c7f041ab833e01b429c805f069a04ac12b81df17261adc35986b5224a1d1c3b081ab07a604ac0cf81df17261adc02f834d154a33b20d5c4c3056e109c1cc822706e60e140198daa833f017c095834d20ce067c2bf80a920ba14e40d5811f20c506ae7ba849109de194c7e581730e1604343208d8e833f016c7e5412b869a01b40958145877a1704099c447021104ae02f80992052017c04c9013015240941a6902f0a7204ac30481331eca047c8154133853e194c3be81328257016c7dd405f80da017c2e08447077a0d34084c9b10d1e177202fc53900be04240958f291e8a077c1a68f4d0ff21b1c3629125225e051408f8f48828b3d3414d80a91e7e3bcc248822d0c8208c46a8915d1e0d04ae084805f015201b4095834d007605147d79145000e402402d8d0e825714e483d834d0256047c846412ba1223dfc24880bf1b360dec7eb410980be14e41288109033e0d34095811f0356077c7a141ab8b7a3d2a095c06d0a72017c084819f069a083405482510132098c03482b103563bc47a38299223e2e444f686d70da6076c30d869b0eee04ac2488f3a82571cd409580f50e6e17920d5c25124063bd414d861913d9067e084805f04a214e404c82631e4a0d341068f2b0c32067c08f8f26833f3cac1308eea821301b401d810900be02a4161819f00b606ac7d692831a19067e0cf9006835709440ef81b9033d04260be834d058604247be908f0356336a084c05b1fa9017e29c809900be407c084811f20a904267b880a920860d3482c806d021233340038aa5238e0b92084c0a9208601b402d810905c9017e29c809900be3c541a6820d03e6047c78b41f39e1602a4788834d1e36186429c8ee905320ac4099922f09221dec1cc8a29224a0d4c1fe88f7066a288202fc17d0a7202640f9834d041a094c054826307d60ac44f6805f207e1864822405f87d647b436b9125154a017c30c8ccf00b63f2202fc36d19924a5402f41f38132098c0f9901c84c30ac414e89ec841b490421e835283e7406c1a690210c32094c29c811f1ec60ac414e81ab13da32fc92084c2837324c40d68b7a833f15e445c8626831316948f784ad241a109430785f4828b22e450f8fb6826718645824109801a3a8a04cc06d119e026409990b1015242842a0806d067e047c0848f8919ce45c438286f3216a124432080331b4904ce04c81331e4a0d347a3829b028a3c0a099c099026605f4843854f031214941a6819e826702a404c854100da04242bf8133211215cc1a690fc8267150408f81330b0e067e2bf8541033e15cc805419f830a05143e584148213149406e855f0baa0422099c541023e41dc7bd858721160a748f686d7224a2a944eb84c519b104260f98260813302642a08109015204cc776811f1e6104ce084834d0a9e02642a081b9023e06247938f05030a04448e78557048a0754099859302a206b40cf921b1e99067e7a58619053615f48bb819e83733bac77a81b90af104260be810883730a6c0a2417d807601b208fc44100d9042604c806d007e15e49508109193a04441228e7915c23e2c21385a302f9042604c806d0a8200fc2bc92a1069a061408891cf03e609848b48151035a20347be91cf03aa05140d0829b0d8e39fc5458ca8813302a41a680e705620264084811f1e5a3ccc79a8491053e48e40ea91cf1df5047e14c81451e0e0a6408f8145822218f48e7411f9e123bfc3e582990ae218640e68491073248e415c8a450aee49042a88a2a82133c8478e8f291e560a7430c922f09220e642f382b90ee6109c77c875d07220442054c03f00d902663a88109015202640a290bb2542185c08f4145830a1f2a04cc0a90212026402d857f023f4a2432840998ea2042405480990a82016c67690b90222168c12283bb1d8502a608487510152424483d9065092202fc9508cdd0a3a0ca205fc64122761c2a054c1090ea201b4054905d20ce12449508cd122e21c1432080331b1d02a6036803301520a7430c81350bfa109c248817d0b4641e2054c25320fa367475a8789070a016c66f91710152035c38280bf01de0dd2084c751028a047c3a8814501ce0ac40848fe71fba3a1414f861909220ffc2f381d50ef603745458cae8213150412982990d4e08bc32181d50da21b5c3698b5b185e1d743bb82bf04c20c340848aa50372186409a85fd0b92178c4f2842d090a09ca0dcc18b197905167eb8fcb11923f641d48fce823f3f942a084e30afe15cc808407d80fa00c2064c1d513862d6a04cc25305324a24353406d80da0264021844b04d214e402d844507c2162c1d881b905e21014142826d02a901b608f806d0132030c33e8e01023e01b433e8dfd1bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfae04183eb087a011c1e8443d8742132421e8fc90cb63f9a1f5c08307420db416e83eb0af2279c18f8fe487d70b741f5808281e30ce407843eb888200ec1f5843109923a4c70c800d2229110621e8fe5201a15242af85a10c160a3c8ab443d886217ac216c3f718221c4a1f5cfe51d224044178c40f0b61020e0418fcf1fae00e43ca83e081070fac1788fdd010615e220ac42715d5020e14c82dd010615247df42f180720bc46b6840580160f9218fd26505320c7c35343d385324a947ae88e91ec10bc601c82f1001600fc6aa8d1905320e9c1e943eb87d600340218e8887d70fac1ffc3e11ff50fae17883e59d0a103c329871b0fc63f92178c3e105e23f1c02e81df136640421f0c6530df610c48e9832f17910b7616e872d196e3ffc1ac81190862402216ec2dd1fa232b41ac800724e2046216ec2dd18ee0f461d083c5864e0d261958acc85bb0f141a4803f05ba0f446578c6119320a641d3878307a7289c19991ac87a30d64003832702320e9c2188e16802307841d387830532289c36091130cde0042178c6490d86403417888e920210f1602183499fea0e44659835906921bdc8a483f7081e3a221c8c4311ff50b7665a8e1105ba0e421ddc0070e910ec61ac808b074e07845ec43a98c060ec41d4835904420ee670389c51c310ec665e8c610ede32ba172c2e5075332bc705839186b20882172c2e5074e1dbc193835919790b9670c82e505f50e3e0ee82aa825710ec095401180220d1a1c5c29b0c32142a1a6cffd05523fea194c76f0b5e15d20b8c3e502e10c9612287668557000c1554305860a32f2186c00324420bea008c01100ed0c160028e9285f71b1c178c29b034a192c0ea912f07ca46aa172cd1924423182060c24f0ba210cc06042e3874e162216fc3a70b690b4e24784f0855f14cc15742c38a72288a0e6c2bd09a20afa0dcc445084e03a20d3d1b7190d067e0138269033e009c1b681cd05ba069c32786b70ec6009c801825118761fc40b284df1ffd069e1b68269033606e40d342bf8b36125443e4269804e0db40e682691f823f4416e86530c921c2c3618539200246dc802829b138a1fe40d184eb1ffd09a6013836d039a32d474580050a823f44800858704d10ae6169887c813f027c0844289804e341c8db8d0a84d315cc80241a7804e15e413480371f82009c04282dd1ae6067c1c280270ca61c2c37188f71ffe069c802419f807a3842042c05b033e02142618427222e0a1692e8e84833f016c036c1cd00da12640cf82850e7e0a2401d8e0e8513193c35b927f1ff50a160e6806d0eb212620cfc1cd033e3efa0e6c05b039a0ae414482b900da073414582bf001a1c5c14242bf89860adc213839916aa351a15cc06d039a0a2c01382b9070a130c15b842707320dcc38391490bd60fda15cc539236e35da145c0350af1073602d81cd004e22546b9821b056d0736036803503990a261c282890fba146a144ce93081e130c15b842707322e72142cd33247635ea139c48b0c8109a60138fd084c3197c70a4227867e17c210dc653070a0e6456441f3a36e3f120e6c05b0af106e601380411fa1020e7fd8fcf24063fda036c06d0106016c7ee41338cc2106c5684083810601b409981b90986016c0e684271ffa094426041b980da016c0d5c65f1ff1065e207817d853a200a041c17d00da04cc0d5802701ce15049508ffb1ff246dc8cf8ffd053a06e40cb80690105076e207880283731f74294417d80da06e40be81cd240617bc02d8ff711e6383a0e6c05b1ff505f6036817c837301b40cf81ab80b63efa0cfc07d0105065e7fb821f1c1d05f602d8fce826701b4013805b1fe9047e317912502c501b602d84f7010a13dc02d806d11e6009c29c82b7073240047ff91b7200a48bc801407d89860d9c15b807d0abd0276147910709961aaa04cc7c9105501b602d806d09ee02160138fde80db01b404184f7004e3f04708900500bf400c013815d0bde017a041c02709860d9c15b84c7149e157c0c580dd018e027410d4081a36e42c2036c2b700da130c2268367088a02044e6819681030f1429c91b7051501b601384c3056e14e41b3866d0a4e13f41e2846b01fd017e38e8fd0804f01b401f817d004e12640998027033e428c036805f089617040138133010202140cf8083013243a4871920320f1020e013819f20810206099819f1ff2009e1b6813302fa067c0408f8b026602041a6806d00be112c2e0802706da067c7f190b9216e42c401984910c3214e46d3864108024704381906307320d9403f811e810301b402f834d06da04cc0cf802702fa112c2e080811f5a3ecc7da8251100e00f47be408186da04cc0cf834d00da017c01980830b1e020487f408380da00f4013825100da017c1a6836d0266067c0be844b0b82020c08e83b921f6480c84740cd801a002c698408380be112c06683d101b211b42024081892214e48f489f4804f0db4099819f004e0d34036805f0896170482b902b20aa413c29c844523820e64074922f1edd009e02f854109ba009c0428fe306da009c042806d00be112c22282b901d215e41cc854109ba02641a68fd5039a403a013c05f08960a2415c806d0102020c06680270225067e1a6805f089601b42d18463080e128c909812d01b1021602f844b00da0ae422291cf010a0f420a2c2450c61) (ReplayFast.packedGroup 6 0xfc9258fdc81eb00f407a4201833e3fd207ac463007e03d41348ff481eb11ac135803f0af20a748cf8c7708c604d410080f509ba3a0c91f8cac8403467c10082b10419128e8a8918313b103d626580f4841b15e414e8541041a28a430c8ffb02863f5a07ad2471f9d02b605680f488d70c1401e8fe7200a09ac7b084631fb223244598fc9028600fc7fe40a7891e24d40f086c70d8a029c8a5912f07f202b605683ca88c704d47f5826b1eaa3fcc7ed829d1d0e123c2354349807e0212135c04104d50abe01c8d6e84d704d425182af04d600d430142f19d06001465642af86da02147438fdb1fe63fac1788fcc84d7128c157834909be067c268848b04d6118a26fcfdf1fce268c7054463a43a38221a4c349055e128c2318fdf1d0a3f9c8868cae88c7067c231848b09ba3a0c7dc92190e261d7426f8ef9104e3f5a26fc44501d23f5c21388f489bb16c44e284d9881e3a02231c19f1fb23a4c7e4840f132a2f240dc8f0886930abc25185410076118c0cf8a2509a109ae245829b0b6209ac1a444d19fb2386465e83a503c20aac39c44639fbe28947f342af894604d47438fdb1fe63f3423181351fd63fcc2d88fef0536122c2068cb118320abc2b944a3826a128c02184cb9fd23a2404280051965131e74380051961128e01d80430efd125620786530e361f7a236cfdb1fe63f347de88a11c1911ae90c87150eee27647f844639fb63f344e28fbc82cf44ac030413582ce1bf409a41898312059c37e418982ce06247fb801108c64a643ff803d1c25118e0208010826b059c09a8e1302ce062416c8ff682cf00440b3850107a1111e195920482cf0044221808d02ce00440228fdd083e3efc09a878f1c1d059e008850102cd110e01b80450f89059e0b38135002200dc04b84ed1a31059e09a81671c163f9c2218fbb1fca4484171444382ce118c0464167826a004422184470312383c7df81671ff5111e0228ffc888702340c4853b101a3fe221ec53b101a38521d4c35907230e149114383808a3fe21bcd115048227d2046c08d08790b661d182d886c70d643b841c3838635ca046c011026a02340228ff51c22004401b88951ae60aee1c287e8841323a4800408d826a00440228209002200dc04640978ab60482046c097057602342188ffb04c635e21a4c40f1bad082670780970022082470b42d98692048215dc33306720cec18d83910e8109de1b18b8c8413279c3c64189808a004209ac03d002102d6129871e811b198c0468574810710ec09a401180223f8405a80111fa6020c80481891c2608247fb83a3083e3f0c0ee85ef08d609da104c05d083e3f0a0c4d009007e00cc6ba800b083e3f0c9188579027704ec0c4420387461d2209bc6fb0c0902d6008900b1fa63f8405a8e13026e4024709900b1fa60a6c15485491f8504de804872d0552080a05ac0111fa6402c7f09009016a00cc6ba800b0536285c2a482511f8502d60089009067e1cb465b83590412004465b83590e5a3f4c0418fe1007e0fc405a900b0536285c32981190efa10ac09b803b2532179a104d28f0231080e32782fb1f850046041801104060aec70482091f9e16142a34209807208245a542bb807e3f3c01987950a8d08263ca8440840700447e5820304123f3c1d08fd9057615e49178fd68577382401a8d6b0f2a098e89586e2841300441018fd71f9e0e847ec8fcb245e0ea2101c0111fb23f2c01f8e0904063ee47eb81679876059c1714203802200fc7048fd9074e3f5c30c8203007203746b581d5128e1d2c2c042038afe1d2465641fd8b46105c221401188da12541bc833f00220db410183a10106111c0f082bb070607f413189ad04123eec3f78fe485770db477d82bb05b215e222fc3391655111e2e985468813002c1e8437988da125400883a106da020c1c18409016a0e841b682bb0af20b647dd911706f110267058e171c0e480c23584088707020c20f846c85b3128c14c8447187d0aee0f085d907420fc407391ef084e0aec8918c17220a117c16c83830dea1abc33944a386da11ec256826b053215e2236c011092a0f4400691171d260a6c2364495802200cc1d087bb078911ae8f88578884b00cc301440983be09da1dcc5a5187e10942044329954a0bea008c011001a3a2401c87ba85cb0a6c235401185ca3f7417280111c1e07841d38083014a0ca42bc401185ca3f741728011007615e42f98fbf063e15e2172c011007e020c02182e5098a1254251876f07710b960418043098a125417292a508d6152470544c58b4a12a44dd8b4b084b17d426c860b084912567f38f610f063862172cfe50ede385a008c01119660d6417282211c1d0b9600882e51f7e3f740ef80a5075300ec2bc42e58022020c7ee8ff9075204ec17243a99fba112c7fe42e58c7e15e2008c08305ca00e401f8043002217641d4401180223f9c02e8fba8023125402e8cab1e9e004470344a39fce3eec95288b2892b3f242f98f6085cb00fc01c82e488db3a442358dd685cb107c172446b874e2042231cfe3089b14ec406444b8c9e0bea223c4270575110621386628107020c21ec6fd1ffe0f8480442dd8e5e124a041c0831fa20b747ef84411eb210f414c8039112a0c7c4598fc08883020c021843d9fea0e84745800d07890fae14d854881070fac0418e83081e3f5c216c4310859)) (q (ReplayFast.packedGroup 6 0x493c0fd838108f6165a03fc3a503c21a340d68ba3024a1b041c0807f0cee493a070c18b0646157a036c0e106521344036802705e901b60ec858709a201b40e68ff902860a2a0e6cff909ba35dc0e6900689bb07841d282ab1aed01b60368cb889a3030c474830b811e401a0f3c08b0556068403981af0615032636b86c701920692049c40d012507660ec8fdb0b7607660f381d91f99079e07081e7004e011417a806d008a009c7448c77008215e42f585de83cf0ca4013804505ea01b463b81e7008220d42bc803702e6134432f83110bbd134663b8cb31ae2041c0458649003e19a4195805483cf023c2c3900683cb023420f81e503cd118e2488462831306247f644018a7e246a0f3c08d004e062402f408d811a00fc17a81e7011a00f42c38fd503ce02342c38fe303ce02342a0803f080112ce0478fd283a3023c7f0408d807a02320bdc013213102360bd808d03a240020fbd12504e905ee10a808d82f602347f181d18a7e46dc0f3408d82f602347ed417b807e05ec01d857903a207dc5b382451fd23f34928875e87ab1234009840d09ce0fe41c0871512664a020e8c17b00bd06ae206801307a905ee01f808d16ce091429f81f7185e079c0d581231362166c3128399028e18442b481d1007605ec2bc8ff90ebe3f5224ac40d00261c22236c44f096511ae047900a886710c42198d5088c713942ed43d39fb23f9c0a18ffc86930e1428d42f584023f7a10ac08d1fd5079e01e81e7119e0854138c08f1ffd089e06b86c8842b079c467808f1d1a402c2a0803f010a3fdc65b848b000a288a0f3c1e71fd608540f38fcc842b079c01f8ff300be3fa4245853f16ce09147ed829b23521b5c36991250d861ddc391837683e743cc68583a10c09079e04681e583ee0bcc5b3405f80be3fb20e9c43b24d206ca0d5c53b03cd03d69558be881230bd42ac408f8ae2017a03bc93701f9017e09a8077004e3f6c0488e0d0602017c047409180ee009c09a805f1f7a3f6c03e8027007649bc7aa408f842a3ef203ec03d1f99017e03b841f00bd01de03e8077010a017c02e83490a4a130c47482710abd01f602f81351d0e3fac03e808f007a38341d2886100823d52047c05f026a3f6c03b8301011e3f347de80911c1a1a447f84091806604d402f807d1d0e3fac2078d6f070a139c07a408f826a3f342af8549051e04d47f785a10ce101f67f4805d01c23ef203bc05f00fa16ec0e9807d00be01dc047819f04c231dc1b6882f0f19023e03b807d00be01140d5407783a601f402f81f3012201dc63b8e091f72378c128822680ef31dc03b8cab18c21a4465d40778c9e1914363874b0cde09841d281e1125e2e8c03b82ab0522023a048c07d03e6074c02f81d918ee0ca40f281e1074a193c15587530c8a1b1c3a582910cde2e8c03b808f8122023c1d29229036a1b2c2cc43298b0e38520f9c07d00be14e40f9832900ba0d2632f8fc483e701f463b81d300be0d2447480431faa193c3638e1507a6289a0e9c03d00fa017c2dd8463007601f402f846d03e63d441788fb900ba074c7e741f380be01f4231846d007611ac1b685790a7221dc32a882103e511b6100805d1f8111ae29c803f0651118e03e805f04d6017c03e81d900fa017c2a0803f0402100601d82ad02860d262c38ff8865346dc7fc426b8b0e3f8a0f2c587197107662c38fd480fb017c09a8feb1962131c03e8e0d04d63ef402e81e51fd220bc1d28f5505560762135c13501c1076601a8d6e80fb00f409a8fdb098e3f3403e8fbd03be029407ac03b1ea901f609a80e100bf04d402f80271fb63fcc07a8f55053a01f4706826b1f7a07643f0426b826a009c29d8269901a3fba03ec13500be009c7ed8ff301ea3d5403e82691f9a0a740138e87006635bc0228fe9014f12440534269804e09a49378fbc84d30a742a440f580fa04d402f803b0082009c7f98fdb1f9a0a6c180854908d901f609a805f004e3f6c263807d1f7a03d401381351c1a08566f181d984a23fc207ac13500be009c263807d007a009c7de8ff31fb627147e6407d826a017c013807d01ea38340ec820d808a3fa20ecc4c70ca61c2c371929681eb00f403e40a78c821a748a8407d826a017c01384c719623fcc7ed83291f99017e135805f1fbe3a147f38f53091e01f47dd80a71f96486401b914903b235b2053cf531fbe123c2008fe480fb118c07a8085008a017c7f3826b1ea63f7c2478e8508c603d47e5807d1c1624d45b586c680bf118c10682690692029c10a8e1100be3f0210ac29d2262375c74081e5042a2f52053c46301ea02140228463041a0d2414e826901ea021405385491fa1029e14e8039014e152474140a7881e05f46b580a71a310d26106846301ea02141a480451f923f6490190108693083423180f5010a011446485491fb109a6231834901e9083623180f504d63d64739800d092903d613580f51fbe3a147f3844f1ea6123c4e540f581ea118c135820d0af208041348c7708d631dc707924b1bad11ae41780ad1d1109a61828e19105e3ff2106c0f504d608347458cb51c223d640028783042102b614e848f0ca6193c325871b0dae1a640568a4a841b011407a826b041a09a42478c7713963a0c3c18dd684d33d446fb8c991ce64a940f08522841b0c147b08e190f063f6207ac26b01ea3f7c742844f1ea6) (ReplayFast.packedGroup 6 0x31da0e1c1c31ff1084630082110186402c450800b0072181a108cff31142002c15741c3816e3fbc061830a816f017c00d8269016e070c2d081fa83873f047ef813504223fd425f8fd10446070c18d4223826a400c195822284ef0c6c19c81208423401480182a9042109ae0ee87f8816f006c05b822b9f8e1c341f040b784d202dc13583a304ee004c2068741086208aa13bc3a304ee1cac4fa427786da11ec24681710af109ae0e68e93001a0b62104c041233d07361d18276816f02dc02e820900ba1d3a05bc26904d602dc09a85370a6a3f2c7f2859b039a44dc32a89bd167e05cc0d685a9041d02de05b8039026a0a2c32981cd0f264042145c79b0c3e0aa43ca426b85163f7409a840504d635b2145c0451ffa3fec218825109821e32135c59b227d09a602f900104d2006c7e24269851609a402e801b04d50a2e145826900ba02643c6428b84d201747fc422b845604d20e1c381070a070c43e427b8746048488a865313ea138422b870b09060f3c051426b9f8a04d47ea84bf1ff109a609a805f0b4e4562115c4bf1fad078e1548ff0824f0e8c4fa82ab0216048488a8483090e078c093845706b60c5205bc34d1f9d017e013805f016e3f340228027016e017c7e6822b00363ef47f88fdb04a200dc8af8d6f04f63fb2115c0b7004e3fa47f9801b1f7a3fc47ed82d103833fb401381438a6e09a205bc0b701db16940fd40b783f6017c07680b70b460e0a05bc1fb0b4640340fd85a300be050c0768135004e3f8c1b6859b04460e0443e8567038202da111c0a306361c0c1aa910705c103b607681fba2b204d20a1c01b026a3f14081c5a322b1017e0818135004e017a081c01b22be14dc4068fe31f8a403c154900c80db030c29e806d057d03c678080e1804e3bf206ec13500bd02ee14f8462816f185428a852107820422036c887088a0ae2023c1ad1075006e023806d003604d41ee8fe280db011c0368fdd1c16006c88b82d880db011c7ef801b07ca002c2e74047808e10f40238e11016e382406e806d07d63862036c0471c22011c70b804700da383c05b8e09003604d429f8431138e385405d857881bb011c00d857f18c219141ac911323a6385a05bc047006e18a4023806d1c1e006c0208579091a13c470b406d808e174c02380451c1202dc0368e18816f006c09a80470a7e4652036c01b026a14fc2b94047816e15fc07083eb01c202dc02380dd00da1e6c01a85791192152a070c0b701ba1612065c70b09d502de02380dd00da050c00d406d80860374023806d09f2232463b85490b0901b6036844d1eba011c06e801b026a14fc19f864f11921b5c1178245235605bc2af8173016e032c06a8363197a040c65640b79192038478480b7202103860818fd70f223be206ec01b026a07bc02382f3140d01b6023806d0afe038406e900507d63f4206ec04701c207ec036857f003603740ea800d1d120e8c0788fd7141e40420fdc06d0afe0384135800b008e010c01c81870a9103860368047003604d40228a07008200dc12285790f8a1e6c1d1834e80db011c00d80e100da050e19f82d9044501b600d813501c2011c03690051fea0e8c0fd406d80820384023801b0af2467c32984f10e163fec036901081c3006c023833f008a038480281031fa103860218135067e193c329864b0dae1d8c37d871b0d3203840818143202103867ec822b018e3d42023c01b026a100402385cd008e006c0708ff5026a194c37d859b074604d429f81210c0a0d5493d8cb4808f006c070828b001a3a2407880468517006c070820985b20ffa070c20900860db4070857f001a110c135831f1ce50386474813501c2194c80686fb094e32e2135c0390f2908ae7ec8fd11ea23be414e872484473ff40818fce83f7010450384ab0af107a638588f683b3045c85a41cd8df61d940a140fb83d20bcc07d419f8eba14aa0c5c3a306f106269129281051e48da0b8c2a72449050e21885b50a56474a082c119084e2d2a064c3a70c0901e6322866f0ca61d3437d83a703c224bc16f87450b02143c03c406d8746275a00dc06d003603240828fdb1fe60fac7e6410580363f6c0368ff301923f3470684c702070a6c3b787530c9606240ea912f0a7e05c2064c041003601147f4806d1fe63d542488fdb053a3a1c8b1929680630af415f401b804e006c7ef806d1fce00c47ee848b010a11b2018c01b0186074200dc031003600d40c58541055a040c082802705ea03247e7857f089503260a182f10191062e0828045011e31dc2258600820b006c013806d200a040c08283d3006a3d82082c0c308d5040e01b801b803600c6018808480371504301818b033e289400d40c9833e1504922401b80da150404786030316067c0e6836d1c3235ec7498cbd0116193c32286d70cca006c7ec83d30192288c2bc828f020606741c2895a820711ec00086670c8a19bc04582ab00e60dbc08e8055020a040a00dc19f06da20d4503804102e609142bc801b045602ac2ef41cd944a402a0c5c603004e01b40c580c305ea3ff474480ad0c9e15e436b80411f9e0a6c8d4888d0ea5062e301808f20163fdc022864f05f63f4a07bc699225e4524063c29d091e27ec07b822e8063009c261818b0abe0d9c52780c70062302401c822281ef0c9407b406d80da09ac7ed40bb802610342cd8bfd0176))) (q (q (ReplayFast.packedGroup 6 0x471c55b8ab300e108e62bf827f047209aa13fc57f122a04b413f8d311a8e34bc07bc0f70c9509fe1ac913b07c21df40878ee4824f034c021857f024e09ac207827f18a2142462d427f881e44ec327846717921bc436b842704fe340c1c289df078909fe4508509235231ac0a28c9284d7320464583391885049e2bf83590472103c575823f04d6375411f857f02b20a6c450812684d70d642078aeb085e10a4073913b07a6192c1dd871b0de21df411a82330d0a486419e8779070a0e1c0f58c1506c108e611c8d3d04d6351a11cc35922760eec08c870b0de21df40878ed5161a2c241c281d787360dd425e833c821f1914332864f0dae0a6c8d4925f243e1d4c8fc824b048e075c0ad81b10472008436d810e83d7193c36b829b235211fc3a9925f0496499a096c57f07c23222093c427086634ac09680e9075e18c406c827f08ee097c1738a1481a715fc0938d951d5a421482f8cd706b207ac7bc810716a20a743ea81190dae1da4117811d084e3c8c12280d283d7335c1ac857f008641d4090803b1c65049e0f58cd106b23a9c207812683d707ac1f5840f079e36746ac8be31b350f3e1f583cf081e0d6411f8f7f032e42421f5c57f07c23aca0f5c1eb081e0fac6258359087b08fc6cd43eb83d6103c02183eb0813337c1388cd487d715fc1ac823f0ca61bc419e838520f507ae69b8eb50afe010c75583850a2102f611880bd03d60dae2bf83eb080a487c14c836a880b15fc8578ce51f0e0a7c1dd8753073207540ef86de87d715fc1f583e10ca6192c38d86850782103c0598f8d020e292c6d543eb8afe0f842a6921e83d702f41f58043080a368c84f8ce5070a0d6418d92230c8e42ac72090a9073208f411d89b503d626c2202c2310afe0fd6184921f053643da1f5c0bd0afe0fac1fa43ff9b4214246d543f587c200ec1d58e4687d708c42bf83d38612487c01d829b075639a21e0c3e11d810d2e69686911ba902f6118857f017a0d2c1e04201881e4864100849909163e021e0d08520be14bc7bc434b86963a9c8338cd11b1e3dd42078a4b229213ca1a5c57f0696103c1e08d9d097635621e0c3c1079f337c0cb8c9a8783103c1ac823f095e3dfa1a5ce770a5e3ad21a3c40f04e3122c33c4127847e419205ec03b01ce02f4118857f00860d1c11e823b04e20f04753905f1736419c6688d8f1c5a4174207834b024d0f0619f857f11360f0464883f507750f060978ad1048a47ea1b3c36720c50a4e0ca830a810f14dc2c8858d0526028404341e99efa336c8478d9920f20e148eb81e8875b094467b43838dae282204ec645013a487a1bcc24f227107de0fb906a86e3192c324829b225e1b0c41c4367a17239144b88f8a86c743b46808033000e228472b41a389160a6c0d18a510fea1b1a1adc48b053608b48a686d7224a0cd40264101856e471c246833502010d360e7834d22b90d3e14f849114a10d362cd8a52868f423c84090791b320ce61c2848b001644b2015c02b02c50ca60ee89448547418c843908d04a20a8a192c08519c50c7e02d8ce8862b001c1d58e448623197c831430b92ba11d4107406782aa019c0ab4305a1ea48c47d343018072021217dc65f1a250bd61d68dee85e307140a942e19b36365c68e8c4b04a2135216fd08d12aa165471b42db8d22393215cd1011a090ade465852c826741c46c88251001604ca157c00712390ab61d081630df2449422383468553002c48e42a784624a2a151c931039e366420490788517077c8f1427183960b6a130cf7502c63e2212bc3a106e20d1a106c453214a095c79641239362140c09142018a5a292c83e41fb873226d20fbc0c320fd079601a8f8080cf06b403341e3804e08020e1c08d1f8104e60f2801a816f0db4042408d811a006a02fc0b700be04e470885a3004e07ec706417183aa07da09cc05f027238342e98dd7081e192c8a487e31c2d04e602f8261067e017c70c808f1bae184c2078e0f237e1c6c152808518c102de70a805f80be04e405b8feb04e2030c17a4139803604e40478fc302e227347e24171803604e405b8fbd011e3f0c0618fbf1d023f24245870d139504e605b81c30272078c1068fcd060205c2106c05d1fd20c04104c1dd0411078e7f981e3041a3a1c18089e283c73fcc7e681e31fb505c602e8fe90ca61c6c009840d0bbe0fe47aa847b02e104e60e1865f0271082632487530d2a1c1434541398272082404786fd051601147fb428ba01609ae24586490ca61c1438d837504230cd48df4209827202dc104808f1fee08447f042098272082404786fc8413194c38d808f08d648ec746415d8916100a09cc1c30eea04e406182090f0e030c7ee8ffb1ffa05743c642098272030c02f808518ee14f406186530e3628947498209243104e60e189cd016e04e40618fcf1ffa3f7426588a08273030c29e826b0af2021409c830505e225c432a887684d7030c04280350c06193c35b82a309160a2a09cc64f0ca61adc363871b054646fc09c826b0bd10a8e7ec8fe724fe4042145c53d144509a61d281dd125e265432786910c6a1d2c2878580838702dc7f781c300ba3fe40e1805d00be09a4042831118ee177c3c64269838601740428c770c9e1adc7ea8fe324fe40320e1c0b703863fba111c59b0a720a8a0e1c1c3201e017c18891bf171a1c6c1cc8653056e) (ReplayFast.packedGroup 6 0x3ae485390a30b46101c8ac841721422f0485280e902563cb206bc57f00e30d6489d864f02321c2c37886b7084e021c038802121d6168c8ac90e722020944876407180e23b52033c35900c6013c033905d070a418c91185a30c19019e1ac857f01ae194c08c80670e161bc421381e90b46021c205907d093211ec10940d786b215fc033865302321bec38586f1084e021c83e90790b4645642039077082e032483d8e31025603a47904087870a1904140833c80cf3aac758849b0b46456475740638afe018c0338087189a316c450803f188102f6623923118b1021e0318067009e021c6768043193a251c14f80bd0d8e14cc88185aa817b20346744087808615fc32786d7238e32a465382512351019e031804f0afe019c0438043030e02be3a983bb03aa077c1cc89b11b49021e021818710e6358c6b285a304a245645ea81df1ac1019e2bf804f00c6019c1ac913b0c9e192c1dd81190e9a1adc36386990732109c02180bd024e041c057843b010e168c205840708f6458c079829f023a036479a408786ce42e4269863b2162075404340afa16e168c08383bb09d2109c32586990d0a44ec378835907e2102c203847b081a458c09f833d015e0a7c1c3838901ae116c5f388d0824f3e2c5998b371f1a3e3c2d1856103be440494e91430c320e742be824904aa05d40d882fc817b3b0c75f8e7909a6168c8ac8ebc80cf193c8e383590086193c35b913b0de2019c0108fb50b4645647db8fb101570944880406780e239fa031c0631b1e013c6cc85a322b200fc170406380c6334466e80431936251c2b7838280c7013c2bf806320ce418c2d1913b0e9a4564832906105c600fc716406386b2193c32581190d6e1b5c3428427008601548f28043211a168c203840b081a11ec7bf91291862458a02aceb51cee0a745048eb2809f013c2bf806700c60154672864f0d6e341c68489cd04a20ae202ac06300ce013c2bf8055015604b4207857f22760f845e4871b0de2486423d80bd067a0d045648d00817b0e041c2818919fd01562bf823300aa02ae1f08c5880ab2454096840f0afe44ec325864907c22f2438d86f10d0a19a4214842f243211ec05583570656010c6538299014a041c24080af00aa1f540a0820a81570c9c19e83990155018e033804f00c602f41ac857f024e075c6d18db909360f141cf86530c9e370c1cc870b0de21b1c34981ab2485075e2bf8359017a049c89d864f0776046438586f10d8e13a40eb833d035612520ebc381070a4374940924f035a166c8a190da83570e642ec840d0822104c19a801321ba306c60e849b07360dd487786e913621cbc0ea80a50925049e69f8b0115fa3b3489d8385078a046438586f103ad02f62bf80bd2156273448e90a8817b15fc3278043007e0eac8e38dfe80c715fc027806700c60d6405e8127081e08fc11c8da8824f0d6469c8eb922760e1408c870b0de2049c19e40bd86b215fc05e840f03560a941dd871b0de2486419e847b07020dbc0c48dbc83570d642078aeb085203042ec913b0c960eec38d86f10d0a486419e877908f60e041b7838903560d8414c80a5020e1dac3ea41ab8312303205ec0bd06b244ec1dd81190e361c2c378812707f20cf423d838106de0624768412787e60cd41ba81aa80c7018c01f83ab055e0c544e68e4280c70d642ec8063081e08fc021812710e63592093c359081e2bac214913b0c9e0eec38d86f1007e486419e83ab238e2adc559836080c7018c05ec3e11a89018e1ac913b07760f8438d86f10732018c20680bd07f1019e033905f0afe049a069c38501a5049e03d908280cf013c033857f07c23372033c35900ce34dc207843c80cf0d642bf8067024e103c11f82a507761c6c3789219067a0dbc83d41279d560e140cc80d38ca61bc419e406786b2019c20784f3227645241dd86f124320e6405ec33d08f602ae1c0837e80cf0d640cc823f1d65013e0698067009e368c6728359080a02ac84f8385063600ec72040ab80861012027c06701a615fc05e804f0156342c67d829b138a0f143a992911a0902ae0558dc91b720a6c4e283c50ea64a446e140ab86b24a7c89d83bb0232444c38586f1073213a40108c23184a43841c281f307360dd419e89b10822104c0ea86e9014a0b72010c29b0042487a027c57f009e342c450803f18d9013e0278dc9114234946e392310076357a027c35922760fd432786f10dae008487b86e1223e397c01d8faa8043193c36b929f0cca0a6c8d4875323f2056c010801f0156013c19e40bd8afe34fc6418edb00e30d6489d877d021d019e03880d3017a15fc093840f00ce0ffc89d871b04724864676848b19c508e62078359047e44ec1dd871b0de2486419e836f2149019e207857f04660d6411f803f00ce391a119c3e119d5049e2bf83c080e3049c06980bd0afe0dac11c840f046a08cc13586530c961c6c34292190ef201c40f58509149612620f5cca90132340a038cbc9085e10a432786c70ca61df4378835907760cf41b783cd093207ac14c88b3182a4594038426b847215fc48a826b04fe316c62380f7188909fe1f08ca7032e345a135c40f06b22bac11f842904d6061c6b280a50ca622cc32583bb0de21c6c0ee8685067a48645258779155601c2135c40f06b22bac214913b0c9e0eec38d86f1007e486419e80670552)) (q (ReplayFast.packedGroup 6 0x562bf80150042193c3638051015e3b8476a882104d239fc01d8de6815f0a6c063405180a2018c76a40518ca61c2c327877b0536228408791f90ea60d540d681d501f209d46ef402180021a0432986f10c9e1b1c35b8027004202bc059840f1792109c02881df21ce0e145668539143902ce15790f2815f009c074402180021a0432986f10c9e1b1c35b8021015e103c5e484270b820414028c75302c205940d08225016202cc00c8051067904160ea81dd1cb2086c4d840af804e4384031c385159a0e6411140218ca61bc4385802705362284057802123f21d4c1aa81ad03aa03e413a8e52802b15fc32786530d6e1c2c3788063020a042c6018bff218a435c1c28acd0c8214dc4068399219a26c42078bc908fa075419e88b702ca094400a410b8afe194c385864f0dae0a6c8fc8753141206b40ea82752185041608282af21a504162bf864f0dae0a6c3a98a0903be434205ec57f017a0414061810b024e0abc85a41278186009c093812d97a62f3c85480d72159049e329871b0186103c52581270257077c3a985390239049e0218f88823b194c38d864f0e96103c90c8bc9084e1784102835282173b0c5798af71d7a035c76041059d6e42745e38bc30ca61c6c84c909b01ae425c8ac85a3212a103c52580fd80863e0a071c399071d035e327874b0d8e1adc0ef929d228618643a980fd02ea05dc0d8857d052e052a05ec57f017a035c94f91070186009c074864f0d8e030c01f80e321fa20840218fb681c7094434880e302c903a632786d7053602bc3a98a0903be43c2071c1df1cc9035e061864f0d6e031c14d8ee101563b92063c64f0dae1d4c50481df1dbd02f62bf80bd21b248c40218f9a817b193c36b829b11421d4c5048e4f03aa077c1db90d0815f194c38d9219081e0fdc27080010d021de4378864f0ef61b5c14d91a9004211fc11691f924be092c123835d06be08d40d786d480c7193c36b8ecb05362824764404f803e013c6c88d9d1b1e34dc0138d95081e018c6c9923d237d018e0138d951b3a366c5f180431ab1013e00f857f009e018c8338ea720ba416c01389e320bd018e027801f0afe018c013907320d20e14329870b20de23dc2d18f7722b241b4371803b1c5d018e027801f0afe193c32986d70ec61c6c3858063015e421483a9083070a0dcc320853904a228241cc85e1232d02be2bf86530de21c2c38d8067081e08041fb842700d602bc8df9091086a3caa057cf21086a41ea035c5390afe11141a8835301d2038c1aa8399023a0cf408583851c61019e75a82731d55018e8358ea920e648ec834404f803e15fc027802720b6193c35b90710612106c3f8404f8afe013c82f90671d4e103c8bc80431ee9013e2bf864f0d6e013c0fb9083187600fc719404f8afe018c29c864b0d32194c38d864f0dae1adc027844500ce103c5e48427007e0d4c0718399023a042c71d8043018e37ea033ceb5018e44f2031d06b1d5241cc838840f032e2f24021806a809f030c48a803f05e9007e027857f003e018c0338c4b189a02bc62883c50742457c62a40af808602f2033c063003e013c03380af01ae338c1c2915f19ce077c95883a1035a1a3467440d78afe01c415480d72462457c68740d7a2be328a038c4ad00e102be2d284a9015e31f45a886c719d248940a685aa815f15fc32786d70d8e010c25485a5015e48c441091591a1d02be6528ca701274674912406780c6013c00f806700ef12a4038d15f0771018e00f804f0afe01dc0388063012636848af849b1b49024e1ac8119084e47bc32786c70126126c8af8d6124623732049c49922be20846dd407180c6364c8af807080ef007c027857f00ee02bc03183590126193c32581191d721adc3638685084e428c8af91ef0026428424c840d22864a7489481ad02e608c40a840af80c60d64049864f0232109c8f791c7093101de00f804f0afe0d64031807701270e1432981190e161bc42138641067a11ec049407786b2169475585350ca6192c08c90790de21a14213860b002647bc206849922520cf411883810b72150c927406386b2041200fc04f0afe018c00f80771896313462d8a1704a2316203bc067015e33b4671838519d2168c2d581df074201dc67540af8afe44ec327870b0d8e02bc06b8385078a13ec1cc81270ff223dc0ea89b11945035e681849919fe134c2d18620815f02bc1e283d10732035c093cd150206344206bc64f0dae1b1c14d87f9141207544d88d0e815f340c4508095807631aa033c57f19aa0e1427d8cdb0b461b3200fc063009e15fc03380d70256061c0578359024e04b41e282770c9e47e43a9921f07361b5c1038235045e06d40ad86cf012a007a096cd310d52029432983d1035a075438582751a8104ae0958dab1b42369c2d191591b4a077c1d08605026e1bd432a87050e8e069435f837682570d6419f857f0ca6193c1dd81190e161b1c1cc8427024e0f4413b812b0b46102c23d837507021a4c21385a3080e105c69380e908a104ae6e98dcb180a1fe2093cdc11b7a0a6c2d1915901e71d4c0ef8dba81af019c031804f1b2636642d1915900e3126c6cb406780ce0d64031804f0afe035c038913b0c9e046438586f10d8e109c04390a70932428c14f91030b4616fa06bc06700c6013c06b8359067e15fc89d83bb02321c2c3788427010e) (q (ReplayFast.packedGroup 6 0x4027805119c2197c18f4051809e000400f80510d72014c2bf803f0cbe0bec3488c7080a7014c32f8c5680a714e40d38053081e14e42bf91b71a2633fc348838518e2139c01d8ca480a7176429c828880a3334c028857f0086327c9188cf680a3313c63f8cef070a014420784e7193e33d4677857f041200ec6344051989e15fc04f404f8002007c0278ced19a2313463e8ce1004e33941a383250186339c0ef8c7d004e33942bf8539007e0144633404f8002007c027802700a6335c66f8c7b1896065c2078c9b00861022029c01f0002013c029857f00d600fc68b86e118e901ae14d88a100d6077c3538251007e31ca035c0c3007e31ba029c01f0002013c013805318a6310c62d8c51081e068c00c85b1035a0e0443e8c5480a7014c29c857f00d6322c64088a10692122c62e842706a617041cc8c8507163222035c57f00d6340c0cb88a1012a1262035c40f070a00642738d1719521b8401d8c7480a7009c6858cfb053634241288a092436201c2de86d7035a05c4682404f8afe31fc67c8cd3189e2284634804f007e33ba027ccf9070a33d400c8cf10b46456467983ad100d0066207801587b20132000c01f002a000400c831120b500660008015003e0064027857f0186176401f86570cbe0b7a027c04f0cbe3662027c04f0a7246dc013857f0cf63ac483c908d0bbe468c7be865317923c9c378842700d5013e013865f210100662bf8d91003241a483789cd20e241b41288de3007e38ba00cc64f0ca61b5c385906f0c8211ec912828f141241c2000c015003e15fc02780530002006432786530c8a1adc363871b0cde02bc06180270a7200fc32f80811c8a0ca43848bdb17be42dc94e9143011649b45c0916500e60fe40bb81b105aa03bc0f34001803e005402780530002006632f8da68003007c00a804f00a615fc05580010d02194c378864f0d8e1adc013853901024a748a18173035a0544118865f0e12428c75f80b1070a006419e40af804e197c85540ab8ca6009c29e87750e12428c8558385012702bc56440539b3e42644e682a9212d013e00a857f009e014c04980c3129202aa049c093122a1914337864f0d8e1adc061803f0cbe0ca4052875302c2059414a829102ee09447338c33186e079a049c0270a7200fc32f80bd0d223972029c57f00a6194c38d864f0d6e024c06380ab8cbe37440558dca818f1dd43b68dd107ee1a4421385c11a51024e013865f1b89014e2bf8093019614e400086670c9e1b5c35b80c704a20c243f88a0902ca05d40bb819d03be014c06b91b721c5035e329870b0c9e1d8c1c28641159a0ad41cc9196818f46dc06340cb8afe1dd429e864f0ec61adc06382510d2205940ea83db07320ef41be8e54818f194c37890e91dc60e14566840f17920e644a8833c812715fc32786b7012614e401380bd04a205940ef91b721dd02f601386bc812715fc3ba802721ea0c14348803b1cb9013e00a801f0afe013c03180931b62077c05280431ab9024e2bf80bd00c734ec329871b1b66004c0498daf00c64862049d15f019636d2027c015003e15fc027857f012602f406380cb8c9e1adc91882510d2205940ef8f950076392a063c6530e363b2486890d52432077c23d80ca817b15fc4e6803f05b64352049c64f0dae1b1c35b80bd018e12a4021809303be20840b282511f31031e86381df170e432a05ed15f139a4322027c6530e16027c1f880bd1d8a190423d804f1d8d02f6329871b013e486423d80c7017a42fc86081df01970cdc91240bd8ca61c6c90c840f07ee11ec00086810ef21bc432787630dae1b1c35b838508fa2b3419e8093017a077c94e9143046e05940ba81b102f1013e0278012818f194c38d809f243211ec1f88537018e43042cd8013031219fc2aa84710dd5031e2b886530e36486420783f709c2000434087790de2193c3b186b7070a11f4566833d06ba0d7c05e82370dce1c3c17f869504de2e040d881af02f102f6319863717f609442e4409f813e457c32786c7017a42fc410813b093102f6329870b0c9e1b5c320847b0552024e867809321a1027e329870b217a4324320801300c711ec027c1890043147c3754015803e15fc0278015004236ac69c8d9f004e368c20783ff0186369429c81df007e347c028c11d125d00862bf802100a2030c0318d471a820a6c0ef910f1a89018e031803f0695018e0618063122a103c450829b0c9e194c3a98bc90dae1c6c0ef84272352292c6b08d27028a353a031c29b0186009c6e181df221e371a028c0270afe014469f8d471a7a122c1614051804e15fc03180511b92373c6e0840f04d226542ef8d2d1aa62f240dc8d6680a3009c14d805101e5018e01380631b92103c5e484270b820d2a031c53d004e22840288d230b820ef42cd809e80a30a6c50b921f23f21d4c1258247046a081c0da91a513c61c42010c57f1b6e00846d688a1007e3482010c29b138a47e43a98653019636c200ac04f003e15fc05e80150042009c329870b00a23aec76182731d710146013805100c642bc853840f0a720e14059cacd015f28fc5e44063804e04b4207850902564282028c6530de214f4028840f1792109c2e08063070a2b3412c833c80c738fc071822280a3009c031909e804315fc849909d21320e145e38bc30ca61c2c02690950b46456484b80d72135) (ReplayFast.packedGroup 6 0xe1402a84b100823e6207cc01f015236d2079c02b00ce168c8ac80551b3e427484b838501e612c40208f8281e7416c0008781023e06b471e834f01e5037e0e588cd01bd0276095801e805700ac3cf80f9013a007a07cc067024e04ac093802b01f204c485040ef847603ba098c79f0262427c1f090a4826306fc3cf80670b461e048528ce3239a0d6479680410442046471f8427080e102c20c8131096d049e01580f921423684154905c81f3019c09f802b20ba36843cf806702060332015c02b003e003404e402b80ce032c093802b025603e41c2814109f642a435d850921690506093802b00ce04ac06580f9070a13ec01580cb024e019c09580f9037e1e042d18385216a16ac25883590ac2191c01d8bc081f306fc6d28dab07421e0462686050dea1c1403080411ab500ae09380cb01f20e1401580cd09f64182015c001024e03e41c2928b0462019c2d18141002604ec20686a50ac200ac7ba41418002049c07c838501961e040d680670b4613ec83090b50962158401d8bc11c86470c19040f981f2363a093c067024e04fe0958137837e166c15f83650a320422095c1bf002604cc063412781960004093840f025602bc1ff4127800202bc0968126826706fc93a845907de4a02096c10300cd04ae1c28bc90ca617e427d84310e161bc456480a3087e0cf2093c07720bd027e0c891c880cf027c022806681ff2fc4341912880b3002402c4067813e00dc033879f2146027404f406781fe019c04f8127013b06fc04e4127813e42ac04c80411f15027655c809c823b1ecc04280548217425405b8ce481ff042c07f809f08c20944874410b813e00dc08580ff004e027c033812b024e04b408e8460825b027c2d284610316094401e8e66814f0a740534127813e11841288fb3070a049a095c09f01523742093c4b121fd047612890d4813b06fc598809c8217010404f40ff813e00dc013809f0196369c8519099070a01047c584b109f642e48af90b0813f03fc04f8039003d027e83180ff0072027a082c05b000103fe0828eb101fe4574118810b020a0034184908c8217418c082c0ff020a4574086823102e600cc08581950afe0144087c0350931042e75c8e3f001a09ba082c10501fe042c0868195006600d42bf83ab0912397415b8e02821703fc086819519d200cc18a4105820a495407f410581fe04148ae810d039e246c14182430a8a0b342b44105804e03fc0868173069a04140858edd0afe1192085c10b000a0dc415790fa821734341568cf4820b15fc086834d02e6119485840ff813e007c831409f803e032c48e801f0002027c85840f9855a3692079c03b1f0503a66ca838520e9022e04580e9190503be0c9815081d3022c0048c5281c700240028c5081bf051c0e5818c819b007c0668077003e0004329864f0de2058c06f80af21421aec1c283c513be2f2206fc0af2151033675b909521260e1406b83ab1f0600ec71e4077803e01dc065c00b001a34e203bc01f00ee032c00f80cd003e0eac1f0803f1c8d03361d5803f1c81032e1d5803f1c7901de00f80771b5634e46d189e31b4101de00f80770756194c38580cb07c242ec85283471d81032e857909f1c820e141ba803b07cd02f635d90b50a12428203bd09d1d6e42541a3909280cf002c0068d4280ab002c0068d3a803f000402d801f00aa002c0068d3680ab019c066801f0002015403b801f017a000202ac0550332193c32586b70dae1a148f28f7f1d66366c153912880ab194c327871b0d6e1b5c02a91e51efe420c2078a4b2121019e899801f0c9e1adc36b91e51e52033406f8067003e193c35b80010dae479405e864b0d0a3dfc759915f00024a2c1518231002648cc6cd40bd8c9e1adc36b91e5054e14c2033c01f019a037c033801f019a032c0cc800101c62f24213819525162d7c118921f15a20a3c122845d017a033a033c64f0d6e1b5c8f286530e161c6c03340e39b2a41d4276907e80cf420c10080671a6d037e066801f00023aa46c890691eee037c754838501ae41ac8af83b90f0211ec0d6864123fa2fc206fcf77071a029c83940d7881e139a066c0430076000400f81330c961a1432986fb00f606543c0928b04623acc1f680d501620cbc83d8aed1c7102f606f8242803f000402d801e80c7105431840518532487a00fc0bd00c6007c00080cb0f0206b4945823104ce014400680cd1a820ab4021879e80a31e040d6928b04620eac133864f0612058c0288fae819702bc00040bd803e002c325912f00024a2c118822d05320a3c3c081ad0c9e1adc8f286490d8644ec38d82a90756068405e915f1cc6457c01d8fae817b00040578faf0076396c1948de117ba4862031c01f017a34ec00683ab1a4200fc03140bd817a007a063c021250102f6000928b0462002c154921f053202bc7ca803b0756392a057d28b032a1b9404f401f803e02bc3c4864b0c9e02f489786b7186228246ea40bd86123752057c0af0001007e005864b0c9e44bc35b91e50002002c1b8928b0462487c14c800b003d02be0ca82c88157487c41291f8813f06549458b5f04860a1c107409591ca47e2045c005000634fa040c3ab1c8501ce32786c70ca61df414d848b0e462812035c28d01fe09b41074053874a0aaa00fc3ab003d014601d8d26809f1b5c1e5401f9f6e00ec7344001803e))))) (q (q (q (ReplayFast.packedGroup 6 0x193c361816303b20982015c02b006201ec0428063006e0434755857f02e609bc0198dde80c700c40158eb900c6007a03dc02b00623ae4762807b003e04340b9819519020d640498ecd0c5a3b4a049c02b00623ae403d801f021a06542bf8eab00ce168c8ac8ecf03be0294087407b805600c475c806381523b4a018c06700c6457403d80850056024c01b82310a7246dc2bf8031004e0dc40668eda815745f42d683c8812701ec0338539236e018c04e8085004e00dc0158ea718fa15fc75d8ec309160abc4fa81fb1d7901ee033806322ba08ec0e78159006e00ac3c08093018201ec2d0860b002601d4940922b09ae11a4174837b019e02f4737407b8182024c0158063039e1e04086817322ba08c401b80e5015615fc03d80e30afe0ab47568c7b091614241ac833504ad03960e7806722ba0f242d691588183018c0e7810d00ce030448d854524e5030601580670b4645640498063039e1e040868173006e02ac2bf80c101c70dc475440c1806603047598eaf05a2376a060c2ad053645ac6f040bd9cda0ab473840ab9d963ad477085fb1915024e0158063039e1e04033809d021a05cc01b8eb71d4e31f42fd83591d7a21f425289b480f73abc1ad8ed680c700ac033807b067e009c29c91b700c604dc08e803d012602a476c8ee51dbe268c6f240939d763b047618ebd02ba3772031c06300f700ac04980ab037e1e043d980bd00f63b2205ec02b015606fc3c0809300ce04ac09b80a91a8a32241d48ede8157007c049c02b1a723adc04981bf070a02ac32383590f0231f2055c3a3007a3772049c02b1d6e34e40338ea700021e040d6838525623af429b80af101a01da018c07b1d6500ae05580bd015200ac0428093015600dc071815900ce06fc013909f081e03bc018844501ca030412f82ef05ce1aaa060cb6f019d00c604980ab006e019c0df802b0062428409590a7004e427c19280bd041a133479640bd8156024c015802700ce00dc8528dbf21be04ac87681970f1502ae0158093010a02ac086857f02e602f406080ab039e07c2060c09320f60304055802b010a024c0338539236e0d8a060c0ab021a05cc0158085012615fc05ed05d006609bc71f40938056021419f80670a7246dc05e8037023a04dc29c80c101d602a42078067236e00dc0798dd51a2e0e14152809281e7103c01b848b237e1c5438d87050c820a9462c40eb8182019c29c91b7004e03ac05490f681d702a401b8dc7070a12c40208fa88183019c29c91b7004e00dc060840f01d636ac676838523ae024a075c037091646fc38a87050c8236a46d28403007a347a060c0371b4642bc1c284b100823e1a05ec0ab22ba08c401580670a7246dc04280bd0182003420780cd0bbe0f5c24581e4819b00cc1d5810106b600d470240c1821a05cc0e780270f4600cc03d86450c92441c38281612106075413a828a817b019c055809d005614e48db80850afe02f420780330182142483340c18756142472440bd804e0cfc085905f07560abc72090a9077a26d2055c02b00c702140004055853a128a015c02b00aa073c031909303e2430a031c02b021a05cc8ae8231039e00dc02a80bd03e203040ca857f019a02ac86f8d0104de0144498840f06b2395c24c824500c5033601581cf017a07c402a837b1e7d030601581cf017a07c4086803700aa019c2d1819522b241ec68082af21c902f6015810d00aa02f4060909f0862103c575835924c5030601b905d021a05cc03385a3032a456467190a1253a1adc01986f91782181205ec055214902ae02a907520f6103c2b240558056019c02a860b021a073c2b48545236d02768e581c505e2055c0c782ce80eb182c0e783c880ab00ac01b802b24aa01d404e802b021a05cc02a90730afe09bc728405580aa00ac03a81cf03e20204838409d806600aa040c29b001a02aa03ac02b006e00ac92a80550102027400280c1017a01d406682031c75033600289e3175e38cc03d913304f502f6002837107560a9472f871b0de20d6405e83ba818300ac02a8081013a0014066835901d6103c0608aeb084e142479581cf126209142ef86311f0103ae0e781f1210503360028371054a01ec38d86f106b20eec87b80bd881e2f8490c409d813a02f466f8c65039a335a05ec00d06e20eac63a409d813a335c207856519b9027600683711a1600ec0f5408180aa00ac006803301020d64090809d039e07c471c409d80ce168c157837122b23992040c0670b4602040c58c6481030eac03d8c7280ab015492a802a80ab0154015803719c2001484e808113c64252040cce100ce168c82d80050c9e058c8ac909680ab00ac01b802b00aa0204833905f013207347ba803b1c59020600686530c9e1c2c0b1810d039e05cc07581d504ea02f485440558056019c2d18055006638b4086915902e60b0483040558056019c2d1800d0c9e058c0199159010100ae01580552126007c05490c280ab019c079809d01f203cc015805500ce367c09580cd20b503e60798067013a03cc033915f0056367c1c2801302561034000813b0f024a2c7c181ad046203fa079c02b01e603e408f801f024e02a41a390ca823f00ac07980f91b6e36bc207848b237e1c54382801f026e36c4593803d1a4103e66cf909d068e4252079c02b01e603e400f811f024f02a486c411f8152) (ReplayFast.packedGroup 6 0x40dc13b8fc506b2024204ec537015e194c04e90370162011443b805481a3011402a89f3016301047b7409d808a015401e8059015e194c37d809c815f41540228055018240dc05b8ccb000600dc6c4409d858a4152048cbb3199501567df804980aa360c02490408047008c8204055a082008c81e9255208240946628007006600dc0484023804e40c4011878101a1008e0118055204a41140139031037a405c14d809d01a1008e01180558092360a011c0272062495401140498092002c02a901701aa40f4058805b0f024a2c81881ad046240942e182670536126482280af007640fc03c80588163405c069903101623a6a02ac049037e1e0474d812b026e40fc0689031004e195c020805481ab409401390311b0603540058781032a4a2c0d6823104ce480424c829b0076411402c915f107640fa02ac4990b42409482289a100aa410a068c0d101a640f2068d04101aa00dc80b85a322b240fc0689045208600cc02c82e5204903566c18cc506b2001c82180d1208a41042d18e9b01aa12648ac833f064e0074077c03b00b1035619f8b8516a2041c36b83270232409421d842b086e0a748ac822f22c61f5481f801d049a12141ce813c81a733141ac8e9b081e08fc82140d1a082008e0118c351d35008e37886fb198a008c81e84a72085008e37d85a1198a0d640038563084e101c2068417067a008c1c0859d249d02c6013903d001a066c8128085198a14e48208091236e00cc8228d83032e00ec24c409d832a4802048c059202e3a6c329871b081e0fdc04891f910760a6c81f90450eea410c21890308123194c38d8fbf081e0fdc21381ad01de192c342864f238e055c0a98499046208f40c7926b15a202c40a38f11048a035409780d081170f0c81a401d803a40c41d29034803b0e9c1d1903e8037022c00d81310039022e00d808b024e06140d4809d021a03ec7178c691a4238f40488e508117006c00e8181024e022c01b81bf021e055c147823102260c0c90f408b80360ed400d80d3024e0274089811501160c0c327813f06e2471c0218e04827f0f8471c408b8036049c04e808b0225045618181151cb6349463683a91ca5045608a8e5906e238c208ac11518ea126c732411586e20f7c71a408b9cbe38cc04583708227034c04e81271c92390c6338e411a3e391c00184c905a638fc0218dfc81f7044c350815302aa09f425a40d38036061408a80d3003603ec107895d177611d40e58219028d0456069853f03ea0bcc0b540d381e6006a04ec53b236e007202cc01d029605047158013081a0454711813f1c42381c02c807708f60fe438a87050c82346c03a92a706ed0166703814b1c3e05047158013081a04fc7108059013a318c68d830306b2034a0a5c1410cbe38aa0a0c13f1c42050402f413f808637e470e80391a3604fc71581151c46065c6ec413f822a388c0218df9008a386c703813f1c3e00740098e291c3a103493c414580ee01620a0c1151c46122c0a08d1b0c821c1c8a492191bb1050670e8dd9022a388c24592190e361b6401b915d0942386a09fc65f003903d621d825301e904c6000844d022902460018370803b024400e8e4d003615040988111030a473c17782cb064607fc2cf85568123024471341318352006a048c0011c29007600e8df31c2a0004713827918e215fc1ac81190876399a00ece150002389c29d818518420c5c8e78091061603e412e821d003a05440ff82c7037504560988e29024638ac70e813f1bf20a7401c8d1b1c4e168c02291591bb20ac471281070c32128c23d840b022a490446a413f808604c6713812d9bb2168c00680271c3e38848ac83d11c49049e13c801a8247107c06f8e27139a048c2628e208247037c71389cd1c4a009c70f8dd9001a151a08fc29923a1043e0bf810f0d5606ec0e4411d881a004c36e410f83de1aaa07cc25b01f1042e237841c820b166c92741018016363202ec00100b9023e0478fc281ff061407640f984ba072a079d191030a1684076c20f17760c2a075c08d1f7100c60008fd7000204d47ea8537101a3f44128803100023f6409a848b086214dc1fd83450e2500c607580e501da00047eb8fd10b8e00c2076c00101da03ae07280cb000212cc00087751fa90396000803d00bd00c600080310269038e091822881bf000402f40cd8a66160a060c0c107c1032e0008fcc81830ccc19d823e817b002c054c00d1a69027e04f8f0b008a02a478d809f1e163c3c0138f131e22122c01b8d4b0c82214473540a99e1e197c78b409f9dee1fdc7878f1706e2197c78d409587424aca049d037002640ea03dc00103a2000403380271fbe017c06185c1010a109c227828480cf00047ed8067000204d40818001222e0f947ef406780023f8a031d159192900c621887e3047e1d040cf8712805f0f2443d89b0805700042bc401fa2b20372000c02b007200ac0228105003e00bc75380010062018c75e4031855234e2000c0670002016401580cb006212a403b403180863a9c76182b3012900be033800100b200ac018801300ee12a424e841d08e611bc0ca802e80ef0cc4176922480630034018807720b6419482f840f24ad016604f80de80630004015804325161e0411881ad0062363c7ba86a5066a0162018c001005604b43c081ad00860034018406380ce273403b40318c92)) (q (ReplayFast.packedGroup 6 0x40ec08484ed20a5022608490530112015424d903b0166045c6c640b3811201541c2810920a6126c81d8539000e009c8268ea501a602ca044c10920a600e46c681150cae40ec02290210762022208ac029000e042482985a3209a40bc08e903b022a00fc02c878300863dca08ec0290b46413482c8359047e103c7524109805214dc406904d021201540619059018240ea084c59b1f9241340848ccf2516065417c91588213001c08e903b022a045c6c68385005f0db43278acd0d8e0e6401786930212136c429411d8936414c08e8081209904760609058823707841d086ff06420cb441d411780660c04667902f004e4134003805f022a193c8e380351ee50456810810f807a043a089c21f011d043e02f81bf00be016401b810f008a015400386530e1604540208112822b123405f924b1a69044e02a80271aae02fc37189a11eda1dd4014410f821e011402a410f80b20db4013808500520a840638cc9199e31e41d288588217015c7b340f3881a05ea078c3131f990206081808080cb00141278ae1044e1da44e9843902520b5c0ba8064806300047e780311f9501f603e805e81c73e0c2739092813f027c78640db800203c2069c40f2099031624884a280f30c3c18e81f901c500868118fbd007200dc8ae8055202a3a64118840f0a0e3d9c01087d7207501de0e180271f7901c6038853701a501c605e83f100ae00a40388f6d00ee015c0228f631eda015c03c8f6480ef015c6ab845d00aa15e414783850742031c0d681bf23123d8a038c029002610340388077249a015203bc0770182414203bc04500ee030403c902c80ef030480f40718052004c2068d8700ee015403880451af901de2168d8a80e3361c03c8d7e80af01dc06d805700e2031429d81390086085c07991b70182344c874849b21f1036e06280db0a7604e41da8043042e03cc8db8105a162369c85183a919d103ee4e6808e81b701c403b80c501a303048164071818a01c406d80d100ee409c13c80f3076a010c67290a91b460ea484f40db81a20c4c03b80578086015a062c0770189034609c807701a1026e01980de80ef00ec06f4057818a015402b809b00524894147807701f6051438680da81f70314014809b00ee4894147857f01b70f8490f823122ba3f1a03bc09b005248941478077006e031480c80b79d3a003400991f90c9206b4382928107020e54902810b083a1c84823409b805212b408e849f08f603142d080130c16115420e847108e616e411880b71d3a003404d8f13075e1ffc02c409b838e27d466383a30136016205bc4ad023a11ec1fc87150e0a004c24f841d08e61154062837506ee0e041d1928100b2073c04d83af2302119c77b40a9a4aa15fa03bc01323de105c05b405780ae034403880290b42182c0638077039608ec2ea85b880af02a400580d100aa031423d849f095a04741c286410e021c1c33386ef229200a419e83f90026031c1aa8359198e10740d6819508e616dc02b40a980aa031405482d901dd0346062813522be08ac0e140c5818a14e406280d101a746dc01440d1804e0c4c04640c5804223a4062813901a209e418b824501f2432476390d519ea47fc79b40d1880204ea063c0c70025031620f8b75011900867de80c5206603446c08039039e015481b8e9925020e0401040d1818a018481980751d31031625691ef00520cc403b84ff0a2502de305880d244a0cc427f80c506320332049c56d0ad20fa4282407f800200a203ac385004340dc2078015008240ec01d80591f7a0fc480a807520760db48ae807f01260084082903480eb405403f860b206a0f2403a8b770dc902c603d8054815f00dc6c240a180f6408a04ec00b012300e46be406d87e203ac02d8091197e000c03680290cbe408419a9179012b010c7b1409180aa14e405f8029091646dc810406d8a72002c32986f11d2a103c5e491b9067900a67e2809d012a40dc05b8ccb010241248158091203a00a482785371d4214d42cd90550b4e468c3118f17088a0af40a4806d16c606b46c480a1070a256c0778f6e813b00a48278055018640dc04ac0812092030482a4081813a024480e8029209e457c82b8fc506e240aa030c04300a9012e0309127022d00a67e2802900aa0204025407980f2022601f8058810300a402a80391b12002c048901d010201640f080a5205502060148053807e0152025c0431edd00a6048901d0052332c0448095206e014c0139049010214e4815804b035a028401d8f6e814321dc32a8658809700cc1b6804b0a3e2dcc05785d70ad20f8c30783968097009c0198d890ad615b405086110c1e047408d842100962692057c539004e41240a985510076282c7b740898112014a014c053005202261c280331b1100a602d9037074202041b987030e02444c33386ef032a1e0492a81ad1b12002c02b8089005200b423b835506d20d0c19e8427081a0ecc36e405380a6332c05792551b1102be0298ccb00b2024480e838511ca0492029c059000e024480e83a500a62b346c4838101b5014e0f080528103415c048901d1d420204815409d801a3a82023c0470f0102460228055013a40dc05b8ccb0122001475040918122027481b80272092011402a803d00b2413c1d280d0813b0244827804500aa126c6658bb31f89024601e8059008a015404e9049004e) (ReplayFast.packedGroup 6 0x1bc41938119084e011c02a801d07a2021c0198d8681072d2c02d4047800e00bc32986fb008e016406486490d2e0d6408c8427005200e402185a30202361c7b6840b020e0a64447404786da00bc029403580aa0074566402f862604e2004c00902720ed40178009022a04e2017c009006a04e404a80470c8a444c0418185005e026c04f83dd01d9027e03a907b0c921c1403a8385240a4222017c009083e00d409c818504f214ec04a80470c8a444c327876301060c5c2b9824503a643b468b8385093600bc87e4095808e00d432291130c9e1d8c0048139012a14ec0c28317083e15cc122844d03a643fa04ac009012a464204dc64f0ec604e421d82530366172c1aa83be812b00d402386452226193c36b8009027201d429985a30b4a085c0218f7d211a10ec8f685630add020e0418009006a04e40238645222601d413c8c4b06b206cc6cd40838c9e1b1c0048139030a0c5c12291cf03aa06840d6806584ca0542028c10f1b6d00d601a8075004e014201ac035008e009c03280830afe313c55286d7012a357414c91ed1b69025601a8009004e14ec2b980571b6d020e03082790011019600483b500c3009c0a180dc806b00d420f8008806b009c03a803500a303c400440358012009c01a829b021e15241868cb0806b009c86c80271fe60024023825304f2061467c8003092d002600480450012010403a8061006a020480d4035806a01d402880611afa0024023800b00ca01a61b6805300b601642208b4a80cb01d42ec901f0106047c04a406180a2011c01a800901020184032800b06e101961b6805300b601640218b4b084e002c32286630d0e3db405a905080c30db46c3805300b2010c1e38d5680a300e40044035801200e40048047004e3604005802700ea405401a829b0c9e1b5c04d4035804e0db481d805300862d2c0918f67084e002c26790388013011c0138009006a01847de8051004e01a47b38d810016015c032409ba3da40e2034c0271b0201a4001887280d3009c66182992072094c8ed405180c2002401380351f7a01a401383712076042c8ae823100a101a6004802700c2003474c406181360182031c03300bd01860238035001201840698001004e0702030c001004e171201ac00900ea009c80a802700ea032a004c047006a0184004803300c600cc02c872b00a9018e02a8059074601d432986fb1482407a004c075006a018402a8d7d00c6016c00486530e160e1427a80a301de3d8a004c03500ea0184004406380c201d401a8d7d00c600260048e9480c7018403a803500aa151c8af901a80c300d403a8030806b011c01a8061000201d4008915f201e000403a80110a6e093c14d91a917aa0de436886d70da607540b991130eba449436181d30e523fea030c00100c500d6014805500c2011c03a85a3020600d408e818b199201640198d87017e004423d8371028a016a01ac055001600343988d35006604b40f680350e650186023809f00c2040c03c80070b46191408e911306b206cc8284061808e01fc030406586e2016a030cfc500ea00c40308b6d16d23a3c127800515a201a4032409f80923fe4031c1030269011e07d804700c6012477f406381f6011c03a8f210272043c20f8f40808f00fc06a801b008e03542bf809f01b6194c37d806301921dbc20f8c9680c7011c06a857f01b6027c225806306b204642138b4b1e96040c7a34063992e169403140d5807e011c04f80db00be000401c8059191e352c1d880811e29027e03a803f01be3c2c03a844d1e4d01e60008134808f03ec023809f00f2040c79e407981ca00fc03a810304f20a4c8af8078813f3c0c00082791e29011e03a80270ae2011c78f813500ea000413c8f0a808f011c06a800104f2027a06ac0e1008f15c409a8047000209e43fb404781aa044c023800104f20162089c571026903562b8803301f600fc01d849900a208c43548075035a0044000814f01a903ee03a811701f63c940818f2681f7045c07d81130896049420f8f46824b040c2008f4a822f03ec1e880da81f703ec089811584f215fa089c0fb00021fdc06d802902060f4478a410f830a0b2207dc0db00ea0044072c1031e09036e01380751e3e036c04f8139030a0b2420f8f3881b70fc406d40af804e028203bc075004e3ee40188fcc80eb039401b40458002010601f805e807b096c12e8146806f00dc0d48139006f01140148041007a016c01b812a808300a401e80fb00b500f60228075008200f402a81cd00b101060208077015e002474e4077808201d40228055006e00f46c282bb00b101d603b80750226017a053c05700b501de03a804100ee043c74e4077821e00f40228041006e3614004805500ee411c131805880ef00dc02282a080eb3a640209033008a01540108d81070a01d406b8f66808304541f88077004e04548118e99008a015401b8d81005204cc02d80a700823d9a08ac081008200a408a8117008a01542d18733023b0e844fa82410ae9045e0228055006e02f40b3854700b5045608a80371b0d04560228055070a002c3f4803d00b1042623d840a8203456474f401d803a4a9a069c99500f502ce02b845c811348c403d4069a28a01ea024c00100910186034805e80b73f240448ccf0f024a2c0d681bf046240bc81082671ee601847e48089199e49546c6810100b6))) (q (q (ReplayFast.packedGroup 6 0x3413c8e94800b004c1898013000200a40098001000a35f41808cbf000e003c00d8059003e01540e7915d0a7202ac8db901b1346016a00fc01300020244002c0130002001200dc0330026000400d83131af9006e009800106260012009c009001e03ac02f803f007600cc7e7802b002635ac1c28422802f08fc80f400f80123f44000901904f215fc00780091fa2000480c8317048a061400d905e801f002466b905f1e46003c00183591d5a03d4841400f80123ab40048fd1000240641da800919ae3c8c7e880012032003c0618111239e05a4177815e801f00247e880012032150483a801f22e2306408887050d1209141b98a3f17d1002e4978058800b002401b806d2031000e0048003011a3ef40018fef0012000c0058ff3000a0db40138fcd00f63fac02b800e80170024001800b004e3f340028feb00f6171406e853700e5003e1ea85788017000c0314005800601147f44003802e000c6cf80011b02003c6d980510012005c0018d9f1b5e00146d6800f07aa015c6ae4003801200d40058001000600a4010805b0002000c002805500160d1c74c40218002001402a800f00ae0f547b34003804a000a005c0092192002c00480012066003c29d91b708964332001c03d0042000c011800e807b002401ac005212a424c1c28035213a0d1c75b40358012001484a805701e6038a010cce1001e002c01e4017801200041da80212065003e013906f0012009c83580170012009c8358001202a0014834853b030a46dc086907304e23642002c027001e00140218f76800b001400780fc800b011c0078001000a015c4748f66800b0024002829b00960db401a857f00920004027840f007e01643b78753179240d40ea842700de01ac17980ce809f043c002c04b06da00d4024800100b633e486c91a31e7214ec0c2800502de08c407c81508097003c0008e991cf63adc02b810f1d9501260049095001e3e4c004802720d600048198057021e4332023c0472132003c013906f1f2e015c08790d6808f000481b400f808e003c84c40478012011c00780e7004e42544748039071a42746cf81db1d6d011e050800f804e011c000901500120db401a802720d615fc007906f1e3e23a407b9072808f0db401a857f10e500f667a844b11d233e2011c53b030a0c5c0b6824503aa008a01ac025006a015401280a1004a009c80a8fbd032a480414c80431ecd00d606f8025006a00fc0584035804a00d402940258012009201ac009000200cc01a805d1fd63a1c6b78ff3081e05f4730403580023fa2013c0370002066c03e402584f20232011cad10c9e08c4363911b02a10016004808d000a2b441228316803f0024074401d85360a7c7b2401380021e52008c07b2051002600e8001005e009c008903900ea4054057801320760a6c00480290b4607f48ac9035003e102c224802300b21d0c408804907320bdc1bf4023802200bc057801d0002009c01485a322b240d40098e99207201d480a903b053600cc01f8d810076008c0628f66803f0044013802f003a000401485a322b240d4057903900ea4054009903b053611ec4ec92390ef6022c8928059006600fc6c08641004500760088060803703e403240118022007c09c81590036007200fc011003e00fc012805e805b000405e401f8022007c012c0010052040c01a401f826a01dc040805f006604d40098025001644ec327870b0efa1b1c8ac85370b46403c00f8ff8804b45642d18d7680370f7407f4011802200bc0138067010240a2008c04f004e01d403380130ae2004400d805b1d2e00340128cc10f0206b441d8059007e00ec024804b1ec90096013806700363a5c0068359008e009c0338e97001a0f44029401b80ea15c40088279004a00e4027803f0036113467483b11b4d009603a85710022013c0128279030a14ec8518ce3021a0d646d08eb9214a0ec400d8a91062e091423c8f2d01f2086401e402580ea15c400883b500ea15c400880251b4e09e42d1857f023900961d080750ae200440058391070a0d54564866b00d2060c016802480d31134082404f804e01d40339013089a418a00fc00100be02ec01d802a8027013c00f8001083e065494580290b66004c20b8145036e16741b4855c809f013c2d2801f232201fa027c06909522d2c3aa804e80d301a4004857f003e00042d28103232201548148547015d01a600984170c16116400f83070a320e4c027810307720ff404980d900ae169403a873d0bee0bac25c401f8b4a009c00f404f8026105c30591b709520bdc06683b8806b01e400ec02f00ea007480d813500ea00d465f800706b2126c02980478442016201ac0750f024a2c0d68231006a0154023800d1d29011e03a809700b200cc01d8d7d1ec60e1490287010cce2fc474a403580ea027461c864f009e01a200ec02f006a007401c80bc803b00bc03a8011003a00d4023836d0106014c02c40838cc61dbc2138082808f33243c08039008606b405e86a91ed900d600e8075002200bc02a8035084e011c02c8033017a19241e881190cd233246c383550f0206541c2802d805a06b4903404788be445201ac02f00aa009c0238059010e00d41958120810f00bc02c8075002200342bf8e9f0f0206b408d4047805e00cc05e802f07a200a46c385a3021202fa00ec02f004e001c1ac86530e16) (ReplayFast.packedGroup 4 0x30c01f8059002600544978010802b001401f8059018624bc05680431ed9004e0048005204e1dbc823400f8012000c000800d01a2409a006c3710009002e0048005000e0004014805b236e14dc01c8057005a00340018071208e3dac8138299007e002a006c007000200a432f805a800f00240028007011a003c020805500ae3f2400981c31d02136400c8b8d001a1a8a009c009011a023a007c009011a001c0078009011a3d3c0048005038612340468e81011e218406b86ad2431003e0208054801b1b1c892914b04220132003c007001201047fa80631ae60e1444a807b03c6085489d864f159a1c2c3638399001a3d64004800500ae26c405c9004801b001435484eb0149001e02f803b000e003400180c100823fea006c00500f60034015805d01863d847ad829b03be443c7af400d80be00fc002805f000e021421280891ff5001e1b68007013200aa003c03b00bd001603a80130002003474a800f002600340028003000e000465f8359081e005a006c3130025001e00480050006001c075805f007e00c2003c001001e09e40038f0b251608c474a9013081e280c80f4007800209e40038055000209e400792551afa3a541c2840f01ae00540538f62800f09e4000800f000a000c00390130072010c7b180f700e2016a003c5850002)) (q (ReplayFast.packedGroup 2 0xc02b83d501823dc2009c005001202cc147800100ae01547b590270d5202dc0d680c680230024000805b13c60034813400f815200b2005c007001600e4016800f00220004001801301823a8a009c00900023a72008c00101863a7c0028001007e01643b78e96801f003c00280010022010c00e4011800a) (q (ReplayFast.packedGroup 1 0xa40018e9d000a000402a8011001a015c1ea8e74801b0004006805a8023000474b40038002015400880570cbe000c009801501323d9200ac0050cbe) (ReplayFast.packedGroup 0 0x2f000e002c004800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31540 : (runProg 6 (evenMask 217) (s31540,get4 s31540 0) p31540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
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
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h74 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s31540 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4860,(R (R Z7549 u18 18) u58 58),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1199,Z5691,Z1199,Z1199⟩,⟨Z2121,Z6598,Z2121,Z2121⟩,⟨(R (R Z3179 u54 54) u58 58),Z7078,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u69 Z341 69),Z5064,(R Z7670 u58 58),(R u69 Z341 69)⟩,⟨(R u96 Z1446 96),Z6042,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2302,(R Z6756 u74 74),Z2302,Z2302⟩,⟨Z3412,(R (R Z7202 u18 18) u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u69 Z664 69),Z5194,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u32 Z1633 32),(R Z6207 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z6861 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3661,(R Z7313 u18 18),Z3661,Z3661⟩⟩,⟨⟨Z1017,Z5393,Z1017,Z1017⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),Z6962,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3874,Z7433,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4897,Z7577,(R Z165 u3 3)⟩,⟨(R u96 Z1241 96),Z5737,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6648 u123 123),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3236,Z7099,Z3236,Z3236⟩⟩,⟨⟨Z405,Z5091,(R Z7708 u89 89),Z405⟩,⟨Z1502,Z6086,Z1502,Z1502⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3452,(R (R Z7224 u58 58) u74 74),Z3452,Z3452⟩⟩,⟨⟨Z737,Z5242,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6286 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6892,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3710,Z7335,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5459,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1989,Z6458,Z1989,Z1989⟩,⟨(R u113 Z2924 113),(R Z6984 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4739,(R Z7465 u58 58),Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4930,(R Z7609 u58 58),(R u69 (R u65 Z237 65) 69)⟩,⟨(R Z1355 u89 89),Z5827,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2217,Z6713,Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7121 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5132,(R Z7773 u58 58),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z6121,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R Z6807 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3519,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3519,Z3519⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5277,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R Z6913 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,Z7376,Z3763,Z3763⟩⟩,⟨⟨(R u118 Z1130 118),Z5549,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2025,Z6492,Z2025,Z2025⟩,⟨Z3006,Z7015,Z3006,Z3006⟩,⟨Z4768,(R Z7494 u18 18),Z4768,Z4768⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5007,(R Z7639 u89 89),(R u69 Z283 69)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5970,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2255 48),(R Z6734 u18 18),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,(R Z7167 u58 58),Z3341,Z3341⟩⟩,⟨⟨(R Z614 u74 74),Z5165,Z7802,(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z6168,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z6830 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3614,(R Z7289 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5333,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),(R Z6370 u18 18),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u118 Z2775 118),Z6942,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3855,(R Z7410 u18 18),Z3855,Z3855⟩⟩,⟨⟨Z1164,Z5597,Z1164,Z1164⟩,⟨(R u112 Z2061 112),(R (R Z6524 u58 58) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3121,(R Z7049 u74 74),Z3121,Z3121⟩,⟨Z4819,(R (R Z7518 u18 18) u89 89),Z4819,Z4819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4864,(R (R Z7562 u18 18) u123 123),(R u1 Z40 1)⟩,⟨(R u32 Z1206 32),Z5697,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6616,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7083 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z353,Z5068,(R Z7683 u123 123),Z353⟩,⟨(R u96 Z1456 96),Z6050,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,(R (R Z6762 u74 74) u123 123),Z2311,Z2311⟩,⟨Z3427,(R (R Z7207 u18 18) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z678,Z5202,Z678,Z678⟩,⟨(R u32 Z1640 32),(R Z6229 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R Z6867 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3668,(R Z7319 u18 18),Z3668,Z3668⟩⟩,⟨⟨(R u116 Z1024 116),Z5399,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u34 Z1942 34),Z6424,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2834 u117 117),(R Z6968 u58 58),(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3878,(R Z7440 u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4904,(R Z7584 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5746,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2191,(R Z6690 u58 58),Z2191,Z2191⟩,⟨(R Z3258 u123 123),(R Z7105 u123 123),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z473,Z5107,(R Z7714 u89 89),Z473⟩,⟨(R Z1513 u89 89),Z6098,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2338,Z6792,Z2338,Z2338⟩,⟨Z3462,(R Z7229 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z748,Z5252,Z748,Z748⟩,⟨(R u96 Z1658 96),Z6298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6898 u58 58),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3716,(R Z7341 u123 123),Z3716,Z3716⟩⟩,⟨⟨(R u69 Z1071 69),Z5521,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨Z2001,Z6464,Z2001,Z2001⟩,⟨Z2973,(R (R Z6990 u89 89) u123 123),Z2973,Z2973⟩,⟨Z4744,(R Z7472 u123 123),Z4744,Z4744⟩⟩⟩,⟨⟨⟨Z247,Z4950,(R Z7615 u58 58),Z247⟩,⟨Z1369,Z5853,Z1369,Z1369⟩,⟨Z2228,(R Z6717 u18 18),Z2228,Z2228⟩,⟨Z3321,(R Z7127 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z557,Z5139,(R Z7779 u58 58),Z557⟩,⟨(R u96 Z1547 96),(R Z6128 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z6814,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3525,(R (R Z7263 u74 74) u123 123),Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5288,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6338 u58 58),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2663 116),(R Z6918 u18 18),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3823,(R (R Z7395 u58 58) u123 123),Z3823,Z3823⟩⟩,⟨⟨(R u118 Z1137 118),Z5564,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2029,(R Z6500 u89 89),Z2029,Z2029⟩,⟨(R (R Z3021 u51 51) u57 57),Z7021,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4775,(R Z7500 u18 18),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z300,Z5019,Z7652,Z300⟩,⟨(R u32 Z1418 32),(R Z5986 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),Z6739,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,(R Z7172 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z621,Z5173,(R (R Z7815 u58 58) u123 123),Z621⟩,⟨(R u96 Z1600 96),(R (R Z6180 u18 18) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R (R Z6836 u58 58) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3618,Z7294,Z3618,Z3618⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5356,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u116 Z1863 116),(R (R Z6389 u18 18) u58 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6946 u18 18),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3860,Z7415,Z3860,Z3860⟩⟩,⟨⟨Z1181,Z5656,Z1181,Z1181⟩,⟨(R u112 Z2070 112),(R Z6532 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3132,Z7053,Z3132,Z3132⟩,⟨Z4827,(R Z7531 u18 18),Z4827,Z4827⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z4878,(R (R Z7566 u18 18) u123 123),Z154⟩,⟨(R u32 Z1218 32),Z5706,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2151 34),(R Z6624 u123 123),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u118 Z3193 118),(R Z7088 u18 18),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z360,Z5072,(R Z7687 u123 123),Z360⟩,⟨Z1471,Z6056,Z1471,Z1471⟩,⟨Z2315,Z6767,Z2315,Z2315⟩,⟨Z3434,(R (R (R Z7213 u18 18) u74 74) u123 123),Z3434,Z3434⟩⟩,⟨⟨Z695,Z5211,Z695,Z695⟩,⟨(R u96 Z1645 96),(R Z6238 u18 18),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),Z6880,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3684,Z7324,Z3684,Z3684⟩⟩,⟨⟨Z1029,Z5406,Z1029,Z1029⟩,⟨(R u118 Z1960 118),(R Z6440 u58 58),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2839 u117 117),Z6973,(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3882,Z7453,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4914,Z7597,(R Z192 u67 67)⟩,⟨Z1307,Z5770,Z1307,Z1307⟩,⟨Z2203,Z6700,Z2203,Z2203⟩,⟨Z3264,Z7110,Z3264,Z3264⟩⟩,⟨⟨(R Z483 u9 9),Z5114,(R (R Z7727 u58 58) u89 89),(R Z483 u9 9)⟩,⟨(R Z1517 u89 89),Z6106,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2342,(R Z6797 u18 18),Z2342,Z2342⟩,⟨Z3500,(R (R Z7235 u58 58) u74 74),Z3500,Z3500⟩⟩,⟨⟨Z768,Z5264,Z768,Z768⟩,⟨(R u34 Z1727 34),Z6304,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2487 112),(R Z6902 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3739,(R (R Z7350 u58 58) u89 89),Z3739,Z3739⟩⟩,⟨⟨Z1103,Z5534,Z1103,Z1103⟩,⟨Z2014,Z6478,Z2014,Z2014⟩,⟨Z2985,Z7005,Z2985,Z2985⟩,⟨Z4751,Z7485,Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z267,Z4991,(R Z7628 u123 123),Z267⟩,⟨Z1375,Z5865,Z1375,Z1375⟩,⟨(R Z2238 u123 123),Z6723,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨(R Z563 u67 67),Z5145,(R Z7792 u123 123),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z6140,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6818 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3555,(R (R Z7269 u58 58) u74 74),Z3555,Z3555⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5303,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6348,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u116 Z2673 116),(R Z6930 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3827,(R Z7399 u18 18),Z3827,Z3827⟩⟩,⟨⟨(R u118 Z1141 118),Z5570,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2038 48),(R Z6506 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z7034 u58 58) u123 123),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,⟨Z4791,(R Z7505 u18 18),Z4791,Z4791⟩⟩⟩,⟨⟨⟨Z320,Z5052,(R Z7658 u123 123),Z320⟩,⟨(R u32 Z1425 32),(R Z6018 u58 58),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),(R Z6745 u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R Z7184 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5183,(R Z7828 u123 123),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6186 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z6849,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3641,Z7303,Z3641,Z3641⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5368,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6394 u18 18) u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2787,(R Z6951 u18 18),Z2787,Z2787⟩,⟨Z3866,(R Z7421 u123 123),Z3866,Z3866⟩⟩,⟨⟨Z1190,Z5666,Z1190,Z1190⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨Z3144,Z7064,Z3144,Z3144⟩,⟨Z4843,(R (R Z7537 u18 18) u123 123),Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4885,Z7571,Z161⟩,⟨(R u96 Z1232 96),Z5720,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,Z6640,Z2168,Z2168⟩,⟨Z3222,(R Z7094 u18 18),Z3222,Z3222⟩⟩,⟨⟨Z379,Z5081,(R (R Z7702 u58 58) u89 89),Z379⟩,⟨Z1483,Z6073,Z1483,Z1483⟩,⟨Z2327,(R Z6779 u18 18),Z2327,Z2327⟩,⟨Z3446,(R Z7218 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z721,Z5227,Z721,Z721⟩,⟨(R u96 Z1650 96),Z6258,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6887 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3704,(R Z7330 u123 123),Z3704,Z3704⟩⟩,⟨⟨Z1036,Z5414,Z1036,Z1036⟩,⟨Z1977,(R Z6450 u89 89),Z1977,Z1977⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6979 u58 58),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z3886,(R Z7459 u123 123),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4923,(R Z7603 u123 123),(R u69 (R u65 Z227 65) 69)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5785,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2207,(R (R Z6704 u58 58) u123 123),Z2207,Z2207⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7116 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z5127,(R (R Z7731 u58 58) u89 89),Z519⟩,⟨(R u32 Z1522 32),Z6112,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,(R (R Z6803 u18 18) u58 58),Z2346,Z2346⟩,⟨Z3506,(R (R Z7240 u74 74) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z775,Z5269,Z775,Z775⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6308 u89 89),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3759,Z7369,Z3759,Z3759⟩⟩,⟨⟨(R u118 Z1125 118),Z5540,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2020,(R Z6486 u123 123),Z2020,Z2020⟩,⟨(R Z2994 u114 114),Z7009,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4761,(R Z7489 u18 18),Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5001,(R Z7632 u123 123),(R Z272 u5 5)⟩,⟨Z1385,Z5956,Z1385,Z1385⟩,⟨(R u48 Z2248 48),(R Z6729 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7151,Z3333,Z3333⟩⟩,⟨⟨Z588,Z5155,(R Z7796 u123 123),Z588⟩,⟨(R u32 Z1576 32),(R Z6158 u58 58),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6825,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3561,(R (R Z7276 u74 74) u123 123),Z3561,Z3561⟩⟩,⟨⟨Z936,Z5308,Z936,Z936⟩,⟨(R u34 Z1822 34),(R (R Z6358 u18 18) u89 89),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6934,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3831,(R Z7404 u18 18),Z3831,Z3831⟩⟩,⟨⟨Z1155,Z5580,Z1155,Z1155⟩,⟨(R u48 Z2047 48),(R Z6520 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3105,(R Z7040 u74 74),Z3105,Z3105⟩,⟨Z4805,(R Z7511 u18 18),Z4805,Z4805⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5058,(R Z7664 u58 58),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z6032,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R Z6751 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R (R Z7191 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u69 Z653 69),Z5188,(R (R Z7849 u58 58) u123 123),(R u69 Z653 69)⟩,⟨(R u96 Z1608 96),(R Z6198 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6855,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3649,(R Z7308 u18 18),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5378,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1899,Z6402,Z1899,Z1899⟩,⟨Z2807,(R (R Z6957 u18 18) u123 123),Z2807,Z2807⟩,⟨Z3870,Z7427,Z3870,Z3870⟩⟩,⟨⟨Z1195,Z5683,Z1195,Z1195⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6594 u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3155 u117 117),Z7069,(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4852,(R (R Z7543 u18 18) u58 58),Z4852,Z4852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4861,(R (R Z7550 u18 18) u123 123),(R u1 Z36 1)⟩,⟨Z1200,Z5692,Z1200,Z1200⟩,⟨(R Z2130 u97 97),Z6599,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7079 u58 58),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u69 Z342 69),Z5065,(R Z7671 u123 123),(R u69 Z342 69)⟩,⟨(R u96 Z1450 96),Z6044,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,(R Z6757 u74 74),Z2303,Z2303⟩,⟨Z3415,(R (R Z7203 u18 18) u74 74),Z3415,Z3415⟩⟩,⟨⟨(R Z667 u73 73),Z5198,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1636 32),(R (R Z6222 u58 58) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),Z6862,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3663,(R Z7316 u18 18),Z3663,Z3663⟩⟩,⟨⟨Z1018,Z5395,Z1018,Z1018⟩,⟨(R u34 Z1929 34),Z6418,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2818,Z6963,Z2818,Z2818⟩,⟨Z3875,(R Z7435 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z184,Z4899,(R Z7579 u89 89),Z184⟩,⟨(R u96 Z1247 96),Z5743,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6649,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3251,Z7100,Z3251,Z3251⟩⟩,⟨⟨Z470,Z5097,(R (R Z7709 u58 58) u89 89),Z470⟩,⟨Z1507,(R Z6090 u58 58),Z1507,Z1507⟩,⟨Z2333,Z6789,Z2333,Z2333⟩,⟨Z3455,(R (R Z7225 u74 74) u123 123),Z3455,Z3455⟩⟩,⟨⟨Z739,Z5247,Z739,Z739⟩,⟨(R u96 Z1655 96),Z6290,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6893,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3712,Z7336,Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5463,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨(R u113 Z2927 113),(R Z6985 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4740,(R Z7466 u123 123),Z4740,Z4740⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4932,(R Z7610 u123 123),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5833,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2219,(R Z6714 u74 74),Z2219,Z2219⟩,⟨Z3317,(R Z7124 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5134,(R Z7774 u123 123),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6122,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z6809,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3521,(R (R Z7247 u74 74) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5280,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6324,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2659 116),(R (R Z6914 u58 58) u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3764,(R Z7392 u58 58),Z3764,Z3764⟩⟩,⟨⟨(R u118 Z1131 118),Z5560,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2026,(R Z6497 u89 89),Z2026,Z2026⟩,⟨Z3009,Z7018,Z3009,Z3009⟩,⟨Z4769,(R Z7497 u18 18),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z289,Z5014,(R (R Z7640 u58 58) u89 89),Z289⟩,⟨(R (R Z1410 u89 89) u123 123),Z5978,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2259 48),Z6735,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R Z7168 u123 123),Z3351,Z3351⟩⟩,⟨⟨Z616,Z5168,(R Z7812 u58 58),Z616⟩,⟨(R u32 Z1581 32),(R Z6170 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z6831 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3615,(R (R (R Z7290 u58 58) u74 74) u123 123),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5338,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1850 116),(R Z6372 u18 18),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 Z2776 118),(R Z6943 u58 58),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3856,Z7411,Z3856,Z3856⟩⟩,⟨⟨Z1165,Z5603,Z1165,Z1165⟩,⟨(R u112 Z2064 112),(R (R Z6528 u89 89) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7050 u58 58) u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4821,(R (R (R Z7519 u18 18) u58 58) u89 89),Z4821,Z4821⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4866,(R Z7563 u18 18),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u32 Z1209 32),Z5702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6618 u58 58),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u118 Z3189 118),(R (R Z7084 u18 18) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z354,Z5069,Z7684,Z354⟩,⟨(R u96 Z1457 96),Z6052,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2312,(R Z6763 u74 74),Z2312,Z2312⟩,⟨Z3428,(R (R Z7208 u18 18) u74 74),Z3428,Z3428⟩⟩,⟨⟨Z679,Z5203,Z679,Z679⟩,⟨(R u32 Z1642 32),(R Z6230 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6868,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3670,Z7320,Z3670,Z3670⟩⟩,⟨⟨(R u116 Z1025 116),Z5401,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1948 u54 54),Z6434,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2835 u117 117),(R Z6969 u123 123),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3879,(R (R Z7441 u58 58) u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4909,(R (R Z7585 u58 58) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5749,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2197,(R Z6692 u58 58),Z2197,Z2197⟩,⟨(R Z3260 u123 123),Z7106,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z475,Z5108,(R (R Z7715 u58 58) u89 89),Z475⟩,⟨(R Z1514 u89 89),Z6099,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2339,(R Z6793 u18 18),Z2339,Z2339⟩,⟨Z3464,(R Z7230 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z749,Z5259,Z749,Z749⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6300,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2483 112),(R Z6899 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3719,Z7342,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5522,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2002,Z6465,Z2002,Z2002⟩,⟨Z2976,(R Z6991 u89 89),Z2976,Z2976⟩,⟨Z4745,Z7473,Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z261,Z4971,(R Z7616 u123 123),Z261⟩,⟨Z1371,Z5857,Z1371,Z1371⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,⟨Z3323,Z7141,Z3323,Z3323⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5141,(R Z7780 u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z6134,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z6815 u58 58),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3528,(R Z7264 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5291,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6340 u58 58),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2664 116),Z6919,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3824,(R Z7396 u58 58),Z3824,Z3824⟩⟩,⟨⟨Z1138,Z5565,Z1138,Z1138⟩,⟨Z2030,(R Z6502 u89 89),Z2030,Z2030⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7031 u58 58),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4776,(R (R Z7501 u18 18) u89 89),Z4776,Z4776⟩⟩⟩,⟨⟨⟨Z308,Z5032,Z7653,Z308⟩,⟨(R u32 Z1419 32),Z5994,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z6740,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3380,(R Z7175 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z622,Z5174,(R Z7816 u58 58),Z622⟩,⟨(R u96 Z1601 96),(R Z6182 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3619,Z7295,Z3619,Z3619⟩⟩,⟨⟨(R Z984 u81 81),Z5359,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1866 u98 98),(R (R Z6390 u18 18) u58 58),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6947 u18 18),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3861,Z7416,Z3861,Z3861⟩⟩,⟨⟨Z1184,Z5658,Z1184,Z1184⟩,⟨(R u112 Z2071 112),Z6570,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3137,(R Z7054 u18 18),Z3137,Z3137⟩,⟨Z4833,(R Z7532 u18 18),Z4833,Z4833⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4881,(R Z7567 u89 89),Z158⟩,⟨(R u32 Z1219 32),Z5707,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2154 34),Z6626,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u118 Z3204 118),(R Z7091 u18 18),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z366,Z5076,(R Z7697 u89 89),Z366⟩,⟨Z1476,(R Z6058 u89 89),Z1476,Z1476⟩,⟨Z2318,Z6771,Z2318,Z2318⟩,⟨Z3437,(R (R Z7214 u18 18) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z697,Z5213,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6242,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z6881 u58 58) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3699,Z7325,Z3699,Z3699⟩⟩,⟨⟨(R u116 Z1030 116),Z5407,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 Z1966 118),(R Z6444 u123 123),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2840,Z6974,Z2840,Z2840⟩,⟨Z3883,Z7454,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4915,Z7598,(R u69 (R u65 Z221 65) 69)⟩,⟨Z1310,Z5772,Z1310,Z1310⟩,⟨Z2204,(R (R Z6701 u58 58) u123 123),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7111,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z484 u9 9),Z5116,(R (R Z7728 u89 89) u123 123),(R Z484 u9 9)⟩,⟨(R Z1518 u89 89),Z6109,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2343,(R Z6798 u18 18),Z2343,Z2343⟩,⟨Z3501,(R (R Z7236 u74 74) u123 123),Z3501,Z3501⟩⟩,⟨⟨Z771,Z5265,Z771,Z771⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6305 u89 89),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u113 Z2512 113),(R (R Z6903 u18 18) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3741,(R (R Z7351 u89 89) u123 123),Z3741,Z3741⟩⟩,⟨⟨(R Z1119 u54 54),Z5537,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2015,Z6480,Z2015,Z2015⟩,⟨Z2988,(R Z7006 u58 58),Z2988,Z2988⟩,⟨Z4754,(R (R Z7486 u58 58) u123 123),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4992,Z7629,(R Z268 u5 5)⟩,⟨Z1376,Z5870,Z1376,Z1376⟩,⟨(R Z2240 u123 123),Z6724,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3327,Z7145,Z3327,Z3327⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5146,Z7793,(R (R Z564 u67 67) u73 73)⟩,⟨Z1572,Z6142,Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z6820,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3557,(R (R Z7270 u74 74) u123 123),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5304,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6350 u18 18),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u116 Z2674 116),Z6931,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3828,(R (R Z7400 u18 18) u89 89),Z3828,Z3828⟩⟩,⟨⟨Z1142,Z5571,Z1142,Z1142⟩,⟨(R u48 Z2039 48),(R Z6507 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3092 116),(R Z7035 u58 58),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4795,(R Z7508 u18 18),Z4795,Z4795⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5053,Z7659,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R Z6022 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R Z6746 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R (R Z7188 u18 18) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5184,Z7829,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z6189 u74 74) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),Z6852,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3644,(R Z7305 u123 123),Z3644,Z3644⟩⟩,⟨⟨Z989,Z5372,Z989,Z989⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6396 u18 18) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2795,(R Z6952 u18 18),Z2795,Z2795⟩,⟨Z3867,Z7422,Z3867,Z3867⟩⟩,⟨⟨Z1191,Z5671,Z1191,Z1191⟩,⟨Z2084,Z6586,Z2084,Z2084⟩,⟨Z3147,(R Z7065 u58 58),Z3147,Z3147⟩,⟨Z4847,(R Z7538 u18 18),Z4847,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4887,Z7574,(R Z162 u3 3)⟩,⟨(R u96 Z1235 96),Z5727,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u98 98),(R Z6641 u58 58),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3223,Z7095,Z3223,Z3223⟩⟩,⟨⟨Z380,Z5083,(R (R Z7703 u89 89) u123 123),Z380⟩,⟨Z1484,Z6074,Z1484,Z1484⟩,⟨Z2328,Z6781,Z2328,Z2328⟩,⟨Z3447,(R Z7219 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R Z723 u74 74),Z5230,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1651 96),Z6262,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6888,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3706,Z7331,Z3706,Z3706⟩⟩,⟨⟨Z1042,Z5417,Z1042,Z1042⟩,⟨Z1978,(R Z6451 u89 89),Z1978,Z1978⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6980 u123 123),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,⟨Z4733,Z7460,Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4926,Z7604,(R u69 (R u65 Z231 65) 69)⟩,⟨Z1348,Z5819,Z1348,Z1348⟩,⟨Z2209,(R Z6706 u58 58),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7117,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z522,Z5129,(R (R Z7732 u89 89) u123 123),Z522⟩,⟨(R u32 Z1523 32),(R Z6114 u18 18),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,(R (R Z6804 u18 18) u123 123),Z2347,Z2347⟩,⟨Z3510,(R (R Z7241 u74 74) u89 89),Z3510,Z3510⟩⟩,⟨⟨Z777,Z5271,Z777,Z777⟩,⟨(R u50 (R u34 Z1732 34) 50),Z6314,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6908 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3760,Z7373,Z3760,Z3760⟩⟩,⟨⟨Z1126,Z5541,Z1126,Z1126⟩,⟨Z2021,(R Z6488 u123 123),Z2021,Z2021⟩,⟨(R Z2997 u114 114),Z7012,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4763,(R (R Z7490 u18 18) u89 89),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5003,(R Z7634 u89 89),(R u69 Z276 69)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u48 Z2249 48),Z6730,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,Z7154,Z3335,Z3335⟩⟩,⟨⟨Z590,Z5158,Z7799,Z590⟩,⟨(R u32 Z1577 32),(R Z6162 u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R Z6826 u58 58),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3564,(R Z7277 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z941,Z5309,Z941,Z941⟩,⟨Z1825,(R (R Z6360 u18 18) u89 89),Z1825,Z1825⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6935 u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3832,(R Z7407 u18 18),Z3832,Z3832⟩⟩,⟨⟨Z1159,Z5582,Z1159,Z1159⟩,⟨(R u48 Z2048 48),(R (R Z6521 u58 58) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3108,(R Z7041 u74 74),Z3108,Z3108⟩,⟨Z4816,(R (R Z7513 u18 18) u89 89),Z4816,Z4816⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5060,(R Z7665 u123 123),(R u69 Z330 69)⟩,⟨(R u96 Z1440 96),(R Z6034 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z6752 u74 74),Z2295,Z2295⟩,⟨Z3395,(R Z7193 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z654,Z5189,(R Z7850 u58 58),Z654⟩,⟨Z1624,(R Z6202 u74 74),Z1624,Z1624⟩,⟨(R u112 Z2431 112),Z6856,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3651,(R (R Z7309 u18 18) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z1014 u52 52),Z5380,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u69 Z1901 69),Z6404,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6958 u18 18),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3871,Z7430,Z3871,Z3871⟩⟩,⟨⟨Z1196,Z5684,Z1196,Z1196⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6595 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3156 u117 117),Z7070,(R Z3156 u117 117),(R Z3156 u117 117)⟩,⟨Z4854,(R (R Z7544 u18 18) u123 123),Z4854,Z4854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4862,(R Z7551 u18 18),(R u1 Z37 1)⟩,⟨Z1201,Z5694,Z1201,Z1201⟩,⟨(R (R Z2131 u73 73) u97 97),Z6600,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3181 u58 58),Z7081,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z346,Z5066,Z7672,Z346⟩,⟨(R u96 Z1451 96),(R Z6046 u18 18),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2305,(R Z6760 u74 74),Z2305,Z2305⟩,⟨Z3417,(R (R (R Z7204 u18 18) u74 74) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨(R u32 Z1638 32),(R (R Z6224 u58 58) u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z6865,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3665,(R (R Z7317 u18 18) u58 58),Z3665,Z3665⟩⟩,⟨⟨(R u116 Z1019 116),Z5396,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u34 Z1931 34),Z6419,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2823,Z6964,Z2823,Z2823⟩,⟨Z3876,(R Z7436 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z185,Z4900,(R Z7580 u89 89),Z185⟩,⟨Z1255,Z5744,Z1255,Z1255⟩,⟨(R (R Z2188 u74 74) u98 98),Z6651,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3252,Z7103,Z3252,Z3252⟩⟩,⟨⟨Z471,Z5100,(R (R Z7710 u89 89) u123 123),Z471⟩,⟨Z1508,(R Z6092 u58 58),Z1508,Z1508⟩,⟨Z2335,(R Z6790 u58 58),Z2335,Z2335⟩,⟨Z3456,(R Z7226 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z740,Z5248,Z740,Z740⟩,⟨(R u96 Z1656 96),(R Z6294 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6894,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3713,Z7339,Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5474,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1993,Z6461,Z1993,Z1993⟩,⟨(R u113 Z2936 113),(R Z6988 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4741,Z7467,Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4935,Z7611,(R u69 (R u65 Z239 65) 69)⟩,⟨Z1360,Z5836,Z1360,Z1360⟩,⟨Z2224,Z6715,Z2224,Z2224⟩,⟨Z3319,(R (R Z7125 u58 58) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z545,Z5136,Z7775,Z545⟩,⟨(R u32 Z1535 32),Z6124,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z6810,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3522,(R Z7257 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5286,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6334,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2661 116),(R (R Z6915 u74 74) u123 123),(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3820,(R Z7393 u123 123),Z3820,Z3820⟩⟩,⟨⟨Z1133,Z5561,Z1133,Z1133⟩,⟨Z2027,(R Z6498 u89 89),Z2027,Z2027⟩,⟨Z3018,(R Z7019 u58 58),Z3018,Z3018⟩,⟨Z4773,(R (R Z7498 u18 18) u58 58),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z293,Z5015,(R (R Z7641 u89 89) u123 123),Z293⟩,⟨(R Z1411 u123 123),Z5981,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2260 48),Z6736,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,Z7169,Z3352,Z3352⟩⟩,⟨⟨(R Z617 u74 74),Z5171,(R Z7813 u123 123),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),(R Z6174 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z6832 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3616,(R (R Z7292 u74 74) u123 123),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5339,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1852 116),(R Z6374 u18 18),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 Z2780 118),(R Z6944 u123 123),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3857,(R Z7412 u89 89),Z3857,Z3857⟩⟩,⟨⟨Z1167,Z5607,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R Z6530 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7051 u74 74) u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4822,(R (R (R Z7520 u18 18) u89 89) u123 123),Z4822,Z4822⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4868,(R (R (R Z7564 u18 18) u58 58) u123 123),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u32 Z1210 32),Z5703,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,(R Z6619 u58 58),Z2136,Z2136⟩,⟨Z3191,(R Z7086 u18 18),Z3191,Z3191⟩⟩,⟨⟨Z356,Z5070,(R (R Z7685 u58 58) u123 123),Z356⟩,⟨(R u96 Z1458 96),Z6053,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2313,(R Z6765 u18 18),Z2313,Z2313⟩,⟨Z3430,(R (R Z7211 u18 18) u74 74),Z3430,Z3430⟩⟩,⟨⟨Z680,Z5204,Z680,Z680⟩,⟨(R u96 Z1643 96),(R Z6231 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),(R Z6878 u58 58),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3672,(R Z7321 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1027,Z5402,Z1027,Z1027⟩,⟨(R u118 Z1953 118),Z6436,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2836 u117 117),Z6970,(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3880,(R (R Z7442 u89 89) u123 123),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4910,(R (R Z7586 u89 89) u123 123),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5764,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2199,(R Z6694 u123 123),Z2199,Z2199⟩,⟨Z3261,(R Z7107 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z478,Z5111,(R (R Z7716 u89 89) u123 123),Z478⟩,⟨(R Z1515 u89 89),Z6100,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2340,(R Z6794 u18 18),Z2340,Z2340⟩,⟨Z3465,(R Z7231 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z761,Z5261,Z761,Z761⟩,⟨(R u34 Z1725 34),Z6301,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2484 112),Z6900,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3721,(R Z7345 u89 89),Z3721,Z3721⟩⟩,⟨⟨Z1095,Z5524,Z1095,Z1095⟩,⟨Z2009,Z6466,Z2009,Z2009⟩,⟨Z2979,Z7001,Z2979,Z2979⟩,⟨Z4746,(R Z7483 u58 58),Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z262,Z4975,Z7617,Z262⟩,⟨Z1373,Z5858,Z1373,Z1373⟩,⟨Z2233,(R Z6720 u89 89),Z2233,Z2233⟩,⟨Z3324,(R Z7142 u58 58),Z3324,Z3324⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5143,Z7781,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z6136,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z6816 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3531,(R Z7265 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z920,Z5294,Z920,Z920⟩,⟨(R Z1812 u97 97),(R Z6342 u123 123),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2671 116),(R Z6921 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3825,(R Z7397 u123 123),Z3825,Z3825⟩⟩,⟨⟨(R u118 Z1139 118),Z5567,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2032 48),(R Z6504 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7032 u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4779,(R Z7503 u18 18),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z309,Z5043,Z7656,Z309⟩,⟨(R u32 Z1420 32),Z5998,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z6741,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,(R Z7176 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z628,Z5177,(R Z7817 u123 123),Z628⟩,⟨(R u96 Z1602 96),(R Z6184 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z6838 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3620,(R Z7296 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5361,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1871,(R (R Z6391 u18 18) u58 58),Z1871,Z1871⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6948 u18 18) u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3862,Z7419,Z3862,Z3862⟩⟩,⟨⟨Z1185,Z5662,Z1185,Z1185⟩,⟨(R u112 Z2074 112),Z6572,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3138,Z7055,Z3138,Z3138⟩,⟨Z4839,(R Z7535 u18 18),Z4839,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4882,Z7569,Z159⟩,⟨(R u32 Z1221 32),Z5710,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u58 58),Z6627,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3207,(R (R Z7092 u18 18) u58 58),Z3207,Z3207⟩⟩,⟨⟨Z377,Z5077,(R Z7698 u89 89),Z377⟩,⟨Z1477,Z6066,Z1477,Z1477⟩,⟨Z2319,Z6775,Z2319,Z2319⟩,⟨Z3439,(R Z7215 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R Z719 u74 74),Z5217,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),Z6246,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z6882 u58 58),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3701,Z7328,Z3701,Z3701⟩⟩,⟨⟨(R u116 Z1031 116),Z5411,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u118 Z1970 118),Z6448,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2861 u52 52) u54 54),Z6975,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,⟨Z3884,Z7457,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4916,Z7601,(R u69 (R u65 Z225 65) 69)⟩,⟨Z1313,Z5775,Z1313,Z1313⟩,⟨Z2205,(R (R Z6702 u58 58) u123 123),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7114,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z512,Z5120,(R Z7729 u89 89),Z512⟩,⟨(R u32 Z1520 32),Z6110,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,(R Z6799 u18 18),Z2344,Z2344⟩,⟨Z3503,(R Z7237 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z772,Z5266,Z772,Z772⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6306 u89 89),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z6904 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3756,(R Z7352 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5538,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2016,(R Z6482 u58 58),Z2016,Z2016⟩,⟨Z2991,(R Z7007 u123 123),Z2991,Z2991⟩,⟨Z4757,(R Z7487 u58 58),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4998,(R (R Z7630 u58 58) u123 123),(R Z269 u5 5)⟩,⟨Z1378,Z5871,Z1378,Z1378⟩,⟨(R u48 Z2243 48),Z6727,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7149 u58 58),Z3328,Z3328⟩⟩,⟨⟨Z565,Z5147,(R (R Z7794 u58 58) u123 123),Z565⟩,⟨(R u32 Z1573 32),Z6154,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6821,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3559,(R Z7271 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5305,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1818,(R Z6352 u18 18),Z1818,Z1818⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6932 u18 18),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3829,(R Z7402 u18 18),Z3829,Z3829⟩⟩,⟨⟨Z1148,Z5575,Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R Z6508 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3093 116),(R Z7036 u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z4798,(R (R Z7509 u18 18) u58 58),Z4798,Z4798⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5056,Z7660,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z6026,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),Z6747,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R Z7189 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5185,(R (R Z7830 u58 58) u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z6853 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3645,Z7306,Z3645,Z3645⟩⟩,⟨⟨Z995,Z5374,Z995,Z995⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6398 u18 18),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2796,(R Z6955 u18 18),Z2796,Z2796⟩,⟨Z3868,(R Z7423 u89 89),Z3868,Z3868⟩⟩,⟨⟨Z1192,Z5681,Z1192,Z1192⟩,⟨(R (R Z2105 u9 9) u33 33),Z6588,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3152 u117 117),(R Z7066 u123 123),(R Z3152 u117 117),(R Z3152 u117 117)⟩,⟨Z4848,(R Z7539 u18 18),Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z4892,(R Z7575 u58 58),(R Z163 u3 3)⟩,⟨(R u96 Z1236 96),Z5731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6643 u58 58),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3234,(R Z7096 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z392,Z5086,(R Z7704 u89 89),Z392⟩,⟨Z1485,Z6075,Z1485,Z1485⟩,⟨Z2329,(R Z6782 u89 89),Z2329,Z2329⟩,⟨Z3449,(R Z7220 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R u96 Z1652 96),Z6278,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6889,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3707,(R Z7332 u89 89),Z3707,Z3707⟩⟩,⟨⟨Z1044,Z5422,Z1044,Z1044⟩,⟨Z1983,(R Z6452 u89 89),Z1983,Z1983⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6981,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,⟨Z4734,Z7461,Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4927,Z7605,(R u69 (R u65 Z232 65) 69)⟩,⟨Z1351,Z5824,Z1351,Z1351⟩,⟨Z2212,(R Z6708 u58 58),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7119 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z531,Z5130,Z7769,Z531⟩,⟨(R u32 Z1531 32),Z6118,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),(R Z6805 u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3512,(R (R Z7244 u74 74) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5273,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6318,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2613 113),(R Z6909 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3761,(R Z7374 u58 58),Z3761,Z3761⟩⟩,⟨⟨Z1127,Z5543,Z1127,Z1127⟩,⟨Z2022,Z6489,Z2022,Z2022⟩,⟨(R Z2998 u114 114),(R Z7013 u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4764,(R Z7492 u18 18),Z4764,Z4764⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5005,(R Z7635 u89 89),(R u69 Z277 69)⟩,⟨Z1403,(R Z5962 u74 74),Z1403,Z1403⟩,⟨(R u48 Z2253 48),(R Z6731 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,(R Z7155 u58 58),Z3337,Z3337⟩⟩,⟨⟨Z591,Z5159,(R Z7800 u58 58),Z591⟩,⟨(R u32 Z1578 32),(R Z6164 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z6827 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3579,(R (R Z7287 u58 58) u74 74),Z3579,Z3579⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5328,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u34 Z1831 34),(R Z6366 u18 18),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6937,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3852,(R (R Z7408 u18 18) u58 58),Z3852,Z3852⟩⟩,⟨⟨Z1160,Z5583,Z1160,Z1160⟩,⟨(R u48 Z2050 48),(R (R Z6522 u58 58) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3109,(R (R Z7042 u74 74) u89 89),Z3109,Z3109⟩,⟨Z4817,(R (R Z7514 u18 18) u89 89),Z4817,Z4817⟩⟩⟩,⟨⟨⟨Z336,Z5061,Z7666,Z336⟩,⟨(R u96 Z1444 96),Z6038,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2300,(R (R Z6753 u74 74) u89 89),Z2300,Z2300⟩,⟨Z3397,(R Z7194 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u69 Z659 69),Z5191,(R Z7851 u123 123),(R u69 Z659 69)⟩,⟨(R u32 Z1629 32),(R Z6205 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6859,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3658,(R Z7311 u18 18),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5390,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u69 Z1906 69),(R Z6406 u89 89),(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6959,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3872,(R Z7431 u58 58),Z3872,Z3872⟩⟩,⟨⟨Z1197,Z5685,Z1197,Z1197⟩,⟨Z2110,(R Z6596 u123 123),Z2110,Z2110⟩,⟨(R Z3157 u117 117),(R Z7071 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩,⟨Z4857,(R Z7545 u18 18),Z4857,Z4857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4863,(R (R Z7561 u18 18) u58 58),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u32 Z1203 32),Z5696,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6614,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3182 u54 54),(R Z7082 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z351 u67 67),Z5067,(R Z7682 u58 58),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6048 u18 18),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2309,(R (R Z6761 u58 58) u74 74),Z2309,Z2309⟩,⟨Z3424,(R (R Z7206 u18 18) u74 74),Z3424,Z3424⟩⟩,⟨⟨Z676,Z5201,Z676,Z676⟩,⟨(R u32 Z1639 32),(R (R Z6226 u74 74) u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),(R Z6866 u58 58),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3666,(R (R Z7318 u18 18) u123 123),Z3666,Z3666⟩⟩,⟨⟨(R u116 Z1022 116),Z5397,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u34 Z1937 34),Z6420,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2832,Z6967,Z2832,Z2832⟩,⟨Z3877,(R Z7437 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z187,Z4903,(R Z7581 u89 89),Z187⟩,⟨(R (R Z1275 u9 9) u17 17),Z5745,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2189,Z6652,Z2189,Z2189⟩,⟨Z3253,(R Z7104 u58 58),Z3253,Z3253⟩⟩,⟨⟨Z472,Z5106,(R Z7711 u89 89),Z472⟩,⟨Z1512,(R Z6094 u123 123),Z1512,Z1512⟩,⟨Z2337,(R Z6791 u123 123),Z2337,Z2337⟩,⟨Z3460,(R (R Z7227 u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z747,Z5250,Z747,Z747⟩,⟨(R u96 Z1657 96),(R Z6296 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z6897,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3715,(R Z7340 u58 58),Z3715,Z3715⟩⟩,⟨⟨Z1070,Z5505,Z1070,Z1070⟩,⟨Z1996,Z6462,Z1996,Z1996⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R Z6989 u58 58) u89 89),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,⟨Z4743,(R Z7471 u58 58),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4948,Z7614,(R u69 Z244 69)⟩,⟨Z1362,Z5848,Z1362,Z1362⟩,⟨Z2226,Z6716,Z2226,Z2226⟩,⟨Z3320,(R (R Z7126 u89 89) u123 123),Z3320,Z3320⟩⟩,⟨⟨Z548,Z5137,Z7778,Z548⟩,⟨(R u96 Z1546 96),(R Z6126 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6811,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3524,(R (R Z7262 u58 58) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5287,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6336,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2662 116),(R Z6916 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3821,Z7394,Z3821,Z3821⟩⟩,⟨⟨(R u118 Z1134 118),Z5563,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2028,(R Z6499 u89 89),Z2028,Z2028⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7020 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4774,(R (R Z7499 u18 18) u123 123),Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5017,(R Z7642 u89 89),(R Z299 u66 66)⟩,⟨(R (R Z1412 u89 89) u123 123),Z5982,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2261 48),(R Z6737 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R (R Z7170 u58 58) u123 123),Z3372,Z3372⟩⟩,⟨⟨Z618,Z5172,Z7814,Z618⟩,⟨(R u96 Z1599 96),(R (R Z6178 u18 18) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z6835 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3617,(R Z7293 u18 18),Z3617,Z3617⟩⟩,⟨⟨Z967,Z5353,Z967,Z967⟩,⟨(R u116 Z1854 116),(R Z6388 u18 18),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6945,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3859,Z7414,Z3859,Z3859⟩⟩,⟨⟨Z1180,Z5649,Z1180,Z1180⟩,⟨(R u112 Z2067 112),(R Z6531 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7052 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4824,(R (R Z7521 u18 18) u89 89),Z4824,Z4824⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4869,(R (R Z7565 u18 18) u58 58),Z141⟩,⟨(R u32 Z1215 32),Z5704,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z2145 34),(R Z6622 u123 123),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u118 Z3192 118),(R Z7087 u18 18),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z359,Z5071,(R Z7686 u58 58),Z359⟩,⟨Z1466,Z6054,Z1466,Z1466⟩,⟨Z2314,Z6766,Z2314,Z2314⟩,⟨Z3433,(R (R (R Z7212 u18 18) u58 58) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z694,Z5206,Z694,Z694⟩,⟨(R u96 Z1644 96),Z6234,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z6879 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3680,Z7323,Z3680,Z3680⟩⟩,⟨⟨(R u116 Z1028 116),Z5404,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u118 Z1958 118),(R Z6438 u58 58),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2837 u117 117),(R Z6971 u89 89),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3881,(R Z7443 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4912,(R Z7587 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5766,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2200,(R Z6696 u123 123),Z2200,Z2200⟩,⟨(R Z3262 u123 123),Z7109,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z481 u9 9),Z5113,(R Z7717 u89 89),(R Z481 u9 9)⟩,⟨Z1516,(R Z6102 u74 74),Z1516,Z1516⟩,⟨Z2341,(R (R Z6795 u18 18) u89 89),Z2341,Z2341⟩,⟨Z3467,(R Z7234 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z762,Z5263,Z762,Z762⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6302,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2485 112),(R Z6901 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3735,(R Z7349 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z1098,Z5531,Z1098,Z1098⟩,⟨Z2010,Z6467,Z2010,Z2010⟩,⟨Z2984,Z7002,Z2984,Z2984⟩,⟨Z4749,(R Z7484 u123 123),Z4749,Z4749⟩⟩⟩,⟨⟨⟨Z263,Z4977,(R Z7627 u58 58),Z263⟩,⟨Z1374,Z5859,Z1374,Z1374⟩,⟨(R Z2236 u123 123),Z6722,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3325,(R Z7143 u123 123),Z3325,Z3325⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5144,(R Z7791 u58 58),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z6138,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6817,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3533,(R Z7268 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5298,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6346,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u116 Z2672 116),Z6928,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3826,(R Z7398 u18 18),Z3826,Z3826⟩⟩,⟨⟨(R u118 Z1140 118),Z5568,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2035 48),(R Z6505 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,Z7033,Z3052,Z3052⟩,⟨Z4789,(R Z7504 u18 18),Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z310,Z5045,(R Z7657 u58 58),Z310⟩,⟨(R u32 Z1424 32),Z6014,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),Z6744,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R Z7179 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z634,Z5179,(R Z7827 u58 58),Z634⟩,⟨(R u96 Z1603 96),(R Z6185 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6848,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3632,Z7299,Z3632,Z3632⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5362,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1873,(R (R Z6392 u18 18) u58 58),Z1873,Z1873⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6950 u18 18),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3863,(R Z7420 u58 58),Z3863,Z3863⟩⟩,⟨⟨Z1187,Z5663,Z1187,Z1187⟩,⟨(R u112 Z2076 112),Z6574,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3143,Z7056,Z3143,Z3143⟩,⟨Z4841,(R (R Z7536 u18 18) u58 58),Z4841,Z4841⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4884,Z7570,Z160⟩,⟨(R u96 Z1229 96),Z5712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,Z6628,Z2165,Z2165⟩,⟨Z3211,(R (R Z7093 u18 18) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z378,Z5080,(R Z7701 u89 89),Z378⟩,⟨Z1481,Z6070,Z1481,Z1481⟩,⟨Z2326,Z6778,Z2326,Z2326⟩,⟨Z3445,(R (R Z7216 u74 74) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R Z720 u74 74),Z5225,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6250 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6883 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3703,(R Z7329 u58 58),Z3703,Z3703⟩⟩,⟨⟨(R u116 Z1035 116),Z5413,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1972 u98 98),(R Z6449 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2865 u52 52),Z6978,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3885,(R Z7458 u58 58),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4917,(R Z7602 u58 58),(R u69 (R u65 Z226 65) 69)⟩,⟨(R Z1330 u58 58),Z5784,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2206,(R (R Z6703 u58 58) u123 123),Z2206,Z2206⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7115 u58 58),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z5122,(R (R (R Z7730 u58 58) u89 89) u123 123),Z518⟩,⟨(R u32 Z1521 32),Z6111,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R Z6802 u18 18),Z2345,Z2345⟩,⟨Z3505,(R (R Z7239 u74 74) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z774,Z5267,Z774,Z774⟩,⟨(R u34 Z1730 34),(R Z6307 u89 89),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6905 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3758,(R Z7367 u58 58),Z3758,Z3758⟩⟩,⟨⟨Z1122,Z5539,Z1122,Z1122⟩,⟨Z2019,(R Z6484 u58 58),Z2019,Z2019⟩,⟨(R Z2993 u114 114),Z7008,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4760,(R Z7488 u123 123),Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5000,(R Z7631 u58 58),(R Z270 u5 5)⟩,⟨Z1380,Z5954,Z1380,Z1380⟩,⟨(R u48 Z2247 48),(R Z6728 u58 58),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,(R Z7150 u123 123),Z3331,Z3331⟩⟩,⟨⟨Z567,Z5153,(R Z7795 u58 58),Z567⟩,⟨(R u32 Z1575 32),Z6156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6822,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3560,(R Z7274 u74 74),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5306,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1819 34),(R Z6353 u18 18),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6933,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3830,(R Z7403 u18 18),Z3830,Z3830⟩⟩,⟨⟨Z1149,Z5577,Z1149,Z1149⟩,⟨(R u48 Z2045 48),(R Z6518 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3101 u123 123),(R (R Z7039 u18 18) u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩,⟨Z4799,(R (R Z7510 u18 18) u123 123),Z4799,Z4799⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5057,Z7663,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z6030,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R (R Z6750 u18 18) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R Z7190 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5186,(R Z7832 u123 123),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6191 u74 74) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R Z6854 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3647,(R Z7307 u18 18),Z3647,Z3647⟩⟩,⟨⟨Z997,Z5376,Z997,Z997⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6400 u18 18),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2797,(R (R Z6956 u18 18) u58 58),Z2797,Z2797⟩,⟨Z3869,Z7425,Z3869,Z3869⟩⟩,⟨⟨Z1193,Z5682,Z1193,Z1193⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6592 u58 58),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3153 u117 117),(R Z7068 u18 18),(R Z3153 u117 117),(R Z3153 u117 117)⟩,⟨Z4850,(R Z7542 u18 18),Z4850,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4896,(R Z7576 u123 123),(R Z164 u3 3)⟩,⟨(R u96 Z1238 96),Z5733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R Z6644 u58 58),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3235,Z7098,Z3235,Z3235⟩⟩,⟨⟨Z403,Z5087,(R Z7705 u89 89),Z403⟩,⟨Z1486,Z6076,Z1486,Z1486⟩,⟨Z2331,Z6784,Z2331,Z2331⟩,⟨Z3451,(R Z7223 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z735,Z5240,Z735,Z735⟩,⟨(R u96 Z1653 96),(R Z6282 u58 58),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6890 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3708,Z7334,Z3708,Z3708⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5455,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1988,Z6457,Z1988,Z1988⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6983 u89 89),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,⟨Z4737,Z7464,Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4929,Z7608,(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5825,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2214,(R Z6712 u123 123),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7120 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5131,Z7772,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z6120,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z6806,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,(R (R (R Z7245 u58 58) u74 74) u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5275,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6910 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3762,(R Z7375 u123 123),Z3762,Z3762⟩⟩,⟨⟨(R u118 Z1128 118),Z5547,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2024,Z6490,Z2024,Z2024⟩,⟨Z3005,(R Z7014 u123 123),Z3005,Z3005⟩,⟨Z4766,(R Z7493 u18 18),Z4766,Z4766⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5006,(R Z7636 u89 89),(R u69 Z281 69)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5966,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2254 48),Z6733,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7157,Z3339,Z3339⟩⟩,⟨⟨Z599,Z5160,(R Z7801 u123 123),Z599⟩,⟨(R u32 Z1579 32),Z6166,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,⟨Z3613,(R (R Z7288 u74 74) u123 123),Z3613,Z3613⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5330,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u34 Z1833 34),(R Z6368 u18 18),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u118 Z2774 118),Z6939,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3854,(R (R Z7409 u18 18) u123 123),Z3854,Z3854⟩⟩,⟨⟨Z1161,Z5586,Z1161,Z1161⟩,⟨(R u112 Z2058 112),(R (R Z6523 u58 58) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3115,(R Z7045 u74 74),Z3115,Z3115⟩,⟨Z4818,(R (R Z7515 u18 18) u89 89),Z4818,Z4818⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5062,Z7669,(R u69 Z340 69)⟩,⟨(R u96 Z1445 96),Z6040,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2301,(R Z6755 u74 74),Z2301,Z2301⟩,⟨Z3399,(R Z7201 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z660,Z5192,(R (R Z7852 u58 58) u123 123),Z660⟩,⟨(R u32 Z1630 32),(R Z6206 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),(R Z6860 u58 58),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3660,(R Z7312 u18 18),Z3660,Z3660⟩⟩,⟨⟨Z1016,Z5391,Z1016,Z1016⟩,⟨(R (R Z1918 u97 97) u117 117),Z6414,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6960 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3873,(R Z7432 u123 123),Z3873,Z3873⟩⟩,⟨⟨Z1198,Z5689,Z1198,Z1198⟩,⟨Z2112,Z6597,Z2112,Z2112⟩,⟨Z3158,Z7075,Z3158,Z3158⟩,⟨Z4858,(R Z7548 u18 18),Z4858,Z4858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31540 ok31540)
