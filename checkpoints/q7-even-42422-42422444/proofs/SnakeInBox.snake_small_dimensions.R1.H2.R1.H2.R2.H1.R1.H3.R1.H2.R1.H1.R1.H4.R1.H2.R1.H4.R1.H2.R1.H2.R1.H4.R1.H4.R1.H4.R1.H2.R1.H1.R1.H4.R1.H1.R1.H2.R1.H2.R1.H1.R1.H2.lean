import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27036 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9298059812248247402512) (lf 1155209) (lf 1155209)) (node (lf 7449468967) (lf 9298122875837170237480) (lf 7449468967) (lf 7449468967)) (node (lf 100948774286038799349235726) (lf 909818394999078950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 9224416950041839468558) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898509) (lf 9298113859841822457880) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 9298113876334496874550) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 137447611514998) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 747680009434742806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 8043681221830785957916) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9372062999808240975958) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 7748542312855034740744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 891802890870865956) (lf 3473693) (lf 3473693))) (node (node (lf 2953117733) (lf 7600959365160463040542) (lf 2953117733) (lf 2953117733)) (node (lf 57729259987013) (lf 945844441963970574) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 8781695091172493295628) (lf 1827033) (lf 1827033)) (node (lf 3473789) (lf 1071965570347876402) (lf 3473789) (lf 3473789)))) (node (node (node (lf 21991843299337) (lf 7895909108658213191704) (lf 21991843299337) (lf 21991843299337)) (node (lf 3288719377) (lf 6863008546213539004462) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 141303216980018) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 7231871355800711905300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801187861) (lf 7895918118056491204636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 8043708259921224646714) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 8781289765007005958152) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020102025499227422780) (lf 8560235088593331830806) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537051025429) (lf 8855401011470265925660) (lf 33537051025429) (lf 33537051025429)) (node (lf 401441) (lf 747686057956655112) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 639588116256112652) (lf 8389369947) (lf 8389369947)) (node (lf 3375425) (lf 891802894092255268) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 9371909846634584522782) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 909815645347594260) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 7305586271203111387150) (lf 16040927463) (lf 16040927463)) (node (lf 7600743184681767469072) (lf 1126030756914511922) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 42333143965709) (lf 7379454317788934766616) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9298059828740921819182) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1071965573770756166) (lf 7583965201) (lf 7583965201)) (node (lf 974931) (lf 882786898744475668) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 7600833263271384809500) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 8855392028460266979400) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 693629112761401352) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 891797393312727066) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 52228882915343) (lf 7895963155152276619294) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 1157506477490077708) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 8781343810401557757964) (lf 16980353181) (lf 16980353181)) (node (lf 3424597) (lf 1044926379994791974) (lf 3424597) (lf 3424597))) (node (node (lf 97318121824421) (lf 7379508369780556333096) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869899) (lf 1157552657650221078) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835915945) (lf 747675606824828942) (lf 136904835915945) (lf 136904835915945)) (node (lf 6198817656675055681552) (lf 8560199086184591867974) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 25840603766799) (lf 9371765728147973521432) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163456660) (lf 9371765743541136310324) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120410953392339) (lf 1157555960211685458) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 6125012669280108625942) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301653) (lf 7896026204447548293148) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 8855401038958056620110) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 9224119709167897591816) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 8781596019677272358938) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 8043591150937750011934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47284235075655) (lf 1157552656979132428) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 76973733199884) (lf 14967038159) (lf 14967038159)) (node (lf 3457393) (lf 945847189132427302) (lf 3457393) (lf 3457393))) (node (node (lf 475180) (lf 8855337967672552390696) (lf 475180) (lf 475180)) (node (lf 13758980237) (lf 1125988427864424474) (lf 13758980237) (lf 13758980237)) (node (lf 16175161549) (lf 882783600209592334) (lf 16175161549) (lf 16175161549)) (node (lf 7600833256674315042832) (lf 1044946172144058442) (lf 7600833256674315042832) (lf 7600833256674315042832))))) (node (node (node (node (lf 1220749) (lf 8855391997673941401616) (lf 1220749) (lf 1220749)) (node (lf 97318524477583) (lf 9298239969427482083368) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 1071947981584711718) (lf 114912858300559) (lf 114912858300559)) (node (lf 69276682272814) (lf 6051207677487115059220) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 44531361882121) (lf 9371909843336049639448) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 9150548930943806783542) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 7453115184498247565320) (lf 14564368581) (lf 14564368581)) (node (lf 69827243499579) (lf 945838390623223830) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 49480036745243) (lf 7600977378459460927516) (lf 49480036745243) (lf 49480036745243)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 9224281838754483224584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408159) (lf 1071946878650040356) (lf 3408159) (lf 3408159))) (node (node (lf 11611218085) (lf 7600977379558972555294) (lf 11611218085) (lf 11611218085)) (node (lf 57730333745221) (lf 88520216461326) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810649) (lf 5534689832924518449166) (lf 1810649) (lf 1810649)) (node (lf 3383707) (lf 1044946171204288562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10268844169) (lf 6420178589958019465240) (lf 10268844169) (lf 10268844169)) (node (lf 7583703085) (lf 9150404811357684154414) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 141304022384690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 882786895388885012) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339658901) (lf 9297870667660967264284) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124059) (lf 8855419042361449857082) (lf 4094124059) (lf 4094124059)) (node (lf 119311441748119) (lf 666607514997129224) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598973) (lf 9224416954439885979670) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127537679366701088780) (lf 9150566931048665137180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 891801246032773128) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 639588120819515404) (lf 6241820701) (lf 6241820701)) (node (lf 3506497) (lf 9224281854147646013476) (lf 3506497) (lf 3506497))) (node (node (lf 126456052433063) (lf 9371927861033094037534) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443753096) (lf 1071945231933227028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 9224047654872394416142) (lf 16040911015) (lf 16040911015)) (node (lf 9297843639466133225488) (lf 891820486278299716) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 41784394776589) (lf 7527046284777389129752) (lf 41784394776589) (lf 41784394776589)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 1126008769299300422) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 891794097999233044) (lf 679987) (lf 679987))) (node (node (lf 47282624069655) (lf 6862972507520915324956) (lf 47282624069655) (lf 47282624069655)) (node (lf 4094124077) (lf 9298122893429356281928) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 8559982879317617229832) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 1071941381091901466) (lf 1056895) (lf 1056895))) (node (node (lf 86440483642843358226989070) (lf 6862963501421172195358) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 46184589230149) (lf 738678858970333196) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604059) (lf 7305649320498383061004) (lf 8523604059) (lf 8523604059)) (node (lf 3359063) (lf 7305793449980110340134) (lf 3359063) (lf 3359063))) (node (node (lf 97318121824393) (lf 8855256902879259574312) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 738678859909857306) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 9224119712466432475150) (lf 132506789159081) (lf 132506789159081)) (node (lf 7526983229984559317008) (lf 8560235114981610897478) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 42882966880271) (lf 7600959361861928157208) (lf 42882966880271) (lf 42882966880271)) (node (lf 34638307680295) (lf 7600959378354602573878) (lf 34638307680295) (lf 34638307680295)) (node (lf 14631469267) (lf 1126015364221583442) (lf 14631469267) (lf 14631469267)) (node (lf 8523800631) (lf 9224065673668950442006) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252200188107210760) (lf 9371765730346996776988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 9150666037728258162766) (lf 1564735) (lf 1564735)) (node (lf 67626206978075) (lf 945830694041829384) (lf 67626206978075) (lf 67626206978075)) (node (lf 3457297) (lf 9224416956638909235226) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 8855256897381701435422) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1125988426924900364) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 7748515293456293724172) (lf 14966972575) (lf 14966972575)) (node (lf 3391859) (lf 9224443984833743274022) (lf 3391859) (lf 3391859))) (node (node (lf 3020201997) (lf 7822347321140702724136) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 882795697723179044) (lf 14832738445) (lf 14832738445)) (node (lf 15772262573) (lf 8560181040999756775438) (lf 15772262573) (lf 15772262573)) (node (lf 7600842263873569800208) (lf 1126010965705277514) (lf 7600842263873569800208) (lf 7600842263873569800208))))) (node (node (node (node (lf 1613973) (lf 9372026932528314974224) (lf 1613973) (lf 1613973)) (node (lf 1071961176731410598) (lf 9372080988917983051816) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 1157562554328760358) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058031) (lf 7305586274501646270484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 9372026953419035902006) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 630578722541502472) (lf 14295802005) (lf 14295802005)) (node (lf 138004481663163) (lf 1125982378402398230) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120409073901723) (lf 7896134290838605381660) (lf 120409073901723) (lf 120409073901723)) (node (lf 516157) (lf 88521021857818) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 9224317867551502254088) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457321) (lf 7453367401470543560740) (lf 3457321) (lf 3457321))) (node (node (lf 1368103) (lf 9371873817837565493278) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 738678859507204116) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 7231790287708884205582) (lf 1777873) (lf 1777873)) (node (lf 3506559) (lf 1044950569250865202) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13490266249) (lf 7822131139562495524888) (lf 13490266249) (lf 13490266249)) (node (lf 11879702701) (lf 8855274920576303972398) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 1044942876494856260) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 1044916484390141972) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12147990677) (lf 7379454319987958022172) (lf 12147990677) (lf 12147990677)) (node (lf 8254873651) (lf 9150666026733141884986) (lf 8254873651) (lf 8254873651)) (node (lf 118211661586583) (lf 7748299118475156291592) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975227999) (lf 738675004639838234) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86322065875085) (lf 9372026939125384740892) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 1044923633363648520) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 8559955859918876213260) (lf 14832853205) (lf 14832853205)) (node (lf 3490121) (lf 9224416962136467374116) (lf 3490121) (lf 3490121))) (node (node (lf 22542605918217) (lf 7379481348182792060968) (lf 22542605918217) (lf 22542605918217)) (node (lf 6040420427) (lf 738678859641421846) (lf 6040420427) (lf 6040420427)) (node (lf 66528037642313) (lf 8559982882616152113166) (lf 66528037642313) (lf 66528037642313)) (node (lf 6862891436130552741904) (lf 909834884787814468) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 112710479126669) (lf 7895990173451506008088) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 9371900848231422787630) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 1071967772794011722) (lf 16174948553) (lf 16174948553)) (node (lf 16711852213) (lf 9224281845351552991252) (lf 16711852213) (lf 16711852213))) (node (node (lf 118209782161559) (lf 7895990175650529263644) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 9298276015816687157320) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 7231862342004387381256) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 8560172040397571784730) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550765582) (lf 6715398556030482104350) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5637767237) (lf 882794047046451212) (lf 5637767237) (lf 5637767237)) (node (lf 6376054815) (lf 8781397853597086302220) (lf 6376054815) (lf 6376054815)) (node (lf 3440993) (lf 882796794349125670) (lf 3440993) (lf 3440993))) (node (node (lf 128104447402121) (lf 7379535391378320605224) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 84671052791834) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110232232) (lf 945833992576712718) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 6420223621556246741008) (lf 1044943973120802886) (lf 6420223621556246741008) (lf 6420223621556246741008)))) (node (node (node (lf 95668115996815) (lf 8855337958876459368472) (lf 95668115996815) (lf 95668115996815)) (node (lf 65424633159703) (lf 9371864823832450269238) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 127554154315880) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445145505848) (lf 7748371183765775745046) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462601) (lf 8043618171436002656284) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 9298122900026426048596) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961290) (lf 1125974681821003784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408153) (lf 747687701452734500) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 7379535385880762466334) (lf 270353) (lf 270353)) (node (lf 1035945575865450695) (lf 738678859104550926) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 778273) (lf 7748524300655548481548) (lf 778273) (lf 778273)) (node (lf 3449251) (lf 945863679390810162) (lf 3449251) (lf 3449251))) (node (node (lf 11879686285) (lf 9298086847040151207976) (lf 11879686285) (lf 11879686285)) (node (lf 44535523106831) (lf 90170758971428) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980222125) (lf 909805197973864462) (lf 16980222125) (lf 16980222125)) (node (lf 9297978747454954586128) (lf 1071972167954841682) (lf 9297978747454954586128) (lf 9297978747454954586128))))) (node (node (node (node (lf 22541666230281) (lf 6862891440528599253016) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 7896161321232462676012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 115459526115378) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407411798191) (lf 7231817312605183361044) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1220629) (lf 7379409283991684235292) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8855337977568157040698) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 639585917232857096) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135045110511911098) (lf 891795197510860822) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 119859250954395) (lf 8043735265026314502172) (lf 119859250954395) (lf 119859250954395)) (node (lf 499769) (lf 725157614459142152) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 9224443968341068857352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 7453376408669798318116) (lf 3506477) (lf 3506477))) (node (node (lf 3624255527) (lf 9298113863140357341214) (lf 3624255527) (lf 3624255527)) (node (lf 128107668906183) (lf 88520618557460) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 666610818095415310) (lf 1712289) (lf 1712289)) (node (lf 6346364587667236257808) (lf 1071984262045827122) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 110512261243017) (lf 9371657641756916432920) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 7600959373956556062766) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1157536168196784198) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 7305793440084505690132) (lf 16175145169) (lf 16175145169))) (node (node (lf 954862087519273109) (lf 8043537106642709839900) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001528610971) (lf 8855365006862502707272) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176150) (lf 5682272789415183171592) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578824415) (lf 7305658335394219212826) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8117414157133615890572) (lf 6862945487022662680606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 1125988426656464904) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 7748308127873434304524) (lf 14832804045) (lf 14832804045)) (node (lf 3359055) (lf 882796790993535014) (lf 3359055) (lf 3359055))) (node (node (lf 57728185999397) (lf 8855220874082240544808) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398221003) (lf 141297310908438) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61579698176040) (lf 7748371179367729233934) (lf 61579698176040) (lf 61579698176040)) (node (lf 7895909104260166680592) (lf 1044942873609175108) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 13758734477) (lf 7896026202248525037592) (lf 13758734477) (lf 13758734477)) (node (lf 12416622757) (lf 9371909855430677545006) (lf 12416622757) (lf 12416622757)) (node (lf 5839167571) (lf 1126010968322555978) (lf 5839167571) (lf 5839167571)) (node (lf 16644735156) (lf 9224317874148572020756) (lf 16644735156) (lf 16644735156))) (node (node (lf 963870386419859607) (lf 7379508363183486566428) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 7231871349203642138632) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 8560181047596826542106) (lf 3416479) (lf 3416479))) (node (node (lf 105014031999119) (lf 8043564129339985739806) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295867589) (lf 945844441829752844) (lf 14295867589) (lf 14295867589)) (node (lf 14967070935) (lf 909804095509250060) (lf 14967070935) (lf 14967070935)) (node (lf 3539297) (lf 9224263840848648126502) (lf 3539297) (lf 3539297))) (node (node (lf 8560118009301034107016) (lf 9371783751342576058408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980293) (lf 945844442769276954) (lf 13758980293) (lf 13758980293)) (node (lf 1925323) (lf 1125977980355887118) (lf 1925323) (lf 1925323)) (node (lf 7895963147455695224848) (lf 8781596046065551425610) (lf 7895963147455695224848) (lf 7895963147455695224848)))) (node (node (node (lf 113261375897743) (lf 7896134288639582126104) (lf 113261375897743) (lf 113261375897743)) (node (lf 855785096552431766) (lf 9298086854736732602422) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429617172) (lf 130852689199214) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711884985) (lf 7305658333195195957270) (lf 16711884985) (lf 16711884985))) (node (node (lf 7969822190145161576584) (lf 9371783744745506291740) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139091) (lf 882780301674709000) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 7748380198661611896868) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 8855274911780210950174) (lf 1319057) (lf 1319057)) (node (lf 126458200178887) (lf 882794047180668942) (lf 126458200178887) (lf 126458200178887)) (node (lf 1056849) (lf 9224281840953506480140) (lf 1056849) (lf 1056849)) (node (lf 3375485) (lf 1126007667169984562) (lf 3375485) (lf 3375485))) (node (node (lf 846773498580074636) (lf 9298113868637915480104) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 141298384650278) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554170245292) (lf 945833994992893966) (lf 138554170245292) (lf 138554170245292)) (node (lf 7822320286348798918672) (lf 9224444021117626990696) (lf 7822320286348798918672) (lf 7822320286348798918672)))))) (node (node (node (node (node (lf 1220745) (lf 7600977371862391160848) (lf 1220745) (lf 1220745)) (node (lf 4228243471) (lf 9371909852132142661672) (lf 4228243471) (lf 4228243471)) (node (lf 100949364644900102929465358) (lf 1157540564095877158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 1071934784559497230) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854089) (lf 8043744270026546003992) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655849) (lf 9371900852629469298742) (lf 3825655849) (lf 3825655849)) (node (lf 14295916741) (lf 141304022384758) (lf 14295916741) (lf 14295916741)) (node (lf 68727731871803) (lf 882787994900512790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 8855337961075482624028) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 9372081014206750490710) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 8560199052099731406856) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490077) (lf 909817289648783396) (lf 3490077) (lf 3490077))) (node (node (lf 3489988645) (lf 7822320294045380313118) (lf 3489988645) (lf 3489988645)) (node (lf 40136939708425) (lf 1157540562485264398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 1044912087283597324) (lf 1827025) (lf 1827025)) (node (lf 3506557) (lf 108859570569266) (lf 3506557) (lf 3506557)))) (node (node (node (lf 39584029343753) (lf 8043483061248158040088) (lf 39584029343753) (lf 39584029343753)) (node (lf 7583703087) (lf 7600878309163263246382) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 10805493810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 7748380189865518874644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 28589181566997) (lf 8043492070646436053020) (lf 28589181566997) (lf 28589181566997)) (node (lf 16711622809) (lf 8855364999165921312826) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 639585921796259848) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 8781596017478249103382) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237069845) (lf 9298122869240100470812) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056817) (lf 1157516372826439688) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 7231763265011608305676) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 8560199067492894195748) (lf 3408193) (lf 3408193))) (node (node (lf 100067236446375) (lf 8855419026968287068190) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443769540) (lf 945844442366623764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 7453160223793056235534) (lf 15638257863) (lf 15638257863)) (node (lf 7822104113566684741648) (lf 137447141720114) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 42334217707533) (lf 7895963151853741735960) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 7896134300734210031662) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1157555959406379078) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 9224254823753788719124) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 7895981168451274506268) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451571470490) (lf 9298113886230101524552) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901719) (lf 7231817306008113594376) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099197104318) (lf 909811792090644506) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 52231030431771) (lf 8043537107742221467678) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 725162012774154252) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 9224065668171392303116) (lf 1826911) (lf 1826911)) (node (lf 3473749) (lf 1071947978161668134) (lf 3473749) (lf 3473749))) (node (node (lf 101716168335525) (lf 7379517376979811090472) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 88520753332246) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7453232281387094294542) (lf 128108608430249) (lf 128108608430249)) (node (lf 6346391609265000529936) (lf 8781560015069509140550) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 43432789811215) (lf 7379535382582227583000) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 119861130461395) (lf 115459526410322) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 693636809342795798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 48929945346069) (lf 8043600157037493141532) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 9150548944137946316878) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 882780298319118344) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 945840592062660634) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 7379517371482252951582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5235081287) (lf 1071945231396356108) (lf 5235081287) (lf 5235081287)) (node (lf 17114587351) (lf 1125976880844259340) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1044926380934758438) (lf 3482023) (lf 3482023))) (node (node (lf 475182) (lf 9298059825442386935848) (lf 475182) (lf 475182)) (node (lf 14027432133) (lf 1157562553523453978) (lf 14027432133) (lf 14027432133)) (node (lf 16175161517) (lf 9224254820455253835790) (lf 16175161517) (lf 16175161517)) (node (lf 7895981161854204739600) (lf 9224416983027188301898) (lf 7895981161854204739600) (lf 7895981161854204739600))))) (node (node (node (node (lf 1351821) (lf 9298113855443775946768) (lf 1351821) (lf 1351821)) (node (lf 105015105872015) (lf 9372026945722454507560) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1157555957258895398) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 6124994653782087483412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849072140) (lf 9298239960631389061144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 14564368533) (lf 7748263089678137262088) (lf 14564368533) (lf 14564368533)) (node (lf 8255135803) (lf 1044917583901769750) (lf 8255135803) (lf 8255135803))) (node (node (lf 49481915793435) (lf 8043699236229295472668) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 8560235080896750436360) (lf 138003676356763) (lf 138003676356763)) (node (lf 3490079) (lf 90167872733220) (lf 3490079) (lf 3490079))) (node (node (lf 12148088997) (lf 8043699237328807100446) (lf 12148088997) (lf 12148088997)) (node (lf 57729259970569) (lf 1125988427059118094) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 5682263785514463297550) (lf 1810641) (lf 1810641)) (node (lf 3408255) (lf 1071967769371164722) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11342585993) (lf 6862900447727854010392) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 9371765740242601426990) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 891820489163980868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 891794094777843732) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 9371657643955939688476) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341811) (lf 9150566947541339553850) (lf 4228341811) (lf 4228341811)) (node (lf 119311441649815) (lf 7231790284410349322248) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072797) (lf 1071939182606008342) (lf 2072797) (lf 2072797))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 909815644542287880) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9224011624975863758860) (lf 8389369933) (lf 8389369933)) (node (lf 3522881) (lf 945846089620799524) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 88520619114516) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 693632411296284686) (lf 15503777959) (lf 15503777959)) (node (lf 5829873768000938803216) (lf 9224263857341322543172) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 41784394874893) (lf 7895981166252251250712) (lf 41784394874893) (lf 41784394874893)) (node (lf 3959873587) (lf 9371873826633658515502) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1157562556476244038) (lf 14027432137) (lf 14027432137)) (node (lf 1666398940255895602) (lf 7748542319452104507412) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 47282624118807) (lf 7379481341585722294300) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094124061) (lf 9150566955237920948296) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 693629117324804104) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 84670314594330) (lf 1056893) (lf 1056893))) (node (node (lf 86441664234464075638292494) (lf 7527046288075924013086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46184589230149) (lf 1157515273583230988) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087583) (lf 8560027917512914272268) (lf 6376087583) (lf 6376087583)) (node (lf 3359067) (lf 7748515307749944885286) (lf 3359067) (lf 3359067))) (node (node (lf 128104984289447) (lf 9150404808059149271080) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 747686059164614682) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 882783596854001678) (lf 136904835670185) (lf 136904835670185)) (node (lf 7600770206279531741200) (lf 8781596043866528170054) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 42884040622095) (lf 7822320290746845429784) (lf 42884040622095) (lf 42884040622095)) (node (lf 30239992635415) (lf 8855337975369133785142) (lf 30239992635415) (lf 30239992635415)) (node (lf 14631485651) (lf 1157562557281550418) (lf 14631485651) (lf 14631485651)) (node (lf 7986667575) (lf 738672805616582678) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 7379535384781250838556) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9298239990318203011150) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 1044909887320375304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490065) (lf 1071941381629263898) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 9150404802561591132190) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 725160913396727822) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587295) (lf 8781532961585907662860) (lf 17114587295) (lf 17114587295)) (node (lf 3473779) (lf 1125991174495977510) (lf 3473779) (lf 3473779))) (node (node (lf 26941055082509) (lf 7896134297435675148328) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 891802896977936420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 8781541969884674048014) (lf 16980517069) (lf 16980517069)) (node (lf 8855220860888101011472) (lf 8781695129655400267858) (lf 8855220860888101011472) (lf 8855220860888101011472))))) (node (node (node (node (lf 1613989) (lf 5829873772398985314328) (lf 1613989) (lf 1613989)) (node (lf 1071953480082833550) (lf 9371765739143089799212) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717255) (lf 107762944606258) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 7748308132271480815636) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059469) (lf 6641539521041959993372) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 9224002615577585745928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144052860663447770) (lf 7305793441184017317910) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 102265185861787) (lf 8043708243428550230044) (lf 102265185861787) (lf 102265185861787)) (node (lf 516153) (lf 137449759055994) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 8781695088973470040072) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522857) (lf 8560172045895129923620) (lf 3522857) (lf 3522857))) (node (node (lf 30239724216359) (lf 7896161313535881281566) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1157515274120101908) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 7453151216593801478158) (lf 2105561) (lf 2105561)) (node (lf 3539327) (lf 1071972167417741362) (lf 3539327) (lf 3539327)))) (node (node (node (lf 92919001391241) (lf 8043492068447412797464) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 9150422825756193669166) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 107762945015876) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 1071938082557018132) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474325) (lf 7600815248872875294748) (lf 14295474325) (lf 14295474325)) (node (lf 8254873627) (lf 9372026955618059157562) (lf 8254873627) (lf 8254873627)) (node (lf 122609976533143) (lf 8559955857719852957704) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634616894) (lf 738675009203240986) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572230797) (lf 9372080982320913285148) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548449) (lf 1071945231127920648) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 666609718583787532) (lf 14832853197) (lf 14832853197)) (node (lf 3539273) (lf 1071946879187402788) (lf 3539273) (lf 3539273))) (node (node (lf 57727112241189) (lf 7600842277067709333544) (lf 57727112241189) (lf 57727112241189)) (node (lf 6040436811) (lf 747686058896179222) (lf 6040436811) (lf 6040436811)) (node (lf 66528037642281) (lf 8781343811501069385742) (lf 66528037642281) (lf 66528037642281)) (node (lf 7379400270195359711248) (lf 9224281871739832057924) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 112711552868493) (lf 7379508360984463310872) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 8855401021365870575662) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 1157555959674814538) (lf 14027399313) (lf 14027399313)) (node (lf 16913465556) (lf 8560235087493820203028) (lf 16913465556) (lf 16913465556))) (node (node (lf 100066162573463) (lf 8043564128240474112028) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107765) (lf 9372062992111659581512) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 7305649318299359805448) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 882790197279359002) (lf 2105597) (lf 2105597))) (node (node (lf 87421577519247) (lf 7379481342685233922078) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 1157532865769537548) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 747674511876603916) (lf 8523604047) (lf 8523604047)) (node (lf 3473761) (lf 7748524314949199642662) (lf 3473761) (lf 3473761))) (node (node (lf 6789194545579406164104) (lf 8043618178033072422952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 141297579343898) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621220008) (lf 1044913185855258638) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 6862945479326081286160) (lf 1071965570885075014) (lf 6862945479326081286160) (lf 6862945479326081286160)))) (node (node (node (lf 113260302041231) (lf 9298059816646293913624) (lf 113260302041231) (lf 113260302041231)) (node (lf 93696104730989123407757334) (lf 7822347328837284118582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 141302814392424) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 738672810179985430) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 119307280507017) (lf 8855274910680699322396) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 9371909876321398472788) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357961242) (lf 7453367386077380771848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 7231871364596804927524) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 7527109338470707314718) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 747686058359308302) (lf 117661570236615) (lf 117661570236615)) (node (lf 761945) (lf 891789699952721932) (lf 761945) (lf 761945)) (node (lf 3473785) (lf 1044942872669356082) (lf 3473785) (lf 3473785))) (node (node (lf 12684992677) (lf 9371873823335123632168) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534087) (lf 141298250989604) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554573144268) (lf 9224281842053018107918) (lf 138554573144268) (lf 138554573144268)) (node (lf 9371765723749927010320) (lf 9224444009022999085138) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 40133852274697) (lf 7379400274593406222360) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 9298122878036193493036) (lf 1450033) (lf 1450033)) (node (lf 131406606491847) (lf 127554154201138) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452495) (lf 7748326146669990330388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 7526983236581629083676) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9150485882748046737466) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 7453124191697502322696) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052309766652090) (lf 8781559988681230073878) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 119859250970779) (lf 8855392004271011168284) (lf 119859250970779) (lf 119859250970779)) (node (lf 499761) (lf 725160912994074632) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 1125974681821560840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 7748524313849688014884) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 8043744273325080887326) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 882794047583322132) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 5682272792713718054926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 6420151563962208682000) (lf 127551268519986) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 900812294652559497) (lf 6420223625954293252120) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686289) (lf 7822320302841473335342) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 945864784204152902) (lf 5436448785) (lf 5436448785)) (node (lf 16175145137) (lf 7748515297854340235284) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 9297915703657241051164) (lf 1237015) (lf 1237015)) (node (lf 104466222637210) (lf 9150512912042392404040) (lf 104466222637210) (lf 104466222637210)) (node (lf 999917878962077846) (lf 675614714251886600) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204578824383) (lf 7748380193164053757978) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302559) (lf 7379454321087469649950) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 1157562552315494408) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 693631311784656908) (lf 14832803997) (lf 14832803997)) (node (lf 3457359) (lf 891803990382493734) (lf 3457359) (lf 3457359))) (node (node (lf 57727112224777) (lf 9150368779262130241576) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 882794047717539862) (lf 119860593524939) (lf 119860593524939)) (node (lf 65977744687144) (lf 8781388847497343172622) (lf 65977744687144) (lf 65977744687144)) (node (lf 8043483056850111528976) (lf 1071964471373447236) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 112711552966797) (lf 8855256894083166552088) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 9150666020136072118318) (lf 12685058213) (lf 12685058213)) (node (lf 6107603027) (lf 1044950573076250706) (lf 6107603027) (lf 6107603027)) (node (lf 16913170612) (lf 1044916485330108436) (lf 16913170612) (lf 16913170612))) (node (node (lf 117659959279767) (lf 8043591149838238384156) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 7748380183268449107976) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 891797396534116378) (lf 3449251) (lf 3449251))) (node (node (lf 122606218043535) (lf 8855220868584682405918) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 945832896219463692) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 945832893065084940) (lf 14967070927) (lf 14967070927)) (node (lf 3375473) (lf 909818392113397798) (lf 3375473) (lf 3375473))) (node (node (lf 3959808045) (lf 7600959370658021179432) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 1044923634571608090) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 7748515294555805351950) (lf 16846282987) (lf 16846282987)) (node (lf 8855193839290336739344) (lf 945866980341727306) (lf 8855193839290336739344) (lf 8855193839290336739344)))) (node (node (node (lf 1187857) (lf 8855364980474223640600) (lf 1187857) (lf 1187857)) (node (lf 104465954168998) (lf 9371873831031705026614) (lf 104465954168998) (lf 104465954168998)) (node (lf 119311307530437) (lf 141303217045614) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 7453232285785140805654) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7969822190145161560200) (lf 7600959364060951412764) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 9150666042126304673878) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 7453376393276635529224) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375389) (lf 8560036937906308562980) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 9150422816960100646942) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1157532865903755278) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 8560235083095773691916) (lf 663585) (lf 663585)) (node (lf 3391869) (lf 909835981346619442) (lf 3391869) (lf 3391869))) (node (node (lf 1433647) (lf 9371900844932887904296) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 882796797234806822) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554572898476) (lf 9224317870850037137422) (lf 138554572898476) (lf 138554572898476)) (node (lf 7896107262643771342864) (lf 1126027458379694184) (lf 7896107262643771342864) (lf 7896107262643771342864)))))) (node (node (node (node (node (lf 1351817) (lf 7896125277042280857616) (lf 1351817) (lf 1351817)) (node (lf 7449468943) (lf 9150566937645734903848) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929432590) (lf 1044926383820439590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 9224443971639603740686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898505) (lf 8855401009271242670104) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655833) (lf 8043744286519220420662) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 5534653800828964536328) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523833435) (lf 891795194289471510) (lf 8523833435) (lf 8523833435))) (node (node (lf 50031738740763) (lf 9298059818845317169180) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 9372026973210245202010) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 8781559980984648679432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 945846087204618276) (lf 3522845) (lf 3522845))) (node (node (lf 3490021413) (lf 8043681222930297585694) (lf 3490021413) (lf 3490021413)) (node (lf 48933166964745) (lf 1044923633766301710) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 9224443970540092112908) (lf 2105567) (lf 2105567)) (node (lf 3539325) (lf 1126008766681628722) (lf 3539325) (lf 3539325)))) (node (node (node (lf 39585103085577) (lf 8855139800492854706200) (lf 39585103085577) (lf 39585103085577)) (node (lf 3288703017) (lf 7822239238048180518958) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 17247944754) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 8781397857995132813332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46182978224149) (lf 8855148809891132719132) (lf 46182978224149) (lf 46182978224149)) (node (lf 1531963) (lf 9371873833230728282170) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 9224011622776840503304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711438235534327868) (lf 945838393039405078) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 33537051025421) (lf 9371909845535072895004) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 88519813251080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 7748272099076415275020) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 8781559996377811468324) (lf 3440961) (lf 3440961))) (node (node (lf 126455515512999) (lf 9150566932148176764958) (lf 126455515512999) (lf 126455515512999)) (node (lf 7969930299079227113608) (lf 1044923634168954900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 8781325797102559870990) (lf 15638257831) (lf 15638257831)) (node (lf 7895891089861657165840) (lf 7748524331441874059332) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 42334217805837) (lf 8855193843688383250456) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 8855364992568851546158) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 108862456643654) (lf 14027448521) (lf 14027448521)) (node (lf 1007699) (lf 7453376399873705295892) (lf 1007699) (lf 1007699))) (node (node (lf 29688827412503) (lf 8043555121041219354652) (lf 29688827412503) (lf 29688827412503)) (node (lf 137451705688218) (lf 8855401035659521736776) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401625) (lf 7305604282303086018568) (lf 5973401625) (lf 5973401625)) (node (lf 1153061708313116862) (lf 945840589646479386) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 34636696838159) (lf 8855193846986918133790) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 1157507577001721868) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 738667308058443788) (lf 6376087639) (lf 6376087639)) (node (lf 3490133) (lf 91267384360998) (lf 3490133) (lf 3490133))) (node (node (lf 92919941079177) (lf 7822239234749645635624) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 141297311465494) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 8781397854696597929998) (lf 136905372803273) (lf 136905372803273)) (node (lf 6862900443329807499280) (lf 909835984299442246) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 9372026952319524274228) (lf 31339772796967) (lf 31339772796967)) (node (lf 119861130461395) (lf 141301337997394) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511223) (lf 7748326147769501958166) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31337759301641) (lf 8855256896282189807644) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 9298122896727891165262) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 891787497708077064) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 9224317877447106904090) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 7600878300367170224158) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5771952199) (lf 1071933685786066956) (lf 5771952199) (lf 5771952199)) (node (lf 14967038111) (lf 7305793435686459179020) (lf 14967038111) (lf 14967038111)) (node (lf 3506545) (lf 9224416963235979001894) (lf 3506545) (lf 3506545))) (node (node (lf 1417261) (lf 9371846801737359360040) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 747687708901818404) (lf 14027432077) (lf 14027432077)) (node (lf 16980467917) (lf 7453376396575170412558) (lf 16980467917) (lf 16980467917)) (node (lf 6715398548333900709904) (lf 1071967769908330570) (lf 6715398548333900709904) (lf 6715398548333900709904))))) (node (node (node (node (lf 1613965) (lf 9298122862643030704144) (lf 1613965) (lf 1613965)) (node (lf 131403384938639) (lf 9298275998224501112872) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 141298385207334) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 675621311321653268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429036952849072136) (lf 9372026936926361485336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 9150666024534118629430) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 8559919828922833928200) (lf 14832804037) (lf 14832804037)) (node (lf 139105067032763) (lf 1071939182068645910) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 49481915809819) (lf 9371864809538799108124) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325167) (lf 88520082333708) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 8781596009781667708936) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522847) (lf 1125990074983792676) (lf 3522847) (lf 3522847))) (node (node (lf 12148121765) (lf 7896134291938117009438) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485877768) (lf 725162013311025172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 6124985643284297842702) (lf 2105565) (lf 2105565)) (node (lf 3441023) (lf 111058593857586) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11342651529) (lf 7379409281792660979736) (lf 11342651529) (lf 11342651529)) (node (lf 7583703081) (lf 7600896323561772761134) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 909834887673495620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323012656) (lf 909808493555761172) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295441557) (lf 6715371533333206204444) (lf 14295441557) (lf 14295441557)) (node (lf 4228341787) (lf 9298140900131284402234) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631495) (lf 7305577260705321746440) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072765) (lf 9224443976037650251798) (lf 2072765) (lf 2072765))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 945844441561317384) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 666609714020384780) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 9224317882944665042980) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 9372026940224896368670) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1125988427461771284) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071984270166769830) (lf 7305604285601620901902) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 6198808649475800924176) (lf 7748542345840383574084) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 10537279629) (lf 8043555118842196099096) (lf 10537279629) (lf 10537279629)) (node (lf 31889461510195) (lf 7896161322331974303790) (lf 31889461510195) (lf 31889461510195)) (node (lf 16174948557) (lf 945866983227408458) (lf 16174948557) (lf 16174948557)) (node (lf 16980582613) (lf 8560199058696801173524) (lf 16980582613) (lf 16980582613))) (node (node (lf 100615985504407) (lf 7600842270470639566876) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107771) (lf 9298239987019668127816) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 9224065665972369047560) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 1125984577425653786) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798358) (lf 7600833264370896437278) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5100863557) (lf 747686058225090572) (lf 5100863557) (lf 5100863557)) (node (lf 6376054863) (lf 747674507313201164) (lf 6376054863) (lf 6376054863)) (node (lf 3375457) (lf 8560172046994641551398) (lf 3375457) (lf 3375457))) (node (node (lf 101716168335497) (lf 9297978760649094119464) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458444) (lf 84665751052314) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621465800) (lf 891790796242960398) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 7822131135164449013776) (lf 945864781318471750) (lf 7822131135164449013776) (lf 7822131135164449013776)))) (node (node (node (lf 42884040736783) (lf 7896107267041817853976) (lf 42884040736783) (lf 42884040736783)) (node (lf 65424633258023) (lf 9150485880549023481910) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1071984265468428392) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 7231862349700968775702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122774184073) (lf 7527109337371195686940) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 9372026966613175435342) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 1071931485487251464) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522833) (lf 9224443978236673507354) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 9297978755151535980574) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 725162012908371982) (lf 127008023060679) (lf 127008023060679)) (node (lf 778333) (lf 882782500697964556) (lf 778333) (lf 778333)) (node (lf 3408249) (lf 891820483057057842) (lf 3408249) (lf 3408249))) (node (node (lf 11068316686594672459788) (lf 8855364989270316662824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 909817295487451172) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 891790799464349710) (lf 16980517037) (lf 16980517037)) (node (lf 9297942718657935556624) (lf 1044950570190569554) (lf 9297942718657935556624) (lf 9297942718657935556624))))) (node (node (node (node (lf 882795696851353736) (lf 6346382606463792283672) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1071961176731410574) (lf 8043618180232095678508) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 108862456250418) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 8559964871516177481748) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850316) (lf 6715326497336932417564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9372080996614564446262) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 5460875831733246869512) (lf 1761367) (lf 1761367)) (node (lf 1144052860663447738) (lf 882787998256103446) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 119857371906203) (lf 8855364982673246896156) (lf 119857371906203) (lf 119857371906203)) (node (lf 516145) (lf 725156514947497992) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 1044909888260341768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 882795694837497892) (lf 3391789) (lf 3391789))) (node (node (lf 3087335463) (lf 8043735266125826129950) (lf 3087335463) (lf 3087335463)) (node (lf 128107132035271) (lf 747686058761961492) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777825) (lf 8559955861018387841038) (lf 1777825) (lf 1777825)) (node (lf 5756068777307456864272) (lf 115456640434226) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 110511187435657) (lf 8855148807692109463576) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 9297996778346138517550) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1126007669787672644) (lf 5436465169) (lf 5436465169)) (node (lf 16175194321) (lf 81371779710996) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665754) (lf 9372062984415078187066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999917878962176198) (lf 8781316786604770230280) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 115457138711704186097745982) (lf 747682203894595610) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8117414157133615939732) (lf 6420223629252828135454) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 1071931486762811400) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 5682272791614206427148) (lf 16980353243) (lf 16980353243)) (node (lf 3457357) (lf 9224443983734231646244) (lf 3457357) (lf 3457357))) (node (node (lf 57727112241161) (lf 7822203205952626606120) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1157516373765963798) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 9224065669270903930894) (lf 62129453998121) (lf 62129453998121)) (node (lf 7600761199080276983824) (lf 8781596042767016542276) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 11611119757) (lf 7379517368183718068248) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 9150548926545760272430) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 111061479899210) (lf 16174948497) (lf 16174948497)) (node (lf 16913465524) (lf 8781596016378737475604) (lf 16913465524) (lf 16913465524))) (node (node (lf 117658348617879) (lf 9297942725255005323292) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094009373) (lf 9371927886321861476428) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 7453223270889304653832) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 9224254827052323602458) (lf 2105593) (lf 2105593))) (node (node (lf 105014032031887) (lf 7600842271570151194654) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758963909) (lf 891801246301208588) (lf 13758963909) (lf 13758963909)) (node (lf 6375989279) (lf 882782497342373900) (lf 6375989279) (lf 6375989279)) (node (lf 3490145) (lf 8781541983078813581350) (lf 3490145) (lf 3490145))) (node (node (lf 8560118009301034123428) (lf 8855274917277769089064) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 882794047985975322) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958123) (lf 1071934784022134798) (lf 1958123) (lf 1958123)) (node (lf 7379454313390888255504) (lf 9224444002425929318470) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 113261375783055) (lf 9371846792941266337816) (lf 113261375783055) (lf 113261375783055)) (node (lf 101717107859607) (lf 7896134305132256542774) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 1126027460996972648) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712016089) (lf 9224110709665224228886) (lf 16712016089) (lf 16712016089))) (node (node (lf 7969714099905612644488) (lf 9150422815860589019164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341879) (lf 9298239993616737894484) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357895706) (lf 8560172030501967134728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 7305658340891777351716) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 7822257243650597011486) (lf 1319069) (lf 1319069)) (node (lf 126457663258823) (lf 88520215904270) (lf 126457663258823) (lf 126457663258823)) (node (lf 761937) (lf 7748542315054057996300) (lf 761937) (lf 761937)) (node (lf 3506553) (lf 1071964470836232242) (lf 3506553) (lf 3506553))) (node (node (lf 11611185293) (lf 7896161319033439420456) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556295) (lf 1125990077601628196) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573144236) (lf 8560235084195285319694) (lf 138554573144236) (lf 138554573144236)) (node (lf 8043618164838932889616) (lf 1126015363751788626) (lf 8043618164838932889616) (lf 8043618164838932889616))))) (node (node (node (node (lf 40134926016521) (lf 7526974227183351070744) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719405) (lf 9372026947921477763116) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 141302814277682) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 738671706104954900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 7600770212876601507868) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 8043699252721969889338) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 7748272096877392019464) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438235534573660) (lf 909809596020375574) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 725164211529007112) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 5460875833932270125068) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 8560181053094384680996) (lf 3424567) (lf 3424567))) (node (node (lf 127005338443943) (lf 8855401012569777553438) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 1157532866306408468) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925351) (lf 6124994650483552600078) (lf 1925351) (lf 1925351)) (node (lf 7379382255796850196496) (lf 1126027458379579442) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 1155085) (lf 6715371531134182948888) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 8855337970971087274030) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1044943976006484038) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 8560172037099036901396) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 30238650343447) (lf 9371702679952213475356) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705696443) (lf 9298086864632337252424) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 7748308125674411048968) (lf 1777753) (lf 1777753)) (node (lf 140204578693311) (lf 747682208457998362) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 17044242358287) (lf 7600815249972386922526) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 725157614727577612) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 7305604284502109274124) (lf 16980353229) (lf 16980353229)) (node (lf 3375445) (lf 909818389160411174) (lf 3375445) (lf 3375445))) (node (node (lf 89464347826477860678582280) (lf 9297942731852075089960) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128656686547147) (lf 891801246972297238) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905372803303) (lf 738668412133474318) (lf 136905372803303) (lf 136905372803303)) (node (lf 8855139796094808195088) (lf 9224444001326417690692) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 918828892453732493) (lf 9150404799263056248856) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058197) (lf 9298239972726016966702) (lf 12685058197) (lf 12685058197)) (node (lf 6107619411) (lf 1157552661676752978) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1071938083094380564) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 7379517370382741323804) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7896161339924160348238) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 8781397851398063046664) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 909811795043631130) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592719) (lf 6862999530218191224862) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 1157540562351046668) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1044912086343630860) (lf 17114587355) (lf 17114587355)) (node (lf 3408241) (lf 8560235097389424853030) (lf 3408241) (lf 3408241))) (node (node (lf 3892690988) (lf 7896107275837910876200) (lf 3892690988) (lf 3892690988)) (node (lf 14832738507) (lf 1071945232335880218) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 8560172033800502018062) (lf 16040943819) (lf 16040943819)) (node (lf 9297915697060171284496) (lf 9224317903835385970762) (lf 9297915697060171284496) (lf 9297915697060171284496)))) (node (node (node (lf 9346855575561) (lf 7896161310237346398232) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954168982) (lf 7896161326730020814902) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564368595) (lf 137447141720097) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 7748380190965030502422) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9298239994716249522262) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 7748524298456525225992) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 747687706016137252) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 9297996769550045495326) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 891801246435426318) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 8781596011980690964492) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 945864778902454322) (lf 3416479) (lf 3416479))) (node (node (lf 3288719375) (lf 8855401018067335692328) (lf 3288719375) (lf 3288719375)) (node (lf 61028197523471) (lf 891803996489564198) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8781695092272004923406) (lf 1957999) (lf 1957999)) (node (lf 8043681215233716191248) (lf 1126030756914577518) (lf 8043681215233716191248) (lf 8043681215233716191248)))))) (node (node (node (node (node (lf 1613961) (lf 9298086833846011674640) (lf 1613961) (lf 1613961)) (node (lf 61026049777679) (lf 9150666016837537234984) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 1157552658723962918) (lf 114912858300615) (lf 114912858300615)) (node (lf 61580100878382) (lf 1125977980356444174) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 26939175837705) (lf 9298122867041077215256) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 8855401025763917086774) (lf 8120639543) (lf 8120639543)) (node (lf 14295916693) (lf 630578717978099720) (lf 14295916693) (lf 14295916693)) (node (lf 8523833403) (lf 909809593067388950) (lf 8523833403) (lf 8523833403))) (node (node (lf 31887850700827) (lf 9371846795140289593372) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819292319) (lf 9298276037806919712880) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 909801899438981128) (lf 138003676356811) (lf 138003676356811)) (node (lf 3359007) (lf 1044925280483164196) (lf 3359007) (lf 3359007))) (node (node (lf 99517413531813) (lf 8855337962174994251806) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1071945231530573838) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 1125976880844816396) (lf 1826977) (lf 1826977)) (node (lf 3359103) (lf 945866977925742642) (lf 3359103) (lf 3359103)))) (node (node (node (lf 39585103151113) (lf 6198817661073102192664) (lf 39585103151113) (lf 39585103151113)) (node (lf 3288702993) (lf 7896026214343152943150) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 137449758998578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762365821102) (lf 747678909923115028) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46182978256917) (lf 9150296715071022415900) (lf 46182978256917) (lf 46182978256917)) (node (lf 4094124083) (lf 8043735281518988918842) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748167) (lf 5534689829625983565832) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 1044917584841736214) (lf 2072827) (lf 2072827))) (node (node (lf 51129237069837) (lf 8855419025868775440412) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 882794046778015752) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 8559928838321111941132) (lf 8389369941) (lf 8389369941)) (node (lf 3473729) (lf 909817292601770020) (lf 3473729) (lf 3473729))) (node (node (lf 126456052383911) (lf 9298140884738121613342) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560262142083443769480) (lf 1157552657516003348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 675618017350172686) (lf 16040911047) (lf 16040911047)) (node (lf 8043465042451602014224) (lf 8781541999571487998020) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 24191134990349) (lf 9297915701458217795608) (lf 24191134990349) (lf 24191134990349)) (node (lf 3691421747) (lf 9150512897748741242926) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 141300532691014) (lf 16174948559) (lf 16174948559)) (node (lf 1007667) (lf 7748524305053594992660) (lf 1007667) (lf 1007667))) (node (node (lf 47281013456919) (lf 9297933718055750565916) (lf 47281013456919) (lf 47281013456919)) (node (lf 4094124085) (lf 9150548940839411433544) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 7748326140072920563720) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 1044919782925025306) (lf 2105473) (lf 2105473))) (node (node (lf 52228882882575) (lf 9297915704756752678942) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 725164211797442572) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 7231862344203410636812) (lf 6376087631) (lf 6376087631)) (node (lf 3539285) (lf 1125991174495420454) (lf 3539285) (lf 3539285))) (node (node (lf 128104447402149) (lf 7896026211044618059816) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458688581) (lf 1157562553255018518) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 747675611388231694) (lf 136905372803241) (lf 136905372803241)) (node (lf 7379409277394614468624) (lf 9224281872839343685702) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 43433863667727) (lf 9371783742546483036184) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 9371783759039157452854) (lf 31339772698647) (lf 31339772698647)) (node (lf 14363033811) (lf 1126015363751493665) (lf 14363033811) (lf 14363033811)) (node (lf 66528440148023) (lf 693636813906198550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210772) (lf 9297978754052024352796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9371909873022863589454) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 909801896485994504) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440913) (lf 1044919783864991770) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843072142) (lf 7822239229252087496734) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5772001351) (lf 88520082243596) (lf 5772001351) (lf 5772001351)) (node (lf 17114587343) (lf 7453367388276404027404) (lf 17114587343) (lf 17114587343)) (node (lf 3539313) (lf 1071947978699030566) (lf 3539313) (lf 3539313))) (node (node (lf 4094009381) (lf 9371864816135868874792) (lf 4094009381) (lf 4094009381)) (node (lf 13758931085) (lf 90170758414372) (lf 13758931085) (lf 13758931085)) (node (lf 16980467885) (lf 7748524301755060109326) (lf 16980467885) (lf 16980467885)) (node (lf 7379481334988652527632) (lf 9224444004624952574026) (lf 7379481334988652527632) (lf 7379481334988652527632))))) (node (node (node (node (lf 1351829) (lf 9298239956233342550032) (lf 1351829) (lf 1351829)) (node (lf 855780697969049742) (lf 9372062974519473537064) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967695) (lf 1125991177113255974) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 7231799298206673846292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 82209907429036952849055752) (lf 6198817663272125448220) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 9298239977124063477814) (lf 8120639529) (lf 8120639529)) (node (lf 14832803989) (lf 8781280757807751200776) (lf 14832803989) (lf 14832803989)) (node (lf 140204578660539) (lf 82471291338774) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 7822347314543632957468) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 88520619204628) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 945830696458010632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 7305793448880598712356) (lf 3424553) (lf 3424553))) (node (node (lf 98967590600869) (lf 8043708244528061857822) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455614661) (lf 725164212334313492) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 666610813532012558) (lf 1810593) (lf 1810593)) (node (lf 3473791) (lf 1126010965704917042) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13490135177) (lf 7600770210677578252312) (lf 13490135177) (lf 13490135177)) (node (lf 7583703057) (lf 8043618181331607306286) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 945863684692525124) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 945837291111596052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136316053) (lf 6862945485923151052828) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840795) (lf 9371927876426256826426) (lf 3959840795) (lf 3959840795)) (node (lf 122609976631447) (lf 7453151213295266594824) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243729007) (lf 1125982378402955286) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85837127663781805736230924) (lf 9298239962830412316700) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 1157540562082611208) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 7305577262904345001996) (lf 8389369885) (lf 8389369885)) (node (lf 3424585) (lf 1044925281423130660) (lf 3424585) (lf 3424585))) (node (node (lf 31338833174565) (lf 6715398561528040243240) (lf 31338833174565) (lf 31338833174565)) (node (lf 5235114059) (lf 725164212468531222) (lf 5235114059) (lf 5235114059)) (node (lf 1908841) (lf 7748326143371455447054) (lf 1908841) (lf 1908841)) (node (lf 6420169578360718196752) (lf 8781560013969997512772) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 13758505101) (lf 7600842268271616311320) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 9298113871936450363438) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1044946175029739594) (lf 14027432081) (lf 14027432081)) (node (lf 16980582581) (lf 909808496508747796) (lf 16980582581) (lf 16980582581))) (node (node (lf 118208171548823) (lf 7822203199355556839452) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 9372026963314640552008) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 738665109035188232) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 7748515301152875118618) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798350) (lf 8043555122140730982430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5637734469) (lf 88520081686540) (lf 5637734469) (lf 5637734469)) (node (lf 8523604055) (lf 7305658327697637818380) (lf 8523604055) (lf 8523604055)) (node (lf 3408225) (lf 8781532975879558823974) (lf 3408225) (lf 3408225))) (node (node (lf 128105521160359) (lf 9371765736944066543656) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493409292) (lf 88521021210650) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621465768) (lf 909805195020877838) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 8043492064049366286352) (lf 8781695123058330501190) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 113811198828687) (lf 8043681219631762702360) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258007) (lf 9371846809433940754486) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 1157555961688080488) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259286072) (lf 7453223278585886048278) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119307280507029) (lf 7822257242551085383708) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341883) (lf 8855401042256591503444) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 74774709944328) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375385) (lf 1125984577426210842) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 9371765731446508404766) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 725164211931660302) (lf 127008023109831) (lf 127008023109831)) (node (lf 778329) (lf 9224254819355742208012) (lf 778329) (lf 778329)) (node (lf 3424633) (lf 909834881834975282) (lf 3424633) (lf 3424633))) (node (node (lf 11879686309) (lf 9150512894450206359592) (lf 11879686309) (lf 11879686309)) (node (lf 44535523139655) (lf 1044925284308811812) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174915757) (lf 8560199055398266290190) (lf 16174915757) (lf 16174915757)) (node (lf 7379508356586416799760) (lf 9224416987425234813010) (lf 7379508356586416799760) (lf 7379508356586416799760))))) (node (node (node (node (lf 1122313) (lf 6715317487938654404632) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 7600977387255553949740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 111061479538738) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 675621315885056020) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252833928) (lf 6862900449926877265948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 8043681238323460374586) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 5682236760618164142088) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144052860663316666) (lf 7453376400973216923670) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983952629915) (lf 7896161312436369653788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516129) (lf 1157502079175065608) (lf 516129) (lf 516129)) (node (lf 8191345281055680184474) (lf 1071931486024613896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457325) (lf 9224254832549881741348) (lf 3457325) (lf 3457325))) (node (node (lf 3624206375) (lf 8855392005370522796062) (lf 3624206375) (lf 3624206375)) (node (lf 114912455614601) (lf 1157516373631746068) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 8781316789903305113614) (lf 2105553) (lf 2105553)) (node (lf 5829855753602429288464) (lf 1126015363751493682) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 110512261177481) (lf 9297870665461944008728) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 909835987185123398) (lf 5436448841) (lf 5436448841)) (node (lf 16175194289) (lf 1125981278890770452) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670933) (lf 7895963154052764991516) (lf 14295670933) (lf 14295670933)) (node (lf 138001394393243) (lf 7822347338732888768584) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191327264458147414166) (lf 666607519560531976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711701987074490430) (lf 7231871359099246788634) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8117414157133615939724) (lf 6715371534432717832222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 88519813808136) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 675616913275142156) (lf 14832853149) (lf 14832853149)) (node (lf 3490125) (lf 1125990074984349732) (lf 3490125) (lf 3490125))) (node (node (lf 26940786647049) (lf 7895990182247599030312) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 88520752775190) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500509225) (lf 738668407570071566) (lf 66527500509225) (lf 66527500509225)) (node (lf 7822122127965194256400) (lf 945863681806843972) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 13758603405) (lf 7600878297068635340824) (lf 13758603405) (lf 13758603405)) (node (lf 31339638464533) (lf 9298122879135705120814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 141300801126474) (lf 1728595) (lf 1728595)) (node (lf 138555109834932) (lf 945837293527777300) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117659959230615) (lf 6862999529118679597084) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 747672308289945608) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 7748524308352129875994) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076303) (lf 7895990176750040891422) (lf 122606218076303) (lf 122606218076303)) (node (lf 14295834821) (lf 909815644810723340) (lf 14295834821) (lf 14295834821)) (node (lf 8523603999) (lf 891789696731332620) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 891803993603883046) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123400) (lf 9150422822457658785832) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849541) (lf 891801247240732698) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056427) (lf 78073244827662) (lf 2056427) (lf 2056427)) (node (lf 7600815242275805528080) (lf 1126008766682021958) (lf 7600815242275805528080) (lf 7600815242275805528080)))) (node (node (node (lf 927837191354318991) (lf 7822347312344609701912) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642742935) (lf 8855364996966898057270) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544200348022960848916) (lf 1157562558757945448) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712016057) (lf 747680004871340054) (lf 16712016057) (lf 16712016057))) (node (node (lf 7969822190145161576596) (lf 9297996768450533867548) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 9372026969911710318676) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439179) (lf 8781532959386884407304) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 7453232293481722200100) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 8043618172535514284062) (lf 1319065) (lf 1319065)) (node (lf 126458200129735) (lf 141296774037518) (lf 126458200129735) (lf 126458200129735)) (node (lf 729169) (lf 909804098462236684) (lf 729169) (lf 729169)) (node (lf 3539321) (lf 107760058925106) (lf 3539321) (lf 3539321))) (node (node (lf 12684992653) (lf 8855392010868080934952) (lf 12684992653) (lf 12684992653)) (node (lf 43435743043599) (lf 1157562554194542628) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957100478636) (lf 8781596013080202592270) (lf 131957100478636) (lf 131957100478636)) (node (lf 7600959357463881646096) (lf 1071984262582747240) (lf 7600959357463881646096) (lf 7600959357463881646096))))) (node (node (node (node (lf 40134926082057) (lf 7822122132363240767512) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719401) (lf 7379508373079091216430) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 130852689133618) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 7305649324896429572116) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801155093) (lf 7822131141761518780444) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 9371864826031473524794) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 8559928836122088685576) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534573628) (lf 9224281846451064619030) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056825) (lf 738678858701897736) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 5682236762817187397644) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 8781541981979301953572) (lf 3391803) (lf 3391803))) (node (node (lf 127005875314855) (lf 9298122870339612098590) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 891801246838079508) (lf 128107132035269) (lf 128107132035269)) (node (lf 1917158) (lf 675618012786769934) (lf 1917158) (lf 1917158)) (node (lf 7526956208386795044880) (lf 130849803452466) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 24740957921293) (lf 6862945483724127797272) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 9150485876150976970798) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1157552660871446598) (lf 5436416017) (lf 5436416017)) (node (lf 1007735) (lf 8781532965983954173972) (lf 1007735) (lf 1007735))) (node (node (lf 47830836387863) (lf 6862963500321660567580) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 7896161336625625464904) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 675614718815289352) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118554334) (lf 882790193923768346) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 52228882915351) (lf 7822176178857304195102) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 725160913262510092) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 7748326142271943819276) (lf 14832738461) (lf 14832738461)) (node (lf 3391829) (lf 945847186716246054) (lf 3391829) (lf 3391829))) (node (node (lf 89464347826477860678565896) (lf 9371729708147047514152) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128657491853515) (lf 909815645481811990) (lf 128657491853515) (lf 128657491853515)) (node (lf 136904835915977) (lf 9224110705267177717774) (lf 136904835915977) (lf 136904835915977)) (node (lf 9297861653864642740240) (lf 1126007667170394180) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 1171471) (lf 9297978751853001097240) (lf 1171471) (lf 1171471)) (node (lf 12148056213) (lf 9372062977818008420398) (lf 12148056213) (lf 12148056213)) (node (lf 49483795300435) (lf 1071972170840522834) (lf 49483795300435) (lf 49483795300435)) (node (lf 8121147479) (lf 1125981278891327508) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 7822239228152575868956) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 8855392031758801862734) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 747672312853348360) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 8560235090792355086362) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 7379508364282998194206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 1044923633632083980) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1071933684510507020) (lf 14967070879) (lf 14967070879)) (node (lf 3441009) (lf 8781596026274342125606) (lf 3441009) (lf 3441009))) (node (node (lf 376876) (lf 8043681228427855724584) (lf 376876) (lf 376876)) (node (lf 121509793849485) (lf 88521021767706) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 8781532962685419290638) (lf 16846250187) (lf 16846250187)) (node (lf 6420241635954756255760) (lf 8781695125257353756746) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 26939175854093) (lf 8855392002071987912728) (lf 26939175854093) (lf 26939175854093)) (node (lf 855785096552431766) (lf 8855392018564662329398) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510330785989) (lf 137449758998646) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 8781397859094644441110) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 7896107269240841109532) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9372026971011221946454) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 891787500929466376) (lf 138003542139035) (lf 138003542139035)) (node (lf 3440925) (lf 882795691481907236) (lf 3440925) (lf 3440925))) (node (node (lf 28590255439909) (lf 9371783745845017919518) (lf 28590255439909) (lf 28590255439909)) (node (lf 48933166964805) (lf 909815644944941070) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 945832895481266188) (lf 1827037) (lf 1827037)) (node (lf 3441021) (lf 1044943972181000242) (lf 3441021) (lf 3441021))) (node (node (lf 3154436111) (lf 9150548923247225389096) (lf 3154436111) (lf 3154436111)) (node (lf 61029271330831) (lf 1157533967026012198) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 1044913186795225102) (lf 69826572574799) (lf 69826572574799)) (lf 8855337954478412857360))))))
set_option maxRecDepth 524288 in
private def p27036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7e2c983410676002400080fa952b05b4080854b1527415409646f78eae1bda538c2230c6129be7ff8c0694cf0b640974773983a192462e475f8dae1b443af85b10ee51d7e36b86d10ebe2b3a530c33f067641724f3c7070e9927962be86e98de61dc43a846dd8dba1ba24e7c75b0e0f1e2438347158e2a1d02486c0eb0dfa04ba3f9c26f01511dce2db8a0a8ec31b5c369833f066a17ec803825f001207e23afc5b313c91c5e612901f18191c4e37086ec8e23165c1a0833f006e025a05ac6d50da22b6436b8ad70da60cd419785fb016a401c2f9859d0bae08e42e789e7057a16cc83d8a9e816b401c01e86d30dae17ec0fa86d10daa0cec19a85f30bae17643298711121a02d413046fd8dfa1df437847118da21b4c56d86c70b1a161419a832f02da14bc16c86a50f061b7c381812d01fa0b0428d8a9f02062b52314c6dd0ec110e604c900706760cd4130800b031a18a2169c33f067607b60ea800503ad06fe3708712815307b436886d515261b5c36985930b1a17cc0df80a9099213342688a8314de21841a98493015e1952054c711013210e436886d515261b5c54886d3152a1b1c2cb8341067e02a4474816d0a5e0b6438786a5063a0a3c148877b0f06273c43086d90dbe1d743818631025e10f4220803d14de1fcc01c809681531c4404c86d70da607b42f985f508721b4436a8a9315221b1c38b86730eda1dbc3ba86d90db61b7c3bd875f0dee02a4430816f01d6005c3b987f3015708bc220863081531b4c3688a950d8e02ac0548a8314c2149c16986a48e2f0a44145886101522982388c6d70da607b42f985f50da216341a083350e2223a402d81388e2310e436886d515261b5c54886d3152a1b1c2c98341067614bc16c86a50e1e1dec18e828f05221b644e788610eba03ec3188039087a29ba387c2d90a5e19cc352876d06931df43bd41bf837e05ec80d41bf8692026436886d715221c5c4e7822d0daa2a4c14784390d8e164c1a0833b0e2219cc2bb84d10c6221843af80fb0db6005c38781be8ee7165c1a0833f14e10d2636386d30da22a5436a8a930872115c38b89cf051e299c1a447118da21b5c548822d0daa2a4c14786d303da17cc2fa84390d8e165c1a0833f0ede1dcc36d86dd0ebe1c4431881bf0882005c3f98a7180a6025a533c4c90a4e19cc23a873f0ed90d2638b86d70da607b42f984390da22a0c1a48487174d0d263688a830daa0f0c36b85d306f60d4c1a44a13849e19521a4c349202e2e7238bc6d70da607b42fa81e50daa06ac32a824f030e05fc19f833b066a0cbc5f9906d0c7e2fd221cc1ed0da21b5454986d715221b4c2cb85930b5e16cc2d889cf14de17d42f9865308720d4c1d147158ee21dfa37cc6e10df110e636a86d3067e0cec2cf86550b56061c0ea41ed8daa1b4c19d833520ee406421c817b0bae167436886d715221b4c54a86c70b2e164c01e81f5142617ec533822905ae07b41f387150e2e1b6436e875d0f021a942ba86310b5e41ba21cd00720ee175c2ec859d0da21b5454986d715221b4c54a86c70b2e16341a08335027223a429782d90d4a1dec36c875d0ca6299c5c985fb14e2061c21c89cf045a16cc3185077a0f241da533c6d1065e0cd415e8a670daa2a4c36b8a9114de17342d8907b983a0ac463b50798daa1b4c12f8654a0ef00242ec86d70daa1b4c2cb858d067e0cd40fc85fb07d61244329507586a6194a314c6d70da6165c2c680130bea17ec2ec83ea8c4f18a42ce8626a0e7169c1bc507182a60452837c001075141b636986d10d261444806506b89620de2834c6d10ace166a463d069059a0b244635069917e0b5c47b506188964182833c17505be0bf41a1506588ce145a831c06500c620a2830c35307492d4e5a88b5306852e4e1a9853907d5170e2e1859e97232e4c5c88342a0bf20bc030884e93031c8c1924953930201940318952930326040308a38a0a7414c192505d830e076282dc6e10eb141660cd8278a0af1b6c3b750558afa1bf43be874e935f273c17c89ae8eab05d429f805b026d1cfe3be873e8e6f1b7c3aa857c8e3314ac0f683cf0e321d5c39b50538e421e1e3c48786a0a3138433d4bf78b56167a5a5c5d70bf12d265a58b49068508e611c82e1030e07e25facbf517ee0d0a827c17701f2164c1a1504d8b4a167a825c3f706c52e5e5ca8b97068541260b98177104d411e17e82baa08b176c8205043890611a207cc17701f1057e0b9830102bd41062d3859ea0770b6481d503f890e11a281ec5db0b3d1ade36486b6a0771b2c2978325025e1c8c81cc77d0df940de19287610ec61c9a242c48508d140d62be874b0f121d323a4c7890e91275e3ad87398f121ce24eac6d70daa275c4e885b113a940ce0ff81e2a06304ec086502b8dae1b54815502f827a0432816c4b101b52a3636b86d50b6a16dc546502b8b6a16dc57d410b823e042a53bc6050c0229da814c20103bd409e1038198a01b175c36986d1201a1a52812cc7b07ea311a811c38106c5408608f80a6a03f09ac5e2501d8906194a80dc6d50da60cec19a8655202e098280cc2610ca9405e36a86d3090e194a80ac66d14bd404e1fa83b2a0230fb41d9500f86760cbc13d500d865e0cd415d500b84e2065a804c11f0095401e36a86d30ca94016258846aa0070fd41b350018402078a7ffc20118dd) (q (ReplayFast.packedGroup 6 0x3da03fc033005a02ec36986d10dae2c2c16c852f0daa2c2436385930b1a16141a0833b065e132403f80fd02c626b40808b050a36145c33e84570d421dfc36d874108ea026404e80cc80ff1b4436a86d7161213243698b0b006600b405d82d90a5e05b45f985970b2616341a0833b0516223407b809902561bfc36d874108f20d141f58760806700b405d86d30da21b5c58582d90a5e1b54584859306820cec03f80fd0066005c05b8af7051622340a480f6851713240b68291013a0a1e07586fd025505260018032816f00cc03f86d70da20a1c582850f01fa1b4c58582d90a5e05b436385930b1a001c0a4849280671b5c368807f01fa00cc05b8af680671b4436a86d716120cfc1978335067600b405d904f111a0a44268859706822fcc04b88110da62c2c16c852f02da1b1c2c9809d006604ac36c86ff0de21db436d80eb0ce61d0400d85af08f22b3c1a283a8816f1b4436b833f065e0cd419d802d0176413c446859706822fcc04b881100fe0a1c582850f0a2602dc567801b1676191459740b78daa1b4c2c9858d06ae124c05b8654850f00b405d86d10dae164c2c28341065e0a1c2a3854b0a8a2bb44d68aff02ce105425d42878da61b4436b8b0b050e2acc341828a850f0a1c19a832f05790a3e19d832f04f90a2e03f80fd07561b4c36886d716160b6429786c709ea1d2c37187790d410a1e27286d30da20a1a066c0f7111901fe01680bb0dae1b4c368858506820cbc0b189ad00fe2c1408080cd17c60a1e2ef8692819b1b4c36886d716160cd4197867d0d062b5203fc02d01761b4c36886d716160b64297816d0d8e164c1a0833b00fe0334446814b81ee052604c80ed8256034638186df0f061a92066c6d10dae1b5458484d100fe1b4c58582d90a5e05b40428af7013a04ac37f8bd30db619243a0847480ff1b4436b832f0b0a00b405d834102c626b419a813f01fe2acc0668af701a2223404e807e81a31b5c36880cd15ee0cbc2c2802d01760d040b189ad01fe2acc09f859306760cd407b809900ff01fc33e82c0819b1b4436b802d01760d042c9833b010a223407b86d10dae0214056888c810b1b4436b832f0b0a00b405d834102c626b42c980bf15fe020623084b880ff1b4c36886d716160b64297816d17e61b5458486c70b2e0d0419f84c90d421dec3bf87830db21b6c36f86f10e9e1d04381857d08f2299c1e580b5076a2bb421a843110222b3c04b8711006a005c505888d051e03aa01cc461092500b636986d10dae2c2c16c852f0d8e00b436c877b0d4900ce36886d70ef61b4c58582d90a5e1b1c352402d8da61b4436b8b0b05b205b45f986d516121b1c2cb859306820cfc378876d00fe2994016888d09a20a4407480e7002e027404b8af71022006400d8a0b159e00cc0bd8187143a00fc01c8adb075100e6113834506a602d421d871880671b1c19f833b15b60762016c59306820cfc19d8335065e00b480c80f6805b1db45f986d10daa1b5c58486c70b2e0d0419f803915fe130c0168811012e41540768033006a282c2e9828f16c22e9c338811f203d00b636886d50dae2c2401c8aff09861d3c38486d3161614bc0b68bf30d8e0344189828f050e282c054802d019a03b44d685510afa05440428081162d03463b686d10dae01fc53286d5161200e457f84c301a21d3c39187090da62c2c16c852f02da2fcc3638335065e0c940a480ed0cde199c05480cd135a1544176857d15660aec07e901f0296021458b41498da21b5c363876d0daa2c24261859306820cec07d901d0ce500b61a0833b0b2600b407d40d18dae1b4419d8335063a08ac1138a0b143a061c13086d10daa1b5c58486c701da052433940398da21b5c03f8a650eda1c8c3698b0b05b205b45f986d516121b1c2cb8341067e033c06889ad01520a1c1798325007203b4057809715ee2044264822b044e19cc5058a1d029316bc53040398da21b5c03f8a650e1205b45f986d51612165c2c98341067e0cec07d803905162044019809520aa174c02f8ba716c2047c0a4428b97e61b5c368822b044e282c11c8a1c80731b5c3688035007220441158a0a80ff1c8c38486f10da61b4436b8b0b05b205b45f986d516121b1c2cb8341067e0a2c7ff888d200e15bc26184c9099a2bfc57b8acf20ba033c06889ad01520bcc192815100be0254408807f168941762c98341067602b407b407f8dae1b442c9833b062a08ac03f8a0b02a200e44d680cf01f12d1636886d70daa2c2480384cd159e130c57f856f0de23ffc446828b0e461c243698b0b05b205b45f986c7168a033c06889ad01520bcc19281510456020c5058039162d415601980350ebd407e3a787090da61b4436b8b0b0a5e05b45f986d516121b1c2cb8341067e199c05480cd135a15442be814b00be020404a8810a00f1b4436a86d716120a2c363876d0ce61bc47ff888d0b260d0419d900701f64076017802d0ebd401e19f833b066a0cbc80390198006413a803c5af0da21b5436b8b09067e0cec07690070ebe003c0ec50078b2e164c00883a89fff0a2c0b684d10136039a486c16f12192fd636a86d320391c9619280e90e4a1bce3b886f297e70cec19a800b001209848034b9d8e4a0c9256dc5af0ce52b660b780eb011e1b9e37987710dcd1d1636f874495af08146054ad585822aca38dc7890e35) (ReplayFast.packedGroup 6 0xb402f82150b26161425a859708560a3c054819f11f220441fe86eb188d02a62c2859d0b2e00b402f82650b5210ac2c984b5067e0cbc10a828f13761b4c1de85a509321b5456d80a8851f16a42d286d70daa1b445708ae715c60a3c63d8c6f0cca16cc53a819f13d5126661f83fd18dd125e5148c7a85a71b544dc42698dae1b544f74265805a017c36a86d10d8e165c2c98585067e0cec19784b504f60b4c2d6842b042e16bc53786eb188e30346128c6518f60ff45218a231496291c24b849904ca09a450286710cfa1dbc35987710f190b4e197833b04f6164c2c284b5005a017c2ce86d30da20cfc10787610e322a6434a82d314d61d7c0ff86eb145e0ac461242d3805a017c19f832f041e168419d827b0b26161425a8a7706820b4c4ec80a89533167436986d1066a0cbc15e82bb0a261a4a535cc4b14d6320a3afc75f181929de36b86d10dd6189c6238a6d87da0d9a51fcc3f18e6126c62e4a0f97fe0ff460549bb94da283c62149b9937228fc4dd85b1136128163228c8293bf28142d889de94df07fc56b475f97fe126c60140a98daa02a43af434183fe301a028c3410b2e0cfc028809494db0fe41fe8c3894d7126c6354a299886126c63040a98daa02a48158a28941f0fdc62947f394da31ea3afc0a9158e16cc4ee4717865e0cec13d85a30b4e0db425887170ebe272c3f949ff89de0eca4dcc6d70daa26e23afcc1118ee272c614826b178d0a3e36b86d1155e290a054c6d70ebd00b605485ab0b521694368859d0da6256c34986950dae1b542cb85930b0a0cd419782bb0a2604442888423096a283c4ec8a6b00f20a3c0ce89ff14de1dcc4e5802d0cda199457d85ff15c529be62b9025188e31945e28a53893a0d9a054c6d10b3a1b4c4ad86930d2a294c54c80a90b460cfc197821106760cd413d82bb022201e4169836b06de2a7c38b89cb14de1bac63940a98b3a1b4436986950d262a64552833f065e084436b85970b0a0cec19a827b0576144c2118a650e2e02a453b8ad51446409462b4aa5a0da23e254cc5a70b421b442ce86d30d261a542c9858506760cd4197827b0576044428889d905a612d43b989cb01b61c5e5768bb50e2e09bc5fc4a61805a2982529c59d12b641b4507cb830c922dda4f3c02d0dae1b544f3868113aa2ac42db8a9893cf1b5c36a86d313cd1d7e4fe902b158900b636a86d1005a1d7c50785b515a527fe36a8c4318de31ec63089cb0936294c33289ff20562b1a4dbc6d70daa26da51fc5b30b6a28fa4dcca5b137216dc51e4aa38a1e11aa3f9c7f318e52a7e0a980da94a71b54368802d160216cc50149b794aa26dc2d98a52951b128c1b34a3590221b5c3688aa30c022a92517c59d0dae1b4c3688a37146a19fc51783b50be529b63218c2094431b5c36a86d1145a28dc5198a31144219942ff8c7a94d70d042cb833f01aa01cc54f8029012d272e36b86d513962a3453585b314d92bb638b826d04e22ee24e5c6d70daa27244e585b113852b6e83a83a295ab165c2c9858506760cbc2118a65097609fc3754acf983a0ac451649ef93da27bc2d889da941f1b54368875f141d2ad635786089567128c1378a748dd71b5436886ea94731b5c36a8a47148a16c451c47f398de2f0460e86af0fe52abe573860115c11bae3758aaf0cca198c5134aaf8da21b5437580a90cce2962532c15300f1298619d832f04f600cc0544a298b6227fa4adc95b1906190c6144a1d892a0d9a4f3cb07141216dc56649d98b2e164c1d18007074d256e31f8647184924b61e183b091f331843208c7a8fd717fc3f5806312b522361c0834c90231814301802c8ef7018c032895887cf167436b86d307ce17ca3b0c59d0b2e161438c85a708491cce4a987f68e4704f403647198dae1b4419f832f0c4e188c2d4820e8e2305b404e828d01d51c3605982e502711c26367822d0b6a18c2381c55d0d891bb62b184b48dd728a480a8a548dd3112c299859a8c5f1b3c31746e382ee033c0b346e1844618b209cc17502711b7e16c86a28db715ac18786c48db313542b084450b351a862be89e702a1195e0b682d5007e04ba2c6c57d0dd2039a27ac4d901ed1336376872d0e6513263b284c38eae1baa250c22f0882022a21cc00b04c1034629780d114cd0f2e25880d4851716741bb40ed8a5e0b6407642878eae1c0a0a5c5a307510216042892d11f204144554085810a25fc0808aae819b033415982af18510526370870c819b2f8c1588bd2816f40dc31840b5805a1b543688ab50b662762042c10301fe26a203fc2b303c100ce6038c7304da3072016cbf30da21b5c0168931066a16341a081390daa1b4c05880b30cad00b65f986d10dae165c1a0833f06760cd4197802d017601fc04b904f1022223401980b500822c5c06f8761168100ce2cb8bf3006616341f586d10daa1b5c584833f065e0cd419d802d017601fc827888d052213441a0809710221b4c58582d90a5e05b436385930b0a2fd4352877b0db21d3c3b6866f09722bfc24f84a116ba2cbc044857c80ff1b4c36886d716160b6429786d51612005c03f8af7010a02dc44684d1052210e40b68286816f021401680bb0da61b4436b8b0b05b214bc0b686c70b260d0419d814a810b00cc01680bb0dae1b442c9858d0b0a0d0419d832f01fa058c4d68101160a145c042888d202e))) (q (q (ReplayFast.packedGroup 6 0x102c1ca8374936707ec0cc48f9820a01b2408c39507321e242358469095a12042cd472786f61c9a3f9c4e5092a11aa3f5c45109b60e8a3c4c4f90a06166a3bec48308cd1dce2d281cf04ea069a3b8c1cb03491dbe08a81750266166a3b5c38f06e91da62d1839306e91d8e0d881808ec308140ef47578b461d5a3afc3ed027601e23acc1ff03311d5e1c983768eab07fc0ef4753870e0d923a8c1ab034d1d3e1c58cc48e9b0fdc1d740c981be03223a5c15300e105560d481a502aa0a5413e4541856e0ae41a142e78a820b9c09c4741854a07820e0c1c103491c9e39383748e7711bc1a8473583560602398c1bb03011cbe1118b9c8e5b08340d2472b83521ca60fd81de8e4f0fb41d7472187ee0d9a38fc62d0e3b18a435f47198c0a1faa068c16d01a11c3e365870e8db7148c54a46d18da21b6a076c16d01d91c5e831905e8e2305b481d470d89961c42370c6cf0dc11b7e36586de8e171b3c538470982da299a339c6cd0ce504b60b6812c825705b4095412982da04a2097c16d025d1ace36486b28d6b1b2435a466f8d9a19ba34fc6cb0d3d023e0b8808e811705c404546318d9e18c2075c16f01d5039e0b780e681d305bc07446a58d961a9234ec6cb0d391a8e36586a28c5b1b3c31647058e5a1c12381c7570e611bae3ab870a8dc71d8c39d46d78ec61cd236ac7710e811b4e3b8872e8d8f1dc438e46c18efa1b02362c77d0e3d1b0e3c4874a8c971dac32546c18ed2192a2bec7590af91afe3a9857c8cf71d442be463d8e9e15f22dbc74d0af90c9639483248b2f1c9c192414d82d605320a7c16b029d02360b8808c82a305ac0a84593887a1c2202ac0550e191616368870289eb1b5482844a182ee13d224cc171094102ae36780aa892f136c830442d88962e4a04bc179012d04d60ba8134812b05e404a413782ea04da0b3c17302cd058e0b98162884f1b5c31e40fb82ee03ea07ac17701e903de0bb80f687cf1b4436243418daa19ea0b0c17302c105960b98164867f1b44361433b8da21b0219ac6d10d7d0cbe172875485a70c942be905b0e550a3e390832484d30c94396872a84cb054c03942198b4e107c1bc421382a6046a066c0b5019a3e8c3248ff4819b19143238f94816b1904321863f1f2d02a62168583084d0146109832b043100ce236834e805b00b42ce86d70da600cc0c485f48067406c054402d805a017c2cb8585067e0cd419780330b4a16a42d5842b042a02d415e80510b6e0b4c24c8acf18ed014601985a90b4a00b402880330b5616142cb802d00be16a421580a90b3a033432f85b7137609a2066c335065e02d415e80330b5616142cb802d00be16a421580cd146a1fca028c20518dd00ce054802d00be0cfc19d832f041e014405a80330b4e168c38b8a6f04c902d6054859d20d900ce016803314de16142cb805f08560cfc197820f0152167436986d106760cd415e80b50cbe26ec5258a49145a1a0424b8c82816b0cd419782bd005a00cc53785850b2e017c215833f041e1b5c36a86d1019a28b45188a33146e126405a85ff0cca1b1a019c02d0b42301c1a08033033102d60168a6f0332283a028c33f065e00b402f820f0152167419d833500a202d453782d3051e0dac13d8c2520da0af438c8c82851f0cfc197802d00be083c02880b514de0b4c2d78592816b0cfc197802d00be083c36b86d10c4e1d846068c2515320f9c0ff8c83056228ba028c33f065e00b402f820f067609ec02885a714de0b4c1b686ea80a30cbc19d827b0b5e0cfc016805f041e02a42ce85850b5a1d8454c83e7016a0334551850f077e046c08c89d90dc6014453082d313960a3c01d875f0cca2ffc59183870edd02d6016805f0b5e16b43b083e715320cbc19d827b067e083c36a80b513b20b4c4e589d50ebe19944f385b515351dbe36a86d315a219fc565475f83fe30422dbc5ab0b4a2762134c6d704d21d7c2db85b315711d7e36b86d515d216d455d46c78b4231ea338c1b5032d164e05485970b2619c224bc27b092d19c65fa83a28cbf143c1e0449794461b543688a4b0cca291a1f3c0a90b3a1b4c368850d0d250a3e36b86d50da6272c0c9826d0cca283450389df0cfe30a2054c02d00be0cfc19780a90b4e16ac10b83e7092a29bc14781ab092e1bac0ca8c0c892f02a42d5900e851f00b405485ab0b4e29bc02f832f067e085c2d1859d06760a3c338865f18e61b1c1fc8c570782125c641827b1532309438cc2b114411b1e36b86d51366291c2d98a448cbf19c4147802d015216ac2d38a6f07ce017c197833f042e1b5436886c70e32197c52f47198dae1b5433185ff14b51b1e36a86d11496198c5234671805a02a42d585a714de0f9c24a805f065e0cfc10b85a306d60b4c6038c730dd6098c0cc43e7815216ac19f85a3067607b41f344978a2640321f3c02d015216ac2d38a6f00be0cbc19f82170b46125c1b683e6892f00b402f85ab065e0cfc2d382170b460cec4db826584ca31ca1f3c2d30ee50a3e05485a711f1099613d86ea815300b402f85930b0a0cfc19782650b4a16a425a8215015228fc24b8205051e0ff462386eb033e2764169428f805a09942d480a9092e08142d28a3f067e0cbc02f82150b0a165c215859d0dae1b543698593066a29145238a390b660e8c1d389b3038a17d41f381f881530cfc13285a9065e) (ReplayFast.packedGroup 6 0x1a344398709050e1e0c5d8412982ee05d440d88410012074c305814f0a5204a20a7c34f173504a60e9817702ea206c09487010dba1bfc36a86fb0e0e214c22b884100122e3c0b9882d08ea15bc2bb8be9029e0c540454be982e605d408a850f174213940bb882d00c60eca429c17502e6210400481d3171e044c08a81771036182c2ca85870b1e124c435852902520a1c3c18bb110a614525d8c67d0d1a1b7c439485383a605d44208009174605cc5c781150a2619145d641d39082182c0e9885292bf0954592485380160024000895f02ee05d440d885301420d3a5a4c333065a0af2429c339066605dc4294a1f82f205d41a68185078627060f2805c92bf2c9c5f4895f13822eec01381ab036206ec5fd8c310b4a069c13180c9092a0ddc61584a3186527060bb817510360ce40b9833301aa00e443580a110a70984429495f82ee05cc416817510360454437810117a9074e30581d311b3304c3218c3283a71fbc420800b001200040e9801912be0ce40ba833313822c92465c1e50309074e4af833902e605d4199833d02ee1fbc44c88b103a6232c0cd80d311ba02f4130817511b209545db48cb82ea05cc44c895f067205e41998071119601845ba89c184c2095446c495f867205e40b98175067a05dc58f80df00322ec4069895f113222c40e9819b00e231dc465495f82ee05cc58f80df1762034c00c833902f20cf404d8b491382257c0e9819b00e2287c63bc06116e12d2619c833304c121d61a7809f030521065a7864316cd1fbe04e834e807316542c780388c170ce40bc817302ea0cf40bb8013000e00340088b3f162a182c3d988991036037c00c8b431162034c0e9819b00e221d4465460b800e003458a832d067a0ce4199801316921fbc0d581b10c162d323f7c007001a2c540088b3f00260ce40bc817306660cf40bb884101be026c5a180d304c21fbc4af89c103a6066c0388a1f10eb018459e4841801a00440098c7a8c170034196833d06720ccc0098b490022161c0bb884103762d7c2d285d1034a31dc5b3859f0c162d8c1f385d710ea1abc5b44c7b967e0cb419e833906662d240bb8261169e09544294c77967e0ce40bc83330136006413087ee90832cfc19c833302ee210404d8261138131ce1c58381165131be14b81a698d70e741ba4bbf980209c45df4c6587fa408a630c22f088218ba62ec29109a203a4373c6e70119315e03082f702a1314e148866e82bf057c1808165095e157c2354c4b89b6134c1bb4c478afe162c21441f383e607bc1624b01882a0ef2312c3790c4a189c2ed8b008e5b16a43964c438b4a174261fc5dd08320ef261cc2770351307660e8c2998520fe41fe8f7a98533e2c1fb8f80984b0c3c2b581649843062c0d24c1d9baa37341fa8dce98231574347833a977315645dc4c0d87920d42605c53f0271301e1c5834c980701f40124bff8b5208340d44bf99efe0e0c7b94bf5838e16940d34bf3888610a25f1c383069907360e681a297a716ac0d44bc781be009a5e2c50d08d52f060e881a4977313543744bb587f20eca5d3c53307d52e561eb839106852e4e5e5811f17292e0e1bd803a96f70af40894b778b2a163c0038003092502a65bb8447084e108c05482430ad201c25bbc4470c2e08dc2134b618b560dd25aec59d0bf217d42268426968b15940b04b4189a62cee2b08342965f0d940138197092a037413180d696470c042af811102c5199e1b28667032d2c5e13581969613135c1a0408189a60202583c5db14710a06175828113012c16297834920721a8c159812c9603158c184833a94df0f645374aff89c60a8c07d4afb8486025a07bc4e301ed2bb6001800102711bf637e80e695d314341df4ae38b4218cc3124a338a6614e423445f78c6617da016c02d14652046016881093b300b44ec476f805a1dba4eac02d13a91e2601687888a8300b42a046e9805a1ba236cc02d0db1166e0169066868700b42cd42c5805a0d0a161c2c3064e0b12570c3c307da0ef2495c92b134d23de08088f695b710541e04ad785f61ad256ac55705f60b4a44ac8a1017a208240bc895017e205a54ec90b131603fc54e494f8a2204524a4c891129e040c4a44ad38566078a568c937138e02fc41e4acf928227ac03187d892572ab407f892a95970744108497f8cfe25fa563c3db07792aee24a8364956319743594a9382da0b540228a92955f06cc0ca4aa588520dd254dc5d50b3d2a663c7862c952b09f40d34a778366065a4adc207032900b64ad85d7005a167a4b4c3490c79216e42d80bf12d11e3e314878e94eb175c2cf4a718bb20f841de46238baa188a537c5d9077929ae3c186a48d7f0a641a0467b82e21afc33d86dd0de6023418e80ea94cf14c428d4a6196f22dec2cd4a5f8a2211a252dc07900e608d611a8096948f0fd41d74a4586922602521c4e508d128fe032808c947316842cf4a378a2211aa51ac16300f128ce1708231068528c62d38374945f2d745ac8342945b13941d84a29896a0352502c5a5140928866e58383193113ce81a84f2941f04ec0654a0d87063322503c44706e928160e381a493df414c35a49e78b460dd24ecc4b120d60ddc22289d893bf0d44236846893b30ddc23583990f111c9e393834c93ab11a423384a70f11272e205876a93770c1410a49b98d321a541848584936f)) (q (ReplayFast.packedGroup 6 0x274e29786a48ce71b343878673155a1ddc2f68269044e2852168c313201a049409081790fea05dc432817312ee05a40ba8b8d201e021436482d1155208bc09f82690ae6132c3c28aa70d4a193455642d182e605d41898b8d201e413c0424125824205e43fa817710ca05cc4bb831302d205d418f8291051224a4531901b010a155c327865112562a9c29784cb013a1a940688783007e010439b8a15153a11042f78aa882430c4c18c831b05aa0494168812105b228545318aad0bda2aa44e981790fea11040bb886515b2132c2688aa70ca224a24e9ca150bce298c0bc87f502ee219419c833d002e006400d89d3152e061e0c385c303b1414e352843b12d102de1178441016d2aae0ba81790f7623c41898227045e23142f6892691af148434e488f8bd619fa38ec4410e3a02aa044c17302ea0c4c5c6888f1126040480780850a921b240bc87c50a46320c0b481770c9a193c05c897512ba132c04e82890111224e189888f19062e340bc817302d205d40bb87b1112e403c2a580850d92224c326864f017223bc46b851d09960a2404f8089975a13bc2768ba108ea176480f87470e7e2cfc37c863d011203aa449c17302ea225c17d854b02f21ec46418595067205dc47b867f0a421a743bc87810f0e18a435a85fd068216bc05588f30b8e171455588ae911f2e341898595067205e40b9817502ee040c08287ab1026403c04286890a920bbc44988a9059a1a7c3bc87810f0e18a435a85fd068216bc05588a50b8e1714555888e912705cc0bb81751026193432780b9113e224c4d1c09f1759249e0b98175124e03fc4d147fd82e605d41898587065a0cec042859506720d04419817902ee18cc2e385c5007641443578019003e1ff2828c17302ea22e407f8942a09f165419c834102f21fd40bb88650c66171c2e289d3155700ec00c86af96722cdc3578b3292530c4c4948aaa92570c4c0b98175125524a60b9817512511a6e2eb869b0b0e0cb453a85a907cd0c4e5c6817302ea045c189503b8baa28e25a8c41916a140de19e832d041e16a410a50358b320cf41968611084e1694108502b845e18b238fc22f08821c7a812c5d9203f0f841df500f8b0e0cb419d49a9874a03924bfc3f9075d1a0e4bf86830d0226a24bfc97f12ed31ee39b877515af197462944998df21c4c80741438aae2b5a09fc13f088208bc16983250246049c26186f7093204f4073413f845e050c0a0813f064a130c37b8c7aa01b05cc4bb817505f6403280ac6f70986133c80a501d82e60a243288960a02f05cc3c2864d202d403680d808486230a341158019064a0c44261900c8d6305cc0ba80ff203602140bc87cf08820b2c2ca833902d2193c1a08c77134e1a5c2d78c7f0d461e043c186290e6e1ac4630501b8b2a161c19c832d17d20d0280cc33d065a084280bc6a3134d405600d843f201f03ac806c11f011d401e2ef859e86230064115831101d53ffe2fe83e69993194448c4cc582f205cc3e2822f12f123d60b9817512f6040447a48f782e605d447b4c8382e605d40bb8819020220aa63dc499023e039a4d2c2690eee19ba494c92901fe269263bc0ff0a5e269a419c17302ea05dc41980ff104525f60b981750d121a04495467f82e605d433f88f791ee25f2050c0a106a11876186861d07cd0a760f48180815f0a740578c1389be03ea29bc2050c0d04de29b813697d30cec58383e680b7016c6054bd58476025a246c489091a0d0a5ddd073177228c25d8c377088a0de25cdc2e104c12e461df844307812e362eb86a70d31111e3078447084d052e2c0858306f2052c1b94b41888628cc2358b4108d12d462ee83c0961f29bc2ad83be9517168c1c985d0950f071c2e84a618c92305a50fc641186527063248bce933b192460a486f867205cc196817704f6034a431c64516d1214e2c785990b0e1654530803d00020ea458c838b01c9206e0b98177150e267405e88848e1305cc0bb8a8b134202f444447018c822e2237ec17902e601ca37dc59502f216640bb803b000e0e8a305c17902e60f2e20a807286272f8431f8bde83a72f5c1c18b1c836f0e0c072414f82e605dc1e5412f82f205cc038412986720ccc19e832d145e11bc5a840e582f205cc0ba81770c16210400481290f661e743e380e5013a1fe40978039022a1ff408087ef17a904be0bc81730f8e05dc3ce81750f6603543fd80bf0fde2eea072c179025205dc3ce81750f66210400080090016182c19c8333067a0cb458d8b0f17362e440e986fb007203943fc8529099604bc0bc81770f3a05d43d98169029e287c14681b705a2039c188c6f3173904be18883130dfa04ba37dc17902e61f1c0ba87b3022a1ff40808b8e81cb0ce4420800906660cb419e800b1722000458d81290c162e6c37d81b1172e06ac0dd8ba50b4a06940fd81b702f205cc3e381770f3a03940e98b0f02ea1ecc0b480390ff214a450f82d102fa04bc143832505da07720e9c17902e61f1c0bb879d01aa1fec05f8b8c82532104004800103a62c6c094801906660ce4005833d065a2e44305814f17351bee1998339067a0cb45c8814f82f205d41a683c313820602094c8410012182c0e9817502ee206c0a7852903a604a40bb8173105a05d440d810101fe218c43786fb02ee05d440d8173105a04a407e80ff10c60ccc19682c08df7) (ReplayFast.packedGroup 6 0x5d449c8019171a403c044808511ee19fc16c86a516721dfc379870d12ea19444ae809b175a40fc5bb4121888210fc4bc85c512e103fe0418313112605cc0ba88f5020a229a041c3130b2a0ce40bc817501fe23c43dd8121045608bc45c8927010624a42e38340810703fc090831302ea23c40bc87bb045e249c041822b11720884469831d02e6228c0bb882306720cb4268812301d202ec05e905911c5048e07f8121155624ac0ba81790f76089c462831311e208bc49385ef121614ac18d86f1069204943514087827a05044f280e8810705d40bc87bb045622e411088d3044e23140bb88230672166419e80170036021c04189010b9207640eb842703ea083459e412182e605d407f88a302ee208c0bc87bb11e20c4c19c833d024604fc09e812706320b2416388c511b6179c327892909a2048407480170032006c45c8187120104860ba80ff024604fc02f8173114605e43dd806111a6018c48982cb11e2049c16388db0c9e24a418982c9118a17b449380850552050409082ed0dde1bd43c38629042e18c42d99050824f05cc0ba831301fe048c09f805f114605e43dd806111a6018c48982cb010a1b2409e88f105da05dc4118169051e0c444948127173a1bcc07484cb0c9a2462188c4d105221c92165c33d065a188410a428f855205d407f8173114605e43dd813f00c2234c189814100be048c47882ed02ee208c2c38169003222e416589290d9a0a441478b9d0f0e415c18885d7042e021430e859e842f05d419e832d0d661ad433285fd11c6066c10b42a982ea03fc0b98313055223c209fc17501fe23c41898173027e0aa633e900f0d0e021209fc17501fe23c418982a902ee05d407f8823024605e43dd813f003222e400d8901059624a414886cd11e205cc451801705da165419c81690b320cf45ce90570622175c2e183a717ee075a188c17702ea03fc41182cb125213440b98313201e314c32e8084859705dc0ba80ff10462e34327864d11b6246405c89a2827f048c090817501fe23c40b988a305da05e43dd8169011a130c09f8929024e193c5c688db16260b1c192413f82ea05e407f87bb024205cc451817710460ce41968c5d017602f413e88e2824f05dc0ba80ff10460a2432788da824704840ba80ff062605cc0bc87bb1256048c2958527153a246409281270d2e0b2c188813f01190c460bb8175104605e43dd801b12020d34168c353186904fe092817501fe23c449582cd027e1b92165c17302ea03fc45181790f760cf4196805f00c2234c10a80ff02ea05cc45181790f76018c489806111a60c4c0938085024a048447885fd0c2e050c54c8926827f0d2434f412782ea05cc07f88a302f21eec2c3832d024e244c09f806111a6188480c869b067d04fe07f8175024e244c49581230a4e24640b983130a562a742b688f1059a1b2c09088a305da05dc41181790f7605a480d89290522165c19286dd0dd602340a88017003602fc480891f06d2125a093c17501fe24ac0918527123205cc189852b153a15b447882cd0d96048445182ed02ee208c0bc87bb02d2018c80d89290522165c36e86e3011a022c00b801b007a2404216849707560d7420041239256048c092c67d0b0e0cb40b98175062624ac07f88f10d020cec042412382ea03fc47882cd0d9604840b988a305da05dc411831302d21a8c3c1878504d20a44144892911b6406c04285570e6e132c664412182ea03fc478817311460bb40bb882302f21eec1898169067a15e42ba843b088210d454e8927122617bc2f085eb1256231c09086a30f0a09a41468291117224a42e38a6282430c4c2c3817302ea0cb433e8681010a184c19f40ff8626048409280ff055a048a07fc17902e60c4c09080ff0f9e05d436786cb124e269c2f585ed131601740208b0c824b05e40b98313024203fc3e7822f124e05d411389490bc608844ac90350b3d048e0b98313024203fc165883302d205d40918573099613444ca8929203640740428269202e19344be412382e60c4c09080ff106605d40918291051224a44b0901b010a193c34b897d0ffa1ac4493412382f205cc189812101fe1f3c16588330b2a05a40ba85990b2e09a44c083250dae18a43c290390dee40544c281250622049c09f82d318ee14b40918529153a03ac4ca85eb002e0d4c49383a90b5e02da09fc313024203fc0b98943130a05e43e782cb0b320cf42b6813f0c5a249c2e4842705a224ac35186830c2618543bd898e85a305e40b98313024203fc3e7883302ea17b42f58949131600fc32b87ef079d04fe02f81730626048407f858702ea166419685fd07fe263c215836906d6266c2a7808514ea0cfa093c16902420b2c4c0812504d21e142cb86290dba05e40b9831301fe1f3c2c38175065a049c045856d007e01044a48a9d0be217bc49589270d4640ac33e86830bfa0cfa092c17902e60c4c09080ff0f9e0b2c0ba843b08822a7449385eb0bde24ac4a4803f16090486189817902e605a40ba8599067a05dc4bb88650fea048409282d112521b342688b8d201e021417d813f155219cc2d784270baa28545508a63888e167a50ac169062605cc4bb81790fea05dc43282d112521b342688125024205d45c6900f010a0bec09f8aa90aae10d40318127044e28542f6892b0a5e1cdc53541278b2e0b4c36e81270115)))) (q (q (ReplayFast.packedGroup 6 0x378232bcdd30c8637fa327c6471c0118b63238de28c4b1874310c6430c8e381a30ecdd90c7e375a30bcdd10c2b190c6fc46138c8e37ea2f6c6471b7d179e32086491bad178632286491bb117261c183628b8f13ac1d945c388de049a2dbc6411e410c2e18581628b630e041a74597893a0d922bec49b06cd15e626984928aeb0fa41a145738ab6299a2a5c4b106ed15260d981b1193d0da61b48343080e0ef22a3c41106d10c560b583148a5b161434a41cb86560cdc0e58a94826b043c09a43d585fa0b121b4c3d506d114ae1c18364826b0b7c09a452387822e4459d45218abe0582274cd9f055e366a168c40b0c6a0b421ccc4a70732085a273c1f703e20b12268c41307822eec1de449984022aba24bc39909560dda21dc5310a720efa216c38106c91006254846687ff143415683df96820f021e7c39d06ed0e8e27583b086d70f0c1a8436987be0d0a19fc51901050c765dc83c086370f0c18cc37b06990c563648ad486271b3c38e40b782e202da188c1710e3d0bbe2968a9285db168c4ec42e5801a214a168c5a70c490a06163828084470e3c5ca40d185b20342092c5a10249040e11781028113088c044408585ba0212166c3d9161d03b636580ec8597110481542c98baa2b8a040c55901010ab62ef8ae88553169c4db42918a5e1b7a02dc2e500b50a3e2d583788443168c63542178b560dda0cec45515f503de15180f6830f0c0c60840558a7601520a0c381027f199c2dd412787160d3a092c6330b9d048612d818e8207110404584c9205503fe2518364813708c410740898c0618ba043cde91bfa0fd46f740858d220af2041c17302ea0c4c07f80850106021c0828103013602242a3889d024229d480741218b0e0cb4080c61b07cd026e33e900e81130c4c04382ad02e605d418980ff010a02240418087020605dc082881309a205e43d586cd0b0e0cb40808767024225241648227013615d4290851f1152226c2f588a51ffe18b204dc78502e605a40ba857d0d46026c454412182ea05e40b987ab02d204842be843b0882226c2f788a4824305cc0ba8124820302241898083010e040c0b9817702ea0414409829102f21eac36681690242252408081258a42147c45485f111350406189817502e6020c043810502d20224366810302f21eac0bb8813052204844a480ff010a13442c3832d020222a42f688a51ffe1c7a090c2c9044e09a2080c0890626020c043810302e605dc0ba810510260a4426881790f561b340b482cd0d4609a43c1822f044e1cdc4528949087617bc44d40ff81120c4c0418087020605cc0bb8175020a204c14884d102f21eac36681690d12152417780ff1152148416686a30f061e1439b826908761104113889b114a17bc4a440ff810e0bbc04185490d120224189810302e605dc0ba810510260a440bc87ab0d9a16540b4859901fe147c28e889b113e17ac2f888a5129208bc16480b704d216bc2d8879311321ad435983530bfe198c1d1889d06d2228207fc3130106021c081810501360bbc2a48689011205cc0bb81751026134436681690b6e1e1c558409b82ea05e40b987ab0876110444d85eb1149021e04486cd01060c4c0bc817302d205d464184d105222e3404381010a461f1480780850a92026c00d843f024203fc39b831b044e1e0c35289490bda23da04dc08302e605d41898b8d010e040480780850a9205e43e285230112320c26886cd02d2026c21d8c7a8137020c1898087020205cc4b88175171a403c04285490a460224641829109a21b342ca8599067a25cc04d8125068a03fc2f085eb11ee1c3c2d783a32082109a07fc17302f21f140b48979198a110407f412582e605d41898b8d0106021c080900f010a05e43e285230112320c14884d106720ccc19e832d024a25d41a98c3509de19fc61685e50be2407c4a4803f16a5049604e80eb08f2048e39f86f0813705cc4b9897102f21f1426886cd0b2a166400b801912720d3404d812507521db41a9873f12ea027423c4087971a0c4c0418c8302f205d43d88087003623ac091851f0a3a13a4476834d05a223ba091c083062605cc0ba889702f21ec46418b8d201e021417d854b01120a4426886cd02d2048c09287750eee1cdc134843b088223b447985ef0bd6231a092c4d115ad048e0ba81790f620c4c0418c83010e006c4758019115e08bc113822111e622fc46485c90bc60492043c17302ea0c4c5c6900f010a020c44b854b02f21ec40448c83052213443668169024e04fc47980870636089c45f85ef0bda23b482988f6810f05d40b48c8302f21ec40b988970a9604fc47982fb010e10ec091888f11d904fe1178441010d049e0ba8313171a020c28f851d09ce13a44768c5907b20d4461a412586720cf400b81d7033a167a043c0870afa1c4c046412382f205d43d881690aea10ec47685ef0bd6231c47b82690f0a1a8a04dc17302f21f140b485af0b92026a090c01b087e03fe24c857c81371c744bc40898136020c18980ff020205cc081897b0a4605d42cc833d171a403c044808511ee152433f82d90d4a1de43c38121062a331435a85c70bfa109a090c0ff0626020c081810102e625ec04488f705b2148c35287810c52026c0bc87c50b2a0ce41a085af0b8e048431889788137020c18980ff020205cc081897b02ee20ac0bc87c50a46) (q (ReplayFast.packedGroup 6 0x2d0c5a385ef855e40ba0c4d0a506660cf402c85ef0be217a42c78599068a0fac0fc83c102f205cc039818d0312003c1a281e506720cb40bb859f0cb637f432a903708c2197c28680d5201e189c13e81a3213e2c2481b85a30b7e427439990ab2152426a855ca9516d91e8e00f87a2a13705e40b9909a8e672ff4590873316e542a636f81d2a14f1fd415d50a580b20ccc19e800503f1428e25d8466a14307fc0ca4b499692020a84fcbcf00fe309a639cc7316620e0c61e473387fa0e0c399509d8b32161c21583450b2a0e940bc817318822ccc5c383832137254c39987e700ce1f1a399c17902e61cca84cc58702f205cc2cc807100e60834211509789ca0a940415095a12a31044bf8b7ca12b1d345238b86945316542c3817302ea0ccc196817717ee0aec4a78a2896130d0458484dd08cd424e2eb89b88393072410481a489b3136426f84668c5f08fc04b457b860e035c0b0457181ae058a190c35f07190c5e2bd8321062e15c42ff862f0f1e1ad2848c59d0be5423e195827ca11b113c1f5508b890211a2370c62904021b82844c1b520150f5614983d4a10f08040ca41c184120702842c6a70bae2e3434a855d0a62145a291c43b0a45420e29983b50a354206299851a911f01c4447807488ab11542134875836221d4013507f8cb6194c270907d853e0d0283dc0df01490f7e2ce83df077d148e2698522a0f30e1c1b1507787ea040a83ac53109a615641a1506f87920ec233cc67909c6035c06a830704f5281e14982990ca917361ca8a070b9941b63208d28a0cf168c2cf506383d21d522a3c24f1ec102c602b80b11815072e2d281ca862705c418943118d9e0c4205bc6cf016d14265dd8a9687ff177c1ff42e58b5e0b92068c6cb01a102262198088859b176416644978b46125a1e7c5a3079d13f627e85090a8d418603684e520bf0a9482ec13b023513f62a384fd06d100de2d58036a0b7175c5fb42dd85ba0aea82cc6a70d25300e0dd8c02a0af010c0125055803a0122829c5a5200d41462d281d1034d413e20a837896971a9c5a550398c6617322e3c3f50b8d40d62f9860d0d253d862ef8f6091eb177c47a47f58bbe1fd2815c2710eb1407e32488c8a03b002c6b0501b8b4a3fea80cc20d0591405e13181ab0345405635385f29c0b175c2ec8f8e866b158c19a42d18bb2381201bc41f04322ffc106803706ea135416883a8a01b1a9c5c6869516ba3ffe19585849fbb114c1d44fb78c6617427b0c6a71bf93cb618783e69bfb196c32a843b1bf92bee3538afb17193bf6353865a9d7b09b48134eb38a2e020a703c6471fb93816203841106860f7427e83be9c0307a40f0433f856240ca15fc32d0b1e0ccc15f833e9bfb13742494dfb9dde19045584de992b23cf26dfc2551cb536f60fd8aae9b3723c479f4cc98c8619247b04cc58c9223c264fc13d0195320e3208f9e8f27177c1e046b78d6e05440a4c1490f250c763058415063a2c0263dc64911d931de159900098d733a462ec6431a1d31664d18f8698a7190c65b4c118c863aaa5ddc6430c8e3ff25dcc6431e652eb63238e04973b18fc7ce4b95883e088254eca9d0c862dde3238eee96773e7431f8f9a9627190c7734b0f9f1e2c1631f8f8c95f71a4c574c30307cd2b8e32d865315b30a7c58444d18bba134256bcf9315ab190c7f84ab19dc618fc7724aad9e162aae31f8f0c95533a3c553c63f1d212a867a3863f1e892a767658a998c7e3b3254bcf9f0c7e3e8254ac201152709ac0cc4a6b87f225ca531c8c91ef928763248a158c863f324f2c1b312b527661579032936f190c74e49a78c9218524d1c6431fb5226644c8eb0932b081c036498f84e238d24c5cef10c863bf24c2cf031303190c793497d9e0225e63218f2092ef07ec1318bd28dff190c6de457587ca15d2369c6d30dfd25d61c580df0376009a4b9c2050e4525c61c58bc692c30d0c3c4848108c525760dd87ba92b3190c7ad49498c86371a4a1c6431c0524e63218e4e8e0b1c143a3440d883a10341a1492b9d6a190c75e492984960782238c14705a50e261c48471069d249e31f8eca923f3b04489c6431db5242e2899024920307fc55748f783ca1ca247ac513077d23ce3208ebc91e319047a248ef8c823aca476c6411f1923ae32488d291c7192437c48db8c82375a469c6411d9523263208f82806f107c106872d00ea00dc1ba48c7855e40022a3c3c10a8e0efa462c26b204d22fe1e083bd076a2d845dc828e917306d40ca48af83660602454c3f70765229e3218f1491470abc12648998c863aca44bc1e90309224e0f4818504920782447c56902c521961f68a1c90a706cc14e47678c921ac237cc6411c6906fe37c8784837b06f40df87669067128c13780ca8ffb08140f147f58a260f023f7c6431f751f163218cde8f7709540c147b19d8a1dee3218ee28eef191c7f947758c863fb239fc3c306991c96782871f8c863caa38ecf050c8e3cb2387cf710def190c7db46f587020d8c570888c8de311f423146ef87fa0d9a372ced5055e3de2371c26b14ed0a560d48295034907160e2872c8dbf0abc0f046b18c823e6a352c64919d51a8e0d281a9052a076234fc6430d37191c79b46919e0e06d477846898c921a1e3208f768d071924340c6411e1519fe6e686738c8637b2333c6491b9919966e5865d8c86) (ReplayFast.packedGroup 6 0x242603381e2900705e40ba8803142e00fc4844ba182ea05dc40a804110912a962d1903b15492e2e2ea904096ff04f40844b7b97960acc6074b4f8072189c59e4b3992be0d9a15ec333065a0af40b9817502260ccc19682bd1d662dec5a7817902ea2dfc59c8b4700ba2da60f281e096732e8404184e516a6191c5b480011672053c624902f0c162e2a5a7c17902ea309c5a78bcf00ba079403f4b7b86660cb415e808309ca2dec6138bcf0566042c5cc807f001e07a45f34ba18c8e30d25bfc2af05622f825bdc6470c8631fa0efc1e903bd06de0b98175036e04525b6c17302ea143c08a485d90ba02fc54441ed86720cf40f64b5380722eda59bc039175e128c5ef4b25964a190c59b49c193822f624d4c03d0b2a166400689a890772f5c3f1cb9f023e2d522f4c7e30bd230123e8c9b10fa2006c41d4805937a27c403389468fc706c40da8bee807300e45bc47e18f721f8c02288048f5f13941d883b307da1eba15fc3c3169506de2878513057d053e2ca859906ba06da01cc039029e30643208c22829f0cb401c84e5067205cc0bb814f182a2d4c60b88a90fc22dd25a9c0390a1a309c01c863f184506de1d281b696870ccc196850d0106255415d4ab584aa4082437c35908d11f7e0d88182857f0afc0b9817506660cb45bd42bf8b0e0afa01cc6430c92318c3ef864300722cdc0038c3280731f7c3238643007211a459b8c7f0a222f7c0028bf100022d9c126c2af1c0100e624383450fbe190c0b98177166e2eac069826301aa001401c8bf101060954152824c8fbf191c3218b430fbe31fc4378c3315670e0c530c03314532aec233486f829e0ce40b9832d02ee120c23484e50a1a31544548b890fc3034c84c827a8fbf053c62247af82f205cc3f0886f0f5e01143e180670fbd1ebe0bc817302ea1ebc03387aa90df05cc0ba804300c6010444847e188460104437442382f205d43f080450f69026e19c8333067a0cb458a8b5507062d4a042c4230136021482d909894470fe41028ab492bf12742518c62915f2cac06f8ba0905329846398c2a874f16a454d41a196da2c640648b6a810b22bc04d80050b2a161c0b983330b320cb40bb8423074e02140a78955084a034c15d801301060e9441484e514ea16942d481a112be29845e1909b16e9257e5be8bb5188120a660b864318a9021604d842302e605d41968bb3022604540428a28874f108c04d8339067a0cb413e83a717a6411410a43a7865a108c19e83a7042a40dc81e43a78b2a161c2cc8425065a0ce413e88af0136001450281a9074e16a4414895f2136004c530495f8b2a161c25d8599084a0cb419c827d16fe2db45ba8b89170e257c55948298b0e1664212832d067209f460a8b7d188a2ef4620882904de08145114bc38b2a16641d38a612136190c5c4485990ba21643318860976f2edc3218bc2964f09ac1388c2294c331cc6188387164d20a64148c3712be3102414c3f707fa314230fc0bf06cd108e759895514c1026e04d842302f205cc03880730c3e186630c859e8137026c5bf8b6318011fa60f281de8bc703040618828813722bc2f1832d0136161c2cc84250fd207940f082a517ba2dbc1578b7497bb05cc0ba811296f305cc0ba81150e651fa60f287e907ee1d545fe4b6383ca1d523f4c7e9075e21bc0f2800b00821d545a6486f82e605d4466806111391fa60bc87e903fe0ebc0058b4d0792004c5fd4423915e07d42c385990bc6108c37e833d065a08440f2817902ea21bc84a8bdd188230245c38b6307ee07fc5bc4bdda12a0cf4196821102f205d44af876116e62cf41008b79919a01043f4486f98021d545bf45e390de3acc822886f0bc6079460f86df17b921be2f181e510de2de43aa8c0896f325548228a6090df25542f1886f16f22efe3808b8096f305e40b9841f00e521be0bc8173067a0cb41088071170d178e2f1833d065a17f4108817902e621bc0388b789767161c199858f065a2f925bccb7321562dd2530c5870b1e14545a4495582e605d4199832d129e2dea427cb7316ea231c5b7471994c231322f1c5990bfa0cf44378719084e168c2f1859e8e330cb42c385fd07ce08142cc805f08520cf4108833902e605dc13f8719109e255451180bd17862ecc1368bb6915f0ccc19e81f9001a22ba38cc339065a09fc0bc817307f21c6462a8bbf1455257e1fa83f916f922be19e833303f2000445781e516f200244af903b007a05cc0ba8dfd0b4629d46164dfd8b2a161c0bc81730b320e9421180e500e60e0c5be87611881257e58f8b1b12be061260dc5d715f522be19e833303f200240008b79007a07942ca85990b1e0ea40728c7318360e2c58f8185049e37f4249814f115e2c8482d821701022d2260dc1e517de06145d28255183537f62ca8339068219625bcc1e502e605d45bc85d7185b3acc3a0811296f32de43a0808296f330b4272817902e637f461588a916f240440394eb38b0e163c28d8b489bfb05e40b9833d065a2fdc2cf8bfb0b4e1d54108807116f1016602c81f897cb0aec7594b438c921cd63218c628d2705e40bb834d06f61cd401d45f1965a192459245e9837606d45f241898b0e16642d185a1085504061a2858702e605d419985990b1e0cb402c83eb0bd217c40c483b501060454160900702021a4a399c08306660cb415d4627969e))) (q (q (ReplayFast.packedGroup 6 0x29bc034412f817204bc5a18b5302f205cc0a2895f06ce0fb40394145813602e45a18146825f02e4034800d025e0764008814483b32d4c03484a306ce0fb4537412f80d200340088b6717122eac08f812e817302e40348483176502e605c8732828f190461d414581362f5c41d812f16f902e62ca80390b0e026c25d858f20c9026e04d81d301360ccc19682bb010601a400983390022098401c8595068205142d380b9010219620a2c333065a0aec04180390b2a0ce413e8069000e004c19e81d9034e053c094808106820044130865881370ccc19682bb010613940348eb30136104c5374129828a051a05cc33d067201a400385ab03ae04a204dc0690022161c196833b0c1605e40068039067209f40038b53067a08545e9809b017207fc59387e514562d3c03e86ae828b05145a9414f8bd22cc458f81b31641051e5a9817302ee2b420a2c14501860304824414596a605cc0bb8843017a2502094c339065a00e413f80690b0e0cf41f3821103d62a2c0a281ed029e051c300812883db165419c8341065a161c1f38b5303da1c245138a89138e18042d98c6c83db165419c8341065a161c1f3817303da25444b7896b0c02198c63c41ed8b2a0ce41a08b5302ee02fc42e8859107a16cc638414596a605cc0bb814510b6206a0f5c599067a109c0e9c5a314e904a65a9817302ee04a415e414796a6051c604414f96a605cc0bb87090186030441c414784e231e20a2cb5302e605dc40d80c3018220d2094cb5302e605dc2f140e587ea27fa05cc32d06660b045a9833902ea0cf40bb8b4d172e2c845c98b7b01be2062050c3d90bb217ca04dc84f170d01a60a781b703a6026c03485a3029e0394199832d05760dd41da808280d302840a780e507c2026c30580b916be2e14097811f174a000c5a980a1029e026c30580b9170a03941f08b5f027a16540bc81730b3205dc1d48b3100fa1f1c3cb8069003e0fb43e08b6103d902e605088d901ca0f0c603814f07c2026c305817502ee04a458a8b1906a204bc236811f1636003c05c8b1f049e225a094c3bf06f62d4c050809b02f205dc01d8005035607b45b0821707da1254094872312ee327a094c0e5029e0f8404d860b167a0a745b840a191b2053c07283e1168e2d4c04d860b16de2c441e1817902e605a40ba817702522c740e9803b035600140018bc9171e0d341a881830d26131c23982cf04ae027c05081eb10261e540a38145087e0b4a0e9c8d906360392094c09b11b203941e18c0717b6168c0a781018bb2167a04dcb5303a6053c07288d902020f8404d83190252063c002800f049e2ca45cf87e30147037c05141298632039404d88d9078606ac0028b29180e30f40e3812918890c6604d81d317d623640a780e507c20f0c0bc8177063206ac37d8bfd069a06c424f46fb829e03941f08319035623645aa83c303d201fc62486fb165241541a646fba0a61bea24fcb8316510c6614e8b5482532d4c8058bfc8137074c0bc81770632026c0948005077e0dec01d81d102f205dc5a983bf06f600ec0d58003093e2a341f686fd20162dcc5c9812e893f0a745f8412991b20efc1c18b24813723640a780e507c20f0c094809b069904a646c814f01ca0f841e180390b2a161c0018b3f06a211b485181288633039446c83c3111a0d3446c80e5078631cc1a8846d0632316c237800317490c660a780e516a611a427283b50a1a1bf463a8b85056640ba0e9c8d901ca0f0c5eb81d3111a2f6a0e9c8d901ca2f5c1e1817902ee074c59b849f03a20c6401d449f96a605e40bb8bcb06ca0dec01d81ab162e2f3a0e9c8d903a60efe46c873f01c9053e380858f0b3203941f5817302ea044c152817911b2127c01e83c30b0e0efc595814f180e0d340f18c37189e0dec0fd8798877f1c041df84e5125a03923ccc07115491c060728eb311b20f0c380846d06a11c0607285d711b204042ca83390d4e167c3298baf0be9189e00483ea893f163c2cc80e500020faa1dfc0e50b2a161c0b985990b1e1dbc1f542bd92ae02f442840e581ca0af450b82ad143e30ba172c79f03120104022c0450f3106260bc817502ee1e7c40a80430f2904be44d8b5281cb0af45a98333067a0cb450b88f501ca00f40978189027a1eac0fc82e50576020c2728b7f023e003c42442e596860af20c4c2bd142e2d0c15e8a1711ea2702097c2bd142e177c0bc8173067a0cb40bb82ad077a0fb40978b810c1630fc61d836306f60e0c1c08b2d18b600ec5658070825f285c097860b0e0104be5a9812f093e1274622412f942e0af42ef83bd07da0d9c4ce40e5857a285c0728b5306720ccc19e832d025e2cf430586fd055a2d541f68a53145d04be47a8039025e177c1df412f89ca189a072ca17057a177c0bc817500ba00240f28001055a0ef409781890b2a16641d480e518e6104c3b08ba918da2ccc2e18c5e8313017c15e8189142d04be19e82bd0bbe0ef4000832d05ca04bc3058c3f042226a4829882885cb0b945c281898312401a3d5c7ab0f851e7e0ba81770f3e2072424cba30c922e623cfc17902ee212401f879e913704f4083909716fd1f260f28b4a8f5705e40b981750f56226c01f87c88f5705e40b98175008a010c3d54baf8b7a0d0250bc2bd010a2d2a4a5c5db0b52167a448c4ef205d1f0e0bc817302ea252c44880410f85) (ReplayFast.packedGroup 6 0x1b1415a422385b6088a300c55b0886026a259c4b308220dca2f8c3c9069917a608d811505be302a2f1c3f90b670f241d745238a4606522ccc26d0ce11096038842500f116562ca8381141916563a78ed882cf04540b381188b1f11b452f458d89ca277a2c3c1b3030515ee1e188f48aeb0d8c570834c8ae7191c3218fbe8ad73a742588fc48a83121c52f452380ca009228cc50d08d1058e187816284e70a0c0c982728a2b05bc294809d0b1906f62c9801d0b6a06f2206c55700ce181435b40898112019c17b840c880b10cc301808913ae1012264c2f30aaa0542074c01b050a133c07444298ab610a219dc30d06750c8e23f846885cb318426482e4863f19ec18f832301d71b9c07544fd890e119a27ac2d913a5139e2a984310e6d13460b6852f12d20a4220ec5c509e90e9633a809a82970e9420e814a886b157c0b2429782d610d4031819c81f703ec04d82970ac2036a0cec5550d4101162c88589009e4234022819d0bb217d207cc2a309c603e20b3c30102cd058e2b58162897314e4225809a893f113c02240bd893e02f442180c3107902f605e80bf138d127e4a08827018224da24ec6cf0e5d0b9622082e4891b12b4802855f01a911ce16d82ff01091196319862285530aa41cc809b095a106c0a54425889218ba211c5a11f6d104e1388cee881b273c0a8440b8d2206c40dd8f4087ff33bc3208ce887bf338c1c08ce487ab2fe41dfc38707163db21d4c26b04da385a1b4c1b1194d0d8673c8e81093639f21a1cf51067b190c79c414d84aa3ce20a4c2ab0aae0abc158814d02921aca19cc40b01350cce0d88194865b07fc1008102864b15ec0b243198632358c1578d4286330acc1588d3a811f007404742ed8c923562172c22f01190b4e2ad814a85a316ac1478bb10ab6026a020c0d501b6137c02042cf82a60352162c5a320d640142588147092e156c1608bb109f6026a160c4670ae611aa15ec6ab0cb50a1e6fd8645156109fe272846484f30b6c04240218042148a137c02107bd089e0109074844700841ea420f804213f20f9c0210ae907b601082d083d7008445f41d9804225820ebc021081906de01083fe834300841b44189804213420bcc02109cd05de010848c82eb00840f9417380422d020b4c021044500b6010802c829f0084408414780420bb20a2c02113a904be0108788825300842a0411780421ba2071c0210db103860109068813700841a1408580420b12041c3d1077901a6010837320ea0f02022c05317a9010e0ab8a5a80830a5c07d4039860a01da010c069001a06245a98021093a01043248c170e4204a45ba40218136051404d817302ea00844a7803880430084020884107862d2427283b100d2051c0f0404180d20f6401040398e6a3062010c0690106008459e8bbf025e001c58c4021836e020c5a9802116aa00e40218b59093a01043908b5680872d54586809b00d22d4c2c3817902e605d42cc817716da00442128b57167e0fdc0d084e5022e0ebc15281e303c201843d087b50086038c16a84370db500e60db802116aa2c34041809b01fa01a45a9858702f205cc0b481750b3205dc01c8b6d002202142128b57167e0fdc4c4894d03421f2c44e822705aa147c096806d105e0a1c10180e1064900e60db802116aa020c5a980390b2a161c0b9859916b212dc24e8041084a2d5c1fb898c8083026c47a8862804306dc041809b007216542c38333067a01045b6814f096e139401081f9002601a2021cb53017e0d82010c02116a61eac02280630c3e010a020c0390b2a161c2cc8085084a1eac0208063097601165a987ab008a02fc0bc81750fc106de1ae8189804213945bc404582f205dc3cf80450311053e04d88f5169104be04d806916a605e40bb8b6d002202145b580df05c9020e04d817302ea020c08a412982f205cc03983ed14a62d4a021c79f00862e82020c1751006108c02180411181020e04d895509ca00840bc817300e60fb459c8b52804300840418c150042020c24a809b0c92191c61d8a371891020e24a85870b32020c09781b70852169c0a781290c3200e419c832d04fa2f4a0a7c75700d104a619c8069000e0cf40eb8039065a004c0a78279025106de04d895502e605d404d8113022a02142c3858f0a2a1a3424a8069067a1d5c1bc907316b9020e0bc817300e60fb4305809b12aa020a0d0c3b316ad05161528bdc80430084097c1b701350086097809b02f205cc0ba8021129e01cc1f68083810619241d98c4c81070ecc60b4021804201a40088b990c862eaa010c12f013201a45a98039000e00840d08b7504de2e22010c069000e021404182a5001a0082041c099013605e40b981d90a22051404183b303c601943e7414596a622bc0a241d996a617c406f80c70e32020e48483b280432d4c0348007010a026c19e832d010614442f880df0192098c0ec8c4d16b21ebc03e9037041e1d4401041d98c92305c15f83b0828f07a40098bec828b026c2ca858702f205cc0ba859902ee1dbc41187a7109a00fc5ab412f825e255404d412f8b0e163c28a8b53007216542c3833902e60cb40bb84b91106266c05e827d150902e644a88e08137165401c8587013612ec034858f01720cb419982c101061df428c40b98b2a00e42c3809b097602e45e289c10172026c5a98b43025e318c622849d14da)) (q (ReplayFast.packedGroup 6 0x22f425f86cb08e710cc268443d93f624fc4da840d13d1018644e87b500c22332205c4bf05710e9626384d08663149c34e42b98d96149c15c43158b1216441f5430d847a109a17cc5330a2e0b5e2c183ea85ab0b840fa8260857318f41a4869c84f305c4260873484d315fc2998afa8447030c04441d5861a00b20dec283032606f20c5c5d70d4e08f409480850d321a5435d86bd09fe062c2c886390681062e1d28426830f175c35386950cbe14cc2af81110a2d050e2998559013504de32f8b8d0d7a09e201fc5d70d4e17d4329803f0b7a29d201fcefd0d4e194c14f803f0681048e38b87a10f2e019c3cd40c19b4636948098da0817302e440b80c30182204a047c52708f21c5434e403f8d4e194c26b84e109c612f453a8b4b026e197c29984e51dfa175c34a82db054a00fc2fa844d053e19f421c80b1043a0fac0c38513076a02ec3d58a31164617f431b85a90c2201e4111808502460ba405c808f11c6097c00181d5017a1b6c3d7814308f2062c07685951591062e22b8649205e102c30c408f813209840c5808f0db50876008801304c1061e26b84e1169614cc2eb86a70bea11341e183eb0a260ed43d58a310b5219e43248e851d062234745408f8f5e023a09bcb4b0bae1a9c2fa844d0ca63bf409b85330aba026c33a81870b3d04de5a585d70d4e17d4226829f171a0c0c16d80850c7618dc57d85810e0100fe2eb803f0b3d04d67be8f1b1f921b8c7a940459ffe109a01fc5d70d4e17d432985bd007e1a640c38694807f1a9c32985d70bea16f4151803f092a01142338efd04be0b6c35386530bae17d42de8b4b089a0a7c127867d043a0cac18182b90602109c223865f0b520d0429985810a2e0f8409b82fd092a036409a8e711d42161c73e421d9dfa0b6c35386530bae17d42de8b4b053e021431b843d089a0aec0088626826b12f42708122808b2d2c77e86a70ca6175c2fa86fd09ca0b6c15285bd007e125414f8261026a138c009821d0c6e183c2d485a7010a088c094830101b20112091c12301860304417882d1026097441b4123902e09a42a880bf0246215442b885f0d9210c4268426992ca258c4b6825d8a9a10c436584d08483190c7be40458b0212540058005008a0a24233824104ba384c69c810b1cc909762518f7d1ea63f243a78cfc848337e4752902f1dc50876299844d00160fac28987aa826b3bf435386530bae17d42de907c807f175c35385f50ca63bf414f803f175e29d201fcb4b0bae1a9c2fa844d0ca63bf433a803f06620b6c21386950c1a167a01fcefd0d4e194c2eb85f504ba1bf453a86a70ca6135c27084e30cea12f45a585330bae17d42268efd053e19f40c38695026a00fc0428447044611cc21383010bfa09a45788af31432293455f887d122e2b7453e899305b20874297824084d31ebc38c808f1246249447f88211186234448888e111420b5c10e824188620a1418a408f82da02744368889110e21e4364869d09ce1e0a01fc21b048208dc12187090f5e023c5648a1b110e28044068923051a007c01f82d5013a2432047c6cb0d3a1dfc3c087850daa1b7423a808f1042230c45b88d102de0b5c146826905f22492047c09d10da212c3d28843007e10fc047470995e21c245798a1913ea293443e89170d960b5c14682f9148a0a4237ec29f0bae197c5c6830305b6021431d8637087b0d042c08afa84bb097425e843c84bb1e8c77e825f04ba02645a585d70d4e17d42268653053e19f43d38533013619d427184d70022119c2cf81870d2a189c28b87ab07c217f42d486370c2204dc37e808505d20c0436d87190f5f14a429389228e33050c23a46db949a1c64578899315e627d443e8a19043e0b5c2ab828d0db5050e39e87450f0e1e0c34e899f02862c0a3d5c42706560aea313c5330a26189a0c3c5d70d4e17d40c3860d20191e9e77e825d0bae1a9c2fa8653053e197c5c68303010a18dc1f347a38b0210f62eb86a70bea194c77e829f175e167a114c229087a18c23cfc6e719ea06cc66c45058d22141404d47998bbe14341dc478987f223e45da476f87061d461fa83628e9f09ac338473f8b56069221cc00908711cde28783bb0822101c234846b02ce134c29d809a84db09b40cb472f8d4e17d2342c6850c110c2e15683c311190a26039830b00e9048e43080c31071039e708872f1c2d027e04f828908ea048c0734735887e18f2399c8df122e19b448e472f8936384a38cc16b02de20c2384c17102da1eda380c6b906820cdc213440d85ee103237ec24103a91bee1d48e0c8dd3087c00c8a3e8dcf334478981b51de51b6e36489ee8a9f15342a789f28547138c15183408db318341f342f1935e0bd417889be8ae32a7c2b846c58d8a1e8c3fc46c5803a006443546b7836206cc689401b93a220fc00d87d28d5f0bec35940b185c602c225bc5830b2212da355c5630cbd1a4e1e8809a8cbf175c82c44658bb2197a166c5a108c9020e203808282ef0b340bb840914dd1a4623584690d1b12b423f809a888b07d41f28b4a88371114229807285bf13ac4544213890621bc1ad4139a0e2084c16f81388673106c19c467b9922190c6434663841630e2317cb4508d5188e2ac851a8c3f19046774619993a192464c460b94ca219454f42c788d60ad623383791762156c2988c4b01350a0616382450502) (ReplayFast.packedGroup 6 0x1564217844f097602ec04e80cf0602021410d80bd01d227e450889e3139a22ec42386c9098e0a144f885530a2903a619884f5116902f63bf87810de618a431889e1108a1f6c07489c8815716bc33e86d103aa158c376809b0976297c217844f01760cbc04ec09d0ada02ac3ae83490d3a27c42aa8946815702f42aa87d7015627b205ec9450e1624d204ec09d1166276c3eb89ed13d227c429784c70625027605e809d141226f40448946817b24fc4da808913ed0276075833105721de42638707127626c462b87d48037006435386530bae006c2df859e803702743538efd0bae194c14f80191886108c02d85af0be600fc33e8067003610bc22780bd03aa03ac0b189eb128227744fa8a010aaa05420b1c1630a9a154449e416382c6102c4f88a0913c626f4402835f0809058e4e2893f136a27a411189f681d705ac0b887c0817b006c21780bd0032108c03386a71dfa175c329829f1886016c2d785f3007e19f434a802d021e0bc40b1854f087a03ac365816f0cda22b44e183a5138905be23c89fa82c727ac50189dd13ea28044fe83170aa6054626382b88037006421185d100ce006c05e86a70bae17cc0738efd0ca60a7c621805b0b4619d401f867d0136150c2ae850b0d2a0cbc01682f1087a0fac01e805305aa01dc04c815113d6190c60e415181d6034445e866d115903ae508866d1399006e3538efd0bae194c14f80191886108c02d85f3007e001c008849f003502f600c842300ce1a9c2eb85f301ce3bf4329829f1886016c01f865f171a2bec1818583026e05e411d83eb000e004400dcaff017a006a073c5d704d1019e35385d70be61b44233818680b726e417e827a8037027400c85d10b46108c62186a70bae17cc01f86531dfa0a7c33e80d900b61a5432f84e50a66043c233802d003601dc060401b80be2b3c00d854f0246201403384c50d9610bc2688472805b0bfc0164067959e048c4028067098a0264008847301a202fe01e83ea80b7119c77e86a70ca60a7c01f81d500ee036404e80190ba2168c2118c430cea175c2f983c305c219f400d80bf010a1af40f981f904be016c0338da31b4a291c6d040bf8d4e006477e8653053e00fc04e85d70be60b8419581f117d215fc2c1821e813b006435386530cea175c2f98efd007e0b841e983dd0fea026c283865f171a1af415d406782462b3c26280e708e6097404e82071369006e6ce8361159d006635385d70be63bf401f82e10ca60a7c33e834105462b6483f85910b0212f40a881d5045e09cc1f08bc50fea0cbc0338019047200ec239825d0bfa2bec79683e70d1e01dc195830903f2036405e825f017e006c3e8820509d102fe65c8c85023e329a00cc32f035600ec00c80eb02de007c05f8163051a06fc2a6843105720a5c40741bf922a06fc575429782de153415c892f14ba14a404e8065063d0a364908afd037f1c340df829082c7202448d8af515de2b7c21f86cb02c502fe00f80be81d706ac01d83b5087e03ac40f887f110221f443b86cf02c7153426840eb887e05c4075888b110a0b2c43d40eb803a02fe2da8d150c82342a00cc32f00320ed4435887310da21c443481710621019e11d8095010a0c3c03c401982de0cbc03384390032167c2d48f2c80cf05bc197843900320c3c0b18c2504f615c200cc01915821fe455f8ab7158628ec4c186cf0a5e019a00cc529013a00643ff8ac5159a2ae451e89870d96019e17b80bf052d006636780190fce1fdc3e3843305ee019c3fd816f0a9a02fc3504019845a0a3400c8953088203aa21cc7b3120623ec47f890511fa0c4622082cb8a9a102a12ec47304ba1f544f189dd13c2276c297831084bb097421c843f0d9613d426887810c520b2c4fe854d13d909763ec87d704ba1f72239c8b311621eb445a88b7117615342188171057110e64fc8a0113e2282429483118a9a0c421dac7a50f2a1e843ce825d0f5108be3538efd0ca60a7c1a085d70be608bc34c83b504e73bf401f82e10d4e194c14f821d08720c52117c1510d4e194c77e829f0682160418183e70c362a6a0a8cefd0d4e194c14f803f0bae17cc1a08695045e09cc0a842d991ba19b448341519dfa1a9c329829f007e175c2f98ad9068216242c0865f045e0544170818d03f109ce19582dc845f197c35385d70d2a3bf401f82e10ca60a7c2898129043a07c418a410f821e0cba10fc21d07d505461f0906481ef12fc19887790f0e1c1c38d87490d6603dc10f816b0186054415c84a504e60fc4525421f8d9622ac4d68473132103de3658a7b11d211cc548405985c20a7c04282e900b202ec07b83310ef21e1c38386b315ce268452c806702a103de52b899f16061034572405985c203dc12f8058837b08bc0de408b866203443c0891111a21ee445088ff0dba019c10f843f01150a0e170829f010a0ba424e84c113262bc45778a7d122e05ac36584f5045a0a0c16c8a44893b138414184e30d6624745288af915ee0b6413986c702da1272271c78b0f1a0d243638273119e0a4452744e19506259c512840d14e51306170829f010a0ba405d80f70132097c0fc803d00a6130446f80d11501130606182830f9a227c4cc8997045e1c4221ec4c113ea271449f80c30879130623c86b30f161e441a486eb066228044e68947100a27c406184c888f3280c50889f31416))))) (q (q (q (ReplayFast.packedGroup 6 0x3b62c1814a81d7421400c409f8996027a074c3bf07bd01a620a80688087160c02140e18b4a2a1a06dc5570d5d03662d389ca81a3168481c40c38ab6420a060c41f146102fe2998600817b136c25c40b98b4a2f02058c0df004502ae25b82268143353404ec6431aa5025615781e2811f34a43218d20811b0b9c2fc408b89aa114c04d4073840238fa00dc0730842006a033c24308a901963218fa880c710643fa405985d60a0201fc233042100b6097846a8037103c04d40198d4e175c329803f003208f400d859f0b7a111a00dcefd007e006411e86a70ca60a7c170808500b20c0c32f818b14ea16f41a08ad90b12160400d802c80b3175c35386950d760162030cca30c86326202cc59f0b7a109c2c8834080370b8412f846703f229c428b40198d4e3bf42eb8653003240ec2f986750036039c34c86950b0a0cac01f82e103e6016412f81f880b30b8414f802c80a7157c180811102c9006e77e86a70ca60a7c01f801b01320b84016c18d04c1007e2b18ae88037006481d85d7003e006c32f856315f5006e00f86a70ca63bf414f803f05c2175c2f980190cea02ac04e802d00a6167c2d2903b00b616fc83380bd003616bc33e81430ab21a3c087842f096a12ec22b8a5f0176018402c80bf00ca14a403180cf011611d43a387430e2618a4033880f14ba1ba4445408b8996131c439406380ee018a032cac315ea2a0440581bd149d018e0b6852900c608b407087650e8a11d42638a4100ca2002031c9ab159a203c52e8b0b05ee018c26386c90339016605d852f05221de43bf87810e0e1b54314808900ce016423a856f098e1ffc51e8c57130d016656f899714fe0164404408986020b72030c0bb00c2033c180815f010a017c10d8089122a24bc49889030f7a246c4128553098e0074293831e811318c43ad87650eba1e1c261834901160cc404480be81171edc362808c811324cc47382f50aa617fc35a406180ee018404480bf0f7e24bc03288d481131a74198856d1236243c4678089113d01863bc87810e0e18a40308067845a18c2030c91511ca22943de805980c6132200fc6a70ca63bf414f803f05c2175c2f980190cea02ac04e802d00a6167c2d2903b00b616bc33e80a1003e10bc2c183d315f61a3c087805900c21ccc19887810c524194094821b0c6224c4472866d1241018635385d70be6194c00c86750156027477e829f007e0b8401680532076007c1e9858315f6022c05040598d4e175c2f98653003219d4055809d1dfa0a7c01f82e100a640ec033807715f6167c2d290670786018402c808b81da03f483240619ece3d6c4bf8dc680b301dc02c8ded1f8a3f4c10383f91199016603b80591fca380c1fb806080b301645238df080b3081c1fe88cc803f1a9c3298efd053e00fc17085d70be6006433a80ab013a00b402980a10b3e169481d805b0b7e02f400d867d0136150c04a808f0aba141c087801f000e00ec1f5803d02f207c41748059050603dc045405981a21b2c05c401f807e1a9c2eb85f3011e043c00c80ab0ca619d404d85070aba139404a85431dfa0a7c170809d005a014c05086cb0b3e169481d805b0b7e419c05e801b078619f4058801107d600f40bc81f101a20ba400f805901731ccc198852701161e041a482d90c52164c13c87bc80b3345c67f8a471a0d007e00f80bb01b202e424e80f700b102e606887330662022c3c082d90c52164c00e87bc803f034403b80f901721b14060808b01ee048c00f82d8816300fc35385d70be6023c00c80ab0ca619d404d85070a1604bc77e829f05c20b5410e82f8811f1a9c2eb85f30ca6006433a80ab013a3bf414f803f05c200b4029809b012a01dc05082a50b3e169481d805b0b7e419c05e801b078619f432f81370d7a07c40f7810307d60d14003801101622bfc06d80c301d21dfc05c86d50a5e03ac0a886c50362023c23b8e1f098e165a0a8ccaf196a25fc64a41038d4e175c2f98653003219d4055809d1dfa00fc17090a681d738943fe8d8c81d3382c1b48e088187235c19884f51231025681d86d10abe197a029c44f0476014c04a809b010a057403c40a19dfa1a9c329829f007e00b42eb80190b3e169481d805b0b7e17cc33a80ab013a02f400d80bf0186026c2a180a081871a9c2eb85f30ca6006433a80ab013a3bf401f80bd0036167c2df829f0b4a40ec02d802d017e419c2d7842f0b060f4c57d80670d1e01dc0748afd14ba2a3c4d58b0b018619b420640e9845a03ac31887650e0603a4032c60300ca040c1728dc504be06c46dd40bf957a29e45248807037a2baa050c0190d4e194c2eb859f0b7e17cc33a80ab013a02f400d85af01422b344078afd15ea29742638431003a08ac0328321099a0232050c6a71dfa175c329829f0032167c2d2903b00b616fc83385f30cea02ac04e80bd003616bc116843301c21d9438180eb017e0284008806700e603a4081c60300ca365a075c801101a1fc43f6835f0326180c7aa40bf845a03843b287030eb61ce421980bf01d3293c52b8a41097e007419040bf8866180c032840302060eac05f40e78d32157434a40e1886618c205ec5d70b82167a055d03b01cd0276221860101c2197a00dc6a70ca6006433a85af0bae17cc77e803f05c20a7c33e801b0b3e419c81d85a50b7e016c07380ab0d2a197c016810f0286) (q (ReplayFast.packedGroup 6 0x284c0c2403f895603cc180403b88f200ec2ef803f07c22c0201fc06908f200ec01f800103120a1424e82010c822abc6ff4285a14206cc0d886a480d311e42d190068077401c23c85df0b4600ec2438b0107860a140c4806910a612646b58c07191d01a60349087053a3602142c5df15b6141c148841516020a140b4837280d306c435b8453191900ee23c81890322177c07e848716020a4456d85070076026c1cd80690031127e3208dfe890f11e40c484871202023e047849d92863752047d02903d2023a248c183049e0604111c1e50d4e088a243c5a30cae168c0ff848703d236046c18ebd1ab9121e3b081dd055e3e6223fc3c3187d11ee3218d7282ef05dc00c4479a03e00fa23bc649088d11763218fd0888f3dfc4808dcc8797168422e436f8c8633fa120c6431d3100fe80381b7007e09020acc6431afd033e7c889011ba100fe2d3836f088e231c56a403b882a0e5c227837307960a2403a80cf02b200fc01d44479f260f062298d5a86df168c2ef83e1077a07c63538b4b212207c422341d98a1a11cc2ef83c117220dbc20881d888e7129c37844638bbe0f042d082fc88bb3e044ec8dea88ab06c44ad445383d240a2221c9011bed09060db82411f99110647583d30f6110fe248801888073aec2d48ee087a7050454e43b582820f4c201439f890e00620a0c165076a0f4c44c8141073e190c1418ed2873f0a0c75f4141887e11040a08381125616a43a8839e8283110421f835d036608e40a08eca888310fc220892b0b56247a220c4410b4e247a220c499073d10fe5898ec68867140c0f9442f87ea0d8c1d98a47030a0d9c1bf837d0a8a0d1c17780a6884f109c82143d3885e0ed42d283d302ca0ed42d085a3085e10cc7758edb1dc610f61fa83b308ba0d9a219c3b50b4210bc21e843f0866059221ec3b50b4610bc21e443f8c823b82219c2010866066221ec6411dad10be0b2842f076910e63ac84338cd6400a217c5a1073e105c21744318792291a217c5a3123d10a684884e51259109e2729012884718cc2fa442181860d820a2c0d90d1a051216ec2090ee10aee2eb80eb0d4e0aec16e82db0445105e1fa80b0869307ec0b5424588ce12bc1a44059848a2f445e68058881f0fd4546440d81360e541a9440b8c8e36d2202c1e90ec50fae1f58ccc86ef11bc1a8845d06ed100e77486471d8d0fae0008d4287bf11641b243dd836608e611c818287a723cc75d42a18906084c3be835b0ab24202061c39309060a843b480c306b50f46241877d20860ae431142a389060a8c0a2436186c21df21daca75076a0efe77786471d950ee60f2831b88460c6c10d41419d8e3b040d98140876b29d43218a9886ef0eb41b3435386a60dda1d4c3c30f910e9625882b4873f3bac3218ec8872306c4843438f86f6108a1bcc1d1073a108a1b8c49b0a550da61c1834e86932b8c234801906910d8625684a709060ae4151809a86a70c5c1ba42b5856a40120b2c1651d850d2629a851a866312c410c432f89f2422a195c4950ef90c962308578810f021c1928fdf07ee3f3a192c3fd07f23f02187c30f1e890c8e12a8e268643191c7fd431f8c8e329218ec3a9131e1bea18bc4a703ad0c4e366825313490c461008fe4861f191c7b543098a4218ba181c0bd06e90c0619280d4804311a4010846a85fb197c2b38c1a85f30e5c04d42f7885211aa174c4d901e9038e241877d01c60d6a145c39f06b506f620481bc81070a2c04142d58a1e0eec80282d4852f13dc191428b88f60e441ad40838516020c174814b08220a5a145c08d0b3a119c23d847f05160e3c04d841106f10bc61788b00809f340c06f8e4c805708fc227804f0056025a17acadb05e3167482742eb8906118a046c08d094e101c346814b08d1023625684a7011a0ba42ce876b095a129c046814b07750ba6041814b07710b960a5809b14660eea16cc13b00ed0b5620a873685a30a240458374859714fc0b342b995c614d482142a3871e0d6c221876a850b177c0418adb082a2c0418e85590a262b1c142800704690a861c98212853f0c0c16e42358512025c11a832b146902361eb869280ab015404642978646026a148cb010a662b6a146c769092e075a142c41509660f441b984ab01350a0e24180188503026c09784af08d5040e2d58467020611aa13cc50f04dd097e3cf86e704be06ec7a6414b8a02052a139c3dd07a6026a134c6e505660ac475f426184e2327a12fc1b10dcd05760ae86490ded097612a8896848f0e4c06042438d52195211dc4eb08bd08e612381968467410c27288a881630ecc3f9836680bb0f0c0c2907b014607941a3811d016201ec02e422f81ba00ea116c1b1214108ae0d581fb0e7d089e1c185748447196c2fc821f88da0daa0cec2c904360fb40ce421b8baa17da108c26b0eb107561bd83ed06e106fe3218f00837b105c04d419d87860eba0c5c391094e0dda0c3c1b5210d031e09e80df018d05e613580ca82c32d140b0856906f105c61508c6e82df05bc7cb84ef1f0d05be27584ed1f1d05ae0d48295211e1a8a0b2c6431db9058e0d987ba82bf190c7d8415d8d0e3dc20a8c30100e1052e27b809a828711b400c41378caa196c26e86be82470e1c0da813e822334940f48db881db02f41a980ec821f18d42f941038a62312c16840f98792301a07bc1bb0305) (ReplayFast.packedGroup 6 0x2c1c2608d0708aa0e32260cebd07190f2e0e983ca8547168c15144bd99fe11547e944ab960e3eba24bc479036609b40b18e4e832b27640ca4261960e3e2a0cac0cf0076098422381ff032a0bcc0d98f8b20763e2223bc37b1575111e1fb80b084c30984223803b019e118c24b890108ed125e80283a509ca169c5da81ff155e3e6223bce8b20563e6a223c261088d04161fc810484c3033c01d8260879700ec81d8f8318523e0410386090cd2409a130c261079608841f68104879707fc53a81e30f120f2a22cc3f9035d09867bd82c5079e125474382611f19097e2ed9066819f116430b80cf0076116462c83f7020b07fc1d9825f020a078a1dcc1ab0771116622c85e688c724047c444598076033c16f8c7a88af11641a740cf88ae033c30b4457819e115c0ff809512023e4222bc5d720ce07fc04a8f7c819f115c067866709d62e2c1d886410786380c5a581e52051033e06784578076115c23b846309d60ec41d4875488f3190c7f0446383fe2abc7c488c717163f7a22bc1d3203d110e3218fc4819f00ec06743db8c92339a1e0cf8b071b190c7f2429199ce07b63218d0683bb190c6b641ad9b9e05fe3218df082e711547c540ef9f0e097472540cf8c92373a031cdcf1b26058c6f740598fbe161c1c6403b836e06b401d871f007606b4782403b8076242c0ee803b0a261fd447a817300b2105403180cf035a07b4148801107ae03bc2f4813b02fe34e44198d7e82ff09740bf42919ad2114c7da41ed9f4a3f2c1eb820101de2a4c3218ea483bb00ec28987f511ea05cc1e18059082a018c06781ad03ba07b44468be3098107b66b884531f95077624b803b836e033c01d81ad0ef5033e02c81ad019e1fd447a851300c605cc7c9820103da3dc41ed81dc83db144c3fa88f502e610547be80631f260f0c5f18ce900020f020eec1df1ab5033e0db803b035a3b1202cc1b700b200ec0d680cf0c2a06b401d805905221dec067c90b1d8901660f685130fea23d40b980cf035a01646ed800708f1033e0d6805903da144c3fa88f502e6418c1ec8d6880b306b40ee80590fea23d428983c302e6033c221888d08ae118c6fa44578fea23d4289817303fe2a4c8318d38888706b402c88f50a261fd40b9844305231fd428983ed0955033e47a85130fea05cc067405983ba00ec0d68457052234fc02c8dae88af115c2618dad1a3e062425e44c3a0c634f469a818904d6409c6a044579b5624042ef84571d8107760d681dd03da1fd447a8513078605cc4468be3019e125c260cd7b1a1609740018e52892f144c23140cf88c6033a0f6c03b035a06dc2618dae83bb06b40ee85130fea23d40b981ed0887379c0888189205237da0f6c1ad03ba144c3fa88f502e613040c481ed092e13244f284428993418c6bd44c1835a077428987f511ea05cc48084631f91077601d81ad0982132448981dd098513266d781dd1b59130e8318d3e898300ec0d68ec51d820776286900480af015c83841ad83ba242c0d642f387fa06be100875504be42844f2902703ce0bcc0d78537016e01aa113cec103123b220eec22711ea0f640ee84c1044e23d4289864907863bfc44684631e0d130626081dd044e1fd420a85b68983077411387f50a2619241f68db7095707fc0f1905f04bd089e0ee822711dd03be008813881a703bc0698263032d118e2ef84630b3d077625581ad03d223d41e1804b023a144c3a08118835b089c475405983d219f40ff90a10eb207740d68059112d12f62298db2897307a48148f7488af419c763425f83fe01b2113c457044d045e1cd8116844f192401d80698d023c1201dc1b7097201a412f803b0bbe089c00686f6844f00041138c5c897306dc034825f007612e40068f708973177c113800119d112de0018d0a896b000c675449f800633ba248c1fb032911fe1f08a7103e229d212fc64904be0024034425f80d20034034803b0df219047bb846f06d203ce0008cee80d301a407981b7096d03ce255806984be01a40798491036e004423f449183d2097c0798491160e40a456b417f88a63952079c25f00d203cc429876681e707a48148641000e00440799009093e0f0c0d88c3f02fe09547cf425f84be12d425c81b71ad112e612f84b500760a4425bc1591ab512d612f84aa865b16e4196802484bf01a401d825f096a07a481486df1ee23dd42868b50896b0a440f4885320521b7c2428f9084bf00ec0c884b7096a12e412f829c897319040f48763093d12d625b8641096a127c4298d14896f115c0018547112d08be1bd822e88ff07a442990291ca63fac23f9008896b06c41c1876320ae2f8a259c1fb00e9127e58381e92052345a242cb071f2503ce5838e5c80d301a4079849f096612d46938d2102c6347483684851a4912d64298656896737744298d22890b143424240f380d2127c33280f30922185a079c5df01e6127e24f906303fe0ccc00389d9190d12ae32484a58c82358224fc06920c627646aa44918a1a410a243d03b19d911e6088876319390a160d885c90706148a034c069050a00ec148861713b2033a148cbc50a321254236836706a20fb41e18798850b177c0348285093e06cc248428580d242840ff81b30c823e6c6c182af03d20772079c59f0b4219046eb88c71c0501a62ef859f00321a9c236835107862d2c84881e50b7a))) (q (q (ReplayFast.packedGroup 6 0x35c222fc0011ab50f0601e845f0781127612e8e3a88bf09740f48e47172a40a472a43c19ee23df411083ed08bd0bb6077803f05da19241d1c00109490e460e98d5686ef000469642ed8d120f24324873b03d238ac5ca90291c6503be01d80ef05da00046ba42ed80020bb2077cc7b01dd058e1d18d7c825b11bc1bb816280b306141a881e7078e0f141a780a5014e133c09686d300b108ee1c88283072208ec01d8441000e0f0425c84848783421c46381b119d10e461e0849d072200ec255841720761fbc7ba44ab898e000467981b1210e12aa263cd6703d240a425544bd8c8635da1e0c49d072200ec22083c1082e2acc25e84b9090d12f620b8001079e12e481d8d5e878312741c8803b088212f45598ce7118e0f0225ec001097a2c1c25c8f8a878340ec1e044bd8402231c0ef8d58893b08ec01d8441093a12e47b8449d8076127225cc09504721b7c0c9817d114512760758019054a11b40f083b987520d421d1c1850772060a1b5c5d700321a9c236836b0be5053e2d1832f029e0d4a1c8c1d307462c1c1c8849706dd0e4667283911f010e8e0e983a288c7168c24e43df897235521d1c3a300ca3db21d1c3a303a608ec50a80010c8635cc44b839f04aa39221d1c3a3007e0f7c2d1839d08c61276197835288c708841f680010476117e2d98d5a87bf0e8c11d8f7d0002355c1e7c3c90b1a41ba1d1c3a30076074c22143a380760e8a11dc6490076110411d88ed0b8e19041afcb071f3d08ee01d8441007e08ec008835f04be23221afc03b007e110411d835f079e00241ef8d5f080a33b21efc4eb0722338c8378c86879f00ec01f8441000608ea1afc2610722000c673423b84760d7c58384eb000e0f7c2298391079d114e0068c8687bf13ac22983cf9f0240443b4435f9ef6001c1c98ce701820e447c5423b87460d7c11d84eb079e33b43b183a907610f3e1c884bc847708ec7ba80010402077c6aa423b89d600048378d2d1aae11bc11d43a38cfa3dec702906686bf13ac1d983a307da0f0c1a342f389d60bca1a3c2c911ee086a11dc3cf092a08ea179c16307460d1c1ef41af9ede00346ac41638766117c1af834e80c3418c6ab403f835e00ec01f844100c20bcc0b18649047206cc04c8df482c70bcc03081af0c86001c65181b1210e2c1c70140998906297a030c1af007600fc22082f302fe026403086491bb6297c2a08d9102c6105c2658ddc80c3026401d803f088206bc179817f0c8601842318a37092a10b46ff44638c920f746fa40618c8619240308df888b30974324804a81330bcc04c865d035d026622c803b007e06bc179817f08c6127404c84c70002152411c44c7847206cc0258d26893b190c6cc81631bfd118e0d782f30c86074c6f644598c9206ba179c1af04a707fc0f1824b0eb104ae3218d32809707a41e4906f030a012c1a8834d0a3a094c09584c70e0a11d20d7c1af007600fc22082f31ba6179c6e88a37092a14442668b8b050637342168dca8873175c397862b0c0d0bce17981af007600fc220843912021162022c5d70d4e2e345a5872f0d2a113402244599f22144422c8b8b0d4e2a6c32f8f7f0d761ae436c874d0786424222cc4591f3110e60d789010d610bce0d7803b08c6373a0d7c03b007e110424e8b07035e236c2688dd0835f06bc179843909a23e4a21cc4391f2a28dc24a900289c313945da42f385e6320a268c511146e13365c6801f0cbd06be2eb9067183a06bc7c0449d807600fc220849d146e12546e784cd1ef640ec60e8366899b0b14743902b1f19127601d828591da3e1a06dc78f01b5091671e8007196505ce7bf90451f31033e46d8dd0811f179c30b406398f6316201fc0cf02e600fc031808f1566091400881b11bba0e1c09f8de0848b06c4122877d092a1d4c6e987bb1b2909166c88ddd12ba372a087c10f1b9d018e031839f019d018e0b98063007e023c14284cd003211b41a7835107020f0c6e98b4b04aa232a087c03b02fd018e0678063007e05cc01d810f00060912087c49d0006043a24ec0031935043e20b903b1941018e0b9803b011e018c08782858cca001c122cca319321524136410f819e05cc01f841701fa00ec24e85db065e0914353846d08fa0d4414083c3021d023e01f8173019e0a1420b808e89972c1c2418dde811f2c1c24e4061882e40ec24e403f82e6033c01f839f00c206c400b80fd099610d426687bb011d13366c48d8f0dc6365221ad0050962140c23383010082304c19484348997074c030c4971b9900fe0b9803f00c1132625884fc83e3367c3218da6807f0a140b980cf099219fc01f808f0c8637fc3718da6811f375c6e98d9f0366402a01fc32f01fa401425883a509ca140c2d3803f011e0a041d88397078607c41b944c982e6074c33f428582e600ec0d6422d8c86373a0cacfc3058a3a6a0b9c9d902e60654067803b045a00442648285088e3dba264c44719cd130e74584c1a0163e6a25ec1d319c9104e8058f8c87970104233417382e606541e58413092f06c411c44138c8634540b18cb687970f2c0678447045b08b40b98195019e125c6768ce519d6169c0d983a5032e104c65d449793ca33aa1e5c03b02e6125c2314173832a033c01d83cb02e6111c26041738796033c2238195160e00ec0b9803b19cd0f2e0ca83cb03a62c1c32184bc8983) (ReplayFast.packedGroup 6 0x244023816300b200ec33e813f03660e04805902308260fbc3258aaf0dc216e209fc1790362130209cc85303d204e402c8f73000e1d8c675413990a6016401d8f8901e70f240a18350818334c40008cb280ef01ec03b4091818202440238139073e06cc079849920160bb47bb40f3836602ec09f8499201609844b880f2827f0ddc654831d0ce104e642980908183024402381630366214c22f8d5b19d200240068e2f12e23dc2048c059008e02ec04881e9205205ca048c1ed02f1011e02c80471d1606cc06088531a6e000465d8387027e3a3a023c091007e00ec02381b3027211042888a5f0192013209cc0c10122011c429803f007604e442981b306ba0514006800101d22cbc67141458506355209cc38102720d8c1a683ad03b504e66ac80011566339a023c091018201640238d5d02f200345598f72808f00fc01d803d008e1104084c51114be034e0648138808f00ec02c8f89007e011c71880d300223dca069c3c917c612d2023c1e9023e02c40ef83ed03f6402402383ad00f60b6408440918182058c02c803f1f223a240d981451ab600347b8838101220004069848519d1024602c81631f2200fc0a28d5b001a3dc41c0803b036602445978ce8812300347b8809102a105160b1805910a63e42060c2bb00b200fc179836706620df47458e8d0366030410c841f09aa051414e8d3700023f746de807486fb00fc02c803b0962401451b817309ca076c220433186ce0164742837d1aae0d7c198800d07aa38ac43a8f6c86fb01644298f7e86cf0bcc0b18f7d17163e4a1afcd5700023392198c0090992355a179c499057601641988f7f1d1612c4802846709ca0bca1abcd150002360a198c05902c63e42179c46d07660fb41b9837b06ae0d3c7b942bb82c600fc01d82bb05e50bfe53a86a70c6a4242179cf871d0e3dec1988f8a8577126415d42ef872e0dca15dc03b00b23e220edc1b307660fb40c08aaf03f6076c818807882a30aec07582ff02a1058e324816283db06c426141799aba0004675416382c607b40bc81b310a6402c0068d6085db0034130cd571716357a0f6c26103da0034252426190a605e20f6c68702f209840f6803f00760bcc2208641085a29dc24a8263153e3a3a130c1ed00b200ec7c482479ede0e047b78143069d08ee22b836483db058c80f800d094a07a48148641208a3e7a0bcc0590d61058e343816308de016401d88ed181a1ac41d185c30c3d058e0b186f9080a05e20b1c1630df105e600484a482c7190424f412b9a0e00046bb40ef99063e4a02cc23b01de150402c40c9816641c2039c5a3095a103202cc23b01de1444821823b01de297c2368a37092a144401f803b03da032402c807302560f6c12a8643014e04744a79071027605e474a412b94be11b451b849501fa14ac0958255069e0d9c20b8351030a0dfc1be83f3014e2c1c59a82ee825728dc24a852b18a501ce52f846d146e125428880fd000204e4095807304aa190c0538e95025b04741358a0f129d01ce7078b1715260d940d5838f00e504ae0958255069e09741b3841706a206141bf837d07e6029c5838b6505dd04ae22c812a80b3032401d803f047603bc0f68a5f08da04b402c8163048e0954130907b051b190c67c4261829e3a4a123ccab03620f020b1c14700c9016611d8a5f08da03f402c803f029e0ee2096ca5f08da03f4000812d02c638e412e8d6482c7058c02cc255181a01620b1cc0d1a5d032601d803f047603bc0f682470192058c20b82ec82c728dc24a852b082e121a064c03f047628dc24a826102c6338c7b681471eee3a0c13880c882c700fc11d8a5f08da053c0b14261829e38aa123ca5f08da28dc24a8001025a091c1308b0707bd09861b383cf06a2105c1f683c3068e357a123cf6d181a355a0f6c24704c224e412a87df03d9098651b84951ede339c0a7852b1ef5091e00082471272097425e42479ab207a48148260809b054c8388139009a12440384139a0e214ec09c412d873a118a077c0ef002204b401f823b01de001c1af824718ba06c458b833303f608040cb82630c162c1c7514247892e001c67e8247051a343454a8cbc86bf1924096428d801a0e4c0a9828d09fe17a4838853b06b504b6077812d000e33a4199820120763e4a0d7c1d31f0104b609681af0c8210f41af41af801a001c30f8405072104b60038345007604b401e81ae825b10bc67340ef81de04b424b813084470f2439341318c923172096c12d01de04c41118ce281a712440694223801210146aa4131825a03bc0988ce90362002414e8d5a8263088c30f40d38262055c0a98071022a024c27f80d30135088e2eb87df0ec6093c111442f880a3562096c0ef025a10bc24b8c5c885f04b40778f71085e33a41c1848590ea38ba217c1d31ef904b6324812c87b7190c72043c184da3902096c0ef025a338c0d8908705db2c1c7ba412d81de0bb40968649007638b41e0838310e90f0601d83da85db03bc32482ec8773125c65642ed83a638ac237816399ca0ee43b141578a16055c08a40ef800603bc387868901df08ec07782ed078203f409684850c86395c12a800116b610bc0b1448588be04b63248641025a38d21e0c3c1090a127407e8458890b3dc4218848488b714e424943c18c921a1c1e4835108b641ba176c0ef007e0bb41e0800103a6)) (q (ReplayFast.packedGroup 6 0xa9c1388f9f1f46081c06c42a780ce409c284427f8eb209c47cf85e32039089605d827f00cd03162d380c506c104160338225008e04146db8067044a011c08286fe82830fe44ca410580ce0a9c1128047055604147398f3309c24012082c04707560ae42588a37028227640828f088573190c73542ab80ce0a9c11280470556019c11282a704e2011c81386431e110aae78588c51e650a9e8228224818b168c0624225844a18745c5822500ce0a9c2d18b3b155a019c0d9895b0a110a9e1d28aa90a12081c14c80d91f450a661389026818b030c0c580c4844b1884033822507ba1a7a112c2250b4609b213fc267118a2eea112c3a503b7019c108826683732ec417b906a81b30fe43428bb4818b0364062409187c60d6a033c06720b602443124161874a2aa2059c3a504cd024603385ab016602440b0836102c505860488067016616ac1b085728123019c04881b9074e14245da87fd0d16002c0b041b98b561c9c32186470792002c6c3409180ce16ac1d58091074a06e41d3850907f22ed427281db0ffa08141e982a520ba01b20dcc5ab074a190c323872704fe320463e8f371d5e0f141e383f9176a139481f8e5f0ffa1d8410287bb07120aac153822500da06e4238427f8b56191c54d8ffc845f085c147837b07da0d3c1d9821388da09fa033c06703cd02963218f5080cf019c052821300263ce2109c067014a190c0098f50814b05b403380a5208a190c7b3897f0bc60f0c6a981f51695019e03381e6826b12c40038a37002210d2033c98b0166019c0f6822f1e720d8409a8bb509ca0bac1b68212845f190c7a8800719be004419180f680cf019c0f3c9491b81014e2589005205a28dc61280530d29019e4c5816d00ce02965c5836b1e8618ac1fc853680cf079c0b680b3073e190c7138019171609543dd846d06d603dc0d5834f014a019c1178cde83cf02cc0f641cb8c862a82059c0b3024a072a0eac3af03aa0d32092c1e70249072e0e981cb1b823d1c7a2829914463d0a14cc5a31535072e05985a3056a0e94092cbf50b46071c0d28305039609f414c812504290ad60e98244816716bc0e9809080ab02cc02a426189060ae2076c4db01d9095e2ac82d284a314c419240fb8bae1cba055c4610155011e0bd804681eb03ec07a405b8526016a101c145058e01ce253807283fb16ac1b041ed9e82190c7b1416d82da07b47a3416d8c8e2a820b0cfa10bc6358a09cc6ff1b6d041e1548f0c818b141427d869081230244258810304ad024604883ab02720ed412b80c5020e191c75441078c9e0abc4488a6b04c1031606282b50bda0abc44882a8818b16ac0b080c5020e191c6d441078c8e0abc3fe83a71d5903161618621055e04f404a810703f6080c0fe864302da1cfc5e98263193e228c0628495098a094410b83130b9625ea09cc09102721a7a15ac6471ce90aa63218f368273024409c8256830304fc1b0413982720604136c6470c863fea133c6470c863aba0c0c3990bfa16ac1d58145020612b404d83950b9a18e44f38c4307da2fcc0d583b309ca11a432685fb03ca060209cc1390c8e09861d38ff882730eac1cc82610eae1da4053813884c3051428483790551095e04882458c8e07b63218f6a83cf12c42d182b481230244258810307560b147a0409181223c1c6db8e6b1de23c3405b8eb11e16079c5118f0883cf0e641bc80a70552051627d908a81230eac04883b5028a18740edc3f914d627fc7484145828a18740ed80b7074e3e820edc3a71d1905166e08e771e8e02de1598890812302442fe8aa1016e05147cd8f9d1446374a05bc0b7001a076a05bc173016e076e30e820503be064e6b1863f1ac102de00480b682e733c431f8cee816f187405b81639eee04b631f8f78816f02dc3fe868b176902de10283f91d2238dc3b083af03ce0174304853700d601b412b82fb016d0246048812d1e863e640a2c1cb20a226ec05c412d95420de459d4091875602440968f99027f1d5c3b48139895a311c5f980e2825b04d4048818b1676029e06c83930eae1da4256868d06720d6c27d82ca8123142409a80912076029a08ec63f1e8d0246048812d023a3e6a09ac5a70b563d0a096c509173a04761548aa0814f35747a0834903bd02462bf813309f6059a02cc1b507160cb445c404b80961924026c04b008e1c7a025c04b008e1a02025cf05008f012c02c8091007611e4023404b808e00ec25c8441026a00ec023804b09721104048816300b200fc053811d0a22297c069804d007a06c4060411d808e01640b180910ee9029e1ae86431fda28dc52f84d308da396c12a80a7023a055c25d404b809604b409ac09102c601642a084b7001210146bd412d808e00ec25c84408183190c1ab404b80960244023816300b200ec06084410eea1444802845c8183190c6df8138809701640238091026a058c01d813f088204fc0a2812d0182012c122412d94be11b451b849504aa190c053812d1d4d05160d8826d162e3a9a09fc2af03c204e412a817d162e385209cc0951146064c11c41358122011c0b1805903223a8409a8a95208a3faa048c3dd008f024402381630cfa05140d98139070e422453b8aaf0b7616e4360864b04ce1db437085770cdd04e609f813902a200340038c8682a335540008ce2828b04fc09c80591ee600346ae413f8272) (ReplayFast.packedGroup 6 0x1468d809503f6281439f8ffb035625c40078e5e80cf18fc028805d0b56190c0968f8f0016014a02ec05101fa0b0c2fe85ab00ce01747858f8d1eee3e8c27782b31c023584000800919de38d406f822f15a60ecc19a81710c0a219a02ec5ab0ae6023434d808b0c8e020c7f48d1b1cbe095402e8726811700240454083855e020a046c0010d36022e1578647010738046c3406780a216ac3218083025a022c0338aab0c7e01ce2d5801519e238dc7c7822f0e4e01744ba824f1f3a01cc24082bc8117000431f8f0d1ac60a7411581de810716ac004812d00cf2c3c029c63f0446358a028c0150b560b1c25680fd065e0c5c1a9808b0511005600a80530c4900fe1b98501022d005600a808d00ce014c01f808300a22a72041c0831cd2398c19f8e6080a3143c8024015811a014c06280151e8a3e8c0ff8ad2802b18fc01f8189018a014c04680b3023a07fc028803f002a06247d084b1204e098c00780050cc219ac06b8aff14a90316029808d055e40cc12240b380a6019c04cc2671551023602985ab00ce058402985ab0166019e05d808300a602341df805300ce023401f818901323e7c7a280a798ee3e8a04cc03f0312026432388c51ff902661768f66811b0d7401f80670176020c04686431d6a0a64113408d80ce014c01f81890c8640ac7a1810f1e8d020e01f8aa3007e09e416a850f094e12b40b3853f0136101c225837480cf00fc2d5810080a700fc2ef81d90b3d00fe01f80671be200fc033822c807f00fc0098014807f019c01f8b050c8e00fe033803f05963e3a01fc03f0b46019c1ae8147207a014c0418195040e3a1c32180950ad628dc0b24083807e168c81e806700a6020c8158053807e005409280671bd100fe01f8053013100fe0298067011a00fc2d3820e807f019c029835d011a15ac51b8165007e3e341888094811b4114029803f00ce020e7c688c51fc9014e09a904500ce060401f819100ce020c32180531d0d020e01f80670c860a647c5403f8106019c01f808c8107020c2d3803f002a019c1d28fb11fc23a747c680051a0e049c2368a5f08d2059427285ee810700fc041809980ce02367f486471f19020e01f801500ce00146838fb11fc23e347f282ed024e163c0b2403f826a19f403386431e7a38145fb4015802a00fc041808d178a1892041c015014e019c01f81b9020500fe00a8083007e019c04c8f26814f0a8c053409980ce026401fc015007e020e046877c807f020c0238015018a00fa063c36109061df413084a7095a0db4048809a814f031409f40998c863c0a041c0150132029c046808302d22f1418740a781320054033835d1eb616ac0c581b9000e0e4c09f87570022341c2a584950ad6393c05380c707a5026600a8099011a020c5e281cb02d3085c147841102d106e60fe8014826b019c0c04099826a019c04c81818c7e190c7c740998132005209ac63f002a019c09a8181018a3f9a0c0c06703e216ac81e86431f1504d600a85fd027e00541e885fd002a019c09a8181054e076a0c0c0150bfa16ac0c041a1880e0e545b0410f85661ff2081cdf1021e18fc6f940159716040c00a806705d6373a00ac1b9036e0684081801504f2058200ac1b9020606dc0d08aa9074a167400a41b98342040c0338f8d1d0e3c0c0dc85ab055602b20d0c10300ce06841898f8a8343040c01f81b7155a00fc0db8103034207ac28782d504f211ac2cf8469095a0edc18141eb83d618fc1108eca83d70bdc76641a1836e019c0d080bd154106860db81a1040a0bca0d0cf471d9a25cc1f68e0503d500fe08180671f1a3c0c0d08f3d007e02b20d0c06702063e3482d80ad8c7e3e3a00ac26f0a0213dc258830108ce1364056814b0342005420382ee8207040c1548313836e142217dc6471fcd0aa608180670719040e08182a905d706dc31242a98206019c0bf410382060bac32381b705510bae03389808207040c01f82eb0c8e190c75783a50b4627947fd42eb918a040a107c3a51d39040e033810312b206dc1224103a0b60bac323820e817b0b54287810317ee11a425683b7017a2d82107c643040a0bb40ef8eef1b0e143c2ec8473041d0bae82d82ea8443081c4f2872308aa0fb47cd822119dd0bde103872308aa27941f68cf104423e72179cad315390bb615787fc85d7019c16942b185621ff216ccb0f05a7191c165c6431fd10b163238df285773a7c3238e86857315cc7b742ab80ce00fc6f442a7821e0a9c7818ef7118a3c92153c0471bd107c63218f3c821f043c6e141db9cde011c73d417182e212820a0c2a303f904ee3218e94820b190c68d40d98ae6058a033c1050276019c2589005146e1394281830109b200b400781db0869019e06c81f100ce03645c581411bae375413fc271042308040cc41418c862a54701413b81b2187406c862080a7175c0e986a70556014a06cc0d905060a9c0338141020a08447bb827f027508461538067028203640e985d70322084435382ab00a63aac1fc820716c610e2155c05b026d0a9e32182a700ce050406c85d70eb2098c35380531d1a0fe410386690c110a9e815806682773e7c09d8e8e83b70e5c80883728283411406c413ba04e0504131813b2059036606c8b8b200a13945da8508837312c40dc40f581ea035206cc0d903b62aa2112c6471f7903660338b8b044a)))) (q (q (q (ReplayFast.packedGroup 6 0x4640d481a70416073c094852d171904663538a070252424a062c119018a046a0aac5a9041a0552081c0cd034a045c0df810d1f2205dc7b88019020611b47b0824f024e061467481e908bd06fe0d28117019a06fc081c0190916123c06385070205074e0c281e91af603dc64541bf819a043423f81be839715ec1a641bf8c86395c12e8d7e834b03340d2803f0b4a192480f815d0c823e6c0dec01903730e0401941af9f32357c67681e90e6105560a98154834b05dc06641a188da0da20cac1471e69010e2ad80428317192470340cb89462a343af80ca8303394412e8d7882d71cb42d4820d0d4605ac11f874a82e307a403f41698b4a0b72015c5a9083208340158c3e82cf12241ad416187020e0c681407584b6196a015c0750056069208ac11b0b3604520adc5950699051e2fe8146829f00540df414b802a25e20a3c107028e00544be414780d200c40838f010c923c6a08fc38114c100862878020820f041c78481071771015e02b811e828311f42004107820e105c08b413f8a1e11a423584d3097615842324135870604ce55d846a820f041c4c2412d957628da083c107022d049634f8aac80af143c02b9070820f041c31f86471e15041e0db8106823f143c069c0d308d104764538efe80af015c0998aa3077612a40de41178d061c9205fc44f017e0992055c0ab0976159408a410d8b4a29d2081c1bd0f2504061fe836281f30ff42be40f187fa14da071c3d9052e038a076c4e52085038e0718a6e81ab143c821407b87da01ec25940c78bb206f413983bc818b0b9c3688696818708140ef40318c9200c205ecbb507f2081483087fc8063005438f806f0062005432380bd092e332205eccdb008e3442037c5ab00dd02ce00a8d0e815b092c0f14083802a3322040c6491e9500c6324803080df005401fca75019900e602380cc8063001400a8031019900de00a815c806b00540664031802a1c9400a804720b600be6648f3e8053020400c4015806e12c400a8029005e1054178837301da119a017c03709621df40568029806a005401b84b1005e00a40184035806e12c400a841505ea00fc17840318106401423382c114ce0dcc0ad848d205a03c401a803904f500a60a982cf153e03c4014827b060a01c2017c0370962085c1478015006200bc39f806f01a902b604180370962005480284fd08ce095c53381530081029e7938f231e06166466a40a39f7219c467c4083806e0e942ce84b108d613e4233847d050200540eb837308a2112c80a40538b8a17ea022c11f014500de00a8045014e02b40418053014e3e8c02280371e8a168c7cf8c7701663b2a053c1d30089020e02980a7008a020c55340a7808a020c00a80a7015b086420f84ad0119029e02280830a1209fc01b80450106072a029c015008a014c10c84ad083e097c046c2c906760b32029c643011a01142d181d30166014c284408d808a00dc15a405d84d62a4c0fd8a0f00f101165c5804480a3190c7b34045818e00dc02e80451cee3a2c7468051030e32ea028ce8f0c7e3a4402380051cd5011602e8045006e3d0c7cc8f9f04e219c46768509008e0014784404580ba011413f8f9b030e126467780051e150116022803700ba3d1426881ca808b014402e804504fe029c7654045a05240040f282a50089014602e80371e723d047a280510c7e3d1c046808b19ad023679c8f451e7a18fc7a3801908da30340008d4c80bb0174608805d011a190c32384d11d5d023602e80370c86399c4638e8080bb00dc02e86431ece3fdc3238ffd008e3ccc58b81b5000a345a02ec03700ba134454a824480bb0174321824500a7231c5bb405180a6014202ec05d0c8602344638ee70e9e332a046ccdf1ea23d8c045c143024d020604084cc80bb190c54a8f5100ba014c7ad80011aa641bc039c4e500cf1334235405d865e0232029c59d002a105456d83bd0a020a24227814b094e0dcc1cd8a710469014600a8415209e12b416884f7090201741dd40378b5600dc02882a300e501460fe8037802a00dc028841f2031014601b805100ce014c7c585ab002a0d740598ec9035e3e8415984ef15a627fc08681fb0ebd019e01b80510c86191c0e98ffc806f005401b805120b61422028c5ab20b6014403380738166030a033c5ab06c20142029c3990b56005420a904f034212b4172405180a2416c0338aa880a316ac02880b300ce416c02880bd02c601cc005800500a63e347cd8d6101f233ba029c0bd015a058c2d5805280e7416c028806702c616ac0398f9b1e16022c0b58cef03f6077c6b0800912ea38d2045c0bd1f1a16ac000808b1ac101ce033905b00a2058c2d580c502d607ec31f80bd1e1a077c6b1800900e5031605e8b0f0c7e00042d58d6301170f2404581d480cf01442d580670167080c00a4067a0b6014405e80670016001432180b30c8e3fa47fd8d8701f2346a059c6471f7d019e028864320b6191c2d58f371ff60b1c0a2806702d6346c0fd80f70492078a046c067058d014682d80511539022e0a280668107053c00a4067895a129c00a82f906a50146033905b00a20262033c0fd0b56005420a904f094e12b4168858b05c9017629e8ae280a303f42d5805108420504028c01500a2017403380831f1a3e8c277800515a60ecc0fd83ed140a0a3c5b08075094e3f72041c5730c8e) (ReplayFast.packedGroup 6 0x21c2e440e599360e9c36f8ca103ca291c07283c316963292088c1690372056c3248ddb0dbe003408840a9870e06ec83c802520ee16e204fc023013e02a404581b715660c7a054c1b701c618b204fc9a70047022c0118441013e0bb408d81a107ee069436f81e50b920e9c0548d188343046c176819d9566067208dc2ed023606841fb83b3034a139482183a71f7906861d382fa82370bb408d83a705063eba0cec3a71a09027e0458023013e11020c5cd0502b7068400c409f855e0bb404f815b03c60fdc0d282df0dbe07ec6888ff303ca067483c8fee82b7062c04fc09f02370fdc1d783a90dbd027e176864912963f62011c08b0046027c1ae811b02b6191c666807d074e3bb20add05302b60f0c156411b8236191c0718ed482371434829903f20863b4470c895d1985027e011808b013e2acc17683a70c8e038c08d8fbc813f0bb404f41bf8bb206fa04fc1cf04aa0e9c65a839f0c8e3462029c32b0ddd008e0458053004619247678cc7032201f42018a75050d01f61fe85c88047022c02983ab03921924157815d07060da45f185c906ca14941fd83f1097e073c12a84750e7a1d0c36186d7079a01f4323802309e240bc04f41cf839e07ec04a41c98c920bb41d38d0c80a7004402981c90c92386c12a80f71dbe191c8298ee483ab0ff410287fd01f2294c0a4c609029201b20e4c2ed0c92191c04a81fb0392073e45190170305072612a8e5912963952029c053039207362d485dd0b3d014e17680528393192468641bf99ee1bd48268d128373192464e41a78c922b520d2c3f713fd04de72a8cb11ca60ff483c408b826e06940458150830b191c0c241a58c8e04dc04581858c863f5a0bbcf790c8a3dc20b5c64519e105a63248612826f022c01a4127802a01a2045c94b20b6022c6e681271ef602f47c041278116416c089d01f036e3df2045c031011625e205ec3f9040a10e40f28760811700c4339810d074e05a43248137022600c4000800d011605ac00c846d017a3e9c0938fce82d7134467e408b88820dbc1768fa701163f3a0b4c1130062110a09bc031112611ea089c031018f06dc50e40c587b223d2055c63b0429014e3248cc68067224c6bc402b802a090200bc02b00aa0054062801700a600cc672835f000e03cc7b64033802e015400a80c500a6031c7b6810d00320f54019401780a6252c02a8169018a014c01583ab020e02ac1e98001000e005c6aa810d003206e46ae4017800e0434079801700321a9c1cf846d1c5240841278113026e19540fd81cd161105a6029894b0056031402a8053018e019c272901319da2acc7ba415787aa0d8a063c05305060152062c053005603141d3864300aa005479083ab018e0f4c157824d1ae607840f2801900ce2d2c23e8432818f134402a40c580a6252c029802b020e031401583ab00aa014c05583d3000e0004086864300320e7c236806709ca031c83785b11b05031e3218e41156a35b2062c64300aa0434141801908da031468a85b119f1031620b8ab31f7502ae0008015146e297c28880030212031426984bb01560adc2bf8aec80a7014c02a8015018e05467c2863f1f05031e029802b018e0544000800702ab055c31f8f9b1eee05546b041579f3a358c7bc8155879222320a8c0530056015408a812b874e142208ac1150c7e33bc3b784271eed04562138114818f014c01580c70002001c05c820d0a120fd4095863f1ac216cc7bb412b9ac616cc7bc40c7874e0154029802b0756142406381150c7e33bc3b78f76822b33c43b78f788227077c0a84053874e00ac02a805304da00ac02a80150c86191c7eb8bbb084e15cc1c0876f0be2044a029c6430c8e00547eb8bbb07ea0eac2d2859f00a615cc2d9876f0227361c0008d1a818f16942cf8053802a014c3be84832086156425d84d509ae0d6c2f286528123051c78f402b80aa00ac048810d018e3e2400a8f7b0506091a063c0550056024408680c702260f4c3218fe1073e0a0c00c8e4f1f6211b412a9021024e04aa089c0550122043428884d1041a16a45ff815502d60a540e48114818f00ac4c0409180560b62029d0430efa156424184a900a60f4413081530136106c0484053890616940b487730cc60214356865b0ca60b8416d82e3018e0a841aa8052818f054c089402b80aa00ac063811b8a1a0bf43c940c780aa031c00a80e30bb2167c2d2811b1f063e6c37a8f76823718fc08d8f78818f015432180e30bb200542cf826f09ee1404063847d08ce12543238fbf203610b47eb4129870604b208dcf9d0dea3e1208cc6471f8d040e02b813e80ab033482d805481cf1aa409b4055874e0152054c019043e2d2a02ac129022e040c06680551efa3e1c00c86a708da02a47b88c0d06a2356c1e18b4b03ca07dc08c85a502361cac82380e68233006423685b11f2102a606685d7001a41346ad8f91000e07a43988ce880ab04a450a8055020604a44d180cd0bae0064236864302ba3fc41fa835107862d2c80a81e5047a24a405486df088102a600c811b02323fb43f580a9070229a202ac1030252045c00680cd00aa110415786431c0235fa094c3a70c922324324810311da190421e8f9e81cf175c84980e70d2a06a410583e680ab1a9c00c85d7001a0d6402a8b4b202a055c11e81f918360c9c15b852c82371a9c2eb85a502d2)) (q (ReplayFast.packedGroup 6 0x41bc109834a81870334061815b18d5030e324864119de0e0c11d40bf8832023205ec6490c8628745c58ff081733a5454a8fba80ff01fc6d540ab8b2202fa048c5d72029022e0838090810f041c78f4017802e000a02ac055000500fe09c803f000601b63418ef9009a1c7201fc03f05060492029c4dd01a100fe00a803f020e3c84083814e807f000c00a897d2076262c0ff82531e163bfc78381990cd610b2011c0151fad000e001803f00462ab201fc0030d3e008e04580031296041a010c4a51ab500763248158800700740018624803b000c00e808b004629d42d28dd3037a372a00ec0030046022c32e8a750b4a190c0de8dfe80070e9c045801d0046000c010803f01d201ac1ae8c1d00a600040aa82d8807f0e9c01f80210006022c00e835d00da3074220808703a2414405c810d060a085411b8c4306f604047d081a51f15021e1b183811f3203c47c4406d80da1764076406d8a1a0434812830b1f32030c6ae403f8006008c7ba80030046008404580eb0116000c0118ebf0dde1254010810f178a3de2010c3a70006022c0108023003a01b41ae8c1d007d01b60728f6e807f00fc029c1d120a202e4182836306f602ac621403f86c60e047c48f91087a3e62010c0030116008c066815d0042414c0434021870231941b28f9309363e7a001c3a7007e000c0458023088e191c321808b1f623f94010810d05a500863778c65092a008451b8fe2807f000c011801d011600fc324864302ba3f6c82583811fda074405c88f7063500fe045806d0c92190c01f85a51fe231947f64003874e014c00185d9011602f4321859f0b4a1bd47fb40bd8bb23194321859f0b4a09e41768ee680a7000c04581a70bb23194324864300a6167a001c08b0046007407a80030002033c6b582b10179033e12e8647019d03d644980011ad207546b540f1840a1e243fe40ed81aa319428440eb882e3dba06ac0d5209a3e6a06ac63f209a3e72067c1b71c8502f60db8d6e80db008c0ae40538b4a3fb2011c0070039008622082ed1fbd00761d3808b003a01b464c802300a600846e581290c4900860298021003a01b46ea84270115014e00e806d1ba201b400e88da8043007403680231b9e014c06785dd0041014e011808b003a01b464c80bd01aa014c6e540bd8116007403680231ba202f45108dcb0396178205ec01d00da374401185e101160d742ef85130fea23d45c883ed08560f5c2c085690ac2294c6cf801101e901b61d3808b00da111c0458023003a02f403680eb07ee1724072c0e51ee903ae676843d19d2134408a406d874e008c03680bd011600741ae80eb01da0e0c0298c2906c503b60748f6e81d7008c67380e98bb20082036c01d00da0734142406d817a0074011808b07fe03a41c1806d019903a67b7807d02ed01b61ae806d06c5039621e8f70817b022c00e80e504660e9c07480cd14ea169405e873103ca0afc3a640bd817a3e62074cce9087a33b2072c023019e120c06a8a5f05b1033e011801d019a01f4142409f82d633a2043cf991f3603e47c8406d87da1fd4614401d803a008c4d3862500d70e9c268401d81160074223801d0046022c043809f00d6191c036406b810e027c51b84950dde0e9c035409f8a1e07342358495036e1bbc1128053037d021e06a80110906003452f8647030101b67d98ab31a1100760458023003a021c32483f701fa0ebc03683b2810f022c00e83f7075e0ecc1e184e5171a2d2c1528b68803b022c011801d0c92033400c846d00fa3eb41b48d0080fb144c3fa81cd05f901ae0c58fae803b022c324807d003a0e9c3bb401d87fa08143fe82b106c601ac1248d11003a060a03ec94b087e29d42d2800d026e09540e9406d8a3e191c390904b1a2231a46338545070a10dc27940538a1e04d2011c02300a6022c2208cc100da3afc4698ab31d8901b66608dab00da01f40e68ec880fb1ff406180f080db414c0068d3b013e3b1a029c0230116014c0368dcf00fa37441d380e480fb171c1d38dd480db008c029808b019e32640718dcb17c60f0c156861c80a7008c045806d010e014c03e80eb19ce0694678407d81da01f4074838320960672076cce707ee0ebc1d983c309ca2d2c06dcb8d053e197a029c35d00a6036c150837b06560d9206dc94b18523e2c07683b2810f01b4045802301c6021c06d80eb80fa0e9c54b40e9874e3dd206dd05306ba0f541b284951789021e671808719e2044403f408799c6177c82986f519d501b6045802300da021c0b788a90509021e4a580871f160b7c7c940878ffa0a94075406d819a022c011806d01b60d7482983d502020e9c7ba8f9306e23e7a036c0cd01b6414c006894b010e01b40d74087810e3e4a06dcce901b6338c0748ceb20a605aa074c35d01d208ea06dc0db0ec201fc676894b19e101f61ae83fd0ffa01f40ab810d04d104462ec81e503d2321c81283e10dea14346758cf10436043c67640f1801a0c6206dc1e908a5021e061808680db0ff41028101021e1d8407880f920f2182403680db0451039620b8dd481533e6c3208f90813f0e1c6014087801a356a011c023010e1104324840b1b5e325c829850d1b6240fc4ae8d8a810f008c045809f02220abc0728087058a0e9c054876f175902a61578e010c8e34ac0068de2810f0d740bf8e010152252c141810d1bba) (ReplayFast.packedGroup 6 0xfa44468a47015a124c7ae80531ebd020e00480130a22050c27f84e500d6006435382510926137426f8655049e192471180831cfa0b3c45481e6810741ec0008cda8103004c041801300fa020400fc019146e11f400f40838a22020203ec09d1bd203cc00980a480d701ac82d808280d7032c02ac05500d601f4048406b80fa03140714055801e01ac02a4091802e175c826806b03ea004c04840e3802601ac02a80191696003c07240c580d6002c02a404d94be28dc2698511003f175c353859f171a197c2b1801f03e6027a009c013002e001c0268cc90026005c02680071b3501360098047028e0314045804d1e11031600380c481bb17e42fa844d174d001e009801701ba00d4323800681bb001c33e816c81a700dc0b64007800e008e0098016800f008c00380e31bd1001e0118283000e338400a8f590906410c23384e5092a1d4c8098f6520763da2059ce8b1f36103c7c440a799da3e6474680b31f3d01667ab86431e75008e2418015006e008c01d804701162c1c02c800708ce11dc1ad83c301a6029a051c6430069016600a8037008e3c840238037029d008e00a80591f0a008c02cc059000e346c3218cf080b3016424b803480b3120c23484e5006e016423384950ea60d94798837b01460d6c4968f2881af005406540d394860ec2068c0351e75032e3218f568193041c77a40c79e963d4c1c08f5c811f000c04740c5807240f2001c0030c4902e66e380030c7e3722001c003002a19fa001c0c5036e02e400a81ad018e032460e80030b92001464c40c9836e06b40628643082e380a063c0c5018e190c6ea84271b95031e0628de1084e380a062c94b017102fe1c081328173079c05ac037008e00fa059c4a30ea502be00a894b1f8d02b626d84928037144452f81090192006a055c511160e019a01dc037007501fe5a88501017d01a60db80c51e95013601b803080730134324807f006e01a401c807e813f167481a404d8b5200bc0268f95006e3cac02386471fe9013601b804d0169024e01b8f0f008e3eaa03fc07f012616a466440938b5223c203fc5a9005d018600c8f58806b018402380350019018601b81270019016601b8194801b003402c804702a1016600680371e01010e01b903b00b23c72006c0430072018400680430002011c559817280c3010c02380cd0086003404980ab00c2027c0f480470eaa01fc6ec40ab808600340748060813f011c69081ff01d20c640f140938086003404981e900c2011c081809f023e3e7481480a31f41027e0b889268127011c0c940618072011c0c98047079e0b62021c00d006e1a047828107023e40ec78340118baa108c47b82c8801b00440068037008600fa006c037002200fc04f8093001a018204fc037002200fc023809f01c6033204fc093006e004401f80ab008e07fc1998007013d02ae0498037002200fc0238233161d024e0088037007e011c31240118126004401c4093802200dc0344011802200dc77f8043808e058a008c0e320861df42ac8483001a001c00880370086022c02380930a360f441508a330a6a194c32d8677083a2e6c2fd40938906051404980ab074219d40b386530cb21ab42f5821d0536174a049c4950171010e00880370efa1254241800d00860f4c049804705420dec1b28d5702e23e12049c0371c3a351478180b300323c32021c00d0022001c821877d0ab2125424180430976135426b80d10cb202b4057824f0126031c07b8f7e818f1d4c0638e8a81273e0c3a98f9a803700040a28153079612bc254809b0126006a063c2711366032a055c559013612ec055828a818740ec6a54043800e034c0a9804309f60f2c23084a9013602ac20d835a817b041c78740b9806e022c05781b1210e3e043a98f98815f321c4298cea815b00dc7808ccf0ea63c1a054c63f1f0901ee81e85db0d4e00640fa84450bea11f4306812f0cbd00de0058036804b0e1c0da9079117201ec01240a38bba28e201bc005006d016e32380238c86008a01bc0a9006e016c0098ce280b700dc0548013051900de054805b0026028c01b8f6c814705740b181b71ede105c7ba8f77160e048c7b9405b802602a401b80a9014602b40c885d700b616b42cf40ad8c8e02b47de40a38c8640ec051826b015d02ce15984ef021502be7dc8e9501463ea40da8753070e098c24a80af004d02462eb859f0d4e00640728b4b0122063432a84dd0926162c298830d0c1a197a02dc00f03222c1c05980bd036e016c32180b8817b0f0c00c80e500ce28b40af40b38bae167c3538b4b012206342de8654815f037406b40a9818602a40578ce5002a0ffa057c6490c8602cc67f40a9815e030c05e80c7002a03c42ef818920ce03bc0c380a881e30054010801501e60a12063c1131aae3dec0078e2b07921cec1e78f7c817b031c00a86430c9202bc06180f10bbe419c05e81871fd903c606380150c8619240618d7f002a190c32480bd1fb6061c11185a31fd9031e05780c3018e190c6b98643143a03b61e78fc4815f030c057803502a102be01a818480b7177c00c86a7160e3d8421d805b015e15e406b40e5862a116a061c0e50cf6039406180f101da03d467383c9148e22346768b0719d503d632180ad0522345c1e48b07111a3452078c1b701db05cc3238104815b0804056821081cb2acc06140cf8792))) (q (q (ReplayFast.packedGroup 6 0x1ca014d06f1bd100460148047002e0cbc0a08067050214340088de8805300940238001002e004c19781410502160c31a802b01f637a4030906e804b005c023800100263adc1cf80191c4211b40a6902080030004023801700520d0a000c029002e005401f8ef3017a351c787903b00023c4c0128cd0805300a401680150062010c6a44031820e40ec08f80a31e5d00b60148017002a03240198ef48053005c0238019065e11f4014809b025e1aac01640298b0600ac0148de88057006423e86a714ea1434139809f00cd00a600882ff07ca0282008c6a714ea00542d680670c7210a2001c037020e000c0238239036609b2001c00f006e041c03280471776000c3218647001e00dc08380470012080420b8095153a015c7f4400f8052041c0078011000a1f12008c00f0052041c008838306ca12540158de9082e033c0058d50805700441c1800f06ca12545e2816c80530044559800f0052014400480bb00f6079c000864302da04246a9824d125500a600787c48023003c014800700223d3a014c0290122041a014c007001e00dc7a780370023105c046400f802e002400780030ee6281402a81fb038e005c3f48120801f002400b8bf504ee071c50285a500be085411b823101c2173c0c7837b0ca228a2004c009002e002c003800f0022002432183a701263ec2008c00901b20e9c0148bc4801f003c01e80110c86002401d811f1fc20f245238ff712960c82008c009021a00ec00b8005001e00f43238643068a3fa468d83c90ede00447fe400f8012003c2ec904c801f002401d8017007a014c015811f002a04fc02e86df0c86079468a8383008a06ac0078030808b063c007824f008a396a02ec59501fe3b9a029c009000a005a01ec00703ba00ec559803b023e191c0048017007a00146498b07036e323c20b8c88807b002400b8005191900ee01e801508f6002c01d403d80b6014c0db803c80ab08241058084807b005432180ec8077052c01e800980120174041800900ba00ac3238007006e00ec02a803f020e3c5c61f807f07862234798405580762c5c2ec81b10b3e09e402a889307d5017603e80098012035c015800900d2191c01b801500ba011c027808680bb00540278fd48013002402e802b006e013c08380470c8e026400080691a3102663238037020e011c4498d79082e361202ecde90012001c02784171e9e337400083cf1aa100260158009009e017400384171e9e0e0c07f8f6680bb00dc24b8106801301746f4802b04d6002408381b1032d00ae0158099136d01ee321807a813306dc04c408d9bd201f60db816c80f708141fe81490ff900ae015807b00fa001432183ab197e013c3b78eaa80fb001c09d407b8056005c1d5807b082e013c73f407b80560eac20b807b008e191c0278eac80f7013c0834059874e00dc0b685db074e017402c8037009e05040b6832f0d4e0a0417f8635078617d41d8806189ca036a02cc3a70026034a027c3a7009e01f401b800700b23ce481d811f1e810166013804f006e004c122404f804e0024009804f002a005c02d80d0809f005c003804f00b2004c2b94059806a3ce2027c11f079e40ec55980c102f100ce08f903b1df5002600a807b015637a401a808d000e01ec01380ab1bd200d43238059009e150400480331e51016678880471f65013e01a8647009e011c728889304aa35e43ef80011a11013e7948b070a2202fc7914027800e016401b8061015a003c0578de9038a1cb44a581ab038e0aec15c8161023e013c0138d02815f0e9c02c8037000e02bc7a88037000e0cf2057c037079e002c05040ad80b201f601b83a700f901ee01b80ac80c3016401b8015061202c40308de902ca379474b80af129604f415980050586003c67d82e9016a3912030c3a70162016401b801501723ae473c8015006e001c7a480b702da018403d846d181a353a05ac0df105502c602c80370006111c056cde90157252c16c409d802a034202cc017013a11040558059008e015404c4059813a005402c816d023e2c1c0f640ab93160054006801501463c8434f8b07023e3cba04ec007023a001c2208343000e00d43218e9500ab00d436f826b00a902460238090812700547d484171f7502460038572811b3c640238118810700ec02d408184ea09dc042407d802a0162010c409012d007600e802080d7069c0774069952a00d2032c2530069017601b8de880230eac1d783ed00220d1c046853d05ad0156451817d162d014e00a800700c9013601b802e8097096c121403d82f6005a018ce5b178e345200fca1d14c5006e09883fe8027007c32480130bae413400f801b11e1007e00980ab003e006c02a8f3e803f004c2eb904d0036007c0db8cc8803700dc02380130156045a009c013003600c401a801306ba015403580151b35006e009801506ba015401b806b1b35004e02a8013009606dc00d8059003e3ce47a083810259006e0258a5f08da28dc24a81b7002619f401b8047016a00d401e8107003601340298f111cda01741f680b080a711b401b842d06a23c8c1e480c2807b00dc0498f1900a600f4021c0010116010c6694053806e30346a4404b809601546cd864900aa012c009801f11ea0f0c03480c70699012e01b804a803f37a403e80810c92020c5c682a5003e00240358013003207840f28b4b0786) (ReplayFast.packedGroup 4 0xca444780970b06112451a401f804a070c149801e804b070c0d181fb04b2007e3f4818e8033004c06640158002018a008c00102b9003e006800f006e3312007c00100990036000811680133314000802e800f000400f4003838e063c0f28729140900060038003002a3e0c00080a8800f000c000805a8007000c004800700020364000864703220e9c0078643023e3fea001c003000205b401b8124801300540068009000204ac00b8005000205cc00880010ede006416c80010bb2035200cc11f0023001c00080d88007004401a8003000e190c81d864700023fec08f8fbe8007000c008c17b002e00260b68001800e009400c847d000206dc02c800900ce11140974009804e00240088001006e175c00a805900ce1394014904d0056355c8378f7a80570024053811f016500a66f48f43082e0272013c01908fa1a9c197839f0bae00041408583088a00ac02c806708c2037402085d7002600a2008c0010bae004c0088025073e0064353800b00ce118428680dd004e0f2c014c6d101121a52013c01500123db40758f74804b00140004011800200dc2eb859f0b523ce400080370bae167c2d480a48003005c00080111de6028c78a4011800200540458013036e0064197847d004e0a0431a836a800300940008017008e00440db8029009e)) (q (ReplayFast.packedGroup 3 0xe0c00d4013800e023c0008101209601ac0e68062801701bc00740038022003400780050032002c0018bf500260004066804b0d520d0426e8074802700045ff805503522f4c00d801d00d61674003838317c60d8c21883c307da0ef4031400380020064001825b00aa308400a80cd0026411a00ac0010b3a00e406686a71371000e0018015003e067c0c7401f8002007c0e0808101ce033200fc01f060e006413e401f802a002c002818f0336109200ac001001600640ba8307003a001400581ef003205d4105801f03ca00541e485b307da01dc024401f80f200840384019801600040128275000a007c0fd8019066e) (ReplayFast.packedGroup 1 0x1019a00140238002800b002400b817b00070004001802300da008c01b8cc50002008c0264003801a003c00880030016000400280070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27036 : (runProg 6 (evenMask 217) (s27036,get4 s27036 0) p27036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h85 h89 h118 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27036 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4866,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u21 Z1161 21),Z5406,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1999,Z6418,Z1999,Z1999⟩,⟨Z2796,Z7162,Z2796,Z2796⟩⟩,⟨⟨Z357,Z5040,Z357,Z357⟩,⟨(R u32 Z1414 32),Z5691,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 Z2168 122),(R Z6711 u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3109,(R Z7330 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z622,Z5152,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5861,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6856,Z2332,Z2332⟩,⟨Z3455,(R Z7513 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5269,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,Z6142,Z1821,Z1821⟩,⟨(R u112 Z2473 112),Z7023,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3877,(R Z7701 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4915,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1209 32),Z5521,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R Z6520 u89 89),Z2023,Z2023⟩,⟨Z2833,Z7217,Z2833,Z2833⟩⟩,⟨⟨Z478,Z5067,Z478,Z478⟩,⟨(R u96 Z1456 96),Z5727,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z6744,Z2208,Z2208⟩,⟨(R Z3181 u58 58),Z7377,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z677,Z5179,Z677,Z677⟩,⟨(R u32 Z1639 32),Z5978,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),(R Z6890 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3614,(R Z7537 u123 123),Z3614,Z3614⟩⟩,⟨⟨Z980,Z5302,Z980,Z980⟩,⟨Z1858,Z6202,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z7059,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z4743,(R Z7729 u89 89),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z262,Z4942,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5549,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7255 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z522,Z5094,Z522,Z522⟩,⟨(R Z1516 u85 85),Z5770,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2247 48),(R Z6782 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3260 u123 123),(R Z7435 u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z739,Z5202,Z739,Z739⟩,⟨(R u96 Z1657 96),Z6036,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6942,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3710,(R Z7582 u89 89),Z3710,Z3710⟩⟩,⟨⟨Z1016,Z5342,Z1016,Z1016⟩,⟨(R (R Z1923 u69 69) u97 97),Z6272,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2663,(R Z7096 u89 89),Z2663,Z2663⟩,⟨Z4768,Z7770,Z4768,Z4768⟩⟩⟩,⟨⟨⟨Z308,Z5001,Z308,Z308⟩,⟨(R Z1354 u89 89),Z5597,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2110,Z6640,Z2110,Z2110⟩,⟨(R u57 Z3003 57),Z7294,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z568,Z5132,Z568,Z568⟩,⟨(R u96 Z1556 96),Z5824,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6817,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,Z7470,Z3339,Z3339⟩⟩,⟨⟨Z772,Z5242,Z772,Z772⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6080,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2432 112),(R (R Z6990 u89 89) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3829,(R Z7616 u123 123),Z3829,Z3829⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5378,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u118 Z1960 118),Z6346,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2763 118),(R Z7135 u123 123),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z4805,(R Z7806 u123 123),Z4805,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4885,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1180,Z5413,Z1180,Z1180⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7174,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z366,Z5046,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5695,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2176 122),Z6723,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3121,(R Z7346 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5157,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1605 96),Z5870,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,Z6862,Z2336,Z2336⟩,⟨Z3462,(R Z7518 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u66 Z921 66),Z5277,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1832,(R Z6162 u123 123),Z1832,Z1832⟩,⟨(R u112 Z2477 112),Z7037,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3881,(R Z7706 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4923,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1216 32),Z5529,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,(R Z6532 u89 89),Z2027,Z2027⟩,⟨Z2838,(R Z7238 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z497,Z5071,Z497,Z497⟩,⟨(R u21 Z1474 21),Z5743,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2219,(R Z6753 u89 89),Z2219,Z2219⟩,⟨(R u122 Z3191 122),Z7387,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z693,Z5184,Z693,Z693⟩,⟨(R u96 Z1644 96),Z5994,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6899 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3618,Z7545,Z3618,Z3618⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5306,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1870,Z6218,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7067,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4749,(R Z7739 u123 123),Z4749,Z4749⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4957,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u57 Z1261 57),Z5564,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2065 112),Z6598,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7263 u123 123),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5104,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1521 32),Z5777,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6787,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7440 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z745,Z5211,Z745,Z745⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6046,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2404 48),Z6950,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3716,Z7588,Z3716,Z3716⟩⟩,⟨⟨Z1021,Z5359,Z1021,Z1021⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,⟨Z2673,Z7106,Z2673,Z2673⟩,⟨Z4775,Z7776,Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5013,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1371,Z5664,Z1371,Z1371⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6651,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z3012 57),Z7306,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z590,Z5137,Z590,Z590⟩,⟨Z1572,Z5832,Z1572,Z1572⟩,⟨Z2305,(R Z6832 u89 89),Z2305,Z2305⟩,⟨Z3395,Z7478,Z3395,Z3395⟩⟩,⟨⟨Z777,Z5254,Z777,Z777⟩,⟨Z1796,Z6098,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6994,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3835,Z7629,Z3835,Z3835⟩⟩,⟨⟨(R u21 Z1101 21),Z5390,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u118 Z1970 118),Z6362,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2770 118),Z7139,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z4818,(R Z7817 u123 123),Z4818,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4900,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1196 u85 85),Z5417,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,Z6448,Z2014,Z2014⟩,⟨Z2820,Z7179,Z2820,Z2820⟩⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2182 122),(R Z6729 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3151,(R Z7352 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z660,Z5166,Z660,Z660⟩,⟨(R u32 Z1627 32),Z5895,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,Z6868,Z2340,Z2340⟩,⟨Z3512,Z7523,Z3512,Z3512⟩⟩,⟨⟨Z936,Z5291,Z936,Z936⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z7043,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3885,(R Z7712 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4930,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1229 96),Z5538,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z6546,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),(R Z7242 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u66 Z502 66),Z5078,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u21 Z1484 21),Z5747,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,⟨Z3228,(R Z7400 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z702,Z5189,Z702,Z702⟩,⟨(R u96 Z1649 96),Z6006,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6911,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3658,Z7556,Z3658,Z3658⟩⟩,⟨⟨Z992,Z5330,Z992,Z992⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6238,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2645,Z7076,Z2645,Z2645⟩,⟨Z4757,(R Z7746 u123 123),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z288,Z4973,Z288,Z288⟩,⟨Z1309,Z5571,Z1309,Z1309⟩,⟨(R u112 Z2073 112),Z6614,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2988 122),Z7271,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z548,Z5109,Z548,Z548⟩,⟨(R u32 Z1531 32),Z5786,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6796,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7447,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z749,Z5223,Z749,Z749⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6062,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),Z6967,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3760,(R Z7595 u123 123),Z3760,Z3760⟩⟩,⟨⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1951,(R Z6307 u89 89),Z1951,Z1951⟩,⟨(R Z2677 u114 114),(R Z7121 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z4785,(R Z7785 u123 123),Z4785,Z4785⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5017,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1380,Z5679,Z1380,Z1380⟩,⟨Z2151,(R Z6666 u123 123),Z2151,Z2151⟩,⟨Z3077,Z7313,Z3077,Z3077⟩⟩,⟨⟨Z599,Z5143,Z599,Z599⟩,⟨(R u32 Z1577 32),Z5841,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2316,(R Z6838 u89 89),Z2316,Z2316⟩,⟨Z3433,(R Z7490 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u97 97),Z6114,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2460 48),Z7002,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3861,(R Z7690 u89 89),Z3861,Z3861⟩⟩,⟨⟨(R u118 Z1137 118),Z5395,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1984,(R Z6394 u123 123),Z1984,Z1984⟩,⟨(R u118 Z2780 118),(R Z7150 u123 123),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4847,(R Z7828 u123 123),Z4847,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4910,Z158,Z158⟩,⟨(R Z1200 u85 85),Z5488,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,(R Z6506 u89 89),Z2019,Z2019⟩,⟨Z2829,Z7192,Z2829,Z2829⟩⟩,⟨⟨Z459,Z5063,Z459,Z459⟩,⟨(R u96 Z1446 96),Z5713,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,(R Z6737 u89 89),Z2200,Z2200⟩,⟨(R Z3156 u121 121),(R Z7368 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5173,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1632 32),Z5958,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z6880,Z2344,Z2344⟩,⟨Z3533,Z7531,Z3533,Z3533⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5296,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1852,(R Z6190 u89 89),Z1852,Z1852⟩,⟨(R u112 Z2485 112),(R Z7051 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4736,(R Z7719 u89 89),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z187,Z4936,Z187,Z187⟩,⟨(R u96 Z1238 96),Z5543,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6572,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2878 118),Z7248,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z508 u73 73),Z5083,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1508,Z5764,Z1508,Z1508⟩,⟨(R Z2238 u123 123),Z6764,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3251,Z7414,Z3251,Z3251⟩⟩,⟨⟨Z723,Z5197,Z723,Z723⟩,⟨(R u96 Z1653 96),Z6026,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6925,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3680,(R Z7578 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z1004,Z5336,Z1004,Z1004⟩,⟨(R Z1918 u97 97),(R Z6252 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7088,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4762,(R Z7757 u123 123),Z4762,Z4762⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4996,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u122 Z1348 122),Z5576,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7277,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z563 u67 67),Z5117,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),Z5815,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z6808,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩,⟨⟨Z767,Z5230,Z767,Z767⟩,⟨(R u66 Z1756 66),Z6074,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2428 112),(R Z6984 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3764,Z7604,Z3764,Z3764⟩⟩,⟨⟨Z1041,Z5372,Z1041,Z1041⟩,⟨(R u118 Z1956 118),Z6322,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7127 u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z4793,Z7799,Z4793,Z4793⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5030,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1407 u89 89),Z5685,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2162 u58 58),(R Z6694 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3094 122),Z7323,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z616,Z5147,Z616,Z616⟩,⟨(R u32 Z1581 32),Z5852,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2327,(R Z6846 u123 123),Z2327,Z2327⟩,⟨Z3439,Z7494,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5264,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6130,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2468 48),Z7015,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3873,(R Z7696 u89 89),Z3873,Z3873⟩⟩,⟨⟨(R Z1142 u85 85),Z5401,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1993,(R Z6408 u89 89),Z1993,Z1993⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7156 u123 123),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z4861,Z7839,Z4861,Z4861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4868,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u21 Z1162 21),Z5407,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2001,Z6424,Z2001,Z2001⟩,⟨Z2797,(R Z7168 u123 123),Z2797,Z2797⟩⟩,⟨⟨Z359,Z5042,Z359,Z359⟩,⟨(R u32 Z1418 32),Z5692,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2170 122),(R Z6712 u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3115,(R Z7343 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z628,Z5153,Z628,Z628⟩,⟨(R u96 Z1602 96),Z5862,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6857,Z2333,Z2333⟩,⟨Z3456,(R Z7514 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5270,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,Z6144,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z7025 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3878,(R (R Z7703 u89 89) u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4916,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1210 32),Z5524,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R (R Z6526 u89 89) u123 123),Z2024,Z2024⟩,⟨Z2834,Z7220,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5068,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1458 96),Z5728,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R Z6746 u123 123),Z2209,Z2209⟩,⟨(R Z3182 u54 54),Z7379,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z678,Z5181,Z678,Z678⟩,⟨(R u32 Z1640 32),Z5980,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),Z6891,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3615,Z7540,Z3615,Z3615⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5303,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1865,Z6206,Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z7060,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4744,(R (R Z7732 u89 89) u123 123),Z4744,Z4744⟩⟩⟩,⟨⟨⟨Z263,Z4946,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5560,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6588,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7256,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z531,Z5096,Z531,Z531⟩,⟨(R (R Z1517 u85 85) u89 89),Z5772,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6783,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3261,(R Z7436 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z740,Z5203,Z740,Z740⟩,⟨(R u96 Z1658 96),Z6038,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6945,Z2401,Z2401⟩,⟨Z3712,(R Z7584 u89 89),Z3712,Z3712⟩⟩,⟨⟨Z1017,Z5353,Z1017,Z1017⟩,⟨Z1924,(R Z6286 u123 123),Z1924,Z1924⟩,⟨Z2664,Z7099,Z2664,Z2664⟩,⟨Z4769,Z7772,Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z309,Z5002,Z309,Z309⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6646 u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3005,(R Z7296 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z569,Z5133,Z569,Z569⟩,⟨(R u96 Z1557 96),Z5825,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6829 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R Z7472 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z773,Z5248,Z773,Z773⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6086,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),(R Z6991 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3830,(R Z7621 u123 123),Z3830,Z3830⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5380,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u118 Z1962 118),Z6348,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2764 118),Z7136,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z4807,Z7807,Z4807,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4887,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1191,Z5414,Z1191,Z1191⟩,⟨Z2009,Z6436,Z2009,Z2009⟩,⟨Z2817,Z7175,Z2817,Z2817⟩⟩,⟨⟨Z377,Z5052,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2178 122),Z6724,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u57 Z3124 57),(R Z7347 u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5160,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z5871,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,Z6863,Z2337,Z2337⟩,⟨Z3465,(R (R Z7520 u89 89) u123 123),Z3465,Z3465⟩⟩,⟨⟨(R u66 Z923 66),Z5280,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1834,Z6166,Z1834,Z1834⟩,⟨(R u112 Z2478 112),Z7038,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3882,(R Z7708 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4926,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1218 32),Z5531,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z6534,Z2028,Z2028⟩,⟨Z2840,(R Z7239 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z498,Z5072,Z498,Z498⟩,⟨(R u21 Z1477 21),Z5744,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2224,Z6754,Z2224,Z2224⟩,⟨(R u122 (R u118 Z3201 118) 122),(R Z7393 u123 123),(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u96 Z1645 96),Z5998,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6900,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3619,(R Z7550 u123 123),Z3619,Z3619⟩⟩,⟨⟨Z989,Z5308,Z989,Z989⟩,⟨Z1871,(R Z6226 u123 123),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z7071 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4751,Z7740,Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4960,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u57 Z1267 57),Z5565,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2067 112),Z6600,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R u57 Z2916 57) u58 58),Z7265,(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5105,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1522 32),Z5780,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R Z6791 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7442 u89 89) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z746,Z5213,Z746,Z746⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6048,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2405 48),Z6953,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3733,Z7590,Z3733,Z3733⟩⟩,⟨⟨Z1022,Z5360,Z1022,Z1022⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨Z2674,(R Z7118 u89 89),Z2674,Z2674⟩,⟨Z4776,Z7778,Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5014,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1374,Z5668,Z1374,Z1374⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6652,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z3015 57),(R Z7309 u89 89),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z591,Z5138,Z591,Z591⟩,⟨(R u32 Z1573 32),Z5833,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,(R Z6833 u89 89),Z2313,Z2313⟩,⟨Z3397,(R Z7484 u123 123),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5255,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z6102,Z1797,Z1797⟩,⟨(R u112 Z2437 112),Z6997,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3839,(R Z7632 u123 123),Z3839,Z3839⟩⟩,⟨⟨Z1107,Z5391,Z1107,Z1107⟩,⟨Z1972,Z6366,Z1972,Z1972⟩,⟨(R u118 Z2774 118),Z7141,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4822,Z7819,Z4822,Z4822⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4904,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1197 u85 85),Z5453,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2015,(R Z6494 u89 89),Z2015,Z2015⟩,⟨Z2821,Z7181,Z2821,Z2821⟩⟩,⟨⟨Z383,Z5060,Z383,Z383⟩,⟨(R u96 Z1440 96),Z5706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2184,Z6730,Z2184,Z2184⟩,⟨(R Z3152 u121 121),Z7353,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5167,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5951,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6870,Z2341,Z2341⟩,⟨Z3515,Z7525,Z3515,Z3515⟩⟩,⟨⟨Z941,Z5292,Z941,Z941⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z7045,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3886,(R Z7714 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z184,Z4932,Z184,Z184⟩,⟨(R u96 Z1232 96),Z5539,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z6562 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2867 118),(R Z7244 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u66 Z503 66),Z5080,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u21 Z1486 21),Z5749,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2233,Z6758,Z2233,Z2233⟩,⟨Z3234,(R Z7409 u123 123),Z3234,Z3234⟩⟩,⟨⟨Z706,Z5192,Z706,Z706⟩,⟨(R u96 Z1650 96),Z6014,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),(R Z6915 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3660,(R Z7562 u123 123),Z3660,Z3660⟩⟩,⟨⟨Z993,Z5332,Z993,Z993⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6242,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2646,Z7078,Z2646,Z2646⟩,⟨Z4758,Z7747,Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z289,Z4981,Z289,Z289⟩,⟨Z1312,Z5573,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z6616,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7272,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5110,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z5787,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6797,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7451 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z761,Z5225,Z761,Z761⟩,⟨Z1749,Z6064,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6969 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3761,Z7598,Z3761,Z3761⟩⟩,⟨⟨Z1036,Z5368,Z1036,Z1036⟩,⟨(R u118 Z1953 118),(R Z6308 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2680 u114 114),(R Z7122 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z4788,(R Z7792 u123 123),Z4788,Z4788⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5019,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1385,Z5680,Z1385,Z1385⟩,⟨Z2154,(R Z6668 u123 123),Z2154,Z2154⟩,⟨(R Z3078 u58 58),(R Z7318 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z600,Z5144,Z600,Z600⟩,⟨(R u32 Z1578 32),Z5842,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2318,Z6840,Z2318,Z2318⟩,⟨Z3434,Z7491,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5259,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6118,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2461 48),(R Z7007 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3862,(R Z7691 u89 89),Z3862,Z3862⟩⟩,⟨⟨(R u118 Z1139 118),Z5396,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1988,(R Z6396 u123 123),Z1988,Z1988⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7151,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z4848,Z7829,Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4911,Z159,Z159⟩,⟨Z1201,Z5497,Z1201,Z1201⟩,⟨Z2020,(R Z6510 u89 89),Z2020,Z2020⟩,⟨Z2830,Z7195,Z2830,Z2830⟩⟩,⟨⟨Z471,Z5064,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5714,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6740,Z2203,Z2203⟩,⟨(R Z3157 u121 121),Z7373,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5174,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z5962,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,(R Z6883 u123 123),Z2345,Z2345⟩,⟨Z3572,Z7532,Z3572,Z3572⟩⟩,⟨⟨Z967,Z5298,Z967,Z967⟩,⟨Z1853,Z6194,Z1853,Z1853⟩,⟨(R u112 Z2487 112),Z7053,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4737,(R (R Z7721 u89 89) u123 123),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4938,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5544,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2879 118),Z7250,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z512,Z5086,Z512,Z512⟩,⟨(R (R Z1513 u85 85) u89 89),Z5765,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2240 u123 123),(R Z6768 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3252,Z7416,Z3252,Z3252⟩⟩,⟨⟨Z724,Z5198,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6028,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6935 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3684,(R Z7579 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1005,Z5337,Z1005,Z1005⟩,⟨(R (R Z1919 u69 69) u97 97),Z6254,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7091,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4763,(R Z7764 u123 123),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z293,Z4998,Z293,Z293⟩,⟨(R u122 Z1351 122),Z5581,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u57 Z2089 57),Z6630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7281 u123 123),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5122,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5816,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z6811,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7459 u123 123),Z3333,Z3333⟩⟩,⟨⟨Z768,Z5231,Z768,Z768⟩,⟨(R (R Z1759 u97 97) u114 114),Z6075,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6985 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3826,(R Z7610 u123 123),Z3826,Z3826⟩⟩,⟨⟨(R u21 Z1044 21),Z5374,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,Z6326,Z1957,Z1957⟩,⟨(R u113 Z2718 113),Z7130,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4795,(R Z7801 u123 123),Z4795,Z4795⟩⟩⟩,⟨⟨⟨Z353,Z5032,Z353,Z353⟩,⟨(R (R Z1408 u89 89) u123 123),Z5686,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2164,(R Z6696 u123 123),Z2164,Z2164⟩,⟨(R Z3103 u123 123),Z7324,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z617,Z5149,Z617,Z617⟩,⟨(R u32 Z1582 32),Z5857,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2328,Z6848,Z2328,Z2328⟩,⟨Z3451,Z7495,Z3451,Z3451⟩⟩,⟨⟨Z883,Z5265,Z883,Z883⟩,⟨Z1818,Z6132,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z7016,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3874,(R Z7697 u89 89),Z3874,Z3874⟩⟩,⟨⟨Z1148,Z5402,Z1148,Z1148⟩,⟨Z1995,Z6410,Z1995,Z1995⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7157,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z4862,(R Z7842 u123 123),Z4862,Z4862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4870,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u21 Z1164 21),Z5409,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2002,Z6426,Z2002,Z2002⟩,⟨Z2807,Z7169,Z2807,Z2807⟩⟩,⟨⟨Z360,Z5043,Z360,Z360⟩,⟨(R u32 Z1419 32),Z5693,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z6715,Z2171,Z2171⟩,⟨(R u57 Z3117 57),(R Z7344 u89 89),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z634,Z5155,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5865,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,Z6859,Z2334,Z2334⟩,⟨Z3458,(R Z7515 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5272,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u112 Z2475 112),Z7033,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3879,(R Z7704 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4917,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1212 32),Z5525,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,(R (R Z6528 u89 89) u123 123),Z2025,Z2025⟩,⟨Z2836,Z7223,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5069,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1466,Z5731,Z1466,Z1466⟩,⟨Z2214,Z6747,Z2214,Z2214⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7381 u123 123),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z679,Z5182,Z679,Z679⟩,⟨(R u32 Z1642 32),(R Z5986 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6894,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5304,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1866,Z6210,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z7064,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4745,Z7734,Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z267,Z4948,Z267,Z267⟩,⟨Z1255,Z5562,Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R Z6594 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7257,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5097,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5775,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z6784,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3262 u123 123),(R Z7437 u89 89),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z741,Z5204,Z741,Z741⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z6948 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3713,(R (R Z7586 u89 89) u123 123),Z3713,Z3713⟩⟩,⟨⟨Z1018,Z5356,Z1018,Z1018⟩,⟨Z1925,(R Z6288 u123 123),Z1925,Z1925⟩,⟨Z2671,Z7103,Z2671,Z2671⟩,⟨Z4773,(R Z7774 u123 123),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z310,Z5007,Z310,Z310⟩,⟨Z1362,Z5649,Z1362,Z1362⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6648 u123 123),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3006,Z7300,Z3006,Z3006⟩⟩,⟨⟨Z573,Z5134,Z573,Z573⟩,⟨(R u96 Z1559 96),Z5826,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R Z6830 u89 89),Z2295,Z2295⟩,⟨Z3393,Z7473,Z3393,Z3393⟩⟩,⟨⟨Z774,Z5250,Z774,Z774⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6087,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z6992,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3831,Z7622,Z3831,Z3831⟩⟩,⟨⟨Z1095,Z5381,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z6350,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2768 118),Z7137,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z4814,(R Z7813 u123 123),Z4814,Z4814⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4892,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1193,Z5415,Z1193,Z1193⟩,⟨Z2010,(R Z6444 u123 123),Z2010,Z2010⟩,⟨Z2818,(R Z7177 u89 89),Z2818,Z2818⟩⟩,⟨⟨Z378,Z5053,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5702,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2179 122),Z6725,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3141,(R Z7349 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5164,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),Z5879,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,Z6865,Z2338,Z2338⟩,⟨Z3467,(R Z7521 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u66 Z926 66),Z5286,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1843,Z6170,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z7040,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3883,(R (R Z7710 u89 89) u123 123),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4927,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1219 32),Z5534,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R Z2864 u54 54),(R Z7240 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u66 Z500 66),Z5076,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u21 Z1480 21),Z5745,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2226,Z6755,Z2226,Z2226⟩,⟨(R u122 (R u118 Z3202 118) 122),Z7394,(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u96 Z1646 96),Z6002,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R Z6906 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3620,Z7551,Z3620,Z3620⟩⟩,⟨⟨Z990,Z5309,Z990,Z990⟩,⟨Z1873,Z6230,Z1873,Z1873⟩,⟨(R Z2626 u123 123),Z7073,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z4752,Z7741,Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4961,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5566,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2070 112),Z6602,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2984 122),Z7266,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z544,Z5107,Z544,Z544⟩,⟨(R u32 Z1523 32),Z5784,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6792,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7443 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z747,Z5214,Z747,Z747⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6050,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),(R Z6960 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3758,Z7591,Z3758,Z3758⟩⟩,⟨⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R Z1948 u54 54),(R Z6305 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2675 u114 114),(R Z7119 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z4777,(R Z7780 u123 123),Z4777,Z4777⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5015,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1375,Z5669,Z1375,Z1375⟩,⟨Z2136,Z6658,Z2136,Z2136⟩,⟨Z3018,Z7310,Z3018,Z3018⟩⟩,⟨⟨Z593,Z5139,Z593,Z593⟩,⟨(R u32 Z1575 32),Z5834,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,(R Z6835 u89 89),Z2314,Z2314⟩,⟨Z3399,Z7485,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5256,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1799,Z6106,Z1799,Z1799⟩,⟨(R u48 Z2456 48),(R Z6999 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3859,(R Z7688 u89 89),Z3859,Z3859⟩⟩,⟨⟨(R Z1121 u54 54),Z5393,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R u118 Z2775 118),(R Z7143 u123 123),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4824,(R Z7821 u123 123),Z4824,Z4824⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4906,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1198 u85 85),Z5459,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,(R Z6498 u89 89),Z2016,Z2016⟩,⟨Z2822,Z7182,Z2822,Z2822⟩⟩,⟨⟨Z403,Z5061,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5707,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,⟨(R Z3153 u121 121),(R Z7360 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5168,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),Z5954,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,(R Z6872 u123 123),Z2342,Z2342⟩,⟨Z3528,(R Z7529 u123 123),Z3528,Z3528⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5293,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1850,Z6182,Z1850,Z1850⟩,⟨(R u112 Z2483 112),Z7047,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4733,(R (R Z7716 u89 89) u123 123),Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z185,Z4933,Z185,Z185⟩,⟨(R u96 Z1235 96),Z5540,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6566,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2869 118),(R (R Z7246 u89 89) u123 123),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z504,Z5081,Z504,Z504⟩,⟨Z1489,Z5751,Z1489,Z1489⟩,⟨(R Z2236 u123 123),Z6760,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3235,(R Z7412 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z720,Z5194,Z720,Z720⟩,⟨(R u96 Z1651 96),Z6015,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6917,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3675,Z7563,Z3675,Z3675⟩⟩,⟨⟨Z999,Z5333,Z999,Z999⟩,⟨Z1899,Z6244,Z1899,Z1899⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,⟨Z4760,Z7750,Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4992,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1315,Z5574,Z1315,Z1315⟩,⟨(R u112 Z2076 112),(R Z6622 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7274,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5113,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5810,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z6798,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7452,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z764,Z5227,Z764,Z764⟩,⟨(R u66 Z1751 66),Z6066,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u48 Z2410 48),(R Z6982 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3762,Z7601,Z3762,Z3762⟩⟩,⟨⟨Z1037,Z5369,Z1037,Z1037⟩,⟨Z1954,Z6310,Z1954,Z1954⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7124 u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z4789,Z7793,Z4789,Z4789⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5020,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1394,Z5681,Z1394,Z1394⟩,⟨(R Z2159 u58 58),Z6670,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3092 122),Z7319,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z613,Z5145,Z613,Z613⟩,⟨(R u32 Z1579 32),Z5848,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2319,Z6842,Z2319,Z2319⟩,⟨Z3436,Z7492,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5261,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6126 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2462 48),Z7009,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3863,(R Z7693 u89 89),Z3863,Z3863⟩⟩,⟨⟨(R u118 Z1140 118),Z5397,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1989,Z6398,Z1989,Z1989⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7152,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z4854,(R Z7832 u123 123),Z4854,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4912,Z160,Z160⟩,⟨(R u32 Z1203 32),Z5505,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6512 u89 89),Z2021,Z2021⟩,⟨Z2831,(R Z7204 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z472,Z5065,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,Z6741,Z2204,Z2204⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7375 u123 123),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨(R u32 Z1636 32),Z5970,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),Z6884,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩,⟨⟨Z969,Z5299,Z969,Z969⟩,⟨Z1854,Z6196,Z1854,Z1854⟩,⟨(R u113 Z2511 113),Z7055,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4741,(R Z7722 u89 89),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z247,Z4940,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5547,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6578,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,Z7251,Z2891,Z2891⟩⟩,⟨⟨Z518,Z5087,Z518,Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z5766,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨Z3253,(R Z7421 u123 123),Z3253,Z3253⟩⟩,⟨⟨Z735,Z5200,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6030,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6937,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3707,(R Z7580 u89 89),Z3707,Z3707⟩⟩,⟨⟨Z1014,Z5338,Z1014,Z1014⟩,⟨(R (R Z1920 u69 69) u97 97),Z6258,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2659,(R Z7093 u123 123),Z2659,Z2659⟩,⟨Z4764,Z7765,Z4764,Z4764⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4999,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u122 Z1352 122),Z5582,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u57 Z2095 57),Z6632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7288 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z565,Z5128,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5817,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6814,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7466 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z770,Z5236,Z770,Z770⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6986 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3827,Z7612,Z3827,Z3827⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5376,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R u118 Z1958 118),Z6334,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2719 113),Z7131,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4797,Z7802,Z4797,Z4797⟩⟩⟩,⟨⟨⟨Z354,Z5036,Z354,Z354⟩,⟨(R (R Z1409 u89 89) u123 123),Z5687,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u122 Z2165 122),(R Z6709 u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3105,Z7325,Z3105,Z3105⟩⟩,⟨⟨Z618,Z5150,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5858,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z6849,Z2330,Z2330⟩,⟨Z3452,(R Z7499 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z894,Z5266,Z894,Z894⟩,⟨Z1819,Z6134,Z1819,Z1819⟩,⟨(R u48 Z2471 48),Z7018,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3875,(R Z7698 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R u21 Z1151 21),Z5404,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1996,Z6414,Z1996,Z1996⟩,⟨Z2787,Z7159,Z2787,Z2787⟩,⟨Z4863,(R Z7851 u123 123),Z4863,Z4863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4881,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1167,Z5412,Z1167,Z1167⟩,⟨Z2004,Z6428,Z2004,Z2004⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7172 u123 123),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z365,Z5045,Z365,Z365⟩,⟨(R u32 Z1420 32),Z5694,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2172 122),(R Z6720 u89 89),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u57 Z3118 57),(R Z7345 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5156,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1604 96),Z5869,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R Z6861 u123 123),Z2335,Z2335⟩,⟨Z3460,(R Z7516 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z920,Z5273,Z920,Z920⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u112 Z2476 112),(R Z7036 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3880,(R Z7705 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4921,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1215 32),Z5526,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,(R Z6530 u89 89),Z2026,Z2026⟩,⟨Z2837,(R Z7225 u123 123),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5070,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1471 21),Z5733,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨(R u122 (R u118 Z3189 118) 122),(R Z7386 u123 123),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨Z680,Z5183,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5990,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6895,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3617,(R Z7544 u123 123),Z3617,Z3617⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5305,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1869,Z6212,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7066 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4746,Z7737,Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4950,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u57 Z1258 57),Z5563,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2064 112),(R Z6596 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7258,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5100,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),Z5776,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z6786,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,(R Z7438 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z742,Z5206,Z742,Z742⟩,⟨Z1723,Z6042,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6949,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3715,(R Z7587 u89 89),Z3715,Z3715⟩⟩,⟨⟨Z1019,Z5357,Z1019,Z1019⟩,⟨Z1929,Z6292,Z1929,Z1929⟩,⟨Z2672,(R Z7105 u123 123),Z2672,Z2672⟩,⟨Z4774,Z7775,Z4774,Z4774⟩⟩⟩,⟨⟨⟨Z320,Z5011,Z320,Z320⟩,⟨Z1368,Z5662,Z1368,Z1368⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6649,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3009,(R Z7305 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z588,Z5136,Z588,Z588⟩,⟨(R u96 Z1561 96),Z5827,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,(R Z6831 u89 89),Z2304,Z2304⟩,⟨Z3394,(R Z7477 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z775,Z5251,Z775,Z775⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6094 u123 123),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z6993,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3832,(R Z7628 u123 123),Z3832,Z3832⟩⟩,⟨⟨(R u21 Z1100 21),Z5389,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1969 118),(R Z6358 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2769 118),Z7138,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z4816,Z7814,Z4816,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4899,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1195 u85 85),Z5416,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2013,Z6446,Z2013,Z2013⟩,⟨Z2819,Z7178,Z2819,Z2819⟩⟩,⟨⟨Z379,Z5057,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5703,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2181 122),Z6727,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3147,(R (R Z7351 u89 89) u123 123),Z3147,Z3147⟩⟩,⟨⟨Z654,Z5165,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5887,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,(R Z6867 u123 123),Z2339,Z2339⟩,⟨Z3510,Z7522,Z3510,Z3510⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5287,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1845,Z6174,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R Z7042 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3884,(R Z7711 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4929,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1221 32),Z5537,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6542,Z2030,Z2030⟩,⟨Z2865,(R Z7241 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z501,Z5077,Z501,Z501⟩,⟨(R u21 Z1483 21),Z5746,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2228,Z6756,Z2228,Z2228⟩,⟨Z3222,(R Z7397 u123 123),Z3222,Z3222⟩⟩,⟨⟨Z697,Z5188,Z697,Z697⟩,⟨(R u96 Z1647 96),Z6004,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6908,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3654,(R Z7555 u123 123),Z3654,Z3654⟩⟩,⟨⟨Z991,Z5328,Z991,Z991⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6234,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2628,Z7075,Z2628,Z2628⟩,⟨Z4754,Z7744,Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4971,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1307,Z5570,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6606,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2985 122),(R Z7270 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z545,Z5108,Z545,Z545⟩,⟨(R u32 Z1530 32),Z5785,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),(R Z6795 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7446,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z748,Z5217,Z748,Z748⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6058 u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z6962,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3759,Z7593,Z3759,Z3759⟩⟩,⟨⟨Z1024,Z5362,Z1024,Z1024⟩,⟨(R Z1950 u54 54),(R Z6306 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2676 u114 114),(R Z7120 u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z4779,Z7783,Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z346,Z5016,Z346,Z346⟩,⟨Z1376,Z5671,Z1376,Z1376⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,⟨(R Z3075 u58 58),Z7312,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z595,Z5141,Z595,Z595⟩,⟨(R u32 Z1576 32),Z5839,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,(R (R Z6837 u89 89) u123 123),Z2315,Z2315⟩,⟨Z3432,(R Z7488 u123 123),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5257,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨(R u48 Z2457 48),Z7000,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3860,(R Z7689 u89 89),Z3860,Z3860⟩⟩,⟨⟨(R u118 Z1134 118),Z5394,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1978,Z6378,Z1978,Z1978⟩,⟨(R u118 Z2776 118),Z7146,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4828,Z7822,Z4828,Z4828⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4909,Z141,Z141⟩,⟨Z1199,Z5473,Z1199,Z1199⟩,⟨Z2018,(R Z6502 u89 89),Z2018,Z2018⟩,⟨Z2823,(R Z7186 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z405,Z5062,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5712,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6733,Z2191,Z2191⟩,⟨(R Z3154 u121 121),Z7362,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z668 u69 69),Z5172,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1630 32),Z5956,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2343,(R Z6879 u123 123),Z2343,Z2343⟩,⟨Z3531,Z7530,Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5294,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1851,Z6184,Z1851,Z1851⟩,⟨(R u112 Z2484 112),Z7049,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4734,(R Z7717 u89 89),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z186,Z4935,Z186,Z186⟩,⟨(R u96 Z1236 96),Z5541,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6570,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2870 118),(R Z7247 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u66 Z505 66),Z5082,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1502,Z5761,Z1502,Z1502⟩,⟨Z2237,(R Z6762 u123 123),Z2237,Z2237⟩,⟨Z3236,Z7413,Z3236,Z3236⟩⟩,⟨⟨Z721,Z5196,Z721,Z721⟩,⟨(R u96 Z1652 96),(R Z6022 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z6921 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3677,(R Z7566 u123 123),Z3677,Z3677⟩⟩,⟨⟨Z1001,Z5334,Z1001,Z1001⟩,⟨Z1900,(R Z6250 u89 89),Z1900,Z1900⟩,⟨Z2648,(R Z7084 u89 89),Z2648,Z2648⟩,⟨Z4761,(R Z7752 u123 123),Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4994,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1321,Z5575,Z1321,Z1321⟩,⟨Z2083,(R Z6624 u123 123),Z2083,Z2083⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7276 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5116,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5813,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6807 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7454,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z765,Z5229,Z765,Z765⟩,⟨(R u66 Z1753 66),Z6070,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u48 Z2411 48),(R Z6983 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3763,(R Z7603 u123 123),Z3763,Z3763⟩⟩,⟨⟨Z1040,Z5370,Z1040,Z1040⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7126 u89 89) u123 123),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z4791,(R Z7796 u123 123),Z4791,Z4791⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5029,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1403,Z5683,Z1403,Z1403⟩,⟨(R Z2161 u58 58),Z6672,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z3093 122),(R Z7321 u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z614,Z5146,Z614,Z614⟩,⟨(R u32 Z1580 32),Z5849,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2326,Z6844,Z2326,Z2326⟩,⟨Z3437,Z7493,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5263,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6128 u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2465 48),(R Z7014 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3864,(R (R Z7695 u89 89) u123 123),Z3864,Z3864⟩⟩,⟨⟨(R u118 Z1141 118),Z5399,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1990,Z6400,Z1990,Z1990⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7154,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z4860,(R Z7838 u123 123),Z4860,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4914,Z161,Z161⟩,⟨(R u32 Z1206 32),Z5511,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R Z6518 u89 89),Z2022,Z2022⟩,⟨Z2832,Z7206,Z2832,Z2832⟩⟩,⟨⟨Z475,Z5066,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5724,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,Z6742,Z2205,Z2205⟩,⟨(R (R Z3180 u54 54) u58 58),Z7376,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z676,Z5178,Z676,Z676⟩,⟨(R u32 Z1638 32),Z5974,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z6886,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3591,Z7535,Z3591,Z3591⟩⟩,⟨⟨Z971,Z5301,Z971,Z971⟩,⟨Z1856,Z6198,Z1856,Z1856⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z7057 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z4742,(R (R Z7728 u89 89) u123 123),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z261,Z4941,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5548,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6580,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7253,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z519,Z5091,Z519,Z519⟩,⟨(R Z1515 u89 89),Z5768,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6777 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3258 u123 123),(R Z7434 u89 89),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z737,Z5201,Z737,Z737⟩,⟨(R u96 Z1656 96),Z6034,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6939,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3708,(R Z7581 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z1015,Z5339,Z1015,Z1015⟩,⟨(R (R Z1922 u69 69) u97 97),Z6262,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2662,Z7094,Z2662,Z2662⟩,⟨Z4766,(R Z7768 u123 123),Z4766,Z4766⟩⟩⟩,⟨⟨⟨Z300,Z5000,Z300,Z300⟩,⟨(R u122 Z1353 122),Z5585,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6638,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u57 Z3002 57),(R Z7292 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z567,Z5131,Z567,Z567⟩,⟨(R u96 Z1548 96),Z5819,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6816 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,Z7468,Z3337,Z3337⟩⟩,⟨⟨Z771,Z5237,Z771,Z771⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6988 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3828,Z7614,Z3828,Z3828⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5377,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1959,(R Z6342 u123 123),Z1959,Z1959⟩,⟨(R u113 Z2724 113),Z7133,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4799,Z7804,Z4799,Z4799⟩⟩⟩,⟨⟨⟨Z356,Z5038,Z356,Z356⟩,⟨(R Z1411 u123 123),Z5689,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2167,(R Z6710 u123 123),Z2167,Z2167⟩,⟨Z3108,Z7328,Z3108,Z3108⟩⟩,⟨⟨Z621,Z5151,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5859,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,(R Z6854 u123 123),Z2331,Z2331⟩,⟨Z3454,(R Z7512 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5267,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1820,Z6138,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z7020 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3876,(R Z7699 u89 89),Z3876,Z3876⟩⟩,⟨⟨(R u21 Z1160 21),Z5405,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1997,Z6416,Z1997,Z1997⟩,⟨Z2795,(R Z7161 u123 123),Z2795,Z2795⟩,Z4864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27036 ok27036)
