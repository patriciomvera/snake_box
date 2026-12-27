import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39458 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 7748380198661611896868) (lf 1138821)) (node (lf 31338833174565) (lf 9372026939125384740892) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 1157516372826439688) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 693629117324804104) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124955787) (lf 7379382255796850196496) (lf 8560172049193664806954) (lf 113810124955787)) (node (lf 130303739125925) (lf 9372080983420424912926) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314800843) (lf 1157554856136638478) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 945846087204503564) (lf 1908841) (lf 1908841))) (node (node (lf 117658348617879) (lf 8043681215233716191248) (lf 129755928952906) (lf 117658348617879)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1157516374705487908) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 8707628892800135020558) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915351) (lf 9372062965723380514840) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 9372062984415078187066) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176150) (lf 141300398473284) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153058409375531192) (lf 9933078548) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 21991843299337) (lf 3408225) (lf 7453376408669798318116) (lf 21991843299337)) (node (lf 128105521160359) (lf 8043555122140730982430) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211393167559) (lf 141296371941384) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 8560054936911655288840) (lf 778329) (lf 778329))) (node (node (lf 44533509398537) (lf 7895909104260166680592) (lf 8707809052178392956970) (lf 44533509398537)) (node (lf 34637770711055) (lf 7600959370658021179432) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 891801246838079508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 1044928579017981964) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 101715094446217) (lf 6420169582758764707864) (lf 130857453863016) (lf 101715094446217)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 11007172644) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 8707809036785230168078) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8191075032088930599054) (lf 9371657643955939688476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9298086866831360507980) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 17248600134) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708313116862) (lf 7305793441184017317910) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 900812294115631236) (lf 3539321) (lf 1071946879187402788) (lf 900812294115631236)) (node (lf 3087368235) (lf 9150404802561591132190) (lf 3087368235) (lf 3087368235)) (node (lf 57729259986953) (lf 141298653020172) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 8560235080896750436360) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 9297870661063897497616) (lf 8707773037675025088580) (lf 46732801187861)) (node (lf 131403384938639) (lf 6862972516317008347180) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534087) (lf 891801246972297238) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129722466349) (lf 1044946171204288524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 102814874558603) (lf 7895918115857467949080) (lf 102814874558603) (lf 102814874558603)) (node (lf 8120639529) (lf 9371864822732938641460) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 141298385207334) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445818463007429755056) (lf 693635714394570772) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 28590255439909) (lf 7600842270470639566876) (lf 28590255439909) (lf 28590255439909)) (node (lf 1056825) (lf 9372062995410194464846) (lf 1056825) (lf 1056825)) (node (lf 122610245066907) (lf 14094180434) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 127553416003606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 41784394776589) (lf 981891931620196380) (lf 108862791794726) (lf 41784394776589)) (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 2105356) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908965) (lf 945833992576417804) (lf 1908965) (lf 1908965))) (node (node (lf 954862087519273109) (lf 7527055287578597376016) (lf 8707809067571555745862) (lf 954862087519273109)) (node (lf 7583703057) (lf 8855355984270085161004) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 765700457674129434) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127393965) (lf 7748308128972945932302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237069837) (lf 8043555118842196099096) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 9371927874227233570870) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641470487) (lf 93469293854762) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511255) (lf 8560172037099036901396) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1026919682631049348) (lf 7527172387765978988572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105505) (lf 88520216551438) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 1319030) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 891797396534116378) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 10000343173) (lf 3424585) (lf 7231889378995314442276) (lf 10000343173)) (node (lf 31338833174537) (lf 6420223629252828135454) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 891801246032773128) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523603999) (lf 738665113598590984) (lf 8523603999) (lf 8523603999))) (node (node (lf 927828394321764490) (lf 7895891089861657165840) (lf 107763548586026) (lf 927828394321764490)) (node (lf 846773498580123812) (lf 7895990182247599030312) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634004080183119200394) (lf 141296774594574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 765703198936973324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 8781695129655400267858) (lf 1253401)) (node (lf 12416622757) (lf 8855274920576303972398) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 891802896977936420) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 7305793436785970806798) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 34636696838159) (lf 6420178592157042720796) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 8855365006862502707272) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 1157536168196784198) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498287898684) (lf 90170020102166) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 8560199067492894195748) (lf 84122371432581)) (node (lf 128105521160357) (lf 7600842271570151194654) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489772093634) (lf 141296773742604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729169) (lf 7748515291257270468616) (lf 729169) (lf 729169))) (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 8707908131370195288106) (lf 82209907429036952849055752)) (node (lf 131403519221931) (lf 8855355982071061905448) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871749) (lf 1157540562887917588) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579047833768) (lf 11408850956) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7969822190145161576584) (lf 7822122132363240767512) (lf 15972876398) (lf 7969822190145161576584)) (node (lf 12416639127) (lf 9150548926545760272430) (lf 12416639127) (lf 12416639127)) (node (lf 6107619411) (lf 882796797234806822) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107217) (lf 8781695092272004923406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9298276018015710412876) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 1157554860163170378) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 882787998256103446) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11476787339) (lf 3441021) (lf 7453250308979743342630) (lf 11476787339)) (node (lf 96218878664843) (lf 7822257243650597011486) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614661) (lf 111061479538700) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 115457848393736) (lf 1777825) (lf 1777825))) (node (node (lf 46182978256917) (lf 7822176171160722800656) (lf 115461874925636) (lf 46182978256917)) (node (lf 8781442908838841073806) (lf 8043564137036567134252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 1157540563022135318) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 115456640434188) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 120409073901723) (lf 6346436649659320827928) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639129) (lf 7896107283534492270646) (lf 12416639129) (lf 12416639129)) (node (lf 14832804051) (lf 1157532867782803498) (lf 14832804051) (lf 14832804051)) (node (lf 16711852213) (lf 8781388850795878055956) (lf 16711852213) (lf 16711852213))) (node (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 9372081013107238862932) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 141302814392424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 10067296278) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43432789811215) (lf 1144026468625399884) (lf 8560235097389424853030) (lf 43432789811215)) (node (lf 24741897609229) (lf 8855364983772758523934) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1157509776159227918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 9529573388) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 9150368766067990708240) (lf 1071965570885075014) (lf 30238650343447)) (node (lf 16174686383) (lf 8855364991469339918380) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 945844442769276954) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007368015970476) (lf 6272631653468280750094) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85837127663781805736230924) (lf 7379517368183718068248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 855787295844155546) (lf 9372080996614564446262) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232641372183) (lf 891820489163980868) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 107762072190996) (lf 8523800631) (lf 8523800631))) (node (node (lf 3624206375) (lf 8043699236229295472668) (lf 3624206375) (lf 3624206375)) (node (lf 1663171) (lf 108862456733766) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 945830694041518088) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 8781596019677272358938) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221666949) (lf 3457357) (lf 8781415881189735350308) (lf 13221666949)) (node (lf 89464347826477860678565896) (lf 8043537107742221467678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8412634141899923931268) (lf 1157540562082611208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 7748380183268449107976) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 9371630615761105649680) (lf 8707755008982864412714) (lf 1187857)) (node (lf 1062952877763674276) (lf 7379517376979811090472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921869) (lf 1157509776561881108) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 1044926379994693644) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 31337759285257) (lf 9371873810140984098832) (lf 129756465823826) (lf 31337759285257)) (node (lf 12685058197) (lf 8855337970971087274030) (lf 12685058197) (lf 12685058197)) (node (lf 14027448525) (lf 1157540563961659428) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017742) (lf 882783600209592334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86441664369572614550798358) (lf 7526983236581629083676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 9150548940839411433544) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 1157552660871446598) (lf 5973385241) (lf 5973385241)) (node (lf 16980353213) (lf 91269531746326) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 110511187370117) (lf 3457393) (lf 111061680865316) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 9150368773764572102686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575865442498) (lf 141297310679052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 106390194915959185433296928) (lf 107761266884616) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 936836693155233928) (lf 6862900443329807499280) (lf 8781713122063677227050) (lf 936836693155233928)) (node (lf 105015105904807) (lf 9150512894450206359592) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989769924) (lf 1071945231933227028) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726059) (lf 1062957271447273484) (lf 15906726059) (lf 15906726059))) (node (node (lf 50029859676187) (lf 9371648634557661675544) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282290327) (lf 9150666020136072118318) (lf 12282290327) (lf 12282290327)) (node (lf 117661972979906) (lf 945847192018108454) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507057856721) (lf 129751902421006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 270353) (lf 7379472334386467536924) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 51133398212635) (lf 141300801126474) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 909809596020375574) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13624500363) (lf 3359103) (lf 93469628776486) (lf 13624500363)) (node (lf 102816082649227) (lf 9150422816960100646942) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107132035271) (lf 127554154201100) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 1062924286769856520) (lf 1892581) (lf 1892581))) (node (node (lf 117108257235077) (lf 9371702673355143708688) (lf 1062957272118689860) (lf 117108257235077)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 88520753332246) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 15570108428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 981886983952629915) (lf 8043537104443686584344) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 9371864823832450269238) (lf 16711622837) (lf 16711622837)) (node (lf 14295916693) (lf 945849391041364010) (lf 14295916693) (lf 14295916693)) (node (lf 138555109966036) (lf 7231871355800711905300) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 125906229469349) (lf 7379535384781250838556) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548465) (lf 9372081014206750490710) (lf 1548465) (lf 1548465)) (node (lf 999919527894007962) (lf 1157555961956515948) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 747682208457998362) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42882966880271) (lf 1144052856904466556) (lf 1044926380934758438) (lf 42882966880271)) (node (lf 26941055082509) (lf 8043744273325080887326) (lf 26941055082509) (lf 26941055082509)) (node (lf 6040420427) (lf 765700456868823054) (lf 6040420427) (lf 6040420427)) (node (lf 15369543845) (lf 1062931982679457804) (lf 15369543845) (lf 15369543845))) (node (node (lf 29688827412503) (lf 7896026197850478526480) (lf 8781596046065551425610) (lf 29688827412503)) (node (lf 11879653521) (lf 8855401020266358947884) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 1157554856941944858) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 90169483231246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 846764701413228692) (lf 7896107267041817853976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748119) (lf 945863684692525124) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 909808496508747796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 127005875314855) (lf 9371873816738053865500) (lf 127005875314855) (lf 127005875314855)) (node (lf 46184589230149) (lf 141296371073032) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832803997) (lf 78074452492296) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 127553684439066) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 22541666230281) (lf 3424597) (lf 7748515306650433257508) (lf 22541666230281)) (node (lf 128104447402149) (lf 6420241643651337650206) (lf 128104447402149) (lf 128104447402149)) (node (lf 47284235075655) (lf 1157554855733985288) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587343) (lf 7231889363602151653384) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854089) (lf 6641530507245635469328) (lf 8560199070791429079082) (lf 26939175854089)) (node (lf 25841409253391) (lf 9150404808059149271080) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 765700457271476244) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803273) (lf 882798990016725004) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84628054252200188107194376) (lf 9372080975723843518480) (lf 8781713156148537688168) (lf 84628054252200188107194376)) (node (lf 1482901) (lf 9371864819434403758126) (lf 1482901) (lf 1482901)) (node (lf 14027432137) (lf 1071946882073083940) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762097385646) (lf 108861181181966) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606218076303) (lf 8043492070646436053020) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 9372062992111659581512) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 1157555959406379078) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002892771967038) (lf 7748398205363540017174) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 127554355527716) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 7600869293167915466782) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259987013) (lf 141298250317836) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 7748542312855034740744) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 7895918111459421437968) (lf 130853293113386) (lf 1220629)) (node (lf 131404458746027) (lf 9371909852132142661672) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472298815684) (lf 725164212468531222) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1071986469458493610) (lf 909835981346619404) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 49480036745243) (lf 6862900447727854010392) (lf 49480036745243) (lf 49480036745243)) (node (lf 8120639543) (lf 9372062977818008420398) (lf 8120639543) (lf 8120639543)) (node (lf 46734814781461) (lf 1157554857747251238) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014928) (lf 8781325800401094754324) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1319057) (lf 9297933718055750565916) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 8855419053356566134862) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1157552661676752978) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 8781596017478249103382) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 8781532975879558823974) (lf 42334217707533)) (node (lf 1053944579064430763) (lf 7896107270340352737310) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128106595147913) (lf 130852689133580) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 9127772168) (lf 1892547) (lf 1892547))) (node (node (lf 117110136348821) (lf 7600833256674315042832) (lf 13154304068) (lf 117110136348821)) (node (lf 3288702993) (lf 9371783753541599313964) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 738678859909857306) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 15972810764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944730714125) (lf 7379472332187444281368) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 8043744286519220420662) (lf 33539064422427) (lf 33539064422427)) (node (lf 8117540287063797563540) (lf 1062942981353209898) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 138553767657652) (lf 7305676346494193844244) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 810742502202318980) (lf 8855274910680699322396) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1515681) (lf 9372081028500401651824) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 130852689199214) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 765696606967513114) (lf 3375389) (lf 3375389)))) (node (node (node (lf 113809185431691) (lf 6346364587667236257808) (lf 11141038118) (lf 113809185431691)) (node (lf 90673421238059478307602444) (lf 9371927861033094037534) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813212455051) (lf 909815644944941070) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911047) (lf 10334978060) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 8043618164838932889616) (lf 8781695125257353756746) (lf 118208171548823)) (node (lf 12483739828) (lf 9372026947921477763116) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092016033906830) (lf 141297579900954) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 61580100878382) (lf 7231889366900686536718) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 990895282853224596) (lf 7896134288639582126104) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 1157554859760517188) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712016089) (lf 127553281785876) (lf 16712016089) (lf 16712016089))) (node (node (lf 126455515512999) (lf 8855419025868775440412) (lf 126455515512999) (lf 126455515512999)) (node (lf 5637767237) (lf 725164211529007112) (lf 5637767237) (lf 5637767237)) (node (lf 6376087639) (lf 7748308125674411048968) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 130852219371546) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1597573) (lf 3547567) (lf 8781397866791225835556) (lf 1597573)) (node (lf 22542605918217) (lf 9372062967922403770396) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 765700456466169864) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 84671522357256) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198697611) (lf 7526956208386795044880) (lf 8707746001783609655338) (lf 113811198697611)) (node (lf 130304812884139) (lf 7527046293573482151976) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410416439435) (lf 1071945231530573838) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 1062939679260966924) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 963870386419859607) (lf 9371846788543219826704) (lf 1071967769908330570) (lf 963870386419859607)) (node (lf 31339638464533) (lf 9150404811357684154414) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465169) (lf 765702107411333156) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 8781415869095107444750) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 34636696870927) (lf 9372080980121890029592) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 9372080998813587701818) (lf 12685107357) (lf 12685107357)) (node (lf 972895731106496662) (lf 13154656324) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711438235534458972) (lf 8781343815899115896854) (lf 1711438235534458972) (lf 1711438235534458972)))) (node (node (node (lf 39584029343753) (lf 3440993) (lf 8707755005684329529380) (lf 39584029343753)) (node (lf 128104447402121) (lf 9371720695450234617886) (lf 128104447402121) (lf 128104447402121)) (node (lf 127007486189767) (lf 10805641224) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 8781415865796572561416) (lf 778321) (lf 778321))) (node (node (lf 82209907356971112272592904) (lf 8043483056850111528976) (lf 8781596028473365381162) (lf 82209907356971112272592904)) (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1157533965818052628) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 1062942977795899404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6789122479188201341064) (lf 6862891440528599253016) (lf 15570223208) (lf 6789122479188201341064)) (node (lf 65424633159703) (lf 9298086850338686091310) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 17248321572) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 8781596013080202592270) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8191210140627843104918) (lf 6862945485923151052828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 8855419052257054507084) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 945866983227408458) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708313116862) (lf 7748515298953851863062) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 900812294652502148) (lf 3375485) (lf 130852890460196) (lf 900812294652502148)) (node (lf 3892674603) (lf 7379535385880762466334) (lf 3892674603) (lf 3892674603)) (node (lf 57729259970569) (lf 107762944606220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 8707809033486695284744) (lf 1810593) (lf 1810593))) (node (node (lf 28589181566997) (lf 9371657637358869921808) (lf 909834884787814468) (lf 28589181566997)) (node (lf 131404458745999) (lf 7527055302971760164908) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 1157533965952270358) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 111058593857548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 120407060603019) (lf 8043492068447412797464) (lf 120407060603019) (lf 120407060603019)) (node (lf 8120639513) (lf 8043744285419708792884) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 11141390374) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 84672327663636) (lf 974931) (lf 974931))) (node (node (lf 2953117733) (lf 8043564128240474112028) (lf 2953117733) (lf 2953117733)) (node (lf 96718788214909369626001440) (lf 9372081009808703979598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 17248698450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 1062931983351250966) (lf 3408145) (lf 3408145)))) (node (node (node (lf 41784394874893) (lf 878304192522305566) (lf 8707773021182350671910) (lf 41784394874893)) (node (lf 26941055131685) (lf 7822347315643144585246) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 725160913396727822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1044913185854963724) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813060) (lf 7600842263873569800208) (lf 115462009143366) (lf 954862087250813060)) (node (lf 11879702701) (lf 9150503889449974857772) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 882794047985975322) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368016167116) (lf 675618017350172686) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51129237020685) (lf 9371720692151699734552) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325099) (lf 9150666024534118629430) (lf 12819325099) (lf 12819325099)) (node (lf 65426781003847) (lf 141298653642794) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 8707745989688981749780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 88521021857818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 2105462) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 108861986488346) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11074084997) (lf 3457353) (lf 7305676355290286866468) (lf 11074084997)) (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 1157533965012746248) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070935) (lf 90169080578056) (lf 14967070935) (lf 14967070935))) (node (node (lf 927837190414786698) (lf 8043465042451602014224) (lf 7453376411968333201450) (lf 927837190414786698)) (node (lf 8707709976289488486564) (lf 8855220874082240544808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058123378647646346) (lf 10805690382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65978214719560) (lf 882796790993436684) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 13745439023113) (lf 7896134284241535614992) (lf 1044950570190569554) (lf 13745439023113)) (node (lf 12416622741) (lf 9371783754641110941742) (lf 12416622741) (lf 12416622741)) (node (lf 7583965257) (lf 1157533966891794468) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 7748515294555805351950) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 52228882882575) (lf 6641539521041959993372) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 9150512912042392404040) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 945864784204152902) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 6272640665065582018582) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 8707773020082839044132) (lf 92918464454789)) (node (lf 128104447385737) (lf 7895990176750040891422) (lf 128104447385737) (lf 128104447385737)) (node (lf 963883583378350274) (lf 88520618311692) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 8560172030501967134728) (lf 1056857) (lf 1056857))) (node (node (lf 97316511015049) (lf 6420178585559972954128) (lf 8781695107665167712298) (lf 97316511015049)) (node (lf 97318524477583) (lf 9371864816135868874792) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 1044923634168954900) (lf 130306960629963) (lf 130306960629963)) (node (lf 9150666052578913616040) (lf 891820483057057804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7969822190145161560200) (lf 7895909108658213191704) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107859607) (lf 9371909855430677545006) (lf 101717107859607) (lf 101717107859607)) (node (lf 49483795300435) (lf 891803996489564198) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507192107185) (lf 1044913186795225102) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 270367) (lf 9371702679952213475356) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9372062994310682837068) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 1071967772794011722) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 107762206408726) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13624270987) (lf 3473789) (lf 7748398214159633039398) (lf 13624270987)) (node (lf 102815948431499) (lf 7896044219945569435678) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125765) (lf 141300800765964) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 8781695088973470040072) (lf 2105553) (lf 2105553))) (node (node (lf 99516339658901) (lf 7895963147455695224848) (lf 8707908145663846449220) (lf 99516339658901)) (node (lf 8781505959783715651726) (lf 8855220876281263800364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330831) (lf 1157552657650221078) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057873069) (lf 14093533196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 120409073868939) (lf 6420223625954293252120) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 891806195512819754) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980418773) (lf 738671710668357652) (lf 16980418773) (lf 16980418773))) (node (node (lf 95119098552453) (lf 8043591149838238384156) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564833) (lf 9150666042126304673878) (lf 1564833) (lf 1564833)) (node (lf 999920078253867162) (lf 15570575464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522833) (lf 6272631660065350516762) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863553039) (lf 963883583041880142) (lf 945847189132427302) (lf 43433863553039)) (node (lf 59926403964965) (lf 9150512888952648220702) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 738678859104550926) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 9932275724) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 9371729694952907980816) (lf 130855172161606) (lf 47830836387863)) (node (lf 11879686313) (lf 9371873825534146887724) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 1157540563290570778) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 7453223274187839537166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386186389) (lf 7527091320773662916632) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124085) (lf 7896107285733515526202) (lf 4094124085) (lf 4094124085)) (node (lf 65427317907479) (lf 1157533969039278148) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 7453376399873705295892) (lf 7986667575) (lf 7986667575))) (node (node (lf 3624255527) (lf 8855355975473992138780) (lf 3624255527) (lf 3624255527)) (node (lf 1728707) (lf 141303216980001) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 74774709633032) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 945840592062660634) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13221798021) (lf 3490125) (lf 765702104525652004) (lf 13221798021)) (node (lf 97318121824421) (lf 8855193846986918133790) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 1044923633363648520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 8781397851398063046664) (lf 14967038159) (lf 14967038159))) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 891806192627138602) (lf 9346855575561)) (node (lf 1062952877965025444) (lf 7600878305864728363048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132458688581) (lf 738678859507204116) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608430249) (lf 1062940778772611084) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48929945329673) (lf 8043744265628499492880) (lf 1071972167954841682) (lf 48929945329673)) (node (lf 1548469) (lf 9150485876150976970798) (lf 1548469) (lf 1548469)) (node (lf 14027448521) (lf 1044925284308811812) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017710) (lf 107761669537806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86441664369572614550798350) (lf 7600770212876601507868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 9298122893429356281928) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 1062958374515998790) (lf 8120901705) (lf 8120901705)) (node (lf 1153060608667254972) (lf 7231889371298733047830) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 8707809048879858073636) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 9297942726354516951070) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 88521021014028) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 7748524298456525225992) (lf 1827037) (lf 1827037))) (node (node (lf 936845490254913678) (lf 7379409277394614468624) (lf 1062942978467528746) (lf 936845490254913678)) (node (lf 96218744414351) (lf 9371873823335123632168) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697860) (lf 1157555956050935828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943819) (lf 1071964470836232204) (lf 16040943819) (lf 16040943819))) (node (node (lf 50031738724379) (lf 6198817661073102192664) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 9298239972726016966702) (lf 105015642742935) (lf 105015642742935)) (node (lf 119860996235458) (lf 1157540564095877158) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856689) (lf 1071934784559497230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319071) (lf 7527046286976412385308) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 52232909840411) (lf 13557309514) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 111060741341206) (lf 2105593) (lf 2105593)))) (node (node (node (lf 909820593553129611) (lf 3383707) (lf 7305793449980110340134) (lf 909820593553129611)) (node (lf 129205167055019) (lf 9297996769550045495326) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 141302814277644) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349))) (node (node (lf 117110136316053) (lf 6420241635954756255760) (lf 129755526299716) (lf 117110136316053)) (node (lf 3288719377) (lf 9371765739143089799212) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 141297311465494) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 129750291808268) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 981886983818403978) (lf 8855193843688383250456) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416524441) (lf 7896134305132256542774) (lf 12416524441) (lf 12416524441)) (node (lf 14564368581) (lf 1157540564364312618) (lf 14564368581) (lf 14564368581)) (node (lf 138555109966004) (lf 747678909923115028) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 125905424130181) (lf 7527109337371195686940) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548449) (lf 9372026973210245202010) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 141303082827884) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 91269800181786) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42884040622095) (lf 5756068777307456864272) (lf 127554489745446) (lf 42884040622095)) (node (lf 33538124849165) (lf 8855419026968287068190) (lf 33538124849165) (lf 33538124849165)) (node (lf 6040436811) (lf 882794047180668942) (lf 6040436811) (lf 6040436811)) (node (lf 16040927463) (lf 1071939182068416524) (lf 16040927463) (lf 16040927463))) (node (node (lf 47282624069655) (lf 9150404794865009737744) (lf 945866980341727306) (lf 47282624069655)) (node (lf 16174686377) (lf 9150548925446248644652) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 1071945232335880218) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574767) (lf 6272640660667535507470) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990879889489084564) (lf 9371846792941266337816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074925) (lf 8855364999165921312826) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 1044942876494856260) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259286072) (lf 111060607123476) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 127005875364007) (lf 8043735265026314502172) (lf 127005875364007) (lf 127005875364007)) (node (lf 46184589230149) (lf 725157614459142152) (lf 46184589230149) (lf 46184589230149)) (node (lf 16980353229) (lf 666607519560531976) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1062934182374506522) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 40133852274697) (lf 3539285) (lf 8707745998485074772004) (lf 40133852274697)) (node (lf 97318121824393) (lf 6862963501421172195358) (lf 97318121824393) (lf 97318121824393)) (node (lf 5235081287) (lf 1071945231127920648) (lf 5235081287) (lf 5235081287)) (node (lf 14966972575) (lf 7305676339897124077576) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 8707773023381373927466) (lf 44531361898505)) (node (lf 61026049810471) (lf 9371765736944066543656) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 1157518572655034388) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 891806189405683724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84122774184073) (lf 5829873772398985314328) (lf 1062977063327989864) (lf 84122774184073)) (node (lf 103915996881045) (lf 7896134300734210031662) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 1157555957124677668) (lf 16174948557) (lf 16174948557)) (node (lf 9372022478413690945710) (lf 909805197973864462) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014031999119) (lf 8855148809891132719132) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 9372081006510169096264) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 108862456643654) (lf 14564384969) (lf 14564384969)) (node (lf 140754603065566) (lf 8560054944608236683286) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 8781713118765142343716) (lf 110512261243017)) (node (lf 1400875) (lf 8043591150937750011934) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 91270269943820) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 8781559980984648679432) (lf 1826977) (lf 1826977))) (node (node (lf 29139004497941) (lf 8043492064049366286352) (lf 11409473578) (lf 29139004497941)) (node (lf 131403384971407) (lf 9372026945722454507560) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 738678859641421846) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1062958370958917644) (lf 1941613) (lf 1941613))) (node (node (lf 49481915793435) (lf 7379409281792660979736) (lf 49481915793435) (lf 49481915793435)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 51132995510293) (lf 1071947981584711718) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014896) (lf 675621315885056020) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1351717) (lf 9371720694350722990108) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 9150666037728258162766) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 1157554860700041298) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 945838393039405078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 882796794349125670) (lf 42334217805837)) (node (lf 1053937981860438154) (lf 8043681222930297585694) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107132035269) (lf 141303216979980) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 738668406630367244) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283269) (lf 7895981161854204739600) (lf 8707773038774536716358) (lf 117110136283269)) (node (lf 7583703085) (lf 7527172396562072010796) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 1157515274522755098) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 966668) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 33537051025429) (lf 7527046284777389129752) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 8855401025763917086774) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 1157554858015686698) (lf 1761367) (lf 1761367)) (node (lf 1135043460841767092) (lf 8560054943508725055508) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1026919682631073957) (lf 9150422815860589019164) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105529) (lf 9372081032898448162936) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 141303217045614) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 93468823470106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 113810124972175) (lf 6420151563962208682000) (lf 7305793452179133595690) (lf 113810124972175)) (node (lf 97318390292645) (lf 9150666011339979096094) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 1157536164438687758) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 765702099425329164) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782161559) (lf 7527172381168909221904) (lf 1044946172144058442) (lf 118209782161559)) (node (lf 1491124) (lf 9372062976718496792620) (lf 1491124) (lf 1491124)) (node (lf 1712209) (lf 10805788698) (lf 1712209) (lf 1712209)) (node (lf 69276682272814) (lf 7305676343195658960910) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9298140900131284402234) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 1071964474259128388) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712016057) (lf 129752305074196) (lf 16712016057) (lf 16712016057))) (node (node (lf 126456052383911) (lf 9150566931048665137180) (lf 126456052383911) (lf 126456052383911)) (node (lf 117111747322053) (lf 1157509775756574728) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 675614718815289352) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 10335731738) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1597579) (lf 3375433) (lf 747687706016137252) (lf 1597579)) (node (lf 57727112241189) (lf 9372080982320913285148) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 882794046778015752) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 7453223270889304653832) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198828687) (lf 7600743184681767469072) (lf 8781532978078582079530) (lf 113811198828687)) (node (lf 130304007577765) (lf 7379481348182792060968) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226456770) (lf 1157555955648282638) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 90167872618508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117659959230615) (lf 7600977371862391160848) (lf 130855440597066) (lf 117659959230615)) (node (lf 1387141674337476628) (lf 7600896323561772761134) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5436448841) (lf 1157518573728776228) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 765690009897746446) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 52228882915343) (lf 6198817663272125448220) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 9371864833728054919240) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962077846) (lf 17248583748) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1711438235534458940) (lf 84672461881366) (lf 1711438235534458940) (lf 1711438235534458940)))) (node (node (node (lf 39585103085577) (lf 3473761) (lf 8781541981979301953572) (lf 39585103085577)) (node (lf 128104984289445) (lf 6862972508620426952734) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 17248092168) (lf 127008023060679) (lf 127008023060679)) (node (lf 761945) (lf 765686711362863112) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072140) (lf 9371648630159615164432) (lf 945849388155682858) (lf 82209907429036952849072140)) (node (lf 97318524510375) (lf 9150485872852442087464) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323595) (lf 909815645347594260) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 1071950177184858124) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7969714099905612644488) (lf 7379400274593406222360) (lf 130857722298476) (lf 7969714099905612644488)) (node (lf 11437512784544570728470) (lf 9371873826633658515502) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1728595) (lf 765703206922960934) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 945833994992893966) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8191210140627843104910) (lf 7379454319987958022172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 9150666036628746534988) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 1044946175029739594) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 8560172038198548529174) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294652559497) (lf 3391869) (lf 11006820388) (lf 900812294652559497)) (node (lf 3892690987) (lf 7527109338470707314718) (lf 3892690987) (lf 3892690987)) (node (lf 99135164195684672269221896) (lf 141300398063628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 8781596009781667708936) (lf 1777873) (lf 1777873))) (node (node (lf 46181367611413) (lf 6346436645261274316816) (lf 111063828348996) (lf 46181367611413)) (node (lf 7010555477762724118670) (lf 7600842279266732589100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 909815645481811990) (lf 43435743043599) (lf 43435743043599)) (node (lf 61579966644268) (lf 13556596748) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 120409073885339) (lf 8855148807692109463576) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 14564368595) (lf 17248337958) (lf 14564368595) (lf 14564368595)) (node (lf 16980582613) (lf 7231862348601457147924) (lf 16980582613) (lf 16980582613))) (node (node (lf 3489988645) (lf 8855220867485170778140) (lf 3489988645) (lf 3489988645)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 120410684874907) (lf 1157554862176436328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 129752439291926) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1171471) (lf 1144021519950659638) (lf 909818392113397798) (lf 1171471)) (node (lf 26941055131661) (lf 7896134291938117009438) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 725162012908371982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 1062927584632881164) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248516) (lf 7895990169053459496976) (lf 127556637229126) (lf 954862087519248516)) (node (lf 11879702697) (lf 9371864818334892130348) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 1157532866709061658) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 82472901722126) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85837127663781805736280084) (lf 7600842268271616311320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325083) (lf 9372026953419035902006) (lf 12819325083) (lf 12819325083)) (node (lf 47834326425623) (lf 11409825834) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 8781532965983954173972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30239724216359) (lf 9371846795140289593372) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 91270270689318) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 765686706262343688) (lf 14832853205) (lf 14832853205)) (node (lf 3490079) (lf 111061009776666) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221568645) (lf 3490121) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 57727112224777) (lf 6862945487022662680606) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 909815644542287880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 6272640657369000624136) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837191354318991) (lf 8855121781696298680336) (lf 7748524317148222898218) (lf 927837191354318991)) (node (lf 1062946280693907620) (lf 9150368779262130241576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634058124478159274122) (lf 17248141326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65977744687144) (lf 891803990382395404) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 31337759301653) (lf 9150512881256066826256) (lf 127557442535506) (lf 31337759301653)) (node (lf 1515701) (lf 7600959373956556062766) (lf 1515701) (lf 1515701)) (node (lf 5436416017) (lf 909817295487451172) (lf 5436416017) (lf 5436416017)) (node (lf 131407143362735) (lf 8707745986390446866446) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 86440483642843358226989070) (lf 6862900449926877265948) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12684992669) (lf 9371873840927309676616) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 1157540566243360838) (lf 5973385289) (lf 5973385289)) (node (lf 16980484317) (lf 7231871356900223533078) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 110510650499205) (lf 3408241) (lf 8781559996377811468324) (lf 110510650499205)) (node (lf 128104984289417) (lf 8043564129339985739806) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035941177416278210) (lf 141297176444940) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 729121) (lf 8707745983091911983112) (lf 729121) (lf 729121))) (node (node (lf 114908697059465) (lf 6641539514444890226704) (lf 1044928579958013994) (lf 114908697059465)) (node (lf 131403519221927) (lf 7896134297435675148328) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 1157552657516003348) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 945863679390810124) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 12819292327) (lf 8855419035764380090414) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 1157533967026012198) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 127552879132686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 270365) (lf 6420241642551826022428) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9372081008709192351820) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 1157555959674814538) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056881) (lf 891795197510860822) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11476885643) (lf 3506557) (lf 8560054953404329705510) (lf 11476885643)) (node (lf 129205167038635) (lf 8043618172535514284062) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 115459526115340) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 1044909888260341768) (lf 1712289) (lf 1712289))) (node (node (lf 117108525703317) (lf 8043537100045640073232) (lf 1044942873609175108) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 9150368781461153497132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1157554856673509398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 1062977062656868364) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 837756402579759242) (lf 6715371531134182948888) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12416622761) (lf 9150485880549023481910) (lf 12416622761) (lf 12416622761)) (node (lf 14295916741) (lf 1157533967294447658) (lf 14295916741) (lf 14295916741)) (node (lf 16980287669) (lf 90169885884436) (lf 16980287669) (lf 16980287669))) (node (node (lf 125905692598437) (lf 8043600157037493141532) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105535) (lf 9372026971011221946454) (lf 2105535) (lf 2105535)) (node (lf 999920078253801626) (lf 17248878696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375385) (lf 738675009203240986) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43433863667727) (lf 1144031966183538774) (lf 115459861659686) (lf 43433863667727)) (node (lf 33538124898317) (lf 9371873817837565493278) (lf 33538124898317) (lf 33538124898317)) (node (lf 49483258363979) (lf 747686058359308302) (lf 49483258363979) (lf 49483258363979)) (node (lf 1876165) (lf 882787994900283404) (lf 1876165) (lf 1876165))) (node (node (lf 47832447000599) (lf 7600869285471334072336) (lf 13288521798) (lf 47832447000599)) (node (lf 11879686289) (lf 9371900847131911159852) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 1044923634571608090) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298240007367613317292) (lf 8707601871202370748430) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 121508719730843) (lf 9371765728147973521432) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 65426780905495) (lf 909834887673495620) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 891794097999233044) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 9371864809538799108124) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 1319041) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 9126903816) (lf 14832804045) (lf 14832804045)) (node (lf 3506473) (lf 115459056353306) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 882795696851320965) (lf 3359055) (lf 93469494558756) (lf 882795696851320965)) (node (lf 101716168335525) (lf 9150341752166807830558) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 1157552656710696968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 747672312853348360) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854093) (lf 6198808649475800924176) (lf 108863060230186) (lf 26939175854093)) (node (lf 1433647) (lf 7896026211044618059816) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 747686058761961492) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 91267384262668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84628054252200188107210772) (lf 9372026932528314974224) (lf 130855977467986) (lf 84628054252200188107210772)) (node (lf 12148056213) (lf 9371846805035894243374) (lf 12148056213) (lf 12148056213)) (node (lf 16174948559) (lf 1157552658589745188) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 7453376396575170412558) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86441664369572614550765582) (lf 7822131141761518780444) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 9371909869724328706120) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 1157554859894734918) (lf 5973286937) (lf 5973286937)) (node (lf 69826975227999) (lf 7305676347593705472022) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 115459727441956) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 9371729702649489375262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453701) (lf 141297579147276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 891787500929466376) (lf 1827033) (lf 1827033))) (node (node (lf 7674638256168252850312) (lf 7526983229984559317008) (lf 129753781469226) (lf 7674638256168252850312)) (node (lf 131403384971431) (lf 8855401018067335692328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815690) (lf 88520619114516) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943787) (lf 107760058925068) (lf 16040943787) (lf 16040943787))) (node (node (lf 50031738740763) (lf 6346391613663047041048) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 9372026949020989390894) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119861130453186) (lf 1044926383820439590) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507057660081) (lf 130851414065166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1319069) (lf 7600833263271384809500) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9298122896727891165262) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 17248632906) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 8560235088593331830806) (lf 2105585) (lf 2105585)))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 7748515307749944885286) (lf 24740957921293)) (node (lf 129205167022219) (lf 9371783745845017919518) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906183) (lf 129753177489420) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 1071931486024613896) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626117) (lf 6715389541134645952528) (lf 1071964471373447236) (lf 99516339626117)) (node (lf 7583703087) (lf 7527109346167288709164) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 10805755926) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 15838576652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981886983952621706) (lf 9371702677753190219800) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622809) (lf 9150512902146787754038) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 1044928582843695146) (lf 14832804037) (lf 14832804037)) (node (lf 138555109834932) (lf 91269397528596) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 99517413499013) (lf 7822257242551085383708) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105533) (lf 9372081016405773746266) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 15839010924) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 7748398207562563272730) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42884040736783) (lf 5829855753602429288464) (lf 129753513033766) (lf 42884040736783)) (node (lf 59926403915789) (lf 9150566932148176764958) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 10066509836) (lf 15638257863) (lf 15638257863))) (node (node (lf 47282624118807) (lf 9371765723749927010320) (lf 115462277578826) (lf 47282624118807)) (node (lf 16174686353) (lf 9371927868729675431980) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 1157555956453589018) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 7231871352502177021966) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 8117414157133615939732) (lf 7896125281440327368728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094074909) (lf 8043735281518988918842) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1157552660737228868) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 115458653700116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100067236446375) (lf 9371900838335818137628) (lf 100067236446375) (lf 100067236446375)) (node (lf 5100863557) (lf 725160912994074632) (lf 5100863557) (lf 5100863557)) (node (lf 14832738461) (lf 81372987424776) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 129752707727386) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 40134926016521) (lf 3359067) (lf 882795694837497892) (lf 40134926016521)) (node (lf 128104984289447) (lf 7527046288075924013086) (lf 128104984289447) (lf 128104984289447)) (node (lf 5771952199) (lf 1157555955245629448) (lf 5771952199) (lf 5771952199)) (node (lf 17114587295) (lf 7453250292487068925960) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 909820591136653354) (lf 26939175837705)) (node (lf 34637770743823) (lf 8043618178033072422952) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551661581) (lf 882794047583322132) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 909820588183601164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715094462601) (lf 6198808653873847435288) (lf 129757942218856) (lf 101715094462601)) (node (lf 12685058213) (lf 8043708253324154880046) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 90170758971428) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 111060204470286) (lf 1974385) (lf 1974385))) (node (node (lf 122606218043535) (lf 9150296715071022415900) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8043708269816829296716) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 141300532691014) (lf 16711885015) (lf 16711885015)) (node (lf 140754603065534) (lf 8781415873493153955862) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 756688309946753156) (lf 3473785) (lf 1062939679932645412) (lf 756688309946753156)) (node (lf 32438747504683) (lf 7379517371482252951582) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 141298384551948) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810649) (lf 909801899438981128) (lf 1810649) (lf 1810649))) (node (node (lf 46731190542357) (lf 8855148803294062952464) (lf 891820486278299716) (lf 46731190542357)) (node (lf 105015105872015) (lf 9372062974519473537064) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139599) (lf 747686058896179222) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930637) (lf 13288128524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 49481915809819) (lf 7526983234382605828120) (lf 49481915809819) (lf 49481915809819)) (node (lf 8120639541) (lf 9371765743541136310324) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731908) (lf 1157555957258895398) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445818464107209818288) (lf 82473304375316) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 9298239990318203011150) (lf 499761) (lf 499761)) (node (lf 121510733373595) (lf 1157555960211685458) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 115458787917846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24191134990349) (lf 3539327) (lf 107763280150566) (lf 24191134990349)) (node (lf 1053944578930204810) (lf 7600977379558972555294) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107668906181) (lf 10805493772) (lf 128107668906181) (lf 128107668906181)) (node (lf 128658297356482) (lf 765690004797243404) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 810733705035423876) (lf 9371720687753653223440) (lf 909835984299442246) (lf 810733705035423876)) (node (lf 3288670225) (lf 7600977387255553949740) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 747686059164614682) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 666610818095415310) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129237069845) (lf 7822194189957278826520) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107371) (lf 9150548930943806783542) (lf 12685107371) (lf 12685107371)) (node (lf 48934106587159) (lf 1071950180607967274) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 765693308432629780) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026915284316102788) (lf 9297996768450533867548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1450145) (lf 88519813898248) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 15973228654) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 882790197279359002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 113811198713999) (lf 6715299469142098378768) (lf 7453367404769078444074) (lf 113811198713999)) (node (lf 130304007577771) (lf 9372026940224896368670) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410282221707) (lf 945844441963970574) (lf 120410282221707) (lf 120410282221707)) (node (lf 15503777959) (lf 882795691481792524) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782210711) (lf 7600959357463881646096) (lf 127556905664586) (lf 118209782210711)) (node (lf 1523892) (lf 9372080991117006307372) (lf 1523892) (lf 1523892)) (node (lf 5436465229) (lf 17248239642) (lf 5436465229) (lf 5436465229)) (node (lf 132507192058063) (lf 7748398200965493506062) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 17044242358287) (lf 9371909843336049639448) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107741) (lf 9371927876426256826426) (lf 8389107741) (lf 8389107741)) (node (lf 999917878962176198) (lf 1157555959272161348) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16711884985) (lf 1071938083094380564) (lf 16711884985) (lf 16711884985))) (node (node (lf 126456052433063) (lf 9298140883638609985564) (lf 126456052433063) (lf 126456052433063)) (node (lf 125907840344261) (lf 738678858701897736) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604059) (lf 82472499068936) (lf 8523604059) (lf 8523604059)) (node (lf 3473729) (lf 7231871364596804927524) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 13020250244) (lf 3408201) (lf 91270471270436) (lf 13020250244)) (node (lf 26940786663433) (lf 6346436652957855711262) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 1157532865501102088) (lf 117111747289221) (lf 117111747289221)) (node (lf 6375989279) (lf 8781388844198808289288) (lf 6375989279) (lf 6375989279))) (node (node (lf 783713206245908618) (lf 7822104113566684741648) (lf 882798993372381226) (lf 783713206245908618)) (node (lf 130304812884133) (lf 7600842277067709333544) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 88520216461326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 11006148620) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117659959279767) (lf 7896125277042280857616) (lf 13556957258) (lf 117659959279767)) (node (lf 11363464596172608667668) (lf 8043618181331607306286) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965261) (lf 882795697723179044) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 93468018163726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52231030431771) (lf 6346391615862070296604) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 7896134315027861192776) (lf 12685058221) (lf 12685058221)) (node (lf 999917328870719638) (lf 909835987185123398) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438235534327868) (lf 7453223278585886048278) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 39585103151113) (lf 3490145) (lf 108862657576996) (lf 39585103151113)) (node (lf 101716168319113) (lf 7379481342685233922078) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023109831) (lf 88520215609356) (lf 127008023109831) (lf 127008023109831)) (node (lf 761937) (lf 93467615510536) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072136) (lf 6198817656675055681552) (lf 115460130095146) (lf 82209907429036952849072136)) (node (lf 97318524510351) (lf 9371846801737359360040) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849541) (lf 945844442366623764) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150634525732254580904) (lf 93466407550988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7969822190145161576596) (lf 7526974227183351070744) (lf 15838658668) (lf 7969822190145161576596)) (node (lf 12416639143) (lf 8855401021365870575662) (lf 12416639143) (lf 12416639143)) (node (lf 6107603027) (lf 1157518573862993958) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 115458251046926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140627843072142) (lf 7527028272577902870556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 1157552661139882058) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 8707745990788493377558) (lf 1056895) (lf 1056895)))) (node (node (node (lf 10403045515) (lf 3416479) (lf 7231889380094826070054) (lf 10403045515)) (node (lf 102816082665643) (lf 7600896314765679738910) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485861384) (lf 108862456250380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 945830696458010632) (lf 2105561) (lf 2105561))) (node (node (lf 46182978224149) (lf 6420223621556246741008) (lf 945863681806843972) (lf 46182978224149)) (node (lf 8781505959783715651750) (lf 7822203208151649861676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 945844442500841494) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177036410924) (lf 1062964968028782604) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 120407194820747) (lf 9371657641756916432920) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416639145) (lf 9372080995515052818484) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 882798996258062378) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582581) (lf 7453223277486374420500) (lf 16980582581) (lf 16980582581))) (node (node (lf 3490021413) (lf 9371729701549977747484) (lf 3490021413) (lf 3490021413)) (node (lf 1564857) (lf 9372062998708729348180) (lf 1564857) (lf 1564857)) (node (lf 999920078253867210) (lf 1157555961688080488) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457297) (lf 130851950936086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 25840603766799) (lf 981891933633462330) (lf 111061815083046) (lf 25840603766799)) (node (lf 33538124898341) (lf 8043708244528061857822) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 725164211931660302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941733) (lf 78073244532748) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 129755660517446) (lf 1237015)) (node (lf 11879702673) (lf 7896134299634698403884) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 891801247240732698) (lf 131406606491847) (lf 131406606491847)) (node (lf 8855504637150434525356) (lf 84671925010446) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85837127663781805736280076) (lf 8043564126041450856472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12550758555) (lf 9372062982216054931510) (lf 12550758555) (lf 12550758555)) (node (lf 65426781003799) (lf 17248370730) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800663) (lf 882786898744475668) (lf 8523800663) (lf 8523800663))) (node (node (lf 3087335463) (lf 7600977378459460927516) (lf 3087335463) (lf 3087335463)) (node (lf 1630403) (lf 93469293944874) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 882780298318807048) (lf 14832853197) (lf 14832853197)) (node (lf 3522847) (lf 8707809043382299934746) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074183301) (lf 3391821) (lf 7748398213060121411620) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 7895963155152276619294) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7822338331541218279556) (lf 945844441561317384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 7231871349203642138632) (lf 17114587355) (lf 17114587355))) (node (node (lf 927837191354310794) (lf 9297843639466133225488) (lf 8560181056392919564330) (lf 927837191354310794)) (node (lf 1062952877965025450) (lf 9371729708147047514152) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 725164212334313492) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 945847186716147724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48929945346069) (lf 9298086833846011674640) (lf 1062964968700084306) (lf 48929945346069)) (node (lf 12685058213) (lf 7896107279136445759534) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 945846092506480676) (lf 7583965201) (lf 7583965201)) (node (lf 140203773255855) (lf 8781532962685419290638) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 86441664234464075638292494) (lf 7379409283991684235292) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 8855401035659521736776) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 1044943976006484038) (lf 8120901717) (lf 8120901717)) (node (lf 16980484285) (lf 747680009434742806) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 92919001325701) (lf 3441009) (lf 909817292601770020) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 8855220868584682405918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789314) (lf 88520752545804) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1056849) (lf 882780301674709000) (lf 1056849) (lf 1056849))) (node (node (lf 114910844559497) (lf 6715326490739862650896) (lf 127554758180906) (lf 114910844559497)) (node (lf 131403519221903) (lf 8855364989270316662824) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1157554856539291668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1044942872669356044) (lf 15906726091) (lf 15906726091))) (node (node (lf 32437673631771) (lf 9297861658262689251352) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292311) (lf 9371927869829187059758) (lf 12819292311) (lf 12819292311)) (node (lf 981902380739748034) (lf 909818394999078950) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192074417) (lf 1062927585304739854) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 270361) (lf 6862963500321660567580) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8043744299713359953998) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 111061479899210) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 108861718052886) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13624369291) (lf 3539325) (lf 8707628905994274553894) (lf 13624369291)) (node (lf 129204227498123) (lf 8855274911780210950174) (lf 129204227498123) (lf 129204227498123)) (node (lf 110514274869385) (lf 141301337702412) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 127552476479496) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 99516071190661) (lf 9150341744470226436112) (lf 127556503011396) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 9297942734051098345516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 1157555956185153558) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639725) (lf 127551268519948) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 981871590655615114) (lf 7895963151853741735960) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416622745) (lf 9371846809433940754486) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 909820594022334506) (lf 117112149942421) (lf 117112149942421)) (node (lf 15369674933) (lf 6272640663966070390804) (lf 15369674933) (lf 15369674933))) (node (node (lf 99517145063557) (lf 9371765730346996776988) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548473) (lf 9372062999808240975958) (lf 1548473) (lf 1548473)) (node (lf 990912328639266970) (lf 1071986464491683948) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408153) (lf 90170288537626) (lf 3408153) (lf 3408153)))) (node (node (node (lf 25290780835855) (lf 1144046259834699888) (lf 8781695105466144456742) (lf 25290780835855)) (node (lf 59926403964941) (lf 8043735266125826129950) (lf 59926403964941) (lf 59926403964941)) (node (lf 5235114059) (lf 1157516373229092878) (lf 5235114059) (lf 5235114059)) (node (lf 1876133) (lf 1044917583901540364) (lf 1876133) (lf 1876133))) (node (node (lf 47832447049751) (lf 7379517363785671557136) (lf 8707809069770579001418) (lf 47832447049751)) (node (lf 16174686381) (lf 8043744281021662281772) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 1157552657918656538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 8781388847497343172622) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730837) (lf 8043618169236979400728) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 1157536168062566468) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259417176) (lf 108861583835156) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 127005338443943) (lf 8043708243428550230044) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 88519812939784) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 6272532570977943535624) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 1044919783864991770) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1122313) (lf 3391829) (lf 7453367401470543560740) (lf 1122313)) (node (lf 92919941079177) (lf 9371702681051725103134) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1062938031873163272) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 91268592222216) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 6420169578360718196752) (lf 7748542331546732412970) (lf 44531361898509)) (node (lf 26941189316623) (lf 8855256902879259574312) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 1157516373631746068) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 11140382732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84628054252200188107210760) (lf 9372062961325334003728) (lf 14093828178) (lf 84628054252200188107210760)) (node (lf 1482917) (lf 7600977388355065577518) (lf 1482917) (lf 1482917)) (node (lf 14027448465) (lf 1157554857613033508) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762365821102) (lf 8781541969884674048014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421577519247) (lf 7895918118056491204636) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309039) (lf 9372026963314640552008) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 1071965573770756166) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893308837950) (lf 7453250300183650320406) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 8781695104366632828964) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 6862999530218191224862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964805) (lf 90170758299660) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 108860778528776) (lf 1827025) (lf 1827025))) (node (node (lf 936845490254913672) (lf 7600770206279531741200) (lf 1071950177722286122) (lf 936845490254913672)) (node (lf 105015105904783) (lf 9150548923247225389096) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472097464516) (lf 10805739540) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 13153894412) (lf 15772246187) (lf 15772246187))) (node (node (lf 31887850700827) (lf 6420178589958019465240) (lf 31887850700827) (lf 31887850700827)) (node (lf 3825655833) (lf 9298276001523035996206) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1157552658723962918) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 9530425358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319065) (lf 8043555121041219354652) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 9371909873022863589454) (lf 516153) (lf 516153)) (node (lf 12765570287955624935450) (lf 1044950573076250706) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3416479) (lf 8707809041183276679190) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 8707745999584586399782) (lf 42333143965709)) (node (lf 837765199746654346) (lf 7600959365160463040542) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502125705) (lf 141303082745868) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351))) (node (node (lf 117108525670533) (lf 7379472327789397770256) (lf 130855037943876) (lf 117108525670533)) (node (lf 3288703017) (lf 8043618180232095678508) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 17248206870) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 130849803452428) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 14295802005) (lf 1157552658992398378) (lf 14295802005) (lf 14295802005)) (node (lf 136354744402100) (lf 7231889370199221420052) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 125906229436549) (lf 8043618171436002656284) (lf 125906229436549) (lf 125906229436549)) (node (lf 1515697) (lf 9372063014101892137072) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 17248911468) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 8781415875692177211418) (lf 3522841) (lf 3522841)))) (node (node (node (lf 96216999387275) (lf 6198790635077291409424) (lf 130853024677926) (lf 96216999387275)) (node (lf 90673421238059478307651620) (lf 9298140884738121613342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129206509478091) (lf 1157533965415399438) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257831) (lf 1071941381091704844) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985504407) (lf 7600896307069098344464) (lf 8707908148962381332554) (lf 100615985504407)) (node (lf 12550856885) (lf 9150666019036560490540) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125265038) (lf 88521021767706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 91268994875406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 990895282853224602) (lf 9371864807339775852568) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631447) (lf 1062957275004371012) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070709319761976) (lf 1044916485330108436) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1035927981531660455) (lf 8043744272225569259548) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5637734469) (lf 1157507576733286408) (lf 5637734469) (lf 5637734469)) (node (lf 16980353181) (lf 6272568599774962565128) (lf 16980353181) (lf 16980353181)) (node (lf 3375425) (lf 1071941381629263898) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 40134926082057) (lf 3375457) (lf 107763145932836) (lf 40134926082057)) (node (lf 101716168335497) (lf 7600833264370896437278) (lf 101716168335497) (lf 101716168335497)) (node (lf 5772001351) (lf 88519813808136) (lf 5772001351) (lf 5772001351)) (node (lf 778333) (lf 7748398197666958622728) (lf 778333) (lf 778333))) (node (node (lf 44531361882121) (lf 7600761199080276983824) (lf 111062083518506) (lf 44531361882121)) (node (lf 61026049810447) (lf 9371783751342576058408) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 1157532866306408468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 945849385739436044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 119307280507017) (lf 6346382606463792283672) (lf 1071984262582747240) (lf 119307280507017)) (node (lf 12148056213) (lf 8855364992568851546158) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 141298250989604) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 8560235084195285319694) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7010483411371519295630) (lf 9297870667660967264284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 8855365009061525962828) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 13288874054) (lf 14564384921) (lf 14564384921)) (node (lf 140754602934462) (lf 93468555034646) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 900803498022609028) (lf 3506553) (lf 129753378816036) (lf 900803498022609028)) (node (lf 31888924573739) (lf 7896026205547059920926) (lf 31888924573739) (lf 31888924573739)) (node (lf 48933166964745) (lf 93469293232140) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 111059801817096) (lf 1810641) (lf 1810641))) (node (node (lf 46732801155093) (lf 9150296708473952649232) (lf 108864805060676) (lf 46732801155093)) (node (lf 131404458746023) (lf 9372080988917983051816) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 765700457405693974) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930605) (lf 945866977925742604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 102815008792731) (lf 7600770210677578252312) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731860) (lf 91270270599206) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445818464106941382832) (lf 8781343814799604269076) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 28590255439909) (lf 7527055294175667142684) (lf 28590255439909) (lf 28590255439909)) (node (lf 466993) (lf 9372026966613175435342) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 115459526410322) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 1044917584841736214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 41783321034765) (lf 878304192388087836) (lf 891803993603883046) (lf 41783321034765)) (node (lf 1053944579064422538) (lf 7896125284738862252062) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128106595131529) (lf 1318924) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 891790796242665484) (lf 15906709733) (lf 15906709733))) (node (node (lf 954848893111279748) (lf 7379481334988652527632) (lf 111063962566726) (lf 954848893111279748)) (node (lf 7583703081) (lf 8043699245025388494892) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1157516374034399258) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 81373390077966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 33537051025421) (lf 7895981166252251250712) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107355) (lf 9371909859828724056118) (lf 12685107355) (lf 12685107355)) (node (lf 65427317907539) (lf 1157555957527330858) (lf 65427317907539) (lf 65427317907539)) (node (lf 8121147479) (lf 93468420816916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1026919682362613892) (lf 9371783744745506291740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105521) (lf 10805583884) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 17248927854) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 107762474844186) (lf 3490077) (lf 3490077)))) (node (node (node (lf 96217938911371) (lf 6862873421732043227152) (lf 7748515309948968140842) (lf 96217938911371)) (node (lf 103915460059301) (lf 9372062969021915398174) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206375243915) (lf 1044923633766301710) (lf 129206375243915) (lf 129206375243915)) (node (lf 1071984270166769830) (lf 891802890870751244) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 100066162573463) (lf 7896107262643771342864) (lf 1062960570653573194) (lf 100066162573463)) (node (lf 1523894) (lf 7600878309163263246382) (lf 1523894) (lf 1523894)) (node (lf 5436465225) (lf 747687708901818404) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 8560054940210190172174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 34636696870935) (lf 9372026936926361485336) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 107762945015876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 130851816718356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1384489) (lf 9371927859933582409756) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 747686057956655112) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087583) (lf 8781343808202534502408) (lf 6376087583) (lf 6376087583)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p39458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c59e85db06ee1e2a933c343067a25b40658b3ca4a71ebc32083e107aa498493286bb0f5e1ecc5b387b516ca1ec45b487a50c8e0f841ed85e306fa1e2c5af8845077e0d041a187b7153625b4416812b0e4a00ec2858b4e96bf0df42f187770f1620dc314c847108907063da87b124ca1aec3d787b316ce2d945b487a50c820f841ea81c115360d0416f9267017218a43bb883710721edc3dc8845105e1c94313878b06fa4982314c6290376499c05c87b50f62496c37186e50f5e1ecc5b388650c96191c1f083db0b12163c2c9859716be2d5c5a7896d07f604ac09380310af2001c23182ff0496494a314d26701721ebc3da8b6503822a6c16f87b316ce0d0493286bb0f4a191c1f083db24da1ddc31485970e4a25b4417812b0f72005c3f48210a4df034c095526b8c960f841ef80b6a4cf1e943d887af16d21ecc5b392650a4a070454d834124d6499a936c7af0f6a2d9416f87b316ce0d0493286bb0f4a192c1f083df107220f43dc87bb105e1fac39282110a1e005c05b88f4a4d7163c2ed87770a7e209c41b526783821ed43d8925b0dc649943d78b5724ce154465652678f5e2d5c3d9848f0f6a1aac21983fb24cd49a61808752a4cf0fc48ac8c9e83831ed43d8925b0dca09843d981ff0ea60c040e481c107be0f6c1ea83cd23ad499692d87af0f662d9c3da8b6510ca1ec432586470d021a143418a9b169e199c37286e30ea2497c1fd8462a4c720ec42447d78f7e1f5a930c179139d497e3d987b107be0f6c32e87530cfa0724118525d8066001a92dc6530f661ec4358924b0ea21abc3d78b670f6a2d9432583df07aa0a2492986ed242649665a786831b99495e2ab8750a4ab04cc67e52538f661ec43da864b0c820f7c1ea82890dca1bb432b86af0d4212c41fd87508e33356c62b82691a2d1c5e38c86570e2d49461b382fea49f0134003524d9b42130c6ef524b8cde2cca924c04702a9491e6dd87431ba5491633c922ea487065c0a7524180020fac32083e107aa14cc0a780d702f145361f5914ca47f15e4917523d808e001a91dc66724731ed43d886b10dc548de17581c923e148d617581c9045d26e691a837106da26e291ac9af06f62772919c7ab0b1217e43185231a3ea1fea917c3e70861485e28c9216a45b0f3431c81a482830504003522b868e48a61a682faa44f0d3c17d52258286001a911c1ed066948860da838307460f8a90fc1b502ed48761a7834905f5486e0358069126d4866171828ea42f0fec23251f987ca144c306920d23f2193c23a85a108291d063da851f0e8148566218c4507c5484e1fd85ed0961484634986970cb9483e3da8740a41b17942f38414a41711d427852098d6a1c4a903c93f00ce2592902c7f90785480e1d2920187560bfa8ffc71f0df147e628991f90c9d295e52b806b00d2289a52bca5700ce2c328fec3e508251fde3fb83c2a3f7072411c51f9889613c28fbc7bf105547d63dc8838a3e718c43ed8847104147c611782390cee07f28f7c6b30cb947b60da85f502ed209e423881690271ef441386308fe306d42f8817684f3177c361827909421fc441488128fef1fdc428c85310a147ae2d38780a3d3198c20951e78562097a8f2c67d0cb9478e2ab80dea3c30cb417f51df8cde07828eecc39186e0f8a8edc2eb070e072414451d987020bf28ebcd211a460f8a8eac1b72356191c1f151d38d3e1d428e8c169060e1f748e7c83b0fe547361bf91cb870a1d628e4c6770cb9471e32f865ca38b0e1c17583e2824706dc09151c38b4214641fd8468a3831ef43ff51bf836606dc49951bd9a4a349c1f151bb87d6153429951b9891e11c28dbc31905f946d61fe865ca36716948d551b1862a037264dcc9919360f8a8d7c31705f546b60db85a9025146ae0db8128a3530e941b4419f83660e9c0cf51a78cf219728d2c6b50cb9468e1a28334a34319c432e519f87d21adc24645618ac21574318519d8aa214ca8c9c3eb2325466e33c90b688530f9c2145189864246228ccc8470fb5465e3d68723232b0f0c41888330ff9464e2a78532a323211c416518f87ca1134214518d8cde197240ac8531029462e18f81e0a3130d5c17f4b198f6a1ec43d78b3b166a1af458c51878c961904003800d097146161ef83d500260a4a8c1c64b07c20f7c0595181853209128bbc7b50f6645da8bfc579020d45f60ff820b040a308468f800b03b93606219843908823604610800d082145ee0078006a2f300340034b638f6a1ecc343868916c545de3438689179545d6336865ca2d31ed43d89168a2db1ed43d8916ca2e709840e3517182b204ea8b7c0db000d45b614086e4a2d70a6c120516989521b8a8b3c2a303d5459621c841aa2c705640645161801e03928afc6510f6a1ecc32586470cea1194355515d800e092c0f0515b8a9a1d428acc7b30f6215443a851578eda2ce28aac76517812cce3d987b1062e1d4a567c7b50f622ccc567515384ea31028a8d14705fd453e2618472a29b153420a514b84c209028a4c52d0ea1451e19081ea96671ed43d886c10d862cca567cacf0d7a2b2a8a2c32303d1450e10181c4a28309d424d913f82b2018a89ec49507f144ee3d987b10ea544e617b8752a26f09bc24d8adea26b196c899c5790a6944c6261841ea25f1ed43d782b50e2544b614d8244a2570f7c1ed81ed0461) (ReplayFast.packedGroup 6 0x2a6c1ef83d5052600ca5c2c019182900ce9258a9b0f5e21a43d98bab0f622eb43da8ba70c820f841ef83db07aa2b9435f8dc50d061a145c28aab047200e4019890909fe27b438c8b67a49e05da5b2c66f03bd2d860e481cd22752d460d691d0969f1ad48974b3d8c960f841ef8039016d2b4e33287b50f6619dc10c86a295371ed43d883df07aa1ba4333923914ff492c14449cf8f661ec4333875291eb1f6c42387ce90631eec41846ed86862d7a374c6ed0ca61ba2436d23b051121961ef83d510ca075414948658c960f841ef83d5000e1aac0e480410166012414746ab87be1aa61ea829289ff1afc02a8c56866f1aac32886a880f7050c07480b9066e1ed43d987b10f5e1e9432083e107aa01ec5408a7d14fe1a0c5af8179134101ee073814301d213fc21980ed10ca02e419b81090f6a1ecc323863907c20f7c1ed83cd034621b417d874f24960bfc1b3814911ea14d42c2807b18420c8c600867d0d4208e40fd407b8c72039c1e683e1034e1ed43d983df07b60f5414489cf0d4210b4042807b03fa08c402249cf8f6a1ec432b867d0dca374c1918d3892db302c6038439182923d63da87b30f5e1e9432386410c7215642c083ed179a2f3c341880b8eee111c41e8833101521b60a180e7066e21b43da87b30f621ebc3d280bd178a2f245e3868316bd21b659e83cd0c720f840d187b50f661ec43d7875105fe199c09f8dc514021a0c50148658f5e191c31c83e707d615fc43644ff8f6a1ebc31c83e1079a142c28684ff14fa24545df807b034d1d6e1ef83db06f708c411b81c18016001a0a1c8f50f5e1ed45b287b316ce1d6c5a786830b26142c0e087b116d221943d286470c820f841ed83d5153619843a9925315a60b6c35f837b0e4a20b441787b70f72211441c878b0eee178c2eb85df0686273c5b08b5112da03640ba812b0286461a929ca9b0cc21ecc3d887b50eb61d4c35581c116af0f7c1ea927295371ebc3da8b650f662d9c3ad925891eb1ebc3da8b650f662d9c3ad8b4f0d0607043d88b6910ca23d454d918515a62cf435f8dc4953719b420948f58f5e2d5c320864b03821ebc3d88b690f6a2d943ad8b4f24ca1af41f78d788eb71ecc3d8864b0c8e494c00b875b11ea49b423448f58f661ec433687508eb72a6c20187af0eb62d4492980170c960f841ef80b724ea23d254dc7af0f6a2d943d88b690eb62d4435e9253002e070432583e107be2a6c05b8c5711ea015c93a80d7139d2a6e92980170c8e192c23287af0f6a2d943d88b690eb62d4435e81c10c820f841ed8caf025615644b6810b199a15e4082475ba4a6005c3da87b30c96191c3ad8a9b07f611a48af86610d452a6e3d787b516ca1ecc5b3875b15361a141a09253002e07043d88b690f4a192c323864107c20f6c5ab858f0bb61ddc41b87b7102e49ac47a801912da04ac05c925b8a820fb425c4b3d8cc2496a3add253002e07043d787b30f62192c323864107c20f7c1ed83d5167a49ec340846904720fec1fe8b570eb60c7c9308caea4f72cf40e0864b0c82371434b925b24cf0fec25c525b8f661ec43a84b3d8382192c32084b90f5e1ec45b48b3d24a6005c3d98b670f4a191c32083e107b60f541f683fb16ae163c2ed925b0d021ddc41b87b7102e150405c9261825625b405e9260a4b71ec43d78b6907f61ecc1fe87b516ca494c00b86bf15a60f7c1ed92670471494e0e087af0f662d9c3da8b650f622da4325864707be0f6c92986810d0a2a6c92d8c1908d208e435f86bd0ce22b4c5a881c907f61d6a92dc7af0f6a2d943d98b6724a61a1454d8039006623d492d8b5124eb1ebc3da8b650f622da435e81c110ca19041f083df07aa315c02b8059139e2b4c0bb924f051d496e3d787b516ca1ecc5b392530d0a2a6c01c88f500660704432864b0c820f841ea84b9096a0fec1fe925b24ea2b4c02a89cf24f305dc93bc04f000d49d63d787b516ca1ecc5b38685153607043d883df07aa0a4c933c1c90eb5496e3d887af16d21ecc0e087b516ca0f7c1ea8c570d7e1d6c9398ad2a4a707043d787b516ca1ec45b4864b0c82499c35e8b51167a496c92984b8967b1ebc3da8b650f622da435f8ad303821ecc5b383df07aa0d0419e8a9b167a49ce0e48292a4b71ecc3d8925b182a49b63308750a4b71ebc3d98b6716ae163c3d88b690f4a1ddc41e87bb0fd61ed45b292670d7a2d4435f8ad30382192c32083df07aa496c25c829307fa06ec108875b03922a6a933c7af0f662d9c0e08c1924da371422c8d950866499c2c4841ca4db0d041a18a9b007625b2933c1c11832371422f87af0f6a2d9492d9267105e1ee441c87b316ce1e943bb526783821ebc3da8b650f4a192c32087250a0e499625c8b50a4b70b7c1708a9b007223d2929c1c10f5e1ed45b287b116d20fec5a886bd1832117c6e241c18cce496c3d787b316ce1ed43d886470c821b8c0e092530b1e164c2cb8b57169e25b41fd855901a61d4a929d2650d761ebc3d98b670f6a2d943d88b690f4a192c1f083df24a6273c2f1837d16be1e2c1df83410686211454d896d0f6e20b4392850b0a1e2d3c47a803b016d494e92980b90f6a499435d87af0f662d9c5b287a524ce1ddc41b8839107e1edc3dc87bd108a20bc3ea926d12da06bc08c801724d623d4938c2e10a1e1c92936c7b10f5e2da43d280cd0196)) (q (ReplayFast.packedGroup 6 0x162404a8b45106e20843f187b117b2178c0d687a501f211141db834106722aec0a1814701ee046c53e86030c62065404d809717e1111641b87af0f6a02545a287b317ae028c5e6858901f21fe43d88bd906fa06b43d283c30ee61d940a180f714fa0e4c17b8b7e828f0f841ed86470256005c3d787b30f6a2f5c2c488210f861ec45ec85e3035a21bc3d2803b005e2e5c28686312466029c3018bd300ca29f49168147000d03e63da87af10de191c1f083db077e0b7416c82d315762be459a91db049203e40c6c12b005e001a07cc7af0f661ed45eb87a5023606343bb40a38f5e1ed404a8b45106e1fe43d88bd906fa06b43d98bd70f4a192c1f083df01f203ec53e814306720e641e180a30236034c05b8bc5122a163c16e82d90eee2aec57c818d8d0249f2051c7af0f6a02545a287e3035a1ecc5eb864b0c8e0f841ef83db0256028c2228915006a02cc952833700ca32b46298159031911163da87af10de0b7416c82d315762be459a802f23b6092400340a38f6a1ebc01b803b122a0b7455d40958ff21f8c3e787b10f5e1ed45ec837d035a1ecc5eb87a50c960f841ef833d254625fc05186210b12163c2c98bcd178a2e5c35580f901f629f40a183990786065403280b3122a025422246ab8f6a1ebc437864707c20f6c09380d1139e155c9448006812b1ed43d7864707b60ee416e80951576065401d8a7d01f246aa222c7af0f6a1ecc5eb80a30b262e5c2c48bcd0c421f3c951897f067a1fe43f187b117b20df40d687a5186203e407d8a7d02860e641e1819505ba026455d803b17e1028e3d787b50f662f5c3e792a312fe0cf418088370f8606b443787a50c8e0f841ed8777088a02e4060812b178a005c355800716a24a9448a92a7014602a2953c7b50f5e14242868033172e0fec94440a3802e1ed43d783df07aa0f3416e82d905a62aec57c8b35007609245cb82890a1a4744051806505894a9601a803701992d461f083db0f5e1ed43d98bd70f9e4a8c4bf8647088a02e4093833d0f622f643d288370ee61fe43f1837d035a192c1ef8159031e2f3407c80fb14fa050c1cc818d0786019404a8b50831f20843f187b10f5e1ed45ec85e3035a1ecc5eb87a50c960f841ef8765028603dc53e86030c62063c032809716a302cc48a44458f5e1ecc3da8bd7067a1e9441b87730eee1f3c951897f0602191c1f083db16a24a9409586ab0889201e3b281428d5700c401780cc888b1ec43d9875507c20f6c323812b002e208440387af0f6a2f642f181ad10de2f5c3d28639000e1aac1f6866d0a9a32a495383fb172e033401a89150a1a18c4222855f082e15f45e652a78f5e1ed443780330822015c01b89148d5744ec944866f0cce00cc35586c1195d4a963d887b30602192c3208755139e301e2ab8c0709712d4634087af0f661ed45eb833d0f622f641be85e307be0f6c6168c3116a2046c0dd8bf10472083455d52a3867a06b42cb80bb02294a860988cfca53f0df4943515b8f661ec48ad529d90761f423fdc7fb07854a6e33186a0a533199432e52098f6a1ebc33c9208a52f1a043bb52318eee48c41e15295835e046405492938fa220ec3e252918c9619044e791590cce4a3e33684aea51b0a7c69e528b8d761e2a8f9c1ad026217fc8f98166a5131ed43d7864b0c820f841ef83d5096211f4025804f08f22f4c0598177245a2efc48a8a0114fa01a40988c68a50f1e943258641108a1e2c35d84b8a50b20fc941c8290fa94a0616a8724a4ff012c00352618bc618c26b5c0fb23552d9e1be816892db2d9c4b68d6b088235d2600c7b324c103363da87af019a1a0c60040cd8f6a1ebc0668b96a4fb0f7c1ed91fa970b1a145c2527b8f6a1ec493cc6670dc949d63da87b30f62197c35086570dc949ce32083e107aa49e406f526d8c6249963e8883b1045498e3dd87c6a4c31ec43338750a4b3214c3f05253a4c620624e7c9cf0f621ecc923c3190ea948ee3da87b10f5e2a0435e8a7ca3a3085c5b249cf8aa200cc9258319139e1aac3609246a25f13d49174d958d561b025b3c96d08862d9a5a0cd951b76158c6e946c18f6a1ec43d78b410d822f62605c7b30f620c643a94c078632273a600c689157503363428aa681971ecc3d880cd01961d524bec9810eca25f25e3c7b30f621ebc5ed876517a12eae318877723ea208a360c6c115f92e9e337875290db1ed43d883df07aa21b43744b418f6a1ebc5a04b67887636425a0c6bd0d862be2572c7b50f66192c32383df07b608bc23286770d4127b633087529213117c20848698f6a1ecc33b82230d4500ce019924b15361ebc43487b1175a1ed45d3864107c20f7c1ea829315ca1afc38c8b41121213fc5b389ec9683492c54d87b50f5e2e9c3d88bad07aa0f7c1498ae50d7e1c6401988690c960f84059813f8092001a019c03324962a6c3d787b1175a1ed45d387b30c820f841ef83d5027e0a4c57286bf18ae3064004817913da01544848aab805600b419b49778f7e1f2a09fc01707b60f7c92587af12ee2aac117800115361ec45d687b5174e192c32083e107aa0a4c05b8ae512121afc38c8c5700aa024c4f68c8102ee0acc12b813f010d25de00b924b15361ebc3d88bad0f6a2e9c325864707c20f7c1ed83d5052602dc57289090d7e006468b8c5712ee06f402a812b168203544f64033a496) (q (ReplayFast.packedGroup 6 0x28041ea864107c205e43d887b30c96028c603875481471ebc3da807b14020f5432083e102f2025c065809510de192c06c92730143300425a40978f661ec406a80d70ea902563d787b507c219041ea807b1402273c0bc407b8f5e1ed432583e107be0f6c1ea83cd012a039c03d80b723aa24544bf80970066015c5f8810b139e30b204fc6e90d82315a04dc3df07aa49f40e491db0d2e48e414940978c96025c32084b1096a19a435d87af0f661ed45eb83df079a0f541ed809501ce01ec8ea897f0686165c1f080b7122a1ec45ec837d0bc606b43d286470c72456c3c588450f6e208441b87730b022f342b3856b189e304404f863080f7025c04a80e70f621ebc3da8bd906fa178c43787b317ae1e9432586470c8218e41ed83cd002e026c5e280a1014625fc2cb834301f2163c0199213096a12c45cb86bb0a9a01ec3c58b5f108a03343db88370ee6160419a8bcd03e2159c2b6842f1b19163e0d687b10f5e1ed45ec85e306fa005c04d8bc50142163c0b383df07aa016c57c86030eeb492c1494603891e2a6a2c7c7df0f7a21343d787b50f622f642f1837d0f4a1e1a07cc1ad0f81028e0508097012a039c3d887af0f6a2f641be85e3035a1ecc5eb87a50c96191c32083e107be0f6c1ea812701a602e45a281650fba1f7c3dc87bd0fe62134051878b03761aec14980f88143025c04a80e70f6a1ebc32386410c720f841ed83cd025a068c53e813117a61724301897f2522049a04dc097012a039c3d787b50c8218e41f083cd013604b40d18a7d026217345e9409b8f5e1ecc3da8bd70b1e1ec45ec8097012a039c1be85e3035a192c323864107c20f6c3ed897f024e02e40b287dd0f7220642a083ed0962273a04bc09501ce1ec43d787b517b20df42f187b317ae191c1f083db013604b404b801701422f143ed897f0eea049a3edc58f035a0d0c05e87c1823223d40b247758f5e1ed404b809b009e21bc06dc009000d028604b809b0f6a1ebc0508bd30b8a013c09687b117b20df42f181ad0f4a192c323864101b6156405c89cf02ca12e43ef86bb0f7a21343c540db8f6a1ebc4379178812f1ed43d7809b025a025c06d8bc48d57004c2ac40978f5e1ecc3da8bd707be0f341ea83db012a039c8ea897f0686165c32583e1016e24543d88bd906fa178c0d687a50c8e02f404b81650f6e1f743e788370f7204643bb881900361a042a08b9707da11a206dc7af0f6a026c027886f000e1ebc3da83df079a0f541ed809501ce47544bf864b07c202dc48a809b01422f4c2e280db172e006c61245f98c8e18e42c040db8f661ec432586470c82100c234855901b627b2050c09501ce1ebc3da86470c720f841e680a10bf617fc2fc8bbf14fa2f340d384df0b09188692585b785121b921cbc339072e0f0a050c09b025a11ac3d887af0f6a2f641be85e30f4a16dc40e87c110861e1a04dc09501ce1ed43d7863907c20f340d18a7d01364a845e9409b812a039c3d887af0f6a2f641be85e3035a1e9432586470c820f841ed80a10c4225fc09380b902ca1f7c4e787bd109a026c3c546218f5e1ed43d980a10f62180c5e280bd248e3242050c7af0f6a0f3431c809501ce0f840d18a7d10de0f540978b7f06d2014405080068c071ebc3da83cd0c72025407383e1034629f432380eb179a1116296858081431ebc3da83cd0c72025407383e1034629f40978b7f030205fc3d887b30c8e0f6c2228bc50142049c4bf80e902860bdc3aa40a18f5e1ecc3da8bd70b1e025407387b117b20df42f181ad0f4a192c1f083df07b60f541e680b9001202dc8ea8097122a25fc3db83430f9e1fe441081190786028431844458f661ec43258641088a036c00889cf0ea6162633384b8888b1ebc3da83cd0c72039c1f081a314fa191c32083db024e25fc0758bcd0a5a172a183c3d507be0a243da87b100661ba4360871881371aec25c86410c7219b48ad85ca812b1ec43d787b517b20df42f187a5012a1edc422928b060e492c04a87b70fb61ed43d7886f0c9619041ef83db07aa0f3414984b9096a2be4222858923ba09ac6208051230e025c04d8bc507f62e5a2c4c4450f5e1ed41ea83df24960a4c57c86410c960c1c25a886f07c201541378275122a341405b8051230d11163d787b5012a1edc42287b117b20df42f187a50f150c1e92587b50f5e0f7c1ea803315360a4c57c86c100b6315a13cc051000d063e3388412828f1aec325864107be0f54026804f051e03e625a86c10065028e19e8306812f1ebc3da864b07be0f8405b8915108a205c3ed87b117b20df42f181ad0f662f5c3d286410b1e1e2c35d809716ce150402b83ed097200ca04bc7b50f5e191c1f083db017202f404b409b8f5e1ed432583df07c202dc48a87b117b20df42f181ad0c8e0f6c0b48bf10172006c04bc12b12fd02563d887af0f6a2f641be81ad0f662f5c3d2864b0c8e0f841ef87cf106e02545a2809712fe165c1a18117022a005c05e80b7178a245400c801b15762e5c04d81bb03922be402a80a3252e11a2051c2d907da0fec019850904f1026e3d283df07b64a5c11c40978f5e1ed404a8b450c8e0f841ed80970632049a04bc8370f5e1ecc3da8bd70f4a192c1f083df01462f342c48097122a02dc952811b006a00dc55d83370682314c656877502b2063a04bc7af0f661ed45eb80a3179a) (ReplayFast.packedGroup 6 0x19e419a8197059909ce04183e70f661ec43d7864107c20f7c1ed83d5079a05dc23f886d06d2492c13986510cfa19d43a98751181608c417b85370286001c16d87dd048e0a4c24784070d760b541f88d370fce07944e342d580f61ecc3d887af0f4a2af44d58abf151e06b42f1837d05aa0e5c3c586290ff10fc603d87b30f5e1a143438a0316720fc40ac81e5192d0b6e32586410f760b6c36080330eeb101c25c42db8c820f541f0817700f61ecc3d787ef11a23712139c64107aa0f840bb807b0f6a1ecc3d887af0f4a1dd440e86e90066273c28386c10fde315c68b8a03140a26ec07c82730bbe0b6c45288450f1521be325864124f6197433684b8908b21143db882d0e4a1a1434189ab167a2792436d24b10de00cc3ee886d0d8233c2437c3cd07aa11fc1b4808307ce1ecc3d8848f103a19443a88537000e101c1fc8ce4903b192c32087750f7612d425c86b722e91dd63df824d0cb916262c489ff13be04d44d04589902e29540988b7c88ff11fc320864b0b121ac435b84b500661dd43608dd68eeb11fc2c486b107aa0f7c3ba458988fe162404183e70f661ec41ef83cd04ba097c3df87510cba19f433c82cd04ee492c320864b0fba12c43f9c407000d1efe1ef83d50cde199c149458988fe020c32586410c72173435b825d04be1efc3f9866d0b111fce23f86410c72173435b80830b96097412f87bf08ea123c13083d507c205dc1f3807b0f661ec43d7864b07be0f6c3a9875122b6456432e83010a6e14b425c867d0cea10ac140823108661fcc50189ab10331a146e647f387e21f9c3f98cdb19be08140df43f187e231123f9c15907e2327a3f3cc5319de056465647bf87ce0f7c1e687dd091219bc26f84dd0cba19f4166447f88fe020c1f387be8fb700b405b47bf87aa0f7c92582890c820f840bb87b50f621ebc31c85cd0b96001c17e83190dda00cc37483070d821fbc4dd46ed8c96190423d927b097210248ad447f8c820f541f0817701060f9c03d87b10f5e191c31c83df079a492c1448cfd08fe2e0c5be89df15b204c435f830714aa1c640d186671802032c0038c0b080e156223fc3d507be492c144864107c205dc04183e700f61ec43d7864b08fe2f544ff8af5102e1afc183922d0e3209dc0038c01080e12c223fc3d507be0a243d783db079a04cc4dd8d6718c209a48eb427787ce1ecc3d8864b0c82137c243848d0ca6195c357842d24ce1d42065c3e72265020e1ef83d50196012453f8082847b04d467e40a38c8218e42e640a18f7e1f9a041c0cb0096012405180650c820f541f080a102ee00041f387b50f661ec43d7864b0c720f3423f86530cae1d443ed86bb0dd212c490985cd06d2456c216842f00f20204041814704ee20643768c4b188230d4627823d0b6a2df2376c07b0f661ec43d787a50c8e0f841ed87f30256015448b89191206224434185930dd920663d78a2325422bd23f9c1ad00f60b543d987b10f5e1e9432383e107b6005c01f812701f6050c3f9850f00aa029c57e8afb0f920df48e083968fe701ec3d987b10f5e1e9448b891912060ce4341859316bd09de3d789bb04ee08f44ef47db8092012c1f3864b0c820f841ef84b50066180c36080b700f236a462b842d092e113c6bc447f80960124051864107aa0f840bb87af0c9649ec25a80330c061b043f7807900ee271c03d87af0fb6374437a89f0819719041ea83e1014205dc3da87b10c960f7c1e680b301961fcc028860308fa11e423f87db0596207493c8818903b19041ea83e102ee01ec3d887af103a281435f89ba903b0f84916864b07be02cc03d87b10f5e207435f891916762f0c02a806b1851207603d87af15d62b445118af50dea04c467a481987be0f34165864b07c202cc3d78d5b18ae32046e8829f11d6271c02a8ad08c071ed43d880330dd21b0430147f38c960f7c1f080b30c820f540bb87af00a61eec25a8033139e1b043f78c5701f222923f7ccf118ae056465747bb8f6a1ec433386b10dc909de03d87b30f621ebc3d283df07b6280c50288a51376277c4d089b90362143c17086bf07261fcc4d58819108a212c3db87bb0ff220b43f783c30e4a09dc1a186810d0606ec49882390076279240cc7b10f5e28143d286410c721e2c2eb85cd13fd1fce3428341049f465439240cb81420f8432583df016619041ea8177000201ec3d987af0c720f6c06580510492092c90484f5049e492c14987dd0cce12c43f9915b046220746e6886f103223465018685135521be03d87b30f5e245c34288d0903b113c02048198c8218e42e483e1245a1ebc6e68819102e30d4634809317f5206603d87b30f5e2e043428a9e902f04cc0978a788fe70f9c3da87b30cea1a8c216844d0fe5093e06580510492093c1f3867d03f245d43f9c64b0c8212c45b087dd87be0f544368292828f1ebc0a389c68fb71ed43d787c18cf21c420a3c7af165e495458540a18c9619041f083df07aa051c0278047009a02cc0518179014200cc54d86028f7b079469b46038f5e0f7c1ea8c57051e163e07c88a500b6237207cc05700b226ea050c641009e013432580470f6a1ec425a86670142484c07c80cb0dc903e61f3864b0c72195c35684f50859032e1ef83d514fd0286320864b0141028e3258641139e12d4258855718010256227803e80f702543d787b500f6)))) (q (q (ReplayFast.packedGroup 6 0x30e425a826b00a23102183c33901361ed43d9833704561e2c3d887530f5e2e6c16a801717b621c403d87a507c2192c32083df02120d0c01f87bf01660fb400380490096476c258830715f90b5604d801706721a043c5858f0f621ebc3d98bdb10e201ec3da87a507c219041ea913b02f228140d682d517360cdc2858593005e00ac4c1891906860b843bb883910761f1441780a924e2015435d886515f90b563d887af07aa163c32083e102f228140d6800b002e0ce434087b317b601ec3d283df006200b44c189190686165c170850f0eee20e441d87c5105e02a493880550d760a4c57e409b8c96191c1db809b0106119204dc7b10f5e1ecc5ed83e107b6163c323812b1306165c1a183390d021e943bb883f10521f540d782d501ce045c1db864b0c820f7c1ea844707f62eb40bc80b7140a2464951801900ae2d1c55f809b013d111e3d887af0f4a0ce434083e107b6163c323812b13061ecc5ed82d501ce20b432083d5179202f40bc8a0485ab020c1db87b10f5e1ecc5ed83e107b6163c323812b13060d0c19c86810f4a165c3bb8839107620bc3c5807b0f6a192c31c83cd08ca0e5c2bf8b330ea20fec5d6850705aa2da419a86770d4607b459d92810d7636521dbc7b307b60ce43c587b507be0cdc3508677166608ba19cc58f07c219041ea81790f5e1ec4325864706720edc2348b9b010625b21dbc3390f5e1ec43d98bdb00f6192c32383b70d06111c5cd43b78f621ebc3d98bdb076e165c1a18017140a06b43d28777107e20a43ea811701ce20e441d88230b1e0ce46ba8cad0c96191c31c808318a6118c6c88163173610d431885690b0a2f421dbc3390c96191c1db84478106118a1dbc58f0f5e1ec400b87b7168e28143d98bdb10e201ec3d28b9b0a161a0c2c983b7157e0b7c1a08777107220f441d8833105e1fac39282110d76219457e827518a50ede3d787b113062d1c438802f006a001c48c87e70f621ebc0268c5323b6015457e43398f5e1ec450281ad0b1e1ecc5ed807b0f4a0f8432383db07da0e5c2b08b9b0a161a0c2c98cad1b7215ac00b87bf088e0edc1df833906820d0c402880d10122da455f898310a620a441d8035024e1f8441f87c51232039c07d80f70ede02a45e88a8102b2157c0c8456b80f61ec43d787b317b61a0c1f0864b0c8e0f7c1ed812b182a260c00d80b7123115863d787b1140a192c32385610106119a2b0c7b10f5e1ecc5ed856106820d0c55f803b130515862278017072e163c3d887af0f662f6c03d87a50c8e18e43f789830b2e15843428abf00722464170850f0fe61dcc2be8bd10ad62eb41fd8bc9017a32a43e88ca28ad706b42f0805701521f2c3e38803106620ac3e986310ad6045a3f9c07b0a1e0b843d887af0f662f6c2cb81ad107220fc41d88290f8a1f54054811900ae02f45d683fb179115863d887af0f662f6c3f789830b2e113c00b8397035a163c03d87a50c8e18e46568db90eee02f441c883f179220ec41483fb10461f545d681170a0e178407385610afe2f423f7c44f002e0e5c0d6878b0f621ebc3d98bdb00f61e9401b803b12322afc170850f0d0a36e46c887d10ee220e43a8883b07f61f145d6805701511f463d887af0c8e18e42b1857d17a11efe28586830b26202a3dbc78b0f661ec4934478b8cda163c3d887af07c219041ea87bf0bf205e457e8bad013e016c502458f8f621ebc43889cf0b1e302c328865310dd1b0616a8b688b1f1efc6054273819e001a07cc66f2315025e2f18b670fa21e2a041c7b30f62025c04189cf0bf219b492b4083812e09cc04183e70f6a1ec43d7864b0c820f841ef83d502f203e436080330dd2027c2c780b3016e065c00387af0b1e003401487b704ef15e4080409f8f6a1ec404f803281f3190404b83d507c205e413b80f907ce020c360c5f90cda1ecc3d887f30ea103e61f083db0c8e049c1ea864102f21ed43d887af0c960f7c01986e90d8232bc6668c5701f21edc33687df016e306408588908fbf0f9c006844f08211ede3608dbb195e1ebc32386410ab235e429c89f500b62bb213bc09704e6020c3da87b10c720f841e683970bf200cc37486c118ae35e424b8da90b8a053c13b81a68bf3192c32084b109721abc93d43978cda456a16ac7b10f5e2f1c1cb8bd0812f0f541ef8a7f04e604b404183e70f661ec43d787a50c96191c32083e107be0f5416a80b9139e001c00780970012004414980b709621aec2fc80e7103a1edc23486810fde06bc4168bdb0fbe280a416c1af0686165c08a92850eed1ede03d87b30f5e1edc3f789810d0625ca40ec7b30f62034406787548f6f01ec3d987b10f5e1e940d7881d0fbe2f6c48c87b71735207603d87b30f5e1e9450189e5114a1ede1a186830f6e49c23efc5e306fa1e2c0b287d1909a1ee641487de8f6f06bc3d987b10f5e20b441787b70f721f4408a86250b2e2f6c94f8a028fdf01ec3d887af0f4a224449889830a1e0b842f1837d0e4a464494345f98fde467c2e285f908630f9c3258647086210ac3fcc67508d11fbe31c83e1079a137c23a81a7029d0b56139808324960b523ddc44f008511fe3d987af0eca03b455e891700322fda1f8c7b30f5e25f21cbc0ed19a50b6e35b865c85ab0f5432083e102f21efc1f383df0fba0a4c36891e507ce0f7c1ed83cd06ce19740a682ff04be) (q (ReplayFast.packedGroup 6 0x18860a6860381aa05e20bbc7b50f5e1c5c25d817689ff01fc32c864b0c8e118c8bc8466847b01fc1ed83cd05fe05540cb833482ef195c32887b50f6211bc24786e310dd02060408d66828f493441c408187be0f5432886570f6a1ec431083d5079a0da41ef828f010231841378dd68103192c32084b50102051c56a40818c96190425a83d507c205dc31c85cd0102051e4378db481032b7c92a89b280ff0f7c03f8065079a20bc48482cb0102359c32b86510f6a1ec43258641028e013c62589031b5a0a7c42986e5096a36a458c826f1229051e03f882f1ace242431c864b00ca08f432886570f6a1ec43728919028e13dc33e83df079a0b2c23c848307aa0da447088f51bbe0bfc1909166828f19041ea83e102ee01941ef864b01660f341b482cb0f6a13fc23e8ddf053e21b40a3891511c6270402a8c6089ff19041ea83e102ee01941ef864b01660f3491682cb0f6a1ec43018ddf053e24544738b1f1646238c27f89c091cf1bc44738069145d245656586f1158908f603f8065105e195c32887b50f620f7c1ea823d120611e448a423d922e0f5441783cd06d20f8403f8065245a0f7c48482cb0c8205dc4b98ddf10da20b458e823d160921b60a387b510da1bc45964973905e242403f8d67053e377a48cc82f00fe01940294917905e195c32887b50f62190431c83df07aa173423e89158dc60a3a484c07f105e359c33d8065103a1ed432887b10cae202423c86e30e1a013c24183df07aa0a3c1e6836911c223d414c915091eb30f41378d3891c30f84032922d1a8a0a645618ac914322b04567813519e1020603f8065105e359c32b86510f6a1ec41ef83cd08d6020440e82cb10a61b9447a88e10f5e242457548e190722382484c64b08d6190425a87b515ba2ba456286f311a123d6325846b0c82194432b87b50f621b9425a83df00fe01941e6882f103a0b2c6b384c711ea23444708299158523d626384c51a7a19f46cc407f80fe020447a48718c9618e433d867d09dd0206417846b1206011c040882f1ace195c32887b50f62214c37288709207192c31c881d09e901fe03f88f591ea323247bc71f00f61d7457b48f5809636d2411c43907e901fe429807f1045238662d826f1ba1237610b81dc91a3316c24d8dd080ff234432083d507c2011c0bb86510cae1ed43d886e50c9611ac25a882f1ace18e41e683690b9a21bc46e8ddf11c201fc43648e188d620e246ec0330f6a2e8c5ce86f11bbd234602386510cae1ed43d886e5105e359c3d7871700ff01fc438c3d5079a0da4437846b0c8218e42e6864b096a318467e8dd7226e09bc56a8135143921be630849b1bad208e429846b105e359c1ef83cd103a0b2c64286510cae1ed43d886e5190211ac3258641104612d4614829b04de126c5614853905e0f7c1ea8853051121b643686f58dee1bd403d486d8f6a051c3788b0924aa2712429c65116652116470890500da22d2411c64b0c82194432b87b50f621b9425a8639185231ec6378c810cf619f424d84f5190a31dc2618822905f01240268051105e1ed43d7864b0c7219e427887170492194432b87b10dca323432084b50b9a0f849168db50c820f541f08177107b318467e8da11bae131424d8b9d13ce04c452e482f80a236d4024882f191a131c6ef482f80a218e4024864b09ea377c0288641009a18e42e683e1009248b41ea817707be192c0598c8d19fa20e4124824b105a20bc47b812f113d20e663086570ca21ed43d8864b0c821b9425a8dd70936208a417c82d00ce27040988b1c905b1ed43d78a6d14d21bcc514482380661ed43d88b9f0de22b7435f8ba0903b195c3258639101219e42784817961a2e343798b88901b295c47e480b82fa01d2404c7b50f5e0f7c1e687170e2219ec16248058f6a2cc43d88b3707be0f5435d86bf05262b323f9c1ad017a0cfc08c474b8e9619723f7c2ed01651e8e30787a28fdb2c0c8ab8b288fd70cbc17f83a701fd1f9e1c887928fc3144490547d58a32179c32747d18f5a1c8a3e5c52101651f260da81788f8f091c90c47bf85da0a3a3dbc00d0cc624223c5c0fb0692111a3b7c66908211b0633484148b1f166c30985130c9d15ae356871a8ad30f4c32183e10f2505a60d880570bc205a22b0c1ad06f201540b4455f835a1ea4930450b87d64672283c3430b2e18c49328114888f167c0934413881e104c33484b4876f0acc12f43398f6a1ecc33a844d25350c1e14484b10dd10b56335916c814719cc351409f90521f2204dc2e10a1e029201ac3390d021e2c2c787b10f5e1ecc5ed87a507c2191c320863907b60f541e6809b002e21a401a845902f228140d6809f13060d0c2cb8777107e20a43ea811701ce161419a86c0813f1ec43d783d50b1e19041f08179140a06b419c809b006a117c16a80170d021e2c3d98bdb10e2192c1ef80370076246455f87510682001c04f805500ae2bf45d6921300a22ccc144409f80f6143c17087a50c9619041ef83d501521f2441487ed106a084493881bb0d760a4c25c809e806b0f542c7833901361ed43d9833704561e2c3d886a10ce619d416a87af10e201ec1f0864b0c8218e41ef83cd02f228141838983000e00d448c83b705120144024804d0496092427781a51706028c59d8bc3102e1bd467a43b78f621ebc325864115fa49d402a809f18ae) (ReplayFast.packedGroup 6 0x9841029269037d254e32c807f000e19d46e486570ca21ed43d883e10c720f3417f82fb048e1b948be8dd315721c7c0d18cd3152e284c04480e9138a254a550c67900fe195c1ef83cd15551886040814713be2adc33c807f0cb2195c320863907b60f3464280070c42173426f87db0912123c55083350af214c4215840708660fd46be4aa18cb201fc0a380070102195c32887b50f620bfc17d82470dca2ae455084250eea14c255cc07f0cb20f8432383db0af204148c3926f0a6118861b38620956f19e403f86570c8218e41ef83cd0b962aae1b3825f0c420b324efc1470cea01fc32c83db079a26ec29a84250af2001c19a82fb155635146e68de313be335a555c3df07b6073c1184aa1828e0f6c1e683350cea19e403f86591a7a376c6e38ccf0eb6277e191897c828f02040a38c8c902f1ed43d78816938f16d45d74147937619643208639028e14c429a8aab13be271c1b382470b9a368433f86510cae1ed43d886e500fe19640038a8b15422ada3bac64b0c821dd255bcab71bbd2a8632c807f000e195c5508101010a1222545c3e10c8e0f6c54580d1005e04aa55bcd451bc61ed41ed83cd066a335c2b68323083e050c3788b5a938f19640a38535155619fc298853700fe195c32887b50f62097400389c70dc60e5c558c48f07f236124efc659028e14d4555867f00fe195c12f836700fe195c12d86590ca2001c4ef9239138d2aae03f86570f6a1ebc320863905761c5c12f84e506ce17320a3c1471b412a8603f86590f6a1ecc325864107be0f6c8c384b907fe004c117833693bf190431c85cd08ea2aaa4e3c3df07aa461414981cb0016457a0a3c639154219fc32c807f000e195c32887b50f62192c3208d451562277c29989c7048e1b940a384ef0eea122a0a3cddf00fe196432b848d028e36d24e3c55b138e2ad625d841e955701fc3da87b301162aac9354ab180fe195c12f8aaf85fe2a9614a91469543156c3da87af05761c5c25d8a9f883e368254dc68917752a663b08aa4938b0f8432583df138929563da87b314a92a2e3da87b307c2191c1ed8337006204ac008915e9513056409b4a818de62eea470c7b50f5e238458d4a7f96a629f63b18bb294331ed43d98bcb0ec62d6a502d177156d27d64fa8d8d0ace330a4fac5630ada3322067c7b5019d20e632c807f000e19443d987b10c8e19041ef83db05f607d40e78838939f0cc408349a18cb201fc00383e10c720f7c1ed83cd011e022c0d1833105f607d40e7802b23e108f62b2841e82f31d0c6994177819a1d4c17b876912f902066b389a102ee19dc33e8081066207c427f86390c8e16143da8ddf1b4237346f18cd7019a15b44fa80cf956a45dc5c7408182ee19f433b89cf1342020403f865905f6323427f8007140a07bc0678a1902f103363d987af00f6033411e8687173105e633e86770f6a1ecc6ef8da11b9a378c4be8dc30ac628044fa87631795033e1f086470c8218e41ea857d0b0a17140cb80ff029e033c0bc4a058cb201fc00382fb0cfa19443d987b10c8e190431c83df07b628140fa8585039e286441cd1f1001200342ac875082ef273c4d0808107be0f341638177191a01fc32c865709be20e424649ff8f6a1ecc4ff4a798d0a1a1c5894a5596622a2c3448b1082ef0f7c1e689a1058e273c040807f0cb20f8432586470c720f6c0bb8335191a065c043800714aa15f44e2810094ab1714920417787be0f344d082c702ee273a50cc6590b8a14d2502c07f140905de03f86470c7232340bb8de30fda1614502c197122e021a501c197020d28063d987af00f62f3c3428ab893eb1bc420f49ed8e8636f24e7c9cf13da0f541e683691342377c33e8da11bc61ed43d986470c7227d417f81f3066207c42c28cd70ada27fe5948a890d0a2c9a4fac67d1b42378c37a82ff0662335c4f8c56d083d1f6e03f86590cae0f8432586410c720f7c1e684df091a022c04785cb034615e400387db085527b64e786771b99273e1e689a107aa0da44e749e58ab6107a4efc6510f661ec48a449cf9a8a05dc8a849c780fe19643da87b307c2192c1ef808b000e2aac05b49a1810201fc32c8657191a139424689a10b8a26ea4e2c029016d25f63da87b312fa2d8c5a58685169926ee6f189ab8e86370a4d0c4e50cf61ed43d78717052a260e1ea83cd06d20bfc190898183d635124bfcd1f001630824bec7b50f662a5c54c8683152125ce33c867309fd246633d867300fe19641ef83db0462073c00340818102359a48bc65900fe001c1f0864707b60bec07f80cf005204aa481cb5b10e32a543428b5c810302046da482f955e2ac43418aa0847b1ecc3d780cd157905de6ef829b1a8902060408177191a08f44388903122e07cc41782fe922f21c433e867709fe373492689088fdb1ecc3d787ec92131ed43d98b21163e1a0c58649038cfa01fc14a886d11eb18e432385850f6a1ebc6ef8de31b42493466b856d11c32edc3798bb0847b02040bb8c8d07be0f34163823c8fdb1fb447087630ec22c02470c7af0f661fb40a18765165521b60cb808e847b377c6a2829b047a16bc41c8853897611ca41cc07f011e0524310481d8d062ada0bbc177052a20e440e423d905e08f241cc67b0c4220be1ab82448c4301fc32c83e10c820f6c1ea83cd05fa0bfc19a81970c42001a0bbc1771b69))) (q (ReplayFast.packedGroup 6 0xf7c33c82cd0cea27fc6e647bd81020194094867d079a0f7c33c82cd0cea01fc32c86570ca20f6c12d825f0f7a08c40e481cb22b91ef63de84bb00fe195c0408065025219f41e683df0cf20b3433a865910e2109441c86f5098e11fc6d3848d025219f455b48718f7a020403281290cfa0f341ef8679059a1ed43d788390dea2c9c3788b2a907304a433c8dde8f7b01fc32b808100ca04a433e83cd07be19e4166825b0cea1964328925f01020194094867d079a0f7c33c82cd0cea1dd43de84251072373440b87b50f6627b406648398cfa19e433a807f0cb234f46e38871105d1ef63da87b3155a2ec45d988e10d0a371a3bac6750846109c0678dcc8253020403286470c720f7c1e681290cee19ec2be8775059620e44ef88ff0f7a0a7c50084c91b3a1fb40f884ff08fd280604081290cf620e43de877511fe0a7c33b89df07be0f3403282cb0c72192c27b86570ca21ed43d987b10c8e0f5458f8b2112121c7c342846716822a1c10b85b693eb1bd426487ed1b3920e604081290cf618e403286470afa0f7c1e68775059627d40f8883893eb01fc32b86590c72192c04080650cf613dc4fa8147091219dc51580cf147e001a4fac67b0cee1ed43d987af17622edc5d988e11bb6371c3b1868516a607c455649ed905e27d4484490380fe195c32c86390c960204032867b09ee122433b86510f6a1ec405a81f303de091c37289ed1456033c4818a01147e077453284c90de228646ce4a658f66376c6e88c5b1a361d8c13a8af2945736442648dc6816b020403280b5230628ac485ca6500ce242a40cc7b50f662ec45d98819155929e653f8bb68f7b1ef46ed4a55805e08e251fc64b0c8e0ffc23149ed8f661ebc5db8bb316a627b43b18dd2945701ac03688b88eeb04a403f86570eea191c31c81290afa192c04080650cf613dc03f86570ca21ed43d8864106ce172c8cf81471456091c372881d13da375a515c6470c7215f440e8a0591c2377a23fc7b308fd27d63798a9a905f1ed43d9882e91ff23fc6b149038f6a1ecc481481d9b4220746f149ed8f6a1ec45d88bb50d7e2b9a4efcd911b92158c6dc49a19a5a132469e48718416081460e81c11a3502d603287b50f661ebc1f0864b07be2c6c5938b2b165228ac37880691b8e23944ff8683016a00e4587414790e2051c6cc49198f6a1ecc58f8b2110322a1a094c1291bc511fe52a8a79151a1a0c54241298c8e18e42be808100ca0f7c1e68129058a11fc31087ed064226843de9167123127163da87b1163e1afc59149a18f661ebc595875d1651188631082990546357a310d28d1a4d11fe09480810c8e18e42be867312e611fc190875b0c4223fc48c897f853207aa4a9c26103b5246669685631a6523fe6a985631a99188606786208eb701fc32c875a8c43020469b88ff03d5033e3d980cf12fd11fe4b9867307be0f340408065058a1fb417d891911fe25f4310847e91ff355c14c8d3691e30f7c1ea828882531944599812890e3131c2648d8887e30c8c3a18cc885bf23c40338a3e82530204032807f0cae19443d987b107be0f340948295059a0b7c12e836722720f840408065245a18e41ef83db0ce608c4323857d020e27d41f88d371996140619181ea87e31ecc5008a1907e221c216fc3df010201941e68129059a19cc38686ef0c8e18e42be824712e6460c16f8501103a3682280c3df07b608c40678dcc85bf0f7c1ed82310f660b7c47f85631a5a36442808d0a91ff0f7c1ed82310f6636e46998d110a0303341028a9885bf1ed43d987b10f5e2e1c5ca8b8f17262e445518b6b11fe1404342834105be0e541b881b1232d23be06a87c8903b158c6e143f19a8a0c8c66b412980fe195c12f812905ee0fc23decd990ac636f21f8c7b10ca21ecc3a940cf8f66033c8bb881c825318e4323857d01021fb409482a31a8904a603f865704be0d9c12d81290ce627b20a3c4c51b5904a632386390afa0f840408065245a195c32887b50f661ebc32583df07b60f5433f82310e2e13c48c181470f7a041c149916912a604a44b683f1169623bc5a68a91170a25a24a9c3e10c8e0f6c004812700891ef603f8659000d18863d980cd0ec61db4502447f8f661ebc31080cd0f7a2a9a0a3c64b0c8e051c23143f18f661ebc3108b9508fe0fc2310c7630eda2e420a3c6570ca20f7c1ea91690525020664681470cfa19ec33b808100fe195c32887b30f62192c31c82b309fe096c12f8367134213bc3108475247244e44a9497f819e2e443428aa292a719641ed82fb03ea219491b46218c96051c33d86390cfa0204159807f0cae097c1b389a109de196431080070a66122c29b840715611f6e1fc8d7c8eeb097c0f982fe8c4332340a3808100fe195c32887b30f620acc12f91391071051e0a38675010201fc32c86570ca21ed43d987b10c96191c320863907be0f6c1ea83cd13be2adc55085cd0c4232346a28dcd0eb6137c3ed80070912254c19a85790a6210ac20384690eea002c37289c523ad254e32c807f000e19d46e686570ca21ed43d8864b0c820bfc17d82470dca2ae466b832312fa0ffc25c462193be190431c8081028e2a842e68621156e19d403f86590cae19443da87b30f62192c32383db079a32246e48d410eb6137c3ed80070912254c19a85790a6210ac20384690eea005c372897f138b) (q (ReplayFast.packedGroup 6 0x29ac033890c85bf01fc040806502860f341ef82cd0cae096c32c86390c9613dc12f836723060f8491680830c8e0f6c17d923505be1614003802f01fd0b7e05a87b30f5e0b7c53e8bb68683050c33f807f0cae020403283cd07be0b3412f81290cb219443d987b10c8e18e429a85330b0a44e41f0808100ca01fc32b8143079a0f7c166825f06ce48b432c8007151603fa0a1c0830ca20f7c1ed86730cf603365998230816b1ecc3d780b522aa050a05ac7610eda2d52041c08302ee0f7c05a83cd0102019433d82cb0cee23fc041867b0cee02d404080cd1aae0a7c6e340cd810605dc33e86390c960204032867b09ee079437a8dde8107020c06686751b99033605a81290102019403f86590cae192c31c80cd09ee0d0427fc75b010201941ef83cd058a18840a38de3073718e4325808100ca13dc3ba89808683020405a80cd0c42260a139c0811b4213246ef40cd810619cc6e6408381061a041ef83cd016a020403282c5025201fc32c86570c96191c1ea80cd0cf218846ed847f084610940038a190a6a14c420184c708d236c4005848905121bb2041c68107be0f3405a808100ca0b14094807f0cb2195c32887b50f661ec4325864707aa09cc40486210cfe11fc50c8425000e21c4298840308d2002c14480830dca28ac3b088051ba109ce1ef83cd016a020403282c5019a19e4211862108fd033e00380d70f91033634083df079a02d40408065058a13fc23f8d670532351205ac0b50cfa18e4325808100ca19ec27b867702ee03346e48d9d1bb613240f240cd816a19dc6e680b5025205dc33e86390c960204032867b09ee01fc32c86570ca21ed43d883e10c8e0f6c06681e5028e12243ad922d068207cc17d82ff12fa091c3b686e5019e161407f918704e604aa1a0c3e10102019432b865900fe04a405a867d0c72192c33d84f703ca051c3ad922d0f6a11fc8c1806b00da22f44598687114d05de33e867709fd02d66a28de3010201941e683df016a0b343398dcd016a0a548a8808100ca0f341ef80b5059a25cc32887b30f6205da192c0cd0ece033a0f2c7b5105e07943448685171107963da87b317761a1c5c540b582520204032807f0cb2195c3da87b30f5e0f8405a81e50cf219d46a08dc91bb60a8c23f84231432131c6d8875b230648b44738a0083cb02d46a086570102079405a807f04be01943d987af0f4a0f84325863906ce48b42db84f70cfe1a043f08d9d19f213245928b21150e28a40f5839b068205f419287f5100621043b847ed872e04a22dbc6730b6e37220f2c0b51a8202d404082a303ca1f863398dda8863082c0f441e5816a19fc3da87af0e2e37246ce84bb13ca367425d81290102019432c86510c7214d43f08d81083502d605a84310fda0f6c1e68335025215e403f865704be0204032865907c20d9c916883903c91fb633a89df0fd920e632887b30f62109c4f6475b8b8a1232218c657016a01fc12f86510f661ec43ad8673227218e4325808100ca13dc094865700fe196432887b30f621fb44038431028d201e57f87758f661ebc592876316411d6e05a867f1b9a16de4b9847e816b351404080b50ce60a8c6ef4431a292123216ac64b0c820b5425c40b59a8a0f84040806500fe195c12f8367245a04a42db86790cb20f6c1e682a31b8e1d6c05a83350af207960808007085614c40188403086102d603f865707c20204032825f06ce48b433c82a31b8e1d6c3d98775016a460c0f28761100d1dd633c8129084a15e44be8323199d02d61f0808100ca01fc32b825f06ce48b405a475b81020a8c33c806500fe19643d984230eea0334003876123061d6c1058205183a002c68d45b79a8a37341f0808100ca01fc32b825f06ce48b432887b30f6216dc89c8838919f001c0688100907320e4066876d12f920e609486590ab614c403f864b0c8e118c201800683cb1d6c0f28a4100ce23ca3adca1500ce233a2dbc6390cfe19443d987b10c8e16dc2c2897322721d6a3dec6570ca245a48c2475b819a02043d9897d03ca1d8c50a8067122e233a2dbc973019d04a62db81290cfa19d43ad45b793fe20e404081290cfa19e448c862100ca0f341ef82cd0cea01fc32c86570ca21ed43d8864b0c8e19041ea87bd1b9211fc50c84c71b62122400383ff08d212e400585b694331ed43d98a8716421a1458f47bd93fe20e404081290cfa19e448c86210f7a01941e683df059a1ecc3d78a1914561d7c59c4a2b8f6a1ecc3b086f1166128663d987af164a1d845904a0180f62ce43428a8e93ff0204094867d0cf224643108065079a0f7c1668675084623fa48cc08100ca04a433e83cd07be19e4166867500fe196432b865104b6497c50089ff00fe195c0408065025219f41e683df0cf20b3412f86750c8218e41b385cb233e35141518919098e36d2500c1290cf21ef46ed8dbd0ace333c03f86570102019433e83cd07be0b3412f855b0ca21ecc3d883e106ce48b489c810693ff01fc32b808100ca04a433e83cd07be19e4166825b0cea1964328842324be01fc32b808100ca04a433e83cd07be19e4166825f0f7a156c33a86510f661ec441c8d45054611fc6e489eda2721fb23dec1290cfa0f7c33a807f0cb20f6c1bd8081025219f433c87bd0c4201941e683df059a19d443889df884a23fe23f8dcc90e30204032867d079a) (ReplayFast.packedGroup 6 0xfa4028848d019a097a1dbc25101060f341ef82cd0c72192c27b86470afa377c40e814711c1094612883e9052f01fc017817884a3020c017864b0c7213bc14b8143031a07941f08639079a094214bc6410c72171c325808309de0124323857d103a36d425f924d06ce21ac14b407f80fe3682128c3670662068a0f2c0490566023a0c6c049076d02061f4848d0292023a03fc18d0d6e01441f48081010600bc1f0864b0c8e18e41e68de31bbe37346a283fd0cba0fc427b8c8d09121d6c264807f034a07942c2833104a20bfa1fec0811a8a020c6ef818d0c9618e41fe84f7191a132427f43fd8d6e01441f4802f07e21972128c02f07be0f6c0fe81fb01fe0944200800683cb02d43da87b303ca0ff40f688e112121d84540455f801a119a27fc6470c7215f43da87b31bc6373440e80b5176623845d8868503da2ab225fc64b0c7213bc6da924d0abd06360408d450c96020c31c84ef0c8e378c6da84bf249a063417f83310b0a335c47a856d0b262c6a25fcde3097e02046a2864b010618e427786470afa13fc0a3881d140a02d42c9c1ed1031157e31c86410b92191c2be8db51b8620744e38cfc89ff191c31c857d0c96020c27782b31b6a20749268a04897f020c6ef40b5816a1ecc3d78a788803074c52a43fd8f661ebc03d8bc10d062e321f8c02f0566097c0fc836707e1051e0a384c318f50fc601783e10c720f7c1ed83cd0566050c12d8007066207340d182390056021a0c6c3eb005e0f8432386410c720f6c1e683670b9a14cc29a85850662050c0fd81fd05f60694128916f031a03fa192c6df0525050e15981fc819b0d9c2e540819b42020432a8dcd13760fc402880cd0ab610742208439184a45e46c240cd83c602044dd8de307e201440668dcd0caa14c40a1832487e3373404181e30c96191c31c83df07b613bc6da924d072e492c231823103c90e6e3368462819b19541ef83db019a08c21a0c32105f50b6e1f482da8103192c041863907361adc27786b11b4226ec1a083eb03c61ed43d987b1067a36d46ef8de31b9a375c92680810e3e2eec3b091491761020603d87b30f5e0f7c1ed871f1b52130c5e0868501022aca1cdc9bb07d60b7a1a0c9bb07d6020c01787b50c96191c32086390cba1ac435b84ef0b9a14d42c2834105fe03f467e8db51bbe37346eb924d0e3e2dcc5dc813514d10dee024808e868300bc4dd83eb0cba1adc32580830c7213bc35887b50f6209346da8ddf1b9a375c926871f15d22ef4361846e867b01341f0864107aa0d9c17e81530c06001a16fc02f0cb90a5e32083db07aa0f349248153032e001c19a88ef05f1020e0178b4f1a8a1ebc01787b50d6a1c4c0418367155d09ce1f481798cc21972041c02f169e351432587af005e1ed435a87110c721c4c15d84f107d21974041874f02f1020e01787af0f6a1ad438982bb0c961c4431c84f107d2020c25d85310ab62a7a0bcc02f0f5e1ed435a8713052a451c17d417787be0f6c0e882308287192c323840108c5020e0178b4f0f5e1ed435a871307c20aec9168de3052a020c32386390afa041c552817882530a540f540cd83a6001a041cde302f20fc40f54081a49608c203fc64b0c8e0ff4231402f81060204032807f0cb2195c32887b50f661ec4325863907be0f6c1ea8143019a19dc33e81ef03e205dc27b800705f6073c11c800d0ea214dc01782890dca17e424481470252205c139829f100e378a139cd4d1aae10e46a441299b5a23443ed402f8f6619443d883db0106196403f80cd000e07c417d81cf07be19dc11c87510a6e003401782ff028618e4325808100ca19f427b81ef0cae0f84323864104b60d9c3ee922d091e12c407f87db0b0a240c4fa83e100ca48b441680b519f205f466940cd810601fc32c83df07b6033433a837a819b050c13980810286033431c864b00ca13dc094807f0cb2195c27f80810286033431086390c96019427b87b1079a0f7c16686570ca21ed414b86e5158a27146eb429787aa03341e6836905fa020c0e488f0819b050c31c864b0102019427b83cd07be0b3403f86590cae0f841ea825f06ce48b40668297028e12248c191ed05be0cf43f084c91b390cf603f808100ca050c1ef86570cb218e432584f7052e051c244808307b608c43f682d485bf1ecc0408065079a0f7c16682df0106195c32c86390c9613dc03f8147091a04a432887b10f5e19fc3408693067a01a447587612292239219ec7b305be1ed43d887af0f4a22ac51a8a2f1466289c4c4850f05c2181447385930abe1c8c418882485bf28c403488e8852f378c066808100ca050c1e683df059a0e6a066c3e10102019403f865702860f341ef82cd04be0d9c91686390c9613dc04186590ca21ed43d987b10f5e0f6c1ea82df028e2684035806d0dea1224150829717d636648c191ed097e230444988bd118622fc1be833d0fc2033219ec7630cfe22bc34082f7232e0cf445642df8102050c16f8d410546376a16fc3e10102019403f865702860f341ef82cd04be0d9c916825b0c72192c27b8129010619643d987b10f5e1e9432083db07aa19fc340869306821734244918323da0b7c19a82f70b6e1a1c3b0890b0a5a03ec07080070f7a12e435d86ed00ce23f4442890f113e23b42c9833b16bd1bb6416893f1472298c05f8cb28d0f29b403389108b6f))))) (q (q (q (ReplayFast.packedGroup 6 0x19041ea85c5029e033c2994aab800e2a8e0168088954307fc0e14a9f805e1ed43d784dd0e212a6e10281e895330a8c0f34a978d622a3a548c02f151f199c32e4a8d83aa0bf2183d24b060d2a2e314879c9357378c1cb89aa950f0d9c12f4a85810e13d237ac7b50f5e1bd242cc83110b1245610b81f8860f1ed43d8864b0c820f7c1ea83068deb1bd448a8ad08deb1bd43da87af15d21bcc57548178f6a1ebc40b86f516221bc458a42df8cce0fa435782de950319ac32e447f9a02345468d8d05053611fa53fc6ad0e2529f6357848894f321343c44a6b869613fa534c2e70165299600080b301620bc40214a638be20e0c90f4a558bca1732520c013082128fe1c6828e94730ba42fc4a3581060b2c17281fa94670ec40d24a31811e0224515c2e7016d289e261846e9433167c0954a158f0e18a49024a05892a0fe42388a018a6e16bc29949ff862a0bf24fac55b13db14dc29849df8ce61972297c5370a5d271e18b82fc938b0fac91e49a18346023a4c1c38705c60f8a4c0c679085925f66278c4d07c525ce6758ce907c5246628d920e922f15f408049118b4a049a485c6771215243e8fa87769187159c461490d8a2a10b2485c21903f11fde3fb8798921309bc03049038cca08ac22c86a491ff194421648fd8cea10b2438c45f10e1202640483f491eb135445f48f386422092478c4d508a210b2477c433083923b62a5853291d719b48a6480988662022474c5af0ab614d2473c66d0821239682a82991e150cae2a68530844319dc110832b03f5238633b82ad11a308740fc48c3864603d2460c00d089e47f245fc449085922f633a844d085922be10181c2915b0a7c1204871801a1882435c67510d51e963d283c290db12ec0bd808e90d71134217486984d62012423c3e50cc6197241ec11b10770024021483985320902419c441083920be18f8722905b085c0ec482b898a11ba414c723042e0c740fc81fb07560f8a412c10b01e520862d580e286370c6c0f043918bee0e443e4481f906e207631487869033084c0fc4811875a069a407c26b100d20263f3842c900f08340e148058486071c3cfc3570f3d200e16081f8900307f414a82408fff024c03047fd86620bfa3fac24103fe0a540fc47f387ca45d23f7c11b01bd1fb6409885a8fd319c400984148fcf12ec23747e5802607823f0c433091e10423eec49b08dd1e7e18082fc8a0f131420f441390621e7a040c04f010106be1f28412835b06bc2834097835a025a3edc7a916bd1f2e2ec91f28f8f486c903475b809e1d6a3dec5910fe51eee00687ba8f6f0d348e247778f561dda0b3c1ad02cd05960d681648f2f1e9c3cb47998f4e1e623b9c7ab0ee51e163d48784815306c405440a583620292392c7ad0e4904660d78118822b06bc08a4117835e045a3c3c7a90f0d1e0e3d487828f131ea43c447218f5a1c823d2c8290fc91e8e41988108f43211c4074631905618c23cfc8250c611e7641086308f37207c31843c38ffe0f0a3c9c7fd07851e2e3da802f0f5e1c420c8c1ab0321064e0d58192814f06c40534195835606523c0c7af0f451dd63d991ea8ee31ec43f3476f83721fba39fc1b90f95111e0db8446831f004c0c7473d87ca1dba39dc3810f8d1b061f286c081f3003c07c409b8362026a39cc7ad24e11c8e00591d08ddb0f9490646c3869a48d2343c519242518861f291e8816f06e405b40b1837202c2208c3e5082102ce0dc80b282e706d40b94171836a05c2244c3e90911069e0d981a6834706cc0d146038f6a1cfa2fcc7b50e7916de3da873a8b271ed439c440f87ca103a20ac3e5082914c61f585308a5f0fac297440d87ca1032217c3e7085d10ae1f3842a885b0f9c216453387d614ca29ac3eb0a6912161f48484891b0fa4246412b836e04aa092c1b70249049e0db8126890f0fa4243448b87d2122a27fc7b30f0106860d981a0834b06cc0d244f98f5e1e82279c7af0f3d12fe3d7879c88031ebc3cd43fd8f621e4a1f8c3e50f6d0f860db878a876f0e348f6433d80a2467a167c67b169d0b2641d87e8852f0f0c31891f7100109561e18803100109460cb808882eb19e4275922e828f065c92440cd808e21b205ac4f90c6e13ca041c2c907920b3a03fc07f01062b4c05a802f0f6a1ecc06686530d4621a41cb8ae48107020c35b80cc810700bc3d9807f0f6a033432986a30d62020c320863907be0f340a382cd02ea1734026836705fa2d5c12b4175819a00bc3d9807f0f6a194c35181ff02ea0c840f48d4482eb03340a38639079a0f8404180b507d60cf40d286470a660f7c01787b300fe1ed432986a30d421ac432584ef0c820f6c1ea82ff05f6095492e822f242e0c540ba8c8d107a36d20a3c0b5005e1ecc03f87b50ca61a8c35083eb0c8218e41ef83db0092051c2e6836705fa497400381cf045d051e024802f0f6601fc3da86530d461a8405a83eb0c96191c299925d000e100c23240cd816a0fac14b40b59b4218e432080b50d6e171c041865b067a12fa05ac07f019a2b4c31c864b0106094427b864107be0f5405a83e900a2122424685cb06ce0974149802f0f6a1ecc32586470cbe12a4350886908c902d631c864b010613dc323857d07c219041e685c71bbe051c6f184bf016a01341b38331034e0552066c25101060f341ef82cd0c72192c27b8641076e) (ReplayFast.packedGroup 6 0x18b6312862b0c5a0e5450a48d78bc6232e314878890df18541d74865811a022c30b80fd075a011c0d143af875e13ca414c6b704be096c1c0881785da0a4a400c4a914f91f561c786e107f91ede2d5835502551ed63da805700b6235a3dac9b100b222723d9c2f5016d1ec6105868c8f5f19940ed478b87160ff238cc6730e4e1c52354c5eb0be214ca351c5e70bda14ca34bc7270dcd00be01789828d1300bc414464f805e1f522c7c02f0b1d191e01791f887c700bc3db43df805e48821eac02f0c9d0ce601783e285bf180c2c982e900ff09f412d407b85aa29da019c13113b900be01983e900f60b7c01787b50f660f7c1ea8dd700fe37346f1924b0cba1acc35b8ddf15a20a2c47b407f93560ce403f8646867301ec3da802f0f661a8421987b106721d446c2864b8a6e0fda323c07b005e1ed43d9864b0c8e1a8c35081ff08ca08ac6918ad10385190626f848c80671a2401941d187421e62019d24b00662b5416f87b50f66192c32083df07aa12d414981d08d132b646da4033959e00ca31cc60907420a5a257c9e914c204bc5b7447f930e28840998a1a806b14b42e440338c96190416f8ad5096a00d401943db87ca0c1a1e6ca0b152a03ac4a643b7941e2ab403488ca873709ac0e14251808e094216acb7b025e27f2067c04d02a901ee067807a859f173429941d188fe2e92067c0cf0cda0b52067c6530f6a1ebc01780cf0fce1c42067c66f03a20edc34b864b0c8e0e6c06783b703a21a5c1ed83df0472113c21982df1b6a361443783f483a30edc0e881cd0d11074633780cf05be192c320928f05be033c0e88da91b5a19846d3871f0c72312c16f80cf1b5212743368d6e83a3198406783b705be00bc3da864b0c820f7c1ed866d0cde12bc1188689059e07446ad8dd11af21c6462b8801092e44ac0198ac30de62b820e8c66f0cda074468d86a91af907461e6871f03a10f36337866d1a2a1aa46ba41d187be0f6c337864b019e190416f866d095e1a241ea83cd03a218e2354c7b30f621aa43aa8301076e1bd60ff81c48d5314dc89e468987be0b7c3544639876e0f7c1ed823105be1ed4167871915c111fe3d987b117521afc57142cf819e194c325863900fe2b2c27a82cf080b012412d43b795aa377c33083b70e3e37321dbc6610c96033c32082df0cda12bc56a87b50f6637346c28ac9174a2aa434483f485ab2b1456a41d1892a126c90a407b819e36d201ac07b0d7a00d2067c9bb080a0b540e880cf076e137c6468cd702fa33f21dbc0cf19ae36840e884bb076d0b5616a840519f90b5606781d109760b546d08cd7076f107c2b68de285ab0f3416a812d019e18e40d1847f0dde07443da83df09be359c1658c8d053e0edc51742d588fe074406787b50f6618e41e6807f09be069c646840519ae378c67e817d05aa0edc3ae8a7a876f0b7c6eb871f0cc2373216ac07f03a2137c64680cf19ae101467e817d05be375c31c83cd034e1ebc03d803524761afc0198a2308ea0edc16a8588880b194c202840a88ff074432984050816033c323863907aa0f3423f83691bbe137417e858515bd11fe329807f153e377a205c04f0b8a122a202c64b0c820b7c0e884750a66101425c42d585be0f7c1ea83cd05aa0da20e8c6530caa0f541e6875b03a20da4028840b09110b5614986530ce20b52205c65505be192c3208007081212e20e8c66d03a1075e028825c83a3194c0e88d6700a2122416a840a83a3033c31c83cd0ca619543ad81a30f160b7c01783df07b60f5411d8ddf05fa0bfc0e88335085a11fc37a82cb122a075a37ac65500962aaa23fc6530f1600bc325864707be0f34234869703f20b2c02580b701110746329823b0f16377c06781d083af0a2c56086f483a3192c32381d10cc2118a0e8c65505be075c43286530f160b7c325864107be0f3425c84890002012c16580b30dea01040e8871883af0f34329878b05be192c323864107be0f6c1ea91ab09720a3c244804b05961bd40eb87188817194c16f83df07aa0144149825c82ef014412f40cf8cda194c067802f247e01fc16f864b0c8212e4244804b102d033e06786550a6a14c424180070816195429a8483005e001c2e2864b0c8e18e41e6866102ee137c21781a508d200c408041778a621d3c29a85c507aa0f3403f836905f9033e33680cf060215e403f865305be00bc3da87af0c96191c1ea83cd0cc21d3c33784630a6617141b482ff06622abc0bb871308fe1c640e340cf8af201fc1ea83cd05fa0bec1b480fd009e033a40bc6530caa00bc1ea83cd0eb648fc1b482fd05fe2b7c19880fb0cda19841ef83cd0ca61e2c165864b0c8e118c0bb9183008a205a0ebc6530f16192c323866503a2075c2318043102f25b440b8dde95bf1d3c2984ad985be21ba56ac2df1bad2b4e3ae879695a30b7c38c481d903a1e7238cc71915a234141378c3895a309ac8a942cf8c9618e416782b309e92b3e3ae8de2959b002c10b804291bb002c46e4acb805e10b2564cdb5158b12546c240a1814218c2560cd2304d23182548c20503cd0e5e19880fe860f004c00342df85be1d0c6f142df85be370c1cb8a910d620c1a548c3eb15212afe1f58a8e95770c8455cc30105f52ade356865c95671ac432e4ab18d622a0242cc8590e412abe01787b50f5e0f7c1e682c7058a139438840cf87d2)) (q (ReplayFast.packedGroup 6 0x19341ee869d241d322600d850d190b04640ac80a898ef06cc3d687ab14e6313c53a49fd8366243c09783d30c8627f43d483fd14ed27f648781b3025e314c0dc88bb0036296c05d836f035206d412a83c310361ee40b484af13fa29bc1f98bad87f6360a4fec64d0c86177492d49fb80320b745d68118921f190c1e981b5121e0ff44fe490f836606d44cc839318a60dc463b89fb0686165c3d481b50372228c0d989990c7606a432683dd0796375427985890c12243c340920f13f20b8438f87f6921f06d43d481b9114606a448789f905c248c2487c1b3036a2664304864d07ba17e43778799121e215a63bcc530c920f6463b84fe99031d244f94c779baa06d40dc88a3036631dc4fc86bd0d7e12bc4db8c7b1846006c00c89e30d3e26a263dc64d0c8631ec22f84b898f706e41e983dd036e0114115829298ef06d40dc88a3036e313c34c89a918df011400c8c2298d318ec1e584f298c306e40d988b105c2293a4edc1b3036a294409889da806706cc0da8032924706cc0da81b7124604c449c4c5d8136056408a4c5b93f604bc53a4c57825e178c53b4c53836606d40db8943025e24b2627c64d07ba1a6c90740338066294a625c0c107f131161af82fc98830d7417e4c3d84d2070a5a6cc151699034e1a780d30b4a04aa61cc2b303f130d635a871498630a7c37c4c2d8bd6487a614c0fd0c2e068a581c6b71605309617680b68aab154c2aa83d4984312a42454c1d8d6a0aec12f4c19a48a2b944c04c15885e144c9174c11871e0b8c1444c0b891614442464c07801a103a600c3d1079205241b446fd8dfa14543014bfb889e10ba5fbc53701c92fc6000924297d70d9c0eb461d8c3a13ca5edc00b027d2f662e2853497af0adc153833897ab1d441a8875896cb0bf41a282fe8ff318d431b922f0ff210aa56fc3a303c22b7c5b249bb8a221a8c29a89bb0a652f4e359848c831f0f940c74bd1900218342454bcf8cda105248bc6490c7606cc0db8916979b09d40e14bcb862e2d925e4c045178f00fc0058230978b19ec15a87149787156c0804bc18e8631725dfc743190d2ef62b1856519a12eee3268643108e197432f84b8977306e40d98088976f19240dc864d036e00f4022800d08c52ed60dc81b31767137c0444bb199ce10ec5fc4277836606dc13b47d9862e1d620b2c165032249643ec4baf87b20f4c1ee83cb12fa14e46214bada53a1fea5d4c6090742064a5d2c37d0f0d2e8e0fd8ba18c9218ec33e8584973f019c6354b9d817a0fda5cdc321235d2e660338c26972f110c21c8c08972b0d240fd4b3b8a2e2cea5c9c34d068a07ea01ac5e50c1600d25c8c35f06712e3e0238197028e2e360a68b8b8bd61f225c4c45908590a4601e80430a421dba146c28d07a20a425c3c65f13bd2e161eb83cf068a2e0e0ef81d90cd60a3a5c0c4c922c92dfe170850f0fa1161e1a18597022e4a4c05345838b0e18d42c14b7d868e0b940f682368ee70d0c3b94b7396fa0bfc0cfc19f074e06942bb8b7296fb0eb456a81a516e7184429a4b6f8cae2dae0fe81fb05f60bfc1d282e5069a0c4c19c4b698b4216642174b678cfa173c2e6860d0aea48ba5b1c6330c7e13d2142c287050a0ce25b0c04b09be12225afd22f10de1c5a5aecb0f121a180a3a0c741121a483a5adc67d143648bc2cd846894430ba45108b0f1435200e33d880296af19dc3524b558d6613942444333866607f25a9c60d09ed2d4608580c28b2714542c94b4f842e002c33286771216077c46e81fb07560d140174acd807a1cfc5664b4d88d210ba5a5c5e907f92d1e0e781f8968b096c0008b4183f219440ee4b3d87fa1d6259dc2e700fa02ca59cc28109712cde30784f2966b1adc1d583a302ed2cce30c83ae96630ea42794b2f8e221c6c174920e965b1adc581833d085a48bc572c60b15c92cae38f86c49653125c1fa4a338c2e28ca593c29504b52c8635a825a963b125c1fc4b1b8d6e075c12d83a505ca0ce258cc5f50f912c562f887c8844f002c11381de962716642c24b118c2e0692587c51f0c052c36005821716092c2e33d82c103f92c262f683d4960b07741c381de960701442444b0191ba085c32881fa896f144427a44b3896e18fc259482d801620b257ec43b07e92bee033802095f3087c0fa4af78cfa07f257ac60d0c2614d2579c25f0702096a576c2a505e607e2575c22303f12ba635a867b0e352b9e29182f501652b962cd864e95c7129c22583d495c3014435b867d02ee07e412d83a315bf0d1c5654ad984be2b2c12d4ad5875a03f430b81a695a3131c23941d78d6e075a567c4bb0122022a565c2eb07020ce2564c1f903ea195c1d1825e955706e40db8aaa958b33740ac8c949557002c5554ac182b22fd2557c10b18550e5e0d981b7072d2ab60d981b506ce0532555c21700792aa600781b5036e46c254fc2b3010d2a560ff8433008929ee00880de92f306d40db80de928306e40d981b712f222240348940945f288428a860309de02d417a861b010d288628a870305d2180a50dc67d0859285632b86510dd61b9428d86029417147c2c949dd8c2e06824ddc5991363184c1ea49ab883a009c0f4855b02120c840824765874e18440a481a2880b10743b281e8816302dc05882e70809260e2ce84fe888b1664222496d8b021544093494d8ce605e247bc38723b1) (q (ReplayFast.packedGroup 6 0x6dc48d81a90c46140c2868993131e05a438181870b1226244ce839505a60d0c3fb40a9822a06e40d981a9036a0f4c326864307ba248c0c1898d1162083c05489db068605fc311850f0a06293c52385f902d21c0c1fe86ef0b122894019839f05a60df43fb417f8366060c08a8923036a263405489db0b2e083c2ec81a902fe16242fe828b902620fc0e6c75d0ee505fe31d83cb09f2083c08a89230152276c2cb81b3036a060c4c685d903520734409883f068619341ee817f241e1a043bb417f8366060c1458a470dde083c08a89230152276c2cb81b5131a17640d481cd0c621f5c4bb879b102a204c41a8343037222c4431864907b219341ee8a4f18c205fc3e88c8903a21a145218017141a08e423484670ce2105c33c84cd00d62894383865c85171bbc1078115124602a44ed8597036606d40c1898d0bb206a40e686310fae25dc4098835068606e445888630c920f6432683dd02d21c143858a4f18c205fc3e88c890d0a290c50681d1002e08e48d0846883a31f5c4bb8c84839b045405489db036606d40c1886307a6190c1ee85b30bf6291c0b48a4f02fe1fb4382870f0e160ff46ea8db31b9600cc35f81770d0a11fc32e8a0d039a0a2a0bfc681030606cc08a89230152276c2cb8343036a26342ec856900660df40bf41698c9a0f7437f85f88153083c0d98183022a06d40e880a902d208462fe881a841f06cc0da87a7103502a60d98183036a0454491864907b216442c585951492292c5218c690b120b5427f818718c206cc52781d1037222c431d83d30c9a0f741e586810d3e283400c833f01521f1404f82c9106a083c10887d103c606ec37786f30de2289452382c7084213bc14981d685ab06cc0dc88b1036a2634326864300ae499c52241878c9a0f740c341d1836606e4458864d07ba143c2868a4f1486061e34c920e82d304540d981b5030626342ec81b91162248c0d4864d07ba204c3ce8631109a466441389770fae05a4527920f189e1a645068a4305ba0cfc6444169822a06cc0da8183131a17640dc88b112460b840d981b9116206d44c68ba514a61d143a38a49146e0cec1ba8c8902d1060e1e9864307fa060c0dc81b5022a04c444d818713b2143c0d98c690b121e9c2ff8923035200cc2eb8dd51bba1afc35e871f135e274c6e581d113b60d0c2cb8baa83a306e40da889b18f6308c00d801913a21a7c4d14183837206d408a81311136061c4ec850f036631a42c487a7030617fc49181a907a6190c377879910b60ff401985d71026165c4ed88550c52216c0d481b50bae1e1c40983770b2227243a489d4830f06cc0da8c690b12060c0dc81150262226c2ff89230c9a0f740db85f9241e1bbc340879910ae47d40c389db189e06b634c8c6f1345061e1a185970eed060e0da81b3192d04560d981b50c0a293408a8b7703060e841ce85890e022c1a0c1c1b50c0a275c0d98a4d0c9a0f7408a8b770bf215a416a837d0bc61bbc0db896f0c562de42cb834317da06e447c81a903061624304879910b6217440982550a060b4c5b88703160d060e32683dd0bf206e447c81b3149a06a438086ff160e2dc416986070a060a5a0c0c60903a105fe40f8776822b06dc302896f0c562de45f681b513ae06e447c81b3149a06a41e9864302fe0ff416a409b8302143c1708297078605740b0809f2506026c0be811483030b840c0417f85c2165c1a1837d02fe06060c3818503020f0c04f928318b905fe1be85e30a1e0b842cb8343052e18c40c1817f12ee026c0ac81ac8c572fb430281b712de06d40dc88f903662934648862b067e0cec54e8b3f189e31a45bb85890a1e18240db896f036a275c0d98a4d03521d243a38b7505aa17742c8881c8c57181464f8c910c5606dc4b781b513ae06e447c81b3149a06a41e19205250618a46468a9d00321ef44878b74991b181464f8c910c5606e447c8c4f191a143c5bb4c9f836629340da8c978742206a648c1b50c0a275c0d98a4d06ea0df459f874705a932360db896f036a275c0d98a4d03520f0c90292830c52243c5ba85dd0b2202f414b8181022929d6941809f0b2a3222487c74505aa178c3c3462b837223e416e82e1153a313c5bb4605837206cc0d48c53121e04bc1b788bb0c0a18ac31285910b2a165c5378a5b14ea27ec4fe8c7704aa0b741708a11191a29ca63bc1b306761d2451d49fd8366213c3a28c9093f706cc0da89fc8c0b06cc487812f036a1814508881b18a60cfc0dc81b3025e22ec16e801906de06a432683dd0f4e0e544fd82550786056442e809f0152188c287879914e61bbc2fc46058366243c0978c5318ee18141a1833b14ea28ec6278a73145b06cc0da812f18d216240dc88bb0a1e0dbc32483d903521d1c27f8c5714ee1a046f087871096213441888130f2a2dfa302c1b3036a18144fec395103731a42c447ed8c760f2c27c47018c9a0f7438085f88c0b243c0978c77037206cc45d81a9036a0f4c326864307ba206c16982e1145a29cc2fc8c8d0dde1c0c3808a5b14ce1624286860507fa1e6462b87ec9037243c09781b313fa28ec62981b9117606a463b836f0ff64a741e1809f19121ee412a881b109e325c3a68a6f0bba05a24fec1a9121e04bc63b836f0ff64a7462980bb13fa04620b4c0bd02d20fd42a04c97921e0dbc09781b318ae32463c38a76991b) (ReplayFast.packedGroup 6 0x24b405281810b160d0c3d589d7036626641c981a90ff647d40db81b5012e24b40c0858b0b2e06cc08a8c690ee61d742c44181836e06d404b892d0e8e1d144e589f301c218b204fc0a5013606d404b89d7036626641c981b9114606a4053809f041e162c0c0874713962fb41b583c2841f06d40dc80971146026c053809f014a275c0d98999072606dc49680a90c9218ec1ec81a907961eac1a185870786039c07480eb06da27344fb89b7066a160436786dd041d06060db81b5012e24b419d87471395029604d81b5012e04540d981b9114601ec05285df0bb612bc4f9818106de0924053436f836e06d449681b91146006c4f183f5175909260da809713ae01ec1b880a90d760dbc3e14181836606d408a80a5012e01ec2ed89f30bbe12bc4cc81b91146218405486490c76193432183dd079601940be806700d233544e189ef030213dc16584f504ee075c12484a90ab2317c04980db1845060604b81b5036626640dc88a300d227bc03389c3022a31a42c4809b13ae02a435d86ef0e06060442c862a86df18a43c241618e1e1fb2052c07b036a025c4eb83710f52026c0d98999072606dc496811501521aec0d48789109a213c12a83430676162c4e58c690b12182440985911901026e0da809713ae06cc4cc8393036e24b40dc88a310c2045405486bb03520f7431786270a12143c28184af0c5627bc36d86c90dae01ec4dc8789109e095419f83431352162c34d86fd151d025e08a8097014a05844fd809a82c306e40d98115012e04bc45d80a90f5a1ea43158a770dae298402b8bde814b06e40d98115012e04bc45d82e10c5602a40da82d908fe1b6c530805718bd026e0d98115012e04bc1b78c530352026c31285910b2e29bc2c58c7704aa27f204dc1b3022a025c0978c5301360d0c19d858b1476188c516862a813706e40d98115012e04bc45d836f18a602a435d8649035206d4326879304aa48141e187a31062213c8cc928314ea296c04d80a502c20a5c62b85e102ba1774257811914de1b5c00b83fb0c5611a4340824e82c3045404b812f0366296c1b780a90d76187c0b087210c560dd40dc81b3022a025c09788bb18a602a435d81b50db21b5c23f8a6100aa15845ce84a082c301940d98115012e04bc31d81b50c9a0f2c37784cb14ce13dc2108a710c0213e42c440a58352025c1b7920501360954427879324c606e40d98115025e22ec05486bb036a0584052861f00aa015c23f84af0dc20dd63c4807a813706e40d98115012e04bc45d836f01521aec0da85090a1e12bc31586d711ae01ea04bc115015206e40d981a9036a19341ee81b710ce29344b788f906ea025c1e0858b0f56165c3338c690b120e8404d8b770b661a0430186ad0e0a2dc437e865c8e0b06a408a81b3149a06e447c81b712de0f042c587ab0b2e025c1ba81b5015231a42c483a101362ddc30486bb0a0601a40b082d915ae1b6403d85e3102629e20b0c793052e498c0b080a48b671eac35d87db0eee2dec42086d904aa0b6456b43c1822a327c04b8375037223e40db896f0366293405486bb035206d463485890f4e16cc5bb82e1013609543128591109e2dd43c4874516f5025e1ba81b911f206dc4b781b3149a045405486bb035206d41e083430676162c59f8c690b1218243a3874900f62dd42f18591017a1e2404b884d00aa015c4098ad7095e143c36d8b7686eb045405483bb077a0de40af837502b60df456b8b3f16f61b645bb8705037223e428781b712de4a542c8859716ea1d242c5470595ae02a43678b3f037223e40db896f10ce0f641ee80170032006c54e8b6d0e03072490882388dff1e242848a8a849f0b84287824e8d7b06d40dc88a313ae045405482d905c226dc36c862a8827143c2098738893f142402b879d0f42127a34fc1b3036a045434f81ad0262248c0db87450e8e038452480bd196d06b608a869f124602a435d81b5036e06b43a2874701c2275431689c8835b06d40dc889b124619241ec81b70066175c3c1884b106213fc340873913b21a6c0d6469f8152045435d864907b206e40d981b5036e04cc09a889312361a7c4cf83710f0a212c41884ff0d021ce44cd869b0d3231bc4c2469f836606dc0da891b0e8a1d1c0708995131618b605f8cb68c5706cc0da89f9025e29ca311c1150c920f6427f8c53037206dc34d8699008a18146118019003e2402302c1b3036a26a40978a108b6719241ec84ff037223e40db896f0d361a646378a9c8b2b1ab4547458b822a162c5bc407b822a06cc0da807a8b1706cc0da8c5a899b06cc0db8100873f19cc42343778d5a1c9c339871285ab1ab45c342c989ca2f4a108c3dd07960b1433d82ca841f0fac17f865d0a6a0cc45d041878b0222820c1c22b03b905fe3a18cf682d3131c23740a9815204560d981b502a233ea054c17f036a04540548135037206cc099889302d2266c28782e10f5a06dc48d81a90ad2267c2eb83710f0e213440985910b2e26544ce874918d2262c2c4833b0c5905fe08a81b3036a08420b4c115015204cc09a81b3036a19341ee85f902d217f42fd85890dfe264a0b4c115015204d4099817f02d206cc0da8569133e0dc42eb87a9035220720bfc1b3036e06d448d85950b2e263c0c3899c82d302a40d98115026a04cc0da864d07ba17e42b4899f06e21ea437781b91126)))) (q (q (ReplayFast.packedGroup 6 0x46cc07245b188660fd224fc1b1093d165e3d386388b17085c56644138f5a104a127c1b1049d16261d18b908b0f167c4b641cd8cd607322b0c67916bd15063378ade8a1f014458d450988922b8a281c05110510456288811481331bbc04c44f9868e2e12265c4a917a112be1588ac88163309405844a195c22bda23fc5e3174911163578c20880b19bc3ec42358cda00442ab91fc846708d41eb823287831ad45e243bf80962eca1dec6ad0e310eee3058444877309bc12043b580922a7a1cac2b515d1033e1b380ce87270134543437d8cea240a1bac67911e10dc61f5875a82c31adc0b0436f87521e021b6c3ad18510dae0248c1c86b3012c5da43438cfa48ba19fc67517110cee1da861c863b19f4217430595562d3a170c04d15590b7629187b285170ea459b42558be61f520bbc6b702ed09263388a40841f17dc3b841d1880a1a320e6c6b10502076c0f080010016096c5be82fa835b110c1fb418586a6049a0c0c51701650586028848a826b0e3c099c5ef07f904661f391e4822f19bc18e81da822b144c47340a986ba2f5a052c5d10c66173a04fc67b055a07f204ec56d0839026e17182c4812f0bcc34786fc80f718ec1e5867309f100ce0d981b5022a206c04b811500f600cc09981b3036e06d409a891b0686165c0dc88930f5602a435d81a90bfa0e5404d899f0bae0dc43c4884d109e204c12a85090a1e0b644c8899b0db611fa04dc033072a01ec2fe8097022a04cc0d981b7036a04d448d83430372224c3d580a90d7619240d4864d013617542e98991132a1b5c370899b08fe0b841b6824f04aa1a04341885d131e1e643cb83fb0de21d8423189930842265a04dc0a9022a01ec0198133026a026c1ca85fd012e06cc0db81b51236165c3d581a90f362144569409b836a06e40d988930a12143c4c886d7133500ce04b87ab00f6045405486bb037206cc0d481b51246165c1a1809d026217644588c690b1217f404d801b0a1a029404f8813077a0b64426878908fe1b64019409b80f606cc0da8115013a04c463485890bfa06e445885d9012e248c2cb87ab0352026c284828a813701ec08a809d026206cc52181b50152199c4318c690b1217f42ec809712460d0c2cb87ab0d76192432683dd148a026c08b83ed013e1b2436b80330fb61a0423191a70c05027e0d981b9116206a45278c610a1e027a08bc1b3022a01ec04e81310bb2025c49183430b2e045c5d68a48822f02f408c8541104e1f3a04dc1b3148a290c0dc88b10b2e1eac324864d002e006450683f501360584234883707f6209c52480bd0a81027608a807b124606e40da889b013a006c4e881170baa174c4e983f5175a275208bc07b022a06cc0da898d0372226c49180a918d216241d085ff012e0d0c2cb87ab0352045c0b0883f1082204c12a85090a1e274c4ec86db0dae26e20b0c5970399045e0da81b91136045403d8923013a006c4e88019134606cc4c680a905c20b6416989d9135e26f434e86cb02c102760d981b5022a02a4634858900f626342ff81b91136025c49183430b2e1eac35d81a9030206144ec809d077a0b644d786db0db2274c37f8032813b06d40d489230372226c0d9898d0bfe06144ec83a1022e02720c2c2e10a1e02720c0c1b5022a02a403d85d50ba616c44e98db309520fe46c14161836a01ec08a813110be02a41ec83dd002e08e411b866b03de197204ec09d0c6225dc0534117837206d444d86bb0352189c28489d30db61b5c4dc803304aa213c3c4409b836606e445881a90d021a7404d40a58036143404fc1d10c61026e2098a4e812f027c03d8115012e04c40d9813314a2176405486bb036a19341ee8c690d3e162401985fd06fa1e24421885101360ee463087990d361bbc301409b812e045403d8133026206cc528869f00660df42ec80a90d761e244258831013e06e4458864907b213fc340869b01361c94527409f80f6045404b8131036604cc52881b7127206e445885d901521aec506833f00321a7c019837d0f12212494e91cf0f7a29243a48a3701760c1204dc50f0a1a293c34c8a42812f01ec08a81ad012d02660f181b3036a0f741e5806505460b344c44097836606d44ed8135133901ee08a864907b206e40da809713ae228c04d82dd05c226a4315807b0b161a6c27f407b812e026c08a81b513ae06e445182e10c56026416e89a905a6270c1df81b3133206dc49683d90796165c03d811701ce03a491189cc80f7025c04d86bd00f606d40dc88a305b226dc054811513ae0b8431586db13d2177c1de86bb11961f3a04ec17d030a49b408b4099836a06e445182dd13520b4c4e181b7125a0f6432683dd002e006c04e809913c61a7411b86030582309a04dc1b3036a025c4cc81b7125a06e445189d710c2045405483d907ba029404f817d03020eec1b6836b136e272c36787470b16165c04d8117002e006400d89a90e02278a04dc0a9036a025c052809f00ca06cc4cc81b91146019c4e1806913de05844eb818106d6272c3a3858b022a0db44db86d90c5616240c2809b07261aec3e687d310a220c410787250d0a1812107c1b507ba0f2c3cb87990ec61bbc4e681ed0599027e05281b5012e275c08a81b7125a06e445180a9013e005c00c89a903020db41ac836b136e070c4e586cf0d860724635818d1a0506060db81b5012e) (q (ReplayFast.packedGroup 6 0x96a530c5e70b99076e18b81da814b29840524a75864e29bc17d41db8cde076a4ebc2a513ad29ce17f91a305f91fde02687f702991bb637685ca94df0ca41a780fe94cf160c2c0859b085929862e585e71605296e0a68a53875a0bfa528c30f05f9275e10989d6903f021c40f808a949f0a4c358825e948f148c30145f78bee487a4ebc27b148e195c32989d6949b0cc40fa4a4b86ce013412b4a4986c613ca523c27b054a2d12522c54105f9290e08580c6948304ac07f461d8cae18742454a3b8b321bc251bc441083528b62f285990c160f524fec9fd23f920864108756944b125c2384a11868a0d2c3a949fd882a2b94299499b8c1a0f52486d1fd08221664584490188a2243435048c3a10a0a8c82347ad94221eb446182a322ce14041908ecf05f60c5c4338e8491871d0c73347ad8f5a012c2e8867516c2123c461874307f221944fe48c38e86447a3d6c3e9145a28dc000805112022834512865114761eb414c89bd12fe204c0f38321208207fc17f81dd06ae266a3d6c051216e230c3d64a3ba15626f488f4a25948619743378667144a0a6440983b9207528968088a25216124067818a0d1e52204c7778f33064624040f44a37945a0fa45088a370e86039c51d8651223e290482082050f8630f48cd4a4183c60c5c17d82fd06420e8c19a8431044e395251dca3b14862904102884d187a09d454790b0948742ac14c8a8f0772446251dca3b0f8629068c68a8f207612743fd88650a72381c4e98f48947746345479037223218944fe87fa946f1d0c79949fd8a7227f472a4a2d8e863b5a512c275109928461f48a0d8cea05e2312c203115e18940f349fd93a63df23dec0d516311eb602780511fad1a2633c87bc882719bc34441b18362104a127c7ad049d26a633e89a881031acc040427f801e09fa3b9c67b0ee51a7e35a869e89971abc2654095801a0252317c6750c5d177e33a85de93f706dc0da80df19290ec61d882cc93f30fa413c49f3856a19ec0fc42a985520ce201cc67d11ae200c01c89ef85e61d024f5c02b0f6527a6333811893c712e424349db850203e24ecc4dd2489275e0ed8b4703b9275633b822303f5274e1f380da93a3002c0ef49cd809209722e8c04b09be17424d4c33f08b2088c00489a893970fa493f49c989be48ba1f7c5650bae1e141f7878093870c0437a49bd864625fa4ddc6a705e617e24dcc677224526de35786b30bf126c6190890e935f130c11e49a983f22cec02046c98c2a100201cc4eb02ea2c2c1608039085a166c36484689347148423447278e4e1a924c5c7590ea618b44c5499f8a6e22ea3dec7bd0e4e235a4cec2610dcd266e130823e93330a6c0f549958b7a122a4c7c2690485263624b8e709317168c2ac498994d61d5a4bbd0a70e8642ea4b7cffb0e863fb24b6cfbd12731d0c7e447c3840a1f0a491c3231535243e0be80f48ba310b42e8922e863705f409e427f84fe0c6a47ccaab11f117461ac84df0ba22d82481c7431f01230e0be88c2826b1d5c09a8752920307fc5e548f9961a245410b88dd03f6077c17183ab17260ce2478c4eb067d239e5c9802e91af13ac16085611615232e3ac875106a2260a342c6b30d0922ee18087589163131c42e468991ba24541718688913712ec2478b0290cf081454c486588860fd2431c4330c95218614a832115ed217e21987d0804f110c085820d004d217614f880a90b70a7c122406f84c2015412d829500dd21660ac89ea8bc313a426b83d4893f178424f485784d622b23dec17509d60b04585880300721ef4432403982ea13ac1608b0b1006219401c842c82df05bc07048558eca0dea428c49b0bad16de2db8a0b05ea0bcc020484f874e068a426c205038521262628472908719bc333902a908310e43c0483f84de018a41bc26f048520d60be87d2905309a40e3481f8c36068a40ec275038d206e0ac8815893a09d40314813840a30f23fdc49d07f11fde1c6825c8feb0bc40c047ed807a1cfc021408186d60aec27280808fb712741fa47d9893a208a3ebc2950976202a3eac4c90546202a3e9c56d01e91f4624783f48f9f09ac3fa81c28f9b09ac41c47c58992107a3e1c1c30c4a2a423dec2f10f6707e40fe834704711eae2d8803e8f5314e41fb47a38b6a11ca0c2c18500811e86319863f09dd1e760f68799824600f23cbc2e706711e4e90787148f130ec40d147858b6a14aa3c1c53908720fda3c0c56508391dde19381fc8ee70ad40fe47718ac6107a091c123024e16a402047618b3215623adc60d14a91ce624a88088e532b540a647258ca60d8c17f83ab04bd1c8624684890c16179c2e54719869e167c8d5470f89c213ca2cbc4890c1a172a0d5c1ab0b2d1c2e32285848e0f136c2ba87f88e0b10ec20e470187461c0237fc6510dfd1c061d28af68dff15bc37ecb690a611bc62468c0b13611b761a481268d970ec40d346c989aa1ca42b046c3836e06d406e46bd8ade115418e469f856a2bca347caf509e11a1626e848d18321222341c33105f518e614d8a908c630d5c17e462f88aa15cc217462d8bca17b4245462b8b7e1612314c4390839189e2b885308c4b0984593462389760cfa30fc28b0a6918764dd848c8c0b17941ea45fd8b5e14d22efc459085d175e2da84708ba70d9c17e45d195ca12322e7d1ab235a167c21445b381ba) (ReplayFast.packedGroup 6 0xf4c1ee83cb051e30fc02b8b1719031b6c610c4f30e2d2c8e3ca863b07b206e40da83d30c9a0f741e584ef058e2ee45918d4f1aba46f46a58c71187e1a4c15189c111c6015c4154b238c7619343ca84ef17720f741e582c704c206e40da8b23184232046cb8d3b1906316426282991911320661083dd07960b1c0dc81b50d2632046368c27053632264e0805711c5320636882409843308463a81691b2d2c8e697883918f11e563ca899f8c760f4c32183cb133d1e563ca83e7064a0f4c1ee8c8119122c8a640c79507ce0c941e983dd190234ec644c679176d3206192879504c20f4c1ee828f18c220e46ae4c6187ce19e45404bb7851e2a063568a80964b06e40d984eb01112c8e0dc81b307ba0f2c1638c83008e021a4cfc3690b9a00ca3cac325164a267c02383cb16461e5259ccd610e863542591c63b07a6190c1e582770b9231824cfc261133e2c8a592c261133e0f741e586ef058e06e40d98087164731c48b58c6c963f0c941e983dd15020a3a4cfc99f036606dc07f832122ce350a544c63b0c86171a4cfc3cb064a1e561ec8335235d1b461ec83d307ba0f2c36846ab84ee19243218aa9178a1aac5e546df836606dc21281008da30a7c15191bc8d27130c2638c748bc718ec0d981b50c8612362e3814e864b0f4c1ee828880f71b44640805107d20fb4326864316720984247863b037206cc0da83d307ba06dc4cf848d00f600cc19e814f048e178c080808705261b7c34984f7064a2aca349c4271565178e1ab81b90366001c00480870b620f641e983dd079631ac66c8cbb192647740be8a8880f7267c130848f00f616c60dc81b707ea10cc5508044864b0f641ee86790ce616c203dc3250da2320435b83e900f61972192c3ed0c9a190c3688b3907a60f7419245b184622eda03dc3ed0c9a190c3688b3907a60f7414983ed0c9a190c3688b391a3a267c640805108ea2ee424683e9091e06e40db86e10db601ec0d8c5b1008901ee35d8c6b19fe0f640dc81b507ba0f2c11886930d020b5403d86751a320b3468482a311be13245928b23163e238c4e084370f2a178c0d8448d87da193432186d116720f4c1ee8c8107d20a4c36f86b7091e12345d0c1b903660ed431d864d1566046433d84f6891b0f4c1ee83e900a20a4c35b863b091a0b841cb80a515662e846428530933f1b4464086b707d20fb432686431672123c1e983dd05261b7c4cf8c891566046433b8b9707e932261e983dd07b20f2c8eb8d4304c222ba4cfc3ed0c9a190c3688b3907a60f7414986df0dc2123c5fe8261038e267c1fc4c858a6e0fe2640c3ed18f7193432184b098ef1d0c6874c2f841a082c67f47ad985e31343d68c3a98df18ec32686750ce613da5dfcbbf18f91b461f681b3036a0f4c3268643079612c4368847508f200cc4c5c14f06d11b461e983dd051e1b8436f86d10c8619341f684b1051231bc00081d515520fb41e983cb13160dc41b48a8c98df0fa41e983cb000e2ddc634c47d18c30da40194c5d848631c262dc3e91501237e0dc81b311bd20366958bff101a31b262bc5850a61314e27282c6972f2e5c609843b1b1d2036264843b1019295e326863b09ee0fb43248465037206cc6cb8c1b190610ec46fca57101a237c03688b2901b06e40d9880c989f18ec0dc81b30c9a021c04482c109dd30a62d78357006530864158a2719051eae0dc81b70f550ea61d483689433286407f4c1d86120bea60cc6130b012fb60f882fa97a30bfc1e483a50fd6293408d91f0978b0c5c337875694a70e9c5294bb58b3e049a5d9c60f0a692eb629a85330b32184c2c24bab8096023a5d2c4ff1306168c2984b9d83f60b940fe4b9184360aac0fc4561855a07e4179856097130e145c3cb4b160e0ff25c2c71309ce13ca2cfc59f0b4a14c25a0c2ed16812df617880b6830719940c145ef8b3217bc1ea4b7b875a04140d04b798a2212c425985f30dc92dde1f4927696eb0b9c38b4b718cd607720b8c17100121fc25b6c6510cae1b8a3cbc3ab0f2d2dae28e84b096bf0bb41444b4f87460cd25a3c67103b9298e0a08a62968b0b9c12d4a45862e291251fc2eb147d23e633e88f8967f113c11a4b37870630b206cc2f70a6a14cc06c815102a6011c56a4b1b87121f22584c38916292c1e2a48532959b0d245664af5869235aa571c20b22892b8632c8b6a95bf0a6c0f348198556206256bc2bf0665208633085510a6614c430588210b091fc606e87f101c5074e0e98ad720cd074e00990c5001638fc7628db305f60bf4193832d03a60a1410a91011216127443290fc83a7074c0ed4215850a1cea0e9c013218a002c71f800f1ee6074c10c821521fa06b429b853921ea1d5c4c1853095af0bec1908ad715a6076a56bc00b1c7e0bec17e8ae11f66003c7b9810b06ae004c1308adf07ae0d24571828115ad2ba633a865c95c70e048628f731d8a4404259828f093a0d9c7f2817102b2249a56fc3a315bd2b861d183210d060ca48338ad303b62b7e1ab8db304c20e0419c827b15af090c84f4ad383fe07a2566c59f1ad52b26412832105f60c0452142b9815e08b4230804485530ae41544aad8d6a19ec5768712953f0cb419881a2953b0c9c57c4a918d6e01441b191e694770cb40fa4a398c5a28ea381c5150e0628e2545c5e708ea1732543c00104b529e60288a778d6e))) (q (ReplayFast.packedGroup 6 0x3132260cd310e8634fa0d7cbc11899030e1cb81b30c9a190c0db82770186361c69784c1020203fc2ad852d064212440008969181a1074219843b035e35b2260c1b3072e030c6978d4f036e31e407f832112fd030e13b81b3036e030c6a584c118e22f0c28344c187960f641e9839707ba46f413b8d4b0366193432181b7020203fc2ad852d06421244000896918061074219843b035e351a0cac8530111030e06181b3036e065407f83210b5e06e4094849990a60232248c1b9036604a404340c3872e30ec0d9839704ee34ac5f281b7032a040429680650b5e039c0d488531772000402389fb018633720cac27700a60e5c32683dd07961a3c162819504ee16bc19288de86b725fc8c49180864b16bc4244195864a16bc0ca8c73144a309a0cac27718ea319c5f080e7035229dc6318c27018716bc0ac847108e645c409c8499092213041ab835b032a0bf492c83010f36458c2c880c2864b0f741e58397058a014c64581b3072e16bc0da8325029a0d5c13b8849230234aa46fc47103aa311a192c63b079606cc279864d04ee1a3c2d78643036e0004080852d15b612c45a488fb11be0724192884918112d262d78649037219340db846508c600f434e87170d2611ca56dcbcf0b5e46e24f0c6690dd526964d28d2e91f706e40db803e8f6b06e40da87b513c223ec02a8ada962f18ec321804d13f2173253bc1b5036e153c53d473d89521cf2203c4070a65296633b88468bc70a5414c8d51009a29dc2f149c187b206e41ee81b7179102666958d970c7606e40da864d07ba0f2c63a84f7059a0a8c04c889700d2270251ec53917ea110c6554621889a188244cc1b9036a024c0ac889892e3013c0a64969837206dc569803c9277156c20e448d800218ec0d981b50c8609dc246899e922f000431d81b3036a190c019814d0b91236631d81b9036619342788709010d0c960dc81b303aa024c42241d5837206cc0ea832511b2016c454806d11a523660dc81b3036a225c0368892864b06cc0da805900d2015c4c341d583a6015c58b41d3837206d446c805b113d07261ec83d307ba0f2c5f78c4708764852002c63b036606d4321800507d61232029c1b9036606d4029899f008e02240a784bb0b5e11cc029899f03920c944e281d503a51ffe0d981b70ffe25a449d80ef12e11ffe3ff8b4901d628f23ffc0ed01d229620e4c0530c7606cc0da8643133e171c04dc047029d014e19280530c9218ec1e9864d07ba0e5c04d83e7039216041a184f506820a3a2b3cc79181a1ffc62441c980a6026c33e83e7064a0f4c1ee83cb039207e45db82ca847f11cc65241c980a6026c33e83e7064a2aac31d864d0396086400381c9047e14cc27a854d16b5026e02983970136159c6328cc51982331c2628bbd083d159e1928aa900a60e5c04d86490c76161432684f11556159c48b8b23983e28a63a18c0e922f1b445548917194a141c63149178da22e6c41246d18aca15b46df4567981231d46cd8ca11b16042c2b389408137192402983970c76161432684f1064a14d404d86d08f2b30340858ca483930c940e48c8305f91b461f58325062e0bf4641800681370fac1cb8aa9155619241e9864d07ba0f2c00981d508ca0a3c17d832106820b2c485814b11be31d46328c870ada026a0a5c14b172e35a21a0c67b1501026e6328bf3104a318a029c3250f2a026c00081b703721b4401e81c905fa0d5c13080530486352a029c7950136014c00081b703721b4401e891703fe0d046638d31228a36fa1a0c6d1064a026c00081b7037200f402987950392245c01f843314520d045694a298f0232f24d2c4c518d91b46192809b0da200041ec83dd179608dc339823e803319241ec81b9036a19341ee81b7046e119c604889d124a00644d2414b972e35cc2208c0480a7014c04d8001133e271464540538f2a09840d981b700ca014c080855b1aca052c41c8a28829720e469740538f2a18ec1e5809b0c92161453985350296014a368c79504c22c8c0d981b70da2040464c855b1a5e28a62838d2a8da32c8c368824105320a7c69d46939452361c3498d96945313142648daa8da30f741e582c70c76193427781b3036e353c6ae8d4b197e131436889651452327e075841e993306cc0db80ff064220e48b38d5c964706e40d9863b0c9a13bc1ee83cb058e02345918c6c9907052c4cf4b23990645ac638423f800a0f4c1ee8bb681371e54324863b037206cc0db8b23013608fc0438bb90e121c340808c9f0af9324e1e58a72847f267c3ca823f1a9609840d981b51902053258fc74d16d91e160a7899e847f026c6498b23064a09840dc81b3036a021c04482950e1a1c246518033029e0d5c5548b1f07ca0fac11f8cbf19c232646a38d510aca14e43c24ca39512327e1f58b1e9927026c0dc81b31926325e14a80869927452c6a74c8d86ae0532546c32b0b91026e192863b013609843218c8d04860d5c64885c907d62a340034c91836606d40a64c8d84c200cc640c35704852c5e0d981b51382019c4c9409b8f2a18ec32684f10796026c59183251a9e352c6388b171a9613140dc81b307a60f741478c3f0cd6320442284971a8e004c2088c898866106a640c63b0796320258bcb17098a18ec0d981b507a60f741e5806713260a3c61f80571902297258bc4c50372238c0da89c10c76) (q (ReplayFast.packedGroup 6 0x6c47141118132030c1708110822706e40da81b7112a006c48e40bd836606dc07f827707ce0064219839701860b8431d83d90372193432183dd045e08dc33a8665085a172c01982f722ba0b6c32e800104a61ad45424099817a09dc08181b3036e0262081c01901860b8431d81b9036606d432181b7003a007c43988750262172c44540bd8032030c170863b037206cc0da8643036e044c05e801d0412007c103887310ea04c4097888b10fe172c52488910c120e840818d091552241a081c7a7003206a421d843f087a040c3c28cb6820705740ad8296817b0f741cb83d9002e02f41178b9b03d102f608983d907a60f741e5816523ae18ec32180c305c206e40d988a7036a225409888cd0b9606dc43b801908662aa4483843b03d20c84081852d1192063c05e8c9c82cb00640d981b5036e006c48e893302ca2aa40f382d100ce309c0ac8c6282cb079c1688b9e8227006410183dd072e0f6400b81bb045e030c170863b037206cc0da864302ca006c44a88a70262044c466416581860b8431d81b3036a190c0db891d126604c44a881138b9a1adc02880c303d2079c190829504b6098455c81be80330e5c4638019155212340898165188e34ac684809305ad0596463801915520e5c0d981b701fe0c840bf8c3b02ca30da0bfc113118e00645548397012605fc69f8d1d05af080c012417f918e06cc0db80ff064209dc00c8aa9072e05fc0b284cc82ff09dc63b4113872e123406181b9036606dc0bf8049010e03fc14a8321022607ac695417f80322aa44638397036606dc6368c6b0406026646f80fe8033006413b8099177e0064089c3e70186012445580068133006413b80c305c20264088c17f19d1026600c82770132329c3a18cb48133006413b83d907a60f741e58099178225f204cc8c7036606dc07f810104ee030c170863b037206d4321809302b2224c439889d0222044c210889f004a017402f84fd05ae123c58185c90066228c52482f70baa229444c8373035500662468c4719420e5c24680c305c2339c0ac8d2b037206cc0db801918ea01240438aa501fd00661cb88c7002e123400c80c30c9206e40da864d00ca024c04c889d0d6a17fa46fc32103d1231e463848d1b3d231e0dc81b704ee2c8c04a80c305c218ec32185cb118a35c462683f5091e125c0b08da2918b1d0c6f048ab800206cc0db810104ee0f9c06181b90c9a190c5dc80870842109c62f8359122e091c12987b50cba10242584785955229dc68346df8aa214c2355cd0f1552329a1cfc6b5073d17fe1cf8464891b06cc0db8bc308390b4606181b3036e012435584908543131c3d14191857613ba061c0c30dbe0e5c61d83cb07a60f741ec80c30f0a47740d981b701fe0c84000896917de059610181e88187237c0618165133e026e0d981b5013505963c280c300660d5c4c5848d0f0a237c02980c301ce0f640dc81b3035206d41e983dd079606dc1cb82c5045e22ac5f391bd1806340c1018093119a225443b88a7118e23142ec8379026217fc16882a102ca064408887a491571e141cb80c300660d5c4c7918119fd1236246878507b206e41ee81b7001a23ec01e845f072e08c2246c78511be014c0dc864d0c860f741e584b1072e0b1424689ad108a12ec4df89fb1a9e34bc60688ab1a1927ee24b846e937f06e46a38d29180a341c455c299115526b61ee83d9045e190c32684b100a62fcc6358c6d18e231e463982690406125c541448d8f0a030c0198357091a262e635898f18e112360db81b311be04041ee83cb072e0b14321864d0962014c31d884509e2108424688fa92e714e43fd4785872e237c02980c3006606cc0db878501fe002c17b91de8f0b237c06181b3036a1e1446f8053018600cc1ec81b307ba06dc00080ff05ee07840ec8665046d241e6508159188d16462c88c2f1a69237e061803307a60f2c36f804f06d1236e637817891a70f641e983dd112e08dc5c1489798de4a6236fc0c3006606cc1e581b507a6262a2c8c2030416344a266c7431a61030e0dc81b307ba0f2c1cb80c3099a012c0438c530111133664584cd0d1e164406182770b8a0f2c1e9836905fe0c846cf86df037206cc0db841d083e07ac0f4897f00da01ac601801f10e91b7e3478591099a030c13b85c507960f4c1b482ff0642367c0dc81b703d22a5420e468f872e350a2c8c1b3036e2f0a266c3dd07960e5c16286490c760f640dc81b3036a0f4c32181b70b22133407f857d06421b7c04a800b0012156414484c10d1e354463e897d194e343c14c8269158e255c05e89ac8d1f1a3c59c46df872e13040d981b701fe0c8459c86df0d1e303a36fc1b3036e164407f832100020f741e58397058a06d436f8357029a1a3c44b48ab812609a4469468f8e861a3a44bc3d9037206cc0da83d307ba0f2c63e897d12e60a640498897025e22aa36fc1b3036e03fc19086df12fe31f236fc7432302321a2c8c1b3036e1644355c32101fd16462c880c307a60f7414786af05120e5c324863b07b206cc0db81010afa316c36f867511f613fc11b86aa9143228446d805b120d164646f83dd07960e5c16280c307d2001c23e84830b221d0c63e45918b2221160dc81b3036a075442289fb158601544df49fb80ce01ac52e48df872e358469f868f92fe321a061c63b0c86030c2e345918e86) (ReplayFast.packedGroup 6 0x14dc2988a288393360c002848f0f5607241fa47ab9b06001424780170c9218ec3d5800918560fe429b8c57175d1eae0028d83091e1eaa44ac0051b06123c4118dca8037360c002848f0c9a190c67384b90036208c676401b90fe00141e983cb00360144634401b9b06001400d848f037206dc44a8bb9112e088c0d848979b0621fc00286af07d201ec00b83d307ba0f2c16a82cd04b60da453948959b062ec4441cd830fa2001200dc4bb0036339a43fcc7b000904460d981b5022121162a883190eb11f9e0d981b5029d1ed624886d100ae1e9602d88788da306e40da81b70922247c02c8872872f0e5c0bf468f86321fc22ebd12d05360d5c8a844fd86ae271a0a5c14b0d1d12460da81b7124e06e40db895b00aa220a1cbc17d026e30a416b414b837206cc0da814b1322015445a414b837206cc0da805b00b2224a09dc3eb2319001662f800519f604ec0028d830c76190c2e683970922052c2eb8dc0892304ec6d94397892e36ca103cdc102fe0c6c2da8db2829732142994005800a0b846b2413b800a04ec1708113167104ee002814b06b2124425d813b02fe06e40d983b51a96107c2b68d60832718ec1e9864307960b442e58206827b012c5aa413b8296124425d83971b06064c1ac84fd0b5e04ec09e8ac51a56106c21d8bff0012272a09ec14b092212ec09e449180962ee209ec14b027a124227ec16109f9181e0dc81b3010d04f60bf814b06b20e5c1e983cb06420bfc17d836902c216bc09d813d01de107c18c8906832705fc66e81930923012c248414b829633ea0c9c32319ed006e00d841e829700141cb817f07a60f2c0a5836918e200cc2d7831a82970e5c0b085af02fe0c6c64540058296310c0a5823b072e064c4cf8d6d000a31cc04d85af093306e40d98245052a1262002c23b0326267c002814b072e181a347c1b9036606d450e898700ae22a2303c24505320a7c6948d7b0cf6090c134826f1a0e2a046bb45c980da09120c9c14b072e17246398245052a0a7c3478d7b097613746b4819302fd0e7614a8244832727c46bf414b872e317c0a586d11b6608ec4cf8053092e090c0c987e70f09064e24b812d0326026c2d78a24832709145f0817f037206cc0d481b704d209941368c6b1552318c1ce80551106064c45a439d82fe06cc0d481b5036e26444938193873a181c0c9810d0f491e160dc81b5120a2b7402a89e68da3052c11d805318be0e5c31d864d00ca091414a8299108a12ec27884f50cf227ec11d80530c92193469781f903fe30f46868aab121630346d2846908861ed22ffc1b5036e247c02b895a82970e5c12282950bfe317c1cb814b19161a3e2608844829712ec34786b309ba1b4414c814b0f09214e6c5811319cd052e1cb8c5f0d66137426085ff07d2090c134826f029634241a08d92829712ec0bf89f11a3a19243268aab08ca1ed444b814a8f0b05fc69589f11a7d1b462ff83e918be0e5c26088db18ea19243268c7f08c610e43da468f8bfe377414f8c8a8bff0e5c2e4c1b90366012c64b824489fb0f4c1e5803301360da2266c1b903660d644cf8c49008e026c04485af10a513061308242887b002406f43a1837206cc0db806d00d621d21cbc35705fa0e5c1d08317186d0e861ab803305a20bf41d081130b5e0e5c21e8a2506ae0bf418b8d0c887b0c5c683439786ae00cc2d782d1072e000458b83a1022604bc21e82fd02260fac2d7843f1892309c18081c704d611cc62a84c5098e199c6238c59091b1ab48d3443f84d2201221ecd47187e28946a743a186ae0b44019839700022c5c31d864305fe0c8417e83010b5e05fc1ec83d307ba0f2c2e68d8300960e846708c3f18e2243c16b855b02b214c464d8537155234840e3805b07f10e861ab82fd060200cc2d7817f0742317c64582d702b232dc55488291a410e861808c3310520c5c66c439786ae0bf418c8357036606d40a68cfb06ae06cc0da814d0c76190c01985cd0b5e05fc0dc8de1196e317c0ac82d719160d640448d9f097627c216bc17d02710b46019863b036606d432185cb12e2171a13bc6d1083d082618b87e4840f05841b441bf856a2c820c8c2690481063e1f386b5234d05fe00b8cd482cb004c33881dd018a014a0aec67702b7197c5594113836606d4089412f836606d409741318b8a026a097c0470299044e2e28111809e053a081c433031d03161408b7081870f640dc83dd036e2f1c11b40bd87ce283204cc54f0a61007600b8bbd0da2331a00dc017197215b467b40198c7606e40d9864d011206440434017818606cc0db80ff0642007400d86b5003210cc1cb8099002e308a04cc8fb1382000c4a6401d836606dc07f83210d1e005c00c8433018606e40f4916703d607fc14a804517e60124043401b8d1e005c00c8433037206dc60d8ad30089005e00c839701860b840dc81b5036e026466e8017003a007c08188730036031200bc099072e005c260801b80320e5c13b8a770179005e00c83dd072e0f6400b801b045e044c06182e1013203165628c3a817b34ac21d8d2880370e5c06182e10132005c00c8433155230ec64a8ac5022602f4695843b1a5209240c7848f0a6e017c00d80c481330264088801700320e5c06182e10c7606e432683dd079606dc13b8ce7176211041688ce319da319c1cf8cf309ee0b3426482a312ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22244af894102c7015461340c38cf2001400b863b0c9a0f741e583bb09e615ac38b871b241e194c226840c817706dc00281b9012a005c1ec83dd06862e8c45e83bb0fd208e2050c1b7000a06e404a83e517e611c423984c718362fbc33c849b182e026e3348ab680f70064019800514ee05fc0dc81b3036e011c03d809b012a06543ca409b803204bc1ab800507ca05fc6c38ca1021612646048d4b001a04fa03dc019025e0d5c03d8d8709320b846a5407b806600141958019008e06e40d980890976026c0978b2506de01940028a7707ca005c1dd8421084e01ec029823f247a02ec05084cc817700142928019025a0fb40dc81b3036a06dc4438891110221d443985dd0b1a2ea43f188270a79028600c812d036606a40db80bb02c6015449a896312ba25643d386091752163428680a081770064096800507ca06cc0d481b50c9a190c0db8931123624a449286d10f4e18245d4858d0a1a12d420492590f3619742ed86cd125d01ee00c8047037206cc0448005084e021c09783e504a6030c32e40338c76190c2e38033003205fc00b86490c7606e40d981b5036e1604489897b14e227dc0748b5905ee0b8403d8b4300a602ec57780551855006667d8271032618ec32185cd0c92005c2c280330a6a0d5c1038c8b133e012400c42719bc2064c6cf82710c92005c31d81930b0a001432183cb07a60da4019832b0b9509c60bf856d083e12ec0028649002e18ec0c98585067a0cac052424d8cd212a440080010821092e00689ca81db03b41cb42098fe600120c9c00507ca18ec32181930ce2092c32e8209006609343f4847b0b9909360028193041200cc1ec83cb002e19c412582ff066a0f9432e863b0c860eec1a184811519082600283e5032619c4125865d049a0822125c0170cfa324c00281930ce2004c1ec81b70372025433e83dd0cea08dc0ee83e504e2014c125800684e300140c9801313f20f4c1e58368849b0f4c1e5824d06d1064e0db80050372025400b86490c760f641ee82710b02064c117853b07e603b6076817e83270c0c31d80170c9209c42c081b7000a06e404a83e5036619341ee83b50cfa0c741a1886b0f660ad427a86b7236a064a29dc63b002e19242c081b7000a06e404a83d907ba0f2c19a822f072e0fce43583cd8b22304c5fe820517fd0c0e1388302872f05fc0d981b7079903b61cb80ef01da46fa1cbc17f036606dc4a780e9141d0dce0bf8d3b06463762181c3d307960da41684271836e00140dc8095002e0f4c1ee83cb04e2195c1818369133e00cc53983590d66120416588bd0f650c0e13880050c76190c35b85cd237509c600283e5002e192431d83d907a6190c1e5827109fe19b4195854d0cba046453985330ea2109c1b485cd1696014440042718cea211a0c4c0050cd219c46aa8c3f1a4a340c0c4884c83932d440bf418b89521abc371418984d209d46ac40c38cda001203dc00500221b0a038d145190d01be65284c71961006e1918c86800b030c038867507b219f41ee864909fe006c1e58017066a0bec43f80051b0601ec33c86430c9a12e450a874d00de2f14118831906020d6408982e1091e06e40db8b390f5a220c219804507f220a451e8d0e80e306240c58071003621fc02783e907b20f7455480db0471062e32686490312118c00b863b10fe006c089857f000a06d41688d83091e05fc0dc81b7008a2e5c3ff82f70316038429b83f2831701c40c4c0051b06123c0dc81b7031206c40ff88c50036001443f81b3036a013c0a7847501862ee433b81131b0601ec6988c7d0bc6079a0c4c0c30cee0f2c00d82e107ba001443f81b3036a013c0a784750ce62ee41658d8302260b441ab8b390c9219342328a57225a2032061c6430c9a001425c887f00de0fa4547407190fe006c089812d1b06001424783f507f201c429c8db70872214a038ccab08723282037c87f000a1934321801f8d5e12e200dc87f07d2001400d81c90d5e007c33a8bba803f062443f801b06b201bc6288c7f072e0564655801f1106002421988fa803f05fc0c4887f00360d640378c7f18a205f432481b9036619340db84691826024c459887500e2007c25d88a71436030a037c18910fe001400d83591b06123c4328883086601bc47d8bef17e60e5c560806f1b06001424783f90a6e25e2037c17f0312360c002848f10ca21fc0e486af00360d640da81b70002062c5f78bf307f205f41cb853702b22fd400780e117fa0c040e3882900de300a0c5c883086605fc0c4801b037206dc022800b03fe030c50d831d0976156c0c5880b10c2243a0c5c87f03921abc00d835907d2309c6358c3d18e2199c5d041899b0621fc0028c3302fe006c1ac8c6717c6123c0dc81b3035206d40db87ab17f2217c022803f03fe002c0048cd9191e0fd41fc81c50b62163429d8373060602fc6258271123621cc0c581890a1a0a5a42fcd8310be00123d5c01b1b060014247886519da19d443f81c90d5e0fa45dd41c9800a193432184b88037001432686430972367c43f86af000a006c6c1807b037206dc44a81c90f56060c4418433008a088c01f81b9036e05fc4418433008a07fc0008009112e27c425d8bb9228a31b45628396912f00146c1807b1a3a34fc61e81e7164e35820c1c00b03051eae3248d83000a123c00b863b0b0a220c21d8c1f07f2) (ReplayFast.packedGroup 6 0x16c0c340f181de105c00d85af036606d400c815106ae06dc00281b9012a05fc0818c4d187e2fbc53b8c2b0216091414a829f0532316461d867915ee07e419081ff15f603c2081c0ef082e006c2d781b3036a006400280bb0206053c00088ea822306e40db84910f4a1b42081c417003616bc0768053029606cc0da801902a20d5c0db8005037202540bf863b0c9a354460780930b92030c12284f5052a0a6433c8d3103f207fc0108025021610cc11a8ca681df02ec64540ed82220062074c019000a05fc0dc81b7022629dc0298c6302161ed205dc1b3036a006402380bb029d016624880590bfd030e0da878503a6016402b89b48177006405d85af0036030c1ab8047082e313c00283e50c7606e40d9864d0112021c27782950e1a2364423865d048a0622061c12f003102ee00c8047014216bc0bf801b0032011c5dc84bb026209da050c7e70031006e00d8d9f0ab60064002817f037206d40db809501420004026804f00a6030c18e8343097602ec075807b0296123c1fd80df08da1e5205dc55b01860d0c25d831d08660064050804f009a014c0db8005037202540da80bb10e621e403d802300b611b460640bb8c76193400c8047009e0d0c27a84bb009a014c002886b036e06e404a83d907ba02ec11c807b036e00140dc80950c9a190c07686d118c212d205dc63b0c9a0064023804f09ea12ec33e804d00a600040db8005037202541f2864303f22d1c38480bb01d203b43688a8f096903b602b805508da159a074cbef18a2083461b40bb80a606d40db891d01762522061c0190142013c0268053000a156c4358001036e06e404a801707b20f741e58237168e0f3419a80ec8143156c00c817f018603ac05080e902060b840db80050372025400c863b036606d432683dd0796014c163860709ea081c0a7814d06de058c1ec83dd046e0f2c1638005168e03ba081c0a1036e00140dc809507b206cc0da83dd079619e40ba810300a60b14129823703aa2d1c1e688a7141226145038055184e01ac03d41038cf2001435a87f281d3156c1ac80e90066040a074c359000a06d40dc817f01d606dc04a855b003206cc1ee83cb059a00cc0b1820901d2053a104c3dd07b208dc0da80190366053c0a6836f179603be32683dd0c060f6411b81b9036606d41e983cd051203ba0b1c1b7000a06e404a801907b206cc0da83d30c9a0f74009886b029e053411c83cd0512180c1b780ef914e282450b89851426084450340a1836e00140dc8095003205fc0d981b507ba19f418e886b0142276407789f9002600441ff814d0f66091c0a58aaf17dd03be1ac867d036e00140dc809507ca0f741e582cb04e102861a1831d0c76193407780a109e903be1a1800510d619f410440c38ab618ec32680c3006603bc0b184f50cf2094c11f820985a21c2410442d18cf206dc00281b9012a0f941ee8271860e1eca11fc05307ba0f2c162823e84a721ac002423f836e00140dc809507b206d41ee823703aa2d1c1e6891d10ee25244a591bf00aa2e620eac005003206cc0da842f029e100c2988a8882c7014c0db8005037202542ad83dd07960d0c16281d50a62081c0b184030855081e33a918e82c700141ec81b9036606d41ee81b7046e2d1c1e6891d10ee25243e3816283ab06cc0da80191512053a077c0330186156c00c81b3036a040c077814c832b194421184108207001432683dd079619e426e86b3100210a41a1844d058a1e4a077c019022606d40dc8033018606dc0d983dd07960b2c08180ef123621cc4908067177d03be1b7800502fe005c1ec81b9079606dc0ea86bb0cd21abc2548801040e03bc0ca887d02320cd20cac357000a06e40db809507ca0f4c1ee819500aa015c2ff896b05120bdc009811911a5081e00c8113037211ac0bf83d903660f4c1ee83cb036e21d44a3893d0f4e180402b849f0aba25f20eac36f07ba0f2c165835703660f4c32681b70ad20a3c2fc820703aa251449a8937128e084602a86f318b1081e32683dd0bf206e40db888d10f2224443d888f0de61afc6e741d587a60f7414783cb059606dc0ca805512ae019c62e4195984e30fc0338244820700140da81b903660f4c1ee81b7088a222c4a1892d12ce0a3c033816312c103a63318675089a10a423a8410818700cc0dc81b30ab60f74592808706b20f2c16380a1063902ee02a807a8143006400283e50c7606cc0da8643247a053c2e384030a6101ee2398c488037367c01980190036044c00281b902fe06dc04a8359177e0284591807b0126042c002817f037206cc0da83d307ba06dc16880bb1aa2329c355801101ba2aa413482f70512235407488a8817700140da81b70a5614dc53d8cb68143006408981ae80f7006408982d106ae01ec1908d6505f6090c18b82691a4101ee079817e803700141f2863b0c9a01ec00d8d8709e231d423984710d2600cc0298c47093607546c982110135006e00d803385c2006200dc005006629dc65b8053036e00140dc8095006629dc0bf801b18f21e546a780a1189206dc00281b9012a30340bf8a770f2a005c049888910f20eec1348d0d0206008a050c1b9036a06dc496888b12c20154624401b800a00cc8dd817f0142042c412832100a605fc1ee83cb08e211cc24784bb01760b140c980c306e62b4400d8c6c832706e40da81b71256)) (q (ReplayFast.packedGroup 6 0x1dc53444cd855607d225ec49d04de1b1a1a2c2fd068a0bfa24fc5c50946129c027854f0a8601a424f84a18c2e2f6224fc155029e0e0c58c41418cda1d641f2801105fa03941c281410bed0d161a2817703ae2cd4017449989523e8a162c087058a023a231c043007a14842314491892a2632183c14f060e054a211c71507661f02209c55b13da0fda0c4c5c5031214d202dc57900b510262dd88ec88073ec42bc90dc87e71c6406f41898ca61714027818880b7016c29a43e38a6a06260c4853287bb0cc457b43d985fa2d9401740f781ee069a1eac2f307a70d1c03343cd87460bea18ec6450b3a0c7427b43cb889a22f4435862f0c26133c0978069094e10321d9c3b309e50f0e2a3853287771b8c60886e687430f242794397890a121c329800108290e3626e86b300aa151c2a180690aea27621bcc4150abe10321b9c59b00d10dbe1d180c2800b00148d743618d321dd21acc2f516e90d0e23284e90ff10d0636b85f88673194c3a84307874e069a181cbf124790b862f682d98a3201a216bc2d905ae424413a8e9a85b3408c73f826f20150b5e13582691d750b460fe8b9d17260bfc165c37f074a019a0dbc6770662198407681b70cb90b262a18068858b145c5be42a987a20f1412e82570d6a0b3214ec6730cbe1c9a14bd06f041a400a142c45100d109de26a806884e315d4034426d96f60692132d09b092e420a0dac0110a9e06d2129c60d0ff1092633e8343182a183403441718002046c06e838d02e1091e0ac82d68033040408385a5003109060cb8100847f19d491f80cb0af218bc3068209182a16ec03442398c22185c29a423586c21fda10fc11b0201085610d821f00cd0846288845b08210826298875b0a69081e4c482fa83ab15340da41d388b20102077c00f01dd07261e7834d0fe106d60da85308007000c32e41b985fe0bec380837f00cd00160028a44836f001457041b5800a27f20d9c00511cd06be0028796835300141544195800a24320c9c0050bdd06260028a38830f0014378417f800a18720b3c00514590596002821482c70014209414b800a1782098c0050d0904be0028554815300140544113800a1622088c0050509040e0028bd681e3001457240ef800a1502076c00516dd03ae0028ad881d3001428740c3800a2b2a05dc0050a1102860028b2c812b0014250402f800a00ba03dc0050c9d01c6002858e80df0014323406b800a0f8a034c00507a9019e002833880b70014328922f0c1a305429886ff0c090156251805500b3000424440558892128c47f841080a7001425486690d821034000844d089611242658685088a0f542f486e30dd60bbc587403380960b22010c4c9053e30c4120871d1339007602381991461006e059876f168900661a4812a802f0014006844f0af210ac2178651032a47f406586a30a22150c4cd4005800a06d40db801b0002478c00c801b008e013402780530c86007432684b518be00140bf81b9036e00cc02a8d4f18f2005c6c38095181a1e54049887904d2343401081ff02c9005e00c801b008e013c31d864d082e13c40198055009a014c000817f002e19240dc81b71b5e16142b6809d032610cc01f879480ab015400c801b009a011c63880050c860074326804f096a19a424783e508de131c2628d5d091a352a02ac0190036011c0028643003a193402784b50cd201340298c5f091e05fc0dc81b3036a06dc238846f0b5e05441ab8243048a09b4134826500b231ac3f28165060207fc02a8bf3012a2aac63a80711349015662f817f0216072402a802080b317ec002817f037206cc0d481b5036e12f4262829d00da01ac1d08893021a042c08785d9052e2fa404a8bdc80670014321801d0c9a006400d804f096a19a4023848f07ca3294631846f098a01bc2468ca080370064170803306ae006a019cc910031006e321801d0c9a00cc25a801b18be123c05085af08e200140bf841707ca353c122824304d234340b281ff00b20d046d791451a5d01666a7863b0c9a13bc5dc8dab053e31e2019c019036606d46468c5f000a007425480331aca20dc6ea4057956a0cf200dc019036606d400d85af029d00760198005017600746138bbf01d22fcc00688ea803b016c05d801d00ae06bc6238c3f17be0064002817f0c7606e40d981b50c9a06dc0898a7709e2312461584c500f616bc0a8846f06ae09141218067110a227c034810f06f214143e5405780b600746238c3f17be02ec00c812d000a05fc31d81b9036606a40da864d036e015c0898a7700a613c46248c2b098a297450f807b116e264c16c83790baa059c03a893f0f720a7408683c280af06bc00ec05b0176006400280170c9218ec0dc81b3036a0f4c1ee80c3009e044c076857f0b5e006c02c828f0512200425d80eb003a297c4cb8057117103ae0028249086606e40db8069003a22240da81b71256015c4ba406982fe03ac20c4059803605fc0a580ef00d2327c02c40c3802e192431d864d00a613c40a580c300d21614077c17f0296044407581b9036a228202dc019036606d420b801b0b5e05441ab80ef01e2317c02d82451ac9016e20b801b0b5e03b4029814b02fe019c036811101d635940d981b50032105c00d85af02a20d5c0db8005037202540bf824304d2016c3ca8aa91a19016e29280170c9218ec0dc81b508de) (q (ReplayFast.packedGroup 6 0xd8c03340cd809604f401984e50bce0334047819d0b95228e39285ca856f0a9c15b802f05962732427c239109d02c601680b0913b0d7444e46198ca619443898c350c3213ca44ec38704b120b60338103009202ac40f422da45608b20e0c2a506ba019a044c6130111048e43e8327110219440e08915042e002c44e882d062a0c3c0d78122905b20b439dc73b05f9076600781d8914308143268a9a887b046c21e44478af6183491743118ca2114c2168517008a010490e8009088d0b262df85b9059214c20b7c3110a9605ba44fc35d009201fc033465580a20f8a0e0c6550381227648a821700ed22662ba88978a9201a244ac5330cce198417e87ab10fd1cfe3338ed480ef0004021803d00ee0b9c39f414186320502449c21b09992246075836303192236437888c911f194c32880670ac20ab40fc83d517092236599922e81b314cc17f82fd02a60364584488b8ab623ba071c325237503760008655062a038c17e8a6301b91b56329865100920aec12d86d50e29222628389f507f1221e101888391060712354c6670d5122160ff82950c91220e55d81e891030cc443e47258ca60134392825c8d53198488e41738d5205ca43fc2fb0eaa0d2c5d2487d8ca20b4243dc047011d21e603582fa904f0f2441346978d5a197c34b4877842a07e243ac29903cd0eb61d682fa83732e740dc8b9305f521ce26489f0907f126c0ac883e90cb0c9c03348619816122c255806890bf132420d485d8e864012429c4e300d108b61168066908f112c2b7842e904f0bc440f41a193ba068430d922e901b0d4c5ca45939416164c21647ff854647fa3fcc743210d1fde3a190d883cb1adc19e81e50eca06323f9c9bb0d411d6e3f9875b1de91fce4618299053e41621f9c3f301c91fa62dc80688b471d4c3ac85a314d50fee39780a2879b0f341b44343879e0d82124c2e107f60d0a0cac5e516d2092208ac00d17f6113c08a81950859045608a88be8fcf125c43247e593ea10722fcc20d03890d0e31b83428b4f0cbc5e8429783760a5a18ec5a70639084e1a38212803b18dc00e458b8016162a2abc6670bf108de1e382368797198c1e541418aae05023f1c36514b51bce2a08ba482cb0e940b245618cf615821a0c51b06810eb61a686f281ef0eb407b47cb801623e2077c31f01dd014e3578052831719a40c547c78cf223d23dec2a515591ee63068a8a8f6b0d74528436f868e0dba3d6c4eb13011eae1c28b4a8a13179c28442e18b420b823d3c67715d51e9633d8ad68f370a9403f4797944219223cac00b13f1084633a82108aff15fc0b347938b3a01a23c4c77b00cd1afe35f826904d6399238dc6130c2a1c6a3c3c26904ea3c022aec6130c2a1c42291c5230ab91d6e3ad8f0e8f0b166c29080688eb70a6c77c4709811213b4384472785ea291a38cc3d1058d1c36262841a8e13136403441a58c220e9c0a481a48e030e9401746f385d647ea378ce4d0e863902301c2ef0c051b462f3860b00d1176e7d68fb1098a3b8a286c5db0a191b2e2ee86c78b8201a21ecc60b0b0a18f42e6425d809a0d9c1c983d904b905ae1988047032e29d40b582ff06ca019c26682ab05e2021a0b5c16b06be0532361c30d0626019a0a2c31905fa1b7c2a8850b01c2051459b46bf9cb609bc77646ab809604c2349c00b00091a1621d84c3083519c618f91608c9f0d9c1a245ab8c6e1acc2d542f986ce0be2326cabb0389192633e81f88c8f1714027848709b6133c2998535060e16642f880688c870c8c8b34211889a0842010c6af09520082320c11b0c1118ee0448789011518be00081d58cda0752310c06307f2055c5fb461d890a122402785ca8c13000401f42bf857e1c6a2d5c4e1165d0d562d5835509fd0a5e30482971c25182610182051c95181e2f986cd07f90e261c487bc8c0b0cc4168457f8c6e19142bf4601894601a22eac5d513fd17fe10281c48bf700043068611011d17e63c7875085a30b4417d401f809e16fc31b863306e2007c24345f78b7e18dc31983e30a6a1abc30989e280ab133c02a45efa35e29ac5e241fd973a07f45c982ca8bdb198c0da41458a5a051407045e38af2178600c85308bbb14d429985d98aea151c03445d5862a13a417d45c995aa05522d9c6530ead16c600986208b4b19443ab44798a6215d429986ff08f216e422480688b23144c29080888b1f16d4424458d8872104c31442118cc610bc21682110cc60652297c42f183210b2042c61b010a1b2a203c66d0a9a103420391fc883310ec20c84730ab616bc29783f68b1315c408f810489cf166c29843838606051c1c187c884ef139c13b458186320bea2b5cb05051d15a617e83df86ae46020ecc541062a159c17e82fb0b660e8c274838307be1944335821313ae076490c81f887e70fcc36f4567862a1a0a2afc60b0b99157628e86e684270cd41098066846f0f2419682368aab132442e4541864e307229fc309005d0fc611183f08a7b012c3204479800247f4207865108f210b229dc5350a5714c49178c150c1a17945b480688a1f0e0c0a285f68a1b1e1c929853e80ff1ac403f45098c1a144403441958c260652282c663001a177c43887df067e16642f68613042201a2278c3e715d113a61d181e103be0d1c061445f8af6136c21543f18cee07e41f2845f001a0fc4020851d000e) (ReplayFast.packedGroup 6 0xbf215bc2b704bd0df60548363113d074e005822b067e0df40e9807915cd23663378317235e0bf42d183a30f561e3c0e6836882cb08642a0831703b60bf40b2890a8bab003c2ea48d588760fda41dc8cb107614ca469c21716021c040fa48cd801a0752410c2f300cd0e361c6831900122082462c5750ade19b42a6857b0aae01a23f4c7e90859230e0a5842a917315e4295c52b019516c62a685b0916f19b42a691bb06561d64305883b8bd21732274c2fb09d20bf211bc3170cde46bc2d182370662084c1c282fc86930bec17e83a3066a0d1c1a4883a830b061401f48b583ae069419e421d80ce087419a47618a5a1d82451c44108863aaa429c4390e191e4e305879286e7182c1b947f982163d523f4c56f02951f46134916a84db09b408047c18cf61652376c45300d104962cf81248a7f480429f45c38d5e2782224c5151605015622484cf00aa170c3764719874a1c641b4478787561c5a099c38502651d8e28a851f049901c6336854d065601c420646ed8ca61042225c45b08190d0e2698852813300442a78099081e113c008844b0a9e15d42bc840f0892108421285dd00d217ac1a145c38002122432b842c8817013c2e2840b090e44d42e144e78b42139a369c5b9078501be581806f02c1150e35984890916134424c401980321844065444b8a86112c37f840c8c8f191c5b043518d5613fc1e7835116791aae2d2878b0ea11a76178851d005602da34aca5303451a2e29e86478cae272230ecf210e3e3c7a2ecc3fd067112168e988ca872f0e5c2b784cf0bb2126429943978aea15bc23e84850cae22fc2ba856f08fa176424c8396890b015424c84848c03180476382692065180613785ab1d01173e228804b093201a435184868187030c1a245c389be191a074c04b0c761e1421640c3a4560d741b180c301d116f62f487508af719b446585e92375155e22485570819157622488c1180e19442abc511117d137687b902904ea3b02255c44d080d129e31d80b714560f244d0447d894e18020c3c6af09561294368818688ab1b74913812682cf1abc02984a900aa059c22284850002108439e44238c16184c2424415878601a202cc40d082a144c02c43a196c2179c29e438d823605120d0c67d0a62065429a41318cea305422a842e81e3013c2e2817e81770fa4359867909ba02ec216922f0af60e3428f80f102621a5432e41318cf21d041d08b2e81e319e41f485948177137407880bb13b219e4359842d086604c43e884848263149446d40bb81e2149446181a1026202ec4ec860b0dd904c609884230ff203c2211c1a101e2149426e86b300a21c844ec41a1826203c426e86790d66013c5e984890b8616f4211852507d2197445190888263137433c86b30d5604c423e8bd3090a013c21689d9034210cc2cd85190ab602ec7d58557117211e423486150e36157414a871d0da61b6c86c8eb71fbe3c4c867817d0a0241743e5901f04d2243c51187630d15155e07886b30cf2137423e89d90176121421685190a4a12e43198a66817713744ec8679085a1acc24284a9017511f6078852509ba19e446f4423916a12a4211434381ca173c06f413181e2149426e86790d66238c078852509ba19e4098863314ce2762098c4dd0cf204c4216859b13b104c61f684dd0cf21acc1f4842d13b2146446280690aba1b4c32e40f189ba19e4098842d08661acc242848f07ea03c2098c1310cf21acc1f4918c85b31a744f7427385fe0dfc17d41318262013c16c89d90c16172c2f485e509ba19e4216847d00a21acc13986670dc61bac39582890686155a139c27305b204c402789d90c16172c31f84dd0cf21acc597886f05160bfa2d5c27504d63a7a139c6b30cf209ca211c4dd0cf21acc1c6851b11a50e3626e86790d661c543e088b7076503c607882d9871a137416c89810c6e137433c86b308450b6616c8532893316fc3f442d98b7e16e446a40f189ba1acc078848513b2182c30e85e5119a014c86440f193b203c426e86790b5610b2078c0f109ba19e435d84ab093248bc2b982d881e3276435580f111b2239425484dd1d5a129445c80e70cf21acc47384790da21c6c2ae833d052a1b4c83f842d0f0e11a43e581912031239e26e859b1301239607888d901ce137433c86b311c7121446fc9d911b7182c53348d989ba19e4359842d13b2166c2ba8479090a16e4211806888f312ac23c48d580d215bc2984479894a01a21c6c4dd0cf21acc21689d90aea14b4170848481e32334078838d1186137433c842d0262276423c80bb082903c626e86790d6603c424285bf0b7210b44ec859b118a108e28f842281e3276426e89810aea03c41708532919b137433c88cd085a27642d5d0c9017719e445a80bb0c2a16aa469cb2f076613cc38a83c91231233686484dd0d66121424489d90c16013c46186ed8cda1bb224cc4991f6d23261918824918f0c8c48748c580d212e430584848f0f3e8c863905511ca14022e7c34f0b9d1afe35f8e5d0f0e3ba216cc42d245e15ec16c48c3800204c222ac45500d122e632f83e9091922de359855d13b122d626e88bc91670eac1d183c9078a293c12b479d864e1e72455c33101d907ee33e8301038a07fc0fd81f9065a0aac36148a9862e2f148d782fd0ef62d3a453c66101da2384193832d00ce1b0c8e582fc914b)))) (q (q (ReplayFast.packedGroup 6 0xcb41938ad5064215d42b7855b0c0a11ac1f5896b04ee13542dd88ed0a662ed429b85f102a20c1c1af8a650c12223c365848d0f9e2c74766496b834210842b7867d05a229ac196832715aa15d43028b6309ea145c4b2896906be161c10a831092d30bf48db8b1b176a18240a64587865a0c9c17b835f0eae08542c3804492cb0c842ad896492cf257433e82d1064206842b7855b0c0a10b4173896595ea05144b0cfc11c9e20947bc479d9f7e3ddc4128e4c8d973e9471588251ec1177636585bb0bb90b9e33e82d1065a0c9c0d08ad50aea15bc302845300d216ec47685330be20544183835f0226000443b82e70f39257633e81a10aea15bc470842d129f11444a748e18cfa0b44196832703422b542ba856f0c0a11ac21088e10a2a256e3308b57043a25661898c4491c313d403488e10b76044c033816d02a114ae2bc867d0a55255e235823e878716ec1e149518be20c1a4a7c86b00d1252e2bc86750a5521ae2dd8b068a3f21ac45e857516c612dc038402d8cf20f9c09f84eb0f5a012415d8c350116096c28f802d184922fe36182fa8707135c45f40d781ae0e0a4a4c4e7134615d431d494788a610aa3f7cf570fde3d8a4a2c3e709190c0e023893c81af48f406b8302915f19d42ba88ae87070c0c2f883829287125c40449418e5e0a4a41ec6c300ce284417d450d892e289450083f882bf057c28647f58bae440a3e6d09b0ff63a72100c7cd040119064e9833f08b219043fa883c927f2e340aa493d87ca45e249ad167216d235621d841d0ab627b446a48e9898a23a2499c4c9083e459c2ad8321020d08c611887ec8403131c10048398e8638f21ccc66908190a6e331840c8533197c278424f892e14e41fc4201853620e414c887510ce459c1338399040230c4127807285330a6403a493188ae01ea497c74320251cc639884f6925b0d5c8b8492b85aa4342494c1e906420bec493c301228518860e383010c4115ce2b9811f04d9249631a826c92431d0c71a491f840a21d248ec20315311d3e13a8b2a8c631d3c318491980920aec590490791fe25ba22dc4c308b523fe07688ff1fa619f47f2889506e63f8c4898fdf08722ca473c48ff912a22847e7489586e63fc23afc55b065516f63af876715790dce4b780ed06e619cc7fc8fe511fe16f47ef455f908a142c8db855f0f5516f644a890c856f01241be82b705f9157e422850b0dbe1e342af445b88e614a420f43738ca2153420391bb0656116c34885bd06e524162a6890c91ff19d47f143a7874e0da246bcb1d0a6e2432386c4330e19226657686188abb15b428343b59872050c26b8b7d06da0ed220ac66d036903b648280ec830315b441240ed830203b42ae8fed0a9a22620c0c0ed12de010e25588c4807f0b4442383e5001a105422780070dba286c01f804305e201e40c048d185562342076c90501d91c0e11187a708b20cfc33087030d490b663d688d705b2200a477c4c311d3107c453c8e908e503b64b780ed1ff5226630288fa81db3f7c07688fe8c530ed4159804918720bc44f5800681db3f7c07688990aba18147f88f851fc615b431448998aba03b43338fe5034215d441d88958a6e2c7473c471d8f1e0da237cc3190aa22252076c96f1fbe03b42ae8fe51132241c2ae8fe50cbe3f841f582d51fee130c20d84330876380411187a716ae0a5438e86f891333f944778fe51fc60fac30282d51f0a3fe4233c4c313e103b67f68fdf0aba03b444c8fe504760f9c5028466913302f435c81fb86ea02f435e81a11132229a076c3e702b63f3c2ae823f07ce1f0405e865f034203b42ad857506420c9c48c8f8303f6247479f8bb5104a37fc1118459067e011428b84f4923b142c42285e916cd07ee1f387c11fae07ec17e8357048609a473b49198d760f9c23389191dce246e14f81911cf1246635d83e708ce07ec17e8357048609a473c48e7904a3d0a457c06908a210ba08ac66d02291fbe135916a8dff09a445746d1982a44ba2aecfd30aba3f3436888e6881f246c20746d192de19b42a68407122646ec1958871086611341ec8e011fc2080c4d5455d8e862462233cff5152e3f6a20ac0990a9e04545fd855d0dfe15d43688414881f00442a791930a620f642b885770b9a18fc35185eb081e1fbc233491b8132153c8c986a30a6215d42e6491991ce3f3c48c891312dd101e2a68407065610343058a6089571134331854d095622f43dc840c92333fb448c8fe30cc615348dd832b10e2182c1ec8e030b9a080c351840d086626aa48cc5051172380c7c289178406451248ac3e50cd22aca04dc3e50135244e2a6832b237615ec2af490d8a6616bc8a748c5918a0caa473cfdf11ce2416292896e91cf239c7e68feb1fca24147ec88f5120f28147f9490587d63f947e889051fde08145028ff30b2a2b7c7fb49059fca3f441f58a051fe60b544828ff706422662482c3eb05fe0d5c16a912d1fed239e473896f07d62a5c47fc8ef1fc923ee29983d90a6123d61f58a9691cf3f9447388f51fa523e614f84c70df523d67e7896f11de0fac47a8fe31fe216547fc84c322c923d645c8f8512463fc2473cfd31fca239c4b788ef940a3fd2473cfcf12de0fac16a8fdb1ff21f4473c47e98ed644c2217c7e9085d239664082fe91c70c040e248df81fe28cc08248db8a8204440ed489f8d86) (q (ReplayFast.packedGroup 6 0x58c17e8ba7046e236c099402f82d2068433e88b906ea158416883210ab611ac0868267021e3f1401786b91f3e046413188ff01323b9442b8f88805f05a433e88b90ac20dd4462846b021a099c0d08429005e043c2c982d115aa0c842ad820f11fe05cc23584b31f8a026479e8fab035639d2133c1a10ade19f445c842908aa0b44535832d0aea0f9c3338a97090a099c41d854900d2114c50d84b70a2e145437480450f1e0852133c1a10cfa0b4456a83270aea15bc45c886b05ce01a450d85170b0e25a2087c10d02d219f42b0846b021e1ae408c826311fe1aac7988ef1080e3c1a131c67d05a20c9c0d085750ade22e443582e700d2286c188851704362382087c37502d219f42b08593005e231421481a105a22b54235820f11fe05cc355810e83571c7c24a8858821f11ac2598edf1e6a3cc4734871f09362162086c1690cfa0dd4462856111720f9c3aa8a97005e04347728fc91f3e37f47e384c7053e3eac7c48443041a1a32086c1690eaa00bc1f3867d152e0dd446284290ac20b4419081a10ab60e7433e82d1064206842ba856f0ab611ac35588ff10d601a427d810d1cb220947c0410d90c6223c0868f4d104a382a086c8951bea201440480f304c6099c249810d021e395c07a81ab11f122562218825041a3dfc263829f0d19223e71388251ebd1d560b4867d06ea23143aa88b90e811d560b4867d0342156c168832106ea10a44628755140a218e71888251ed11d567bd88251ca51d067e28a051f551a36346875d0df518064eb87b500cd15860b4837504ef0f9c33e859505a206842b78a6b064e0cb4446827707a20c4c3a082fd070a168c3aa86530a92180213bcb8700ce223c3a885610a9209da156c067055a21da3e3c7c70bb91be65288066895b12b420644298aa21b7c2b784288d971ad412e44298df2160418c8988881f14c44318428803315e429880cb14aa103c00b801882d305a41ba846b12261b2c82e4845862e07320b4c8450cae09743658ef702d2401c430d051087e3a5a0b4c16920b921163658375118a4172413d0071c2e3e440138f548d030d9c2e9804d0b6229cc06c830f17161f8a2d8c367116105a633c801311d6123c0b4907686eb1a040b285b084e319d445485490a8a14ec1ba82708b631a0436585b120b91b2e2868e9683a70f9c00581d3000d1a06340802e8d570684168855b1361180613b8710846f086411b45738c661b2a2afc6350ae5104637c855e880f19f43e743478cda101a10ec347043901be03784108b4f1944355457b8476180200cc5790031159e2a6857a86a70b9441341c986a6072229fc5670b4d064e31981928a431ac415b44a38a7e0bf202cc4a300b1070615881c0824719ac09140b18a4202c20dcc67d03711f06357886084931684124431d8c6a0c72129c60b04a50b6633e82d88e0719dc38147618bca1d822e1c4a90b851cfe1f587c08e4b0fac00346a18d761cfa0cac67d0329195635b86548aff14b42bf45f18df2211202ac4a300a900863348020878721ac29d80438ade22ba016c6b5005900be0178043078641ca27ac25d0cae231212ed25104ba0eac1c943c38cfa0b4419081a115aa1814235855b215e083c2f88894841f0fac1b3804d0e4a033c0a68ab30a5a083c46540438cea1a8401784f5008611ac11f83c311670d9c02688b1a4a222cc53943c38bda19d4331850508d608fc7c58e0d1e9e0f0c195474590220532350c02f09ea19d41f5905d20a2056c2abca0520e913d623581fb0a3e13d20a8c67505a206842ba86bd047e0134365815089eb19d423583eb09ea22542ab8f131e0e056c304ca051e61155e0d0855b0cea0b44190890f08d608fc1f58f9f1f56056c5028fc482a301a4228815089eb19d416881a10aea11ac11f8151034215d435e894e82a3286c0a884f4850b19e42ca402f805e0a1483943c38ab615bc56485dd0a6e155a142c46b005e0a1444a867507d60f0c16a9075140a010c82e43c388d608fc7c8907711623bda142c28509760f0c29a84d58b5e11ca1e1c02f050a11ac11f83eb0ab615bc2ba84210d420b5413b84d50b760f0c365853311da000429b845514ca061430446a1805e0a14210857508d608fc33a823b09ea2d8c25b85170a2a0fac33081790d421a9435c877b0e8a08bc470c8e105fe0bec1b286c291c32b5408989688e8b0f2417583350dd21d1c17d46098c12281458e8e92850b0a142ba856f10d601a422888fc850b19d42988535085216842e085bb05091b2e2dd89510a6518267c68e0f15923d4201fcef1121e3e22017c03f08d6225433e86050342156c1688321005e17c67e0890f1e59123624286a303261ba2242c8f705120b8c43b41938bd2064c299402f83f619f4168832d064e06842ba8605047611ac1f5802f084213d45b184b70a2a2d9c299866102f2240435286b90e8a087447b86e8805f11ac33e82d1065a0c9c0d085750ade08ec1f5842d08a201a4351866102f22c1c2a486b90bd21d6419c848506c207e401786e8873b37c44128ede81333f1c4878f34807f00fc81c88e10131054628a832d064e256a04cc67d05a20cb419381a115aa15d42b78605085a114403485bb0a6617c40a8835706be08741ce81f8807f19f41688321034215bc2ad860512ba259c246803f0bba144404c8960891b0684210867d05a2) (ReplayFast.packedGroup 6 0x175c89444b7937a12da14cc6af053112de19180bb096d11460a881fb10c2068435e8575062201a424c8b068623133c2288a1a83f707ec0a884f9097e19542d7834506c60d5c35b825d0176158418886b704ba158418d8ff10b0f17fc426830104c20bec53c833507ae0b322b0cf9106363f4a27cc4f906b607ec0a880bb20ee3a5c27dc269115913e60a881fb017642bc85c886720a110063648bb3080113d62e2804f07c512fe0a886b704ba03444fc41fb82a20edc33e860503f60f9c25f86af151d12fe7cf840f90d23f121dbc67d05a20c9c1a281c1012907ee33e86ab023202ec7fc891b1fb50546017903102a200bc78e4151805e05440fd83b7081e0f9c16a8679097e1ad40bc44bfa13a12564349100881f419445090fa876f07ec01781510cf222e41f383b705aa431420786cb092a3ecc4de909e892b418c4349048881f19e401788ff11723ecc2079066876f07ec01783b702a1103e463855b081d0ede33c88b91f66419c49190fc85c321a487f41fb82a207ec13b4151805e40c40178f1d02a215e445c8657034200bc11f82e104ba419c87e891f213d0b860a885790a6214dc01790c5041210ac21983f682a300bc81883b7005e440c1708151076e00bc24a85d71166427224ac02f02a241941dbc151005e0edc78e4151805e3c74170802f220a06842ba867d05a2204401784bf02a2427c14f802f02a2125484f44bf8cfa0684107909f053e12560c88ec485c300bc47f82e1205a3bac8178f87092a190c7ff44958cfa1aaa170c8ff005e0b8424a8f1b11fe3ec48819065123a0a8c4338e3d1016188c87d4495805e3c7417083b7805e44147d9864320cd0b860178f1d005e19f40d0855b05a20c844878fb281a3000406888b884db19f41db80a081a305fc2df857904da14c42cf80d10932005426789468233062420585c503420464299857508ee0b8450d43b78fae0252138c2ff14e621bc3c341d98baa099c09181d882d3048c3e5413782fa04da098c2fb169e0bf201dce2f104a3d9a017c03b005e078c1338131000a0c5c005827105f904c609881691dc90b9e0f181de82d304c4173802f00760edc0b48485802607520b4c66b03c6039c00291af062e002c19082fd06ae0e8c19a922b14220d2c0ed875704c20a04367853709e2078c0f5824302d21d6a1dbc02f03c600ec0738375a35e0c5c33782fd07460cd41e78373970e2842173c02f03c600ec07381df87ce19e454081de84c72364065413184c600ec01781e304ce001418b800b05fa04c4138c0cb034a178a098d1af062e0bf41d18321000a004c005866f03c60cd41e7922b14220d2c0ed8b870eae0a0417386cf0a6e02f42b4813104e224d2173cfab05ce435426382a30bae459c4059087064249447ee42e78646459c1ad8501228a421414a81ff018b1ac40624271864612da133c5d5062a27fc007865300b60bec1d18335079e487427c800f062a09743f842638cf222e41f3803b150200bc0f181df84e246bc18b866f0b462e2417e40c585022a1c06241ab83be28fc0f0410f8cf2043c46241699dfe06b46f741319f3606b46fb403b80763bc401d813102d23b8c2bc80cb0b5e0cac7888a251ccd05a601d826302623cac0b48f33005e11ac07384290c723c140d589131e2214347334131807604c4772857901960cac2d78f13144a39a2098c263007604c4017426388d605a428f867500760f9c133815b04c63c4a133c02f1e6a175c7834263807618220b4c03b1de219e40b488c5007600bc45c83e70b2a098c7978a051e21098e0988ee482d300ec1f386790b2a043c3048f1282630c8c54d8f2c821f19d4098403b807600bc0878168840343342868ece82d341140b484848357078c340416987ce19e42ca88c502d2099c100891f035505a633c88b902d2098c100d01d140a40f20b4cfa9140a3f0a01dc10f005e05a401d820106ea032c2d78ad12085080610080cb0b5e0b9c48f8ad121710b9e5689120840313ec7cf891f1f8100ee087846b007613d4489403b821e05a401782e70cae09745b9820100763e2406585af203e2894743403b885211ac18885790196178c8bf8101041216bc1978355085612fc01d803706e608148678a251da10dce2de83b686233f044338fc685cf0f9c45c8a9704023f047e38fc5098e1ffa100c2e7062105a601783e70cf2165445c88c506e619e445c846b02d21d02087c02f08d619d41008495021e15841ad90ba8ac319d41f38a970a2b43645029126892b0f9c33a81790b2a1ad4098835b04cf421c50290b2840311ac0178675092a043c13382012086175c80a4201805e11ac11f84fb1f3e08047e344fb86460d6c25bd1672171125633a83e702f21ad409883e70cea11ac11f859506e700bc3a0832312fe422450290b484cf11ac11f8661031e0dd433a83e7152e11ac11f87410cc2063c235823f0cea0c8c249826706e5103e104840e8927078c2e9836724a20c0453983ab22e6292a242d129080f219c89143759f120c46191916720850b9e191916715364482133c8c70ab6459c104840f21ad05a6191816884c711ac0b4832105f60c040e28205224506ae88d8a05219905a633c86cb11fe243c2ad853a826312ac42387c6821f147c462410d8c7a18d42b78130805f0dd40b4867d03420b442b7832d064e29ac01783170bde))) (q (ReplayFast.packedGroup 6 0x21c1e480b681c32b341b680e106160cd41e483ab016e021a212c40320b9102e8288403860e00bc1f0c6750a76010c31f819305a20cb41c1835086bf011c2dd835f02da054a1c1c6610a920c4c3ac43518cea0b44193821d00ce0aac3244307860e401c18382070cfa0b4419081a10ab610a47a68e0b104a3e22183c429060e0d441c1820707850f7e5c385a28787209c8394383878606842b7867d05a2081c1c18965041a30f473a43c3840e19f416883210342156c2148383104a10fc735439d8226227a1c1c0991bd90d4682e8fab040e19f416881a108520c842ad88628233252401740e9805e1c1c26f867d034204645ad863f01d10c1e7cf82071c4e414433e81a108520b442ad88f31ebd081e01783e7040e098c33a826711e20d4480a901f1d0e0f0c1834351805e0cfc25d88f106a210fc1cb435184ce422475489fb213d098e103826306a209141c1839d1d0e0f0e35d85d70a1a40b44218944873b39ec286900c87070e0c21f86a1128a0e5e2eb8ed887070914754850d213d0916122802e86a3081c844901f219e204c75b4263840e0d441c1839704c6032c286903084c700bc134839d093a28141fc85370a6214cc2b785750786012c26f85c504c612621e1c84d21f90e76134884d22390e5e80a90b504ea2134857438386a2081c844901f04d2213486743519d6e3b5450280cb1d89081e01782070cea099c2ef833f02a2135c0c983510cbe020c74b905d20ce41448038371963a09a429b88bb038d020e22c833f0bbe19d401782d104461e9c4d483e101050d4601788f10cea0f9c183c6b902f1081e0178307040e091602586af0489081e183835120ce0c1c1a8837120ba41448038b1d04d214dc0e385310602199c2b7820686e30c1c74b8351805e19f40d082d10d122e445ae81510aea0cb431f848c860f0d4418380cb20cd0d46183855720b90c1e017867d03420b445c88151065a18fc0c986c30a9221fa173c02f009224f426f86b716c214f41d085bf06e212e4131c0ad0c75032e13180ca848b00bc26f837104890b26017810d0cea0e0c2ee84aa84cf00bc086867509be272447e85750b9d0916244853d094a16fc122426390d600bc07885c50816054421791c30a65032e0658657005e012c26f853d091216fc31d851d048b12642b7842b08ae129a0d6d04d1c1a06b482340cb805e012c26f85d11392194c2ba80e90b721524065848682d30f0c0174163a20e448c76d87e71cb1054629d85750ade00bc376842e819717cc4654099987a22140c8408380fa011201fd09d1c4a42b43f38ea6805f00fc017808301960262041c08302c600bc01f800506ea0004357829911b20f8a041c083007e19f40d082d102a2156c19081d902d23e144738e02810700fc09680830133252c1314083805e020c05d8f35007e02641338083005e02ec12283450caa0d5c2d7831b1ce645c479c4245810600bc05d8fc7005e02ec0418099225241dc4de90b88133020c01780bb0cfa0684168855b06420262041c02f007e020c35b865505ce04b446c40d19dbe45c4734408381063b9401f8245010600bc16480d1060e175c77b43079de63c1477f8ae31bdd020e01f824504ce00bc04183450caa0d5c2d7831b034d0b9e33284f0834f3cf48b88e74810700fc122802f0106034614c83748107091404182c901a2175c7c840d19f3637dc0688f8a810700bc05d8245010600fc13381a7059204940be82e7053e175c49b87f91c2d0b9e828864321750b26349803e848b00fc33e81a105a2156c19081d902d209141ce8ee4848b00fc017867d076e1aac7cf829f09fa091213bc42b0b7e24c2065c5c50195058e0178bd9005e013c078840b0b8a15bc2ba83070bea01a426785190859054608c802e827720348d5402f805e3c7409d8675005e058c0a8803f0276059433a83e701ce2ac41ba416391723eca0a8c02f02a20d6c84f4151805e00fc09d816520cd04ee0a88163082e00bc09d8403007e3ec429a88b90cae097446c413b84ee039c09d82e7007d09de073813b007e09dc422803f03c60dd213bc02f0276058c0fdc7f52139058e01f802f02a2058c7d980cb062e174c46c4163805e00fc09d832321fa10c4002800b1c7d054609d803f005e427c18b8568827700bc09d827720cd04ee0179067007e19f4069c2d1065a1504300813b02c61ae411b88da81a3082c54c403f807e034c01f80d1007e043e33688c50a9a0cac2b3856f0aea109403484ad06a1034e02a8397059214d2068c10f0a3d00fe01f8ef1007e054405d80d107ce034c78386b7068a12fc1b181fb141a3cb20fdc1e30b0d034e05d85d71e6903460a8803f1dee3c4c33e81a105a218142ad856f0aea0c8477280d10a6614dc0698f2d05320c44381806911da0e72069c1ad160e37c40348453099e286a068c0e71dee19f40d082d10ab615bc19083270932133c50d8453235a05141ce403f807e07ec822403f807e05440fd81a701a21714027865502aa0f7c80a40d183f6054401f80bb2086069c3218f890af2032c25f80d1020214c439290150b3e120c2b484990856114c06941a796e6294c25085c50196069a01fc1fb200e05440fd867d03420b4430281190ab60c8401f8fce83f705441f381fb0cea114435b817888a305440fd86751172114425b835b1f3d12de05d84b72176) (q (ReplayFast.packedGroup 6 0x38f481786610a92249c3ac403b817e00e41f38027007600fc1f390130bae281482082d5207900fe1f380bf004e00e401d80cb005e19d429d80430c7e064c35183e702f21984583854906721d642d7830108e6071c50291430976098472888fd0d321ba201dd087203a175c434892b21a900e6065803f004e19d429d855b04ce02fc01d906501a600e201dc0cb007e02fc01386750a76156c01d80e10a1a3a52070c02f07c2009a01dd05b0076034e19082d0819700bc0138267017e020c47880cb03f6009c01786750a76010c19f84bb09aa2c1a065ce9520ca143482d403f804e00bc33a853b008615d4086803f06e213ac07082d1065a04ec0b78350807f009c01786750a76010c47685af04ce076405f833f08b2020c25d8349060211cc84e902f10523b0a01cce3d1f6220947b84027805e10a40a8802700921c9400a8027019600e4119402782a2032c21480bf005e009c0028317235e000417e8321074600e4175833510d60d2c01f81df178a15140a5801d05ce156c3ce84311c4a175c72a403fa0b641c48328e150fce3a52013c0bf0852032c0a88163004e06b4069803f01d204620d6c3e7210e407471790cd0bae203c86a828521a1058e0a880cb085202fc33e81a105a2156c1908163007700ec7d44027a0b641c48028f531f1e009c70a4151819602fc0178693035a0124107815120f206e41008ec3205e43ec42682750f861ac487f4201805e0124502850d1d9e3a1476986b10f8506e680e8eb5219a08143e18bcd0d6243420d6c69304c50466761881321f503a605f88a10401034e817850d1d0902fe01780bf01d2078c0698245041e06b405f80d301d2078c11940d381d2078c01780bf01a619d40d6853a81a702fc01780d3008e21ac1f38119235e03a40f1831705fa0e8c19a834b178a15140a5801d05ce156c0ef83d7058e21ec0bd832122f603d44b084311bf903a601780bf01d209141078113046606b60d68042822715d401783e717b619f415981b902260ed454f837a81d300bc05f80e90cea14ec02183c382ca06b21afc15916a106b62a488a881d300bc05f80d3138a002c0898317235e0bf462283a306ae084c19a81db069609845e28537048606b2069c0bf02320bac07480bf007300bc33e803901a50bae18b8375235e19bc17e85a307461c72173c5310a6a00bc18b854505fa052c03487650b2210aa119c317039a0dd2103c8d90a6905a62a0832d0c01044e33e854105a22064089832d0df1046634980bf805e0f9c1038245041e156c08c867502b608cc0b482e7017e40c471f89171f6502fe02483e701b640c47d991011d8a3dcc19182750ff603cc05f81c685cf0f9c33a815b04e328142868ed482d308cc1038245041e0464017804302d218fc2ba82e705d609c483342eb8106419a173c24511fe00bc1f3867502b6012417382710aad0b9e1f380db0106401c74b8f550587450483a423384660b0c80f8fab228a080c71842c3840e09141078119058605a633a8168858708cc1038245041e00bc08c80430c7e15d482e82718cea00bc02482b3037230e454f8b7d010d08ce1f38207048a083c08c867502b60cfc25d90c521a61f7475b420f805e012439285350a6214ec2f2865704ba08242e6842b04722a8c1294119840e0914138802f00920b0c0f1820f05d608cc08c83c3048a00bc016835f08020b9c6fe8fc10406110c553875d0f610bae10382450586078c10788ff04e20bac1e1d0310a1a3a1a175c24505d60d7e87e89231f650bae01783e70092036c2ba824505ce3cf47e08e75040a125c0ac8bcd1f8a05cc54b85210cce109c915883b0c76269c2a48b6a85cf4514102850d1da1046621081188587081c13882e7058610a41e142e7805e01240a885b1200e0914833802f005a01242ba856f20e641dc74b82e70ca2109c31d80ad00d2064c2a488ca85cf125c1f38a970e9e41d2122c02f0092137c35b8b03067a09141a2825d0b7e213c31d8bab0a3a0b9c515420f86ce0974539865714a6083a138d01f04e23eac8a28205219d09c6065820704e20bac29a85310a76094c52a83078cae0972175c271040e4174161c02f07ce19f415981b9187218a43d9836d05d6292a138c2710517068482e4271840e41740a8c02f07ce19f40dc8c390c520544196821506be0db2103c02f07ce0c1c0f1828b0cea14ec021827107920a2c01786750a76010c2ad830703c6081c07083cd05863e2419188251e990f361f9802f0cea14ec021863f0326450c180816907060f3417e43c9860e081c80a8e27040645147cf428b840e00bc21483c90f5a02ec0ba843309ce11a42ba863f0812100c1454409840e00bc1e481750ab610a41838e311ed223247d54403802a27121e4c207060e0f2420182c31f120c8c21890388807081c18381e308520f2420081250466100c10184090816042c464876712a9102e7e086391f8d10267bc86391efd100e103830707920fce2eb8e568793081c1838e27215e2b8c7cf42c38bae381a145c5cd0c9614ca138c4eb0f5a05a431f819302f22c1c2a4838306721a64138828b06d20b0c38b43718c7e00bc204854b11da129c2f5800107e50c1e20183070816109401786750a76010c133863f03261984803906706e23a5a070c63f005e10242a588ed0bd60fcc00080e104e60bfc427871906d2) (ReplayFast.packedGroup 6 0x3ce02d90428107042c07989f51485017e2e0874480b7017c02d80830275035602483eb000e0d9c2e98197028e053406a85bb1635020e80f890d0a6e056c1fc405fa062020c09d805f0caa17142d7834506ae05440ec4083810640c20cfc3c703c9020e0cf8082834b19542df85b90166044c29040838276017c1a283570caa16bc2e2804900b60fac0a881c9203a020c06d81a4839319541a287651f12401c2b6841f0976140414a8baa834b2354704415180be04ec1a283570caa16bc2e280fb02a1067e0cf90310276017c32a80c3068a17142d781a506ae07240eccfcf1de20c6c7c441c9949a29d40e0419f80be0764818406b8566097492885d31496195c196806b1871016e02d819f039204ea0cfd0310276081c02f40e1910206d419882ff24a2067c4e78a7501fe15c4466812a80b70384818805f0276082c20b80bf0bda016c32a83450b5e0d5c0a8420b80be04ec0ec89052061081e35b80d3040e082a0e4c4c308d6229c0e4420f8b8a0f8a105c4170cda15348dd832b0da60b6c2df85850b3a169a103c66d0a9a46ec19586d300b216fc2b8806883cb0f5c19488be83b31adc0288a9103b20acc0f28a7907262bcc40f84d305da02dc54e80668403088433b86b700a20ccc07581f883f7144c02241df814a0cf20ecca9105660cc453c88791499074e35b8051078a0f441668af283931f1420f84c31dd5017e02f904281f7160436f80fb0289017e02f9014823f139c2a2811f0ae21de42d641ad8a8a189a0adc4971d0d017e02f80e191de04ea02fd03100be04ec0ad81ad009e171429a80e11de106b67e78ef10aaa3e22070c85b06ae172417f405f82b604ec070804b039206b42fb83eb0096036c02f41d18a662c4c29a405f80963e247e78e871e9a41140ac89f1097618ec048805d00be09bc2478a7d207d06b60d6815b1f12382c21d841d0ada41120e4c417003f171429985350b321614309801e82ff24ec29a415b82b640c2044c3eb0111056e0bf8ef102b6068619881a105fd05fe0e4813b02b6012c30283310d0605fc17f858911260c3436185b906860b2c5298baa81ab0bf406a814c839306b40e48e050876010c09d41c9827603840e8815b0c0a0cc40788b73139e29d407f8571039204aa0e8c3eb0096001c06b801502b60726198868305fe09cc185853f06d106e62ad87c4835b038480f40d787d61714044c0d70a6500a607f8107023e00a4044857c82eb1abc8e3416f800217ec34a808e81c3038482141198a3a142412840e181c204640ba816f201d05d649780e181c223340ba41a186ae216a070c1750232241470281ad0342153c2f6853101c240a20d0c1a11f0e3d1c817856d104a20cc1908185205106b62eb8ffe8343181433b90290ebe20ca0cec57f0b0a185c0a741858cee0b420bac17508b640d20b5c16b0662065c5018a75143105d608c903082df24148064073812601ca0b1c46f0fc2106a092c66d0c8a11743bc87f28233050409d811902c619dc1f88a590802181482290430d5e0a3409290151d0e3d347058f89207e27c408583b904de1bdc4b14163a08640540adc5d7200d05467a68fcf22e23a1a041cf4b01063f320a5c4c90ee1046608c813ba08a1d0c81a4119a072233419580e11c15034e254862f0da6034a08ac5af2375044e3338545061a1df43ab410f88f2150a086c4a9088a132c2e5863d0c7e18b41bc40bf817e409a080ca0122e102fe05f80e98e86411205fd039017e401a069c071100102fe06980bf206903862ad883281a740d44668e0b041611040e89044819717148dd405b8b8a14cc29a8599009e151c24f805a818f19fc32e40bf8b1a407a059c6af00960d0c23c8488810745c4742405b8686121a021c413083900fe00082108077065c16240398d120b6201bc0171fd900be006844f167e154c0c2851d01660f5c17889110f75009e33c8114803307243f64017805e009c2bc8531002e137c3238043049210aa00bc0270af214c401783e7002e00ec00b8027117219d42bc8531003214d200bc0271172195c2bc85350a62179429b81a1007200bc0ba805b002e00fc107820914aa10ac0ce868722fe0404349832f006e023416382e90776440476287fb2189010e0138579005e137c34582770c8d00e6013857908d614d4298823f0072010c00cc01904a62952021c039004e15e4298802f07ce00ea01cc039004e15e429a85310bca11ac11f803f040e23fa01fc0270af200bc1f3923d0482047c01888c28073009c45c86570af214c429b853508d608fc01c81e3005e05d402d812d0032082452a820f08560674129843322fe040410f8693065e042401b8687011a1c6416382fd05d20c041dd83f7018e3d143f78f648077065c02388cf0bc500e60138039007615e429a85af144a3a5a01cc03912ae009a01cc0270af200e4195905d004e15e433e86fd169900ee29580268073009c2bc80170515009e01382c9021e009e1f380270cea14ec01c815b0076044c1ba403b807e00ec017803900920054392403f807600bc01c804907ce009c33a815b04ce02fc0e980830b6223fc01f90c3205e3dc4761881b21fd00fe013803907ce19d40ad80bf0a2900ee0138675005e14ec021863f032617c201cc027005e19d429d80430786032c01780270cea14ec021863f0326099c05f80390076))))) (q (q (q (ReplayFast.packedGroup 6 0x1b043a6868312710c763a1831c84f3025400683e5007e493c13c8907050b097c2c7823284f302540a1c3e5001a09e204ac25f007e0a1404a801112ee0dc433d83e50cda1974455874305c213140a1424da16e116c84e4095850a1d0c04a8f36847b08f43c084bb0866093218ec235077625da17cc5650f8a08d2142c03f082e0a14086874304020e7c72c83491066448a142c03f050a0be43a1831d1e6d0f0e54b9126863b0de48834285807e0c7414243498aca0d221bac7c50a0e10741ba8e3a863b00fc20b80a10e86396476d912304c6449a188c7431cb10436028839f021900fe01f82999e4e097e3a18f36807f00fc871803f048109662ca90e684030cc43b9410d856a1ad412f8363037e1a7c1c9867b021a0a4c57687bd0e1e0f0201fc03f0402096486490a70cf61f3c008911084b3080401f83e70cf61654110c9770f9e1d0c8934201807e19ec15a86b513e61dcc0ff832d111a1c4c1ea835d04b209840e1415186620544100403f807e094a050c6b700a22a44086879b06ce227a01fc03f0142445405090a7053e064476540a18e86025611a8977053e064476d403f807e014e3fb90c8807f00fc02980a10129062e3ee8ec8814319f448a4095a22a43d488884c70fba3b2a029c03f0cfa1d0c48a9129220e449c26387dd1db500fe029803f21920a6401f809512ee1d0c0c590d4812b19f4042809501420a5425d8fdf10163eac19881518442059a01fc3110cfa198c01f88bd089a0f2c0a8852f063a1fca029c0532192014c3fb416783820bfa029c1670cfa014c1db83c3222a0f1642b91108787059c33e80530e8608d41ddc857224d0ede1db8976876b0c9c0e0418b90ae434204cc18b0ec602621d6d09721de215c878438b8c123c721c2c5951e190de626284730a52141a199c0510665083e02786af041d06260c4835086eb110487c43718cda0d421b7cf2d05aa3cc21a9c65f0dce1a5c398435187d219ec8f741b58ca606d219cc50706710d2620b8fbf1bf6176c51b433f899228da19cc7c522050cce35a82b513e61dcc0df836f04bd0be635b8a5880e70a5425d807285e70fa48e442eb802e3922029c3e70d5e014c3a5818a804b024c012405b80b63d22173c67705b70fac0bc42d980b640920a6c1970299035e06b801e858f19b42a691bb065611ec465840d170e0e2c2cd83cf09fe16ca159c47b08961262152c33111c9096e84c85f91c39026e34189c3149902662e186030315004633d809a80070acc001801100720262008c2b32069000e01c82b3002204ec001825b100607fc16390a684b7438c88a90f509863b2c0a089fb2191004615980031396002400890e321920a9412d42b3827600e41658976854b0cc42c04099a14e0264765413d827a272a12dcfbd1c92445c0c6c43b0139050e11e896c80d71d0c76d401d8c1a0072001c00300730124159806b0072050c32b8677031a096c5798363103e0bb4033832715f20eb40fa4143807201ac02482b3028630e43bb832d06a6019c1ae82fd070e095a01cc04905660cc4526814317da195c1a68890800725dc0018039054a4454152810b00b50a964bb82a505971d0c21f8eda8593026476d42a5800600e4014c05b2085000e00190e30482000e4bb8003005240d487a82a5100607fc163cc3d1d950a9688a9117098627c40bacfbd06620bfc1ab898f1d9500a64bb82a5058219ec585832d02ea1e9c5c8887700521b0c44f866d070a168a0bacb0b06620c843a189391cb205d47c042a5800603a41198743046a26bc4b6833105fe0d5c4c78eda851715b44f8886d01e90a16119826788b608d2119c743220d05d62b288248007094c4e5813d0466000c0ba8028800705d4001804b04ce1abc086c6690219099e3a1817512ee272c09e80f30496449c891880f1cb105d60ba90e3048205d64e5813d02ea08ce11980f282eb272c09e80f30cee0fa40ba826684ef15ec2d590a084cf1d0c893886912ed000e0018253a1c609063a190ec8007272c09e80f3000608ce4bb810b887e3b2a001c241000600a4357804b060612a440082330976322410f40038482000c08590c904933b2c88687d92221042e120800300531d0c89190d90f063e02001c9cb027a0904124828d060603cc014858304a6000c32b823312ee15ec31e85530b4e1edc085910b221e391c7648263841a2f32085c56d12be3dd40858e488007090400142539f6e3ed47cc880f1bf1092612083030052000c4b685650e8626e44198e58800719b402589cb05a2000c1968327073a0f4415581f905e2022c27184d308ee04bc1bc840d0c7a1dd42ec40298096272c1988197005205aa120c677048a0b441968240848b19dc4684241864e0e7211ac743225104f633d813c843f19b411a413d80961394160821f0279086e5af82890436011211fc89300cd02b63228461015a1b7402242358aa61032119c04b0466138c1a1847d132908ce025801d08fa122210fc08b0d3a07e2108c66b02221b9a105c0f10c0a007a02dc6ef00b604ec0f2c017204d06ce33682da810b076433e80950d6e2a445f580a1054a06cc04282f9046a21920ecc3670ff9072602984cb025d00c62d480310255065633e833107ba480c51a41678cfa1e5c1798b5c82b7012435b84df0a7a2d8439080a50856094c1ff89ca82a3059c222819500a5) (ReplayFast.packedGroup 6 0x14d42d78151036a42dc7ec84c9101623548b282951c4a1e9c85641b5868a0d5c18d8ff70992106c21c843b1fde06fc7004151804206542ad85350b5e14c408a81511fb2421c2a78ea7048e3d720a8c05f00420d141ab8150832b008402f8115032a06d432a83450d6e16bc1ab831b1fee132417391651fdd065602f8115032a06d63e290b6832b00841a283570caa16bc02f81518636081c7ee411580be15b42838114816b494405a8848822b04540a8805f004206540da84f50d6e1abc85a41b58ada06d432a83450b5e0d5c18d88731ff106561f680e7002e007c0ca41bf8f4e0ed44ea41958ada06540dac7c52171065632a83450d6e16bc1ab831b05ce3fc43ec8e7882cf0c1c48a4115822a059c0a8c15100bd059e02f80210ada059c3e290d682cf034c4399124822b017c08a815190e6441208ac0e70042045400b84f5009e171435b8533175a121c24f9088822b017c010856d02a23adc08a8fde82a305441038fda82a315b408a87c51db1045640e8abb121d017e010805f022a0544502867b002e0fac12c41518042017c00b81510042017c08a886908d6005c0b388ff007e42520b3c12d08d6005c85f9095073e244a08ac02100be005c86f81150cf6005c1f581ee82a342fc00890e6822b0ccc0504085866229d40b3809a80bf017c0428021021b005c067c50d1d7902d62d7853515aa033a02fc05f0042005c05a815106620bfc1ab9095131e3af205ac021002e42fc010805f002e03847d7405f810a008402f801721d2005c5688115217d017e0738021002e02d402f90eb01420a7c00b80f583223af202fc04d06ce494412e85d30ae603d402f815281eb005c58d81b5217d02d60108017010a11ac05a8b7311fe05f4200801721d6131c53687670ed203d2042c021002e021486f8017021a03c43028fae821b005c086819502a20cc417f827306d20e9451d81ff187a3af20cac10d0141058e21f8ebc82a3005c7d7410d802e02647d740858042005c86f80850142005c0758269115a43aa075c0171d79028600b9094810b19541a286b704ba16bc1ab831b002e3f8a010c0a11e4e028488b810d0142021401080eb02a243d2075c10d0ada141c0754151867e214c886410d8142438c07580a10cfa008440484971d9503ae050808521e9028612f80a106f203aa050c74301420b2487640eb8e86021488340a18e8642ec3a18241004219f41f38085220e1ce41e140858042028404280eb0d6619ec1f481790cf60fa42ca824881d703ac04280a1017619ec1f488690b2a4382075c08512ee19ec02882b5037e09840758aa103ed03ae15a80510d3e2a4433d832700ce22641a84085810a028479340858142008404280eb1f7a0cc488a82d10cee2e0488640998d6e193c04c40eb8142021407590e3014208ec0ca8fbc81d70284042897721c605447de40858142021488b8873222902160508085222a438c08683c4810b021435b8976810b03ac042825d21190216042897681d7438c7f6826d214d028605080eb004208040b183e90cf6027c2ca840e813f0cc43d2809f117d058e0b18350840303ac10682011f3e22041a84201840224e2106c0a101d60084359867b07d221041998179215d07be434825882c721a442086a881d7058c12f409986620d14341809901d60d340fa416382c608d20bac6b704ba25ba0b1c0a10992008417c87c50836158c21c833f224503ae0ec833100a22a4404c80eb03e9054619883dd0cfa076417f88df101a07020a1cdfd02a2393a050c0a1048219f43e78743224e043635789e881430edc120403f856a1ad41c94021804200fc864409591463aba01fc7f7004300fc04a80a11e4e050c008810d00420c740ba89768043050c086800d0e7a10cc0b180212229058e42f90a282873c9c0a1867b02c607bc302896c83170cb419382ad07a20e720b1c371028704340a183f1001a16dc77e8f2104d63c8c30e8163054a3b820b1cf25082e039c2b68583051a2bc20a1c10d001a062c1d684c50286088444081628287050c88990a510ae443a0c5c10d001a2ddc106818b04420cc413b88e512ed08867cc8fb710ae3ee2106cfe91faa215c7f3414390e615b428390f0821b3c9c1f2800d249e050c131820c8143028400880951e4e028433d810d07ca19b432e88ab12d9043601f8095014204341108977049a21a4887424d8aba43d2110c3710141043620b810d1e4e0804106c96d03df09e487a40a1812a00fc05082211e4e25dc88a81ef09f63b220f7c31d082e02d419f829f09923ef472490f5221a0cc43f4820d05a22bfc0f78a92844302547938095014200fc11091150042429a110c095014244541e289768317062c85188732149062e2aa91148143025401f818b1e4e1ac412e841701420c7413340a18cd21ac417980a08317025401f82211e4e09340c581d912d9062e87a84c513e2062c887424d849a0c7419fc1b712d90c7613c90f110e643ca13cc4c513e2445a126c24d04cf3ef4131c3310d060bfc04d809986620262126c3750ada444c885833f1c8d088604a86b714b244347658e4904c6444204cc1c1069e237a04ac09501320044126867b044109363b989f3056a1ad4196821506ba227417e4099812a00fc13c825f01321d0c126826722060a7c11ec1911d85026612f800d07e20c742548099047a)) (q (ReplayFast.packedGroup 6 0x2b3c48440dd8cde037413f89db170e03e201ec1dd160a1efc01e40dd87d6003c2858195244a037207cc551063e1d6206ec0f90a16065406e828718590376007831f03560652003c31507d2003c0b88007023603740f0417187d2036c0278170835319bc2ea41958aa219c20c9ce1d213242745718f96831f06a438b415b802e056a0c5c217046d046632281188313005c0e8417d8f220e0a0aec0170719055600b8bac8293162c01041438c7e064a08ac003200100460dd80108007000c010405f80be3bc2070c66d031d017e02f813a8133253405f405981a60fac336854d2376197402c86d30b4e1e4c195408589c20cf202fc05f01e6005c16c405f8042005c813805f0ce623a481886b305b5017e00b80be8043017c0088017004200fe07982d8804300fc0aa8020807f06fc010c02100223bc2010c011004240d401f801103c900fe008901f002200fc079867b0c0a3e2201fc01101e6017c042803f013204543598333202603847e541158292403201fc0f3007e4052042c085013208ec07990310d663f3c82280e18cf627c441a84bb06420bfc13983a9057e0da204cc08501e619ec23580ed02fa0b4419087d320890216079867b010a062c1684085810a131420c89f11c11021607981892061017e0089035004303a4008c02100be004404280e101323c4c78e8a050e7e3cc2070c02100be004404280991e26045404dcf1d1e6a235c7344099802e082a042c099010a017c0108b731dca0cc453a82ff04e6050c52681ff187a39a204cc02100be02145b980991dca0cc44e78a7501fe0bfc139857102862934783841106c6085409540999dca026478340858042004402f809b010a03840ae867b07d621a41c2858d06dd057678e88ef1e690386010801700be004478480171e2a143472f40858042026c008805f010a0fac7838f1d01c23c4c2c6815d0a1a398a070c38b1e25026e02f80110042005c04d86af1e320b9c05acf130b1a3cb204dc09b00be038204dc02100be00440428f070d6e0b9c04d8f110b1a3caa04dc9f111363c4c4118f2c802300840ca867b0c0a004404d81890369026e01081950cf6181405a809a832b017c01080b5022a3c744828f34816b008402f80b501a603864348f30816b02d402f8f0700be00840708ee4816b017c0108017016a00440ca81c11df63c142338f028383008406980e702ce026a0cac021016a034c02f8f1c816b039c01080b508d606d405a80e708d6026c01041158042017c04240b580be3c7401088cd00be008404280b514b21adc78340b5840e1afc6f788071dfd021600b8f1880bf02d401080850cf618140ca81c10042021408a80b500be1cfc0c481d905c221a4868850d1da507662ae8494838300840428115037f062433d8605002206d600b886b23760cac2e081a78b0a068632284e7096a087a08ac0b50042021408a867b0c0a065639f840e832318dc25c41558cf618141b8809b802e026a08ac021016a021402f81150ada1cfc4349126822b1cfc08a88691fe9045611d81b4816b021433d8605016a00fc7cf8085016a00fc010818900be04542ad856d0a6a0c9484e411580be141c04280b5007e00840c4909e816b0084042867b0c0a02d408a8f9f029319ec3028017056a1ad40a483d90a62082452a860f0729052600b85350e36074208ac0b5010a19ec30283331f3d02d6042805f004202d448381150ab615b42988535041216bc52a860f072a212484e4115822a141c84f41158cf60ad43bb890f083e0c8425d82ff04e607dc1e08363104102d6042805f00420d4419980b50ab615b429885351fb216bc318831a816b021419981b51fb5021602f8021010a02d4302814901e2156c0f740b5816a0084042811500be05540df8fc682ab005c2e2804f03a208e40aa835710b63f1a05ac085016a07640c890b882930cc417f85350292273a0c8c05f0992021405a81d9036e06448449165215d064602f808500421a0c18081d9036e04540c888cd120a096a05ac11500be008404281911f3e02d47d9419189ea03c435b86051f3d050e1d281c106d1026e8dd83d906550216042823b022a026c7e38331032a1a0a04dc1a1053e064473a408580422dcc08a809b1f8e0cc4139808505fd026e010805f022a2dcc0a181a7037d021604291a9013506fe3e2855b0a6a16bc4248fb2834f06e44e7414380422dcc08a820d0ab6273c0a182011f39050e08a805f00422dcc106855b139e13240d3841b087210ec7cf83451f8206fc0a141a7822a00845b9820d0ab6273c29a85af0a623e7c1a283571f0a3eac2a781a6841b017c08a87c52172080604c8fc682a3143476c411582a2045402f80210402156c2b685350b5e08344249102841b0a7c568823c8403017c0a881ef8f8a141c8824151822a039c02f8021002e05441f6801f03de15b489485551ff507be11d87c51ff206d6487832105f6065617f827306020da40e283a503fe28ea0a8c11501ce008400b8151009e171429981d1175a121c11c849f02aa0d5c42d90d682a3045402f8021032a156c2b681b50aaa054486a41b586563f720cac7c521ae05460698869224904560108151022a017c19c855b0a6a16bc8838ad12251054608a80e70042005c0a884f5009e171435b8533175a14dc243848f093e0fe48434151822a017c01081950ab6) (q (ReplayFast.packedGroup 6 0xbc49481e5840a080c72741c9889a0724443850503c3005c1888e48839f049471341c9803e04e43d6805e8277073c00f813b039222840e741c98ce607243a19122839f19ec83c8743039107363a18e148393072400f813b0ce62284886410b821625da066c2bb019a0daa0e4c67b20d903362728033019a21520e0c48b16a612220dac597091506763a1907880ab01540e441938f86433a0b1c3bd12821c52092c071024a005c0c941538e86097c2038234804f01c40928027033a054c0b185050e86204c8914163802e069a013c071024a009c00b8163002e09a47654163a2d644520a9c01700a5009e0a98017004e014a0a9c153002e0bac10186ff10ea39820a9c0170f5a054c22790c882a7054c00b86ff034d054e00b843f1bd104e600f8028824b01c400f8017027501c608582530216058c038810b003e0fac73f81390a1a4082072c58101ca051436f80091599042e038812502a6042a097c3e9221a04bc88a4153887e069c21f858d072e0fa40978ed0824b007c08583e903c6049407940e5a36e0c642f885510a16143c072410b821608cc085815300e212540da843f1d7d06d62c683eb1d8a1f4488282d521f906a64818f74821701c40a982cb021609c428683eb11de163476c82d51da1054e0388153003e04ec00f80f307d60b542c6903882a7054c00f80710352007c5029030835340ac2868e82834f01ac765407180e2007c02f835b087e39a20cdc27305fe041c501819b06d105e61ab883680e301c40c98178833b1d0c72c86ff1db5064e165810a82f301c40a9c0c7003e03a2063c01f206901c603880c68257012c05985b90f81031e0a980c707d604ac45090ce82570b54094c86921a504963598098818f007c80f4089864604a41454071a3761534336808900e2016406986570d660b1c09282b280e308ec0c9832b2376182c317866d0a9a23340a083eb03c601c406385cd068e0f6431e817d0d461e842f4819f0ea204ac34883610fd605e41b480670d720bfc374836d05c6023a063c60b0c5e19b42a68141003e078c43580c70c8a139c2b8859d0342044c277821f0ea21b5c1c883370fc608bc5be82e514e6300404640c78c1601a42c28119089501c619591bb0c1619b42a683eb122619fc06385671196197436680710732139c3c282510b09064e0a088cd065646ec305855b0cda15341f5819d05aa064c2e6834707b218f40be85e9033e1d443ac812b06c20c043f584f300ce0abc38b91430976107c71b419d865646ec30585af0c5e19b42a6814103c6244c465801d03260e443c7858502261f8c2738a7309e6019c10f83570eca123c0da898f097611b476240898282007c195855b07d604e401f808905aa064c1a38433083a409a0c9c32b2376182c435801d034d022600f81e3017d007618180470112065c00e85bb0bc214b42b880690e12136408c859105ba023c20683b30ca2194c38841538bae435a09cc01f03c602fc01f812f8cc206fa017c0550fbe2304227824b025e00ba042c5bf010904d61f4813e824f2cd41e9401f862e007c093813502720a040ed8c4105fa08a44524139824e007c09a83170cde46bc17e836306ba019c508877b02662f12093c01f062e073417e835d01fb0c5c17e91af0cde168c09983fd0c7a17ba027c6330c221f24027406d80da04e2062c645024d013e1b3804d02a5007e0e0801e80770c24113401f803e25da009c0130009007e062801f062e174a00fc0c503b2005c0d48485003e121402780c5002e06a407e803b20f6422c74d8f59092e00148d78693062e0c8470d82fd08620d9484781811f2a067c08881cf03b50606412855b0bfa11c201dc0c5062e0bf41b28005000221ac34981d9002e15a40c0819f03ee044403381db05ca00ec2eb8f1683030c5c06282fd06ca0d5c0a7c1d9235e084c26081da81fb1a4c06281d9170e10140278017090a03f483d908b140a424207ec04f002e121406281a901fa053c18b85691e31053e04481970ec2178207ec0c503b206a458a81e301fa00148d7831700021f8c0f040fd818a07645c391af0cde0c5c2d1404f890a03140ec80170352060400fc5c5009e14cc58a814f003e171429a80fd235d06060e081812112427c85c88d71d5106060d480c503b2070443587c9000a00043f1831705fa46bc190866f0d26005c0f285a3170e07dc0cf834b0226064c5e2819d0a6a16bc1008181086228946f241819eb642b471081811f35080684390811f262b8c70c41f78d5a19bc03381110e56076c10882e509622de40f7c63716621c5a0f2c31705fa0d943378693235e00140ec801707d60b543398b871422101403381cf0a8a1cbc0ed86a52432119431b851318410606191818083c3087419a87af07ae0a3a0ecc30f1889073e0e78225188a019a09ac27b044a076a08bc0171edd03160628117235e19bc18b81cd0f6a0f7a062c1170cca46bc18b832105fa1ed40f481eb06c607fc14a81db018a09ec3c48134812b02546f341d18d6a277a064c1590a6214d429b85af01921e7c8b84117a35e0c5c19082fd07460da41c08ad3022d07068d7866f062e0c8417e81e906ae07fc4a98242837f1acc4ef41b5855e0d6404641ab8cae26dc35240c78d72031a0caca5306ca17049244171801608ac2b58182825f117c09740f980020ee424d87dd052a) (ReplayFast.packedGroup 6 0x55c02e400780c2001c7c84061833a0782020c3f5104610cc21d90731c2e030480381830456002c130806101220102060c0c1087e4142060c3ed07f20fd421d8e170a6e208c83983e901823bdc0e38f5501c619840e88531037241da060c6b700a20fb429b83e901b63d54071866105b614cc07881a5068a41d43d591cd06c609d45ea80c110590866833849707da0fe428680e2838f41e43a180e520d903061fc8063038e055c29b80c1087a3d520f0d06d002e418483c856d0e0a1a4c70b40c580160312085c525021506ae32981aa817702ec0f0402f8cda00ba0a6c0470299085600f906681df46dc2c080ef01ca000a109c06500bd05260a4823082e308ec21f9007041a10cc21d84391c2e41cc0c1817104c222b483b417184561994339829d0d4a1cbc0b8420d8f520fdc3f2906c8417418400b8202840f0074101c19d20d907563a3835509fe260c4928130839b1a4c0e641bf8d6e1892052c6b709be029429e41a18d6e06463128e4882cf2cec281410f8276469207cc13b0cfd038e836853920b9029658180a50bce0642065c00b1395020e1c3837f055101b6520858480b3419c092908a803b18bc336854d082a005c00e806d00b223340ea91bb0a6212142d7855b0c1600841ec858510d61914273859d034210343ab87510e7e0c041c486cd09de1f8c52c86c30556073c34e84cd0642032c071883301063de2071ce57229e38fa041c41500da016446681d5003a12142a6866d0a6246ec30580170b0a16743ab830100420f6431784e7081a0e243f186c30c8a21ac0d0873f09de0aac0e7869d099a0c8406587510d9a29642ad883301063f02065c0171ede3ebc0418e3680b3016406586d300da0074317866d0a9a46ec298848508f616fc2408021081a1e1431d406d803a18bc49e8485021e06dc455805912250076036862f0a9a105400b83e520c23d5407c893d237614c42428e170ab615c474b9007106641cc0b3906701c6241477b9077003a0b541618fd282cf19b42a682b300b103e603684151eaa005c8308f91119a385c07c906701a6032c10390751fa63a5c828835f0f3e20da07cc06d119a385c00b90610a9a0f940b391bb0a623a5c2d7855b106611cc8a79073098a41dc1cf82d51dee414407c907482cf01b400b90611f2219b42a691fd0866027483c406d803e005c036902702ce049484a88cd041638dc1808203003e07148134167802e01b402c86b700e3049484a406d80e206fc03688cd1c7d01b60b3807103c6153443889051cae0e7c03641bf8cda153402c853308f60cac445840c80e306fc10182130a9a14c4299855b083a10cc14d848f00e211ec02c40718a9a14cc2d7801700e20834238909e8427080c092832b0ab620cc10690ae837f153433685330b5e007c1f281390a62156c419841d207210cc0df829b237240c20b3c8cd003e19b42a6801700e214c4299860b1196084c2c2819f174a1d5c1808313170e034c48981670429084e2a685310cda139c2ce840d0eae0c041898b870c0e084c12e82159c4e42bc2fc901484230cec38b41f7a0a210fc80341998b82066492441af8cc207420b4c541065a06bc5a0806682bb1504198868311a60bfa068c3170432242c39d87ae816b026c14c40b1a35e062c19688da813705a446683eb016a19840fb81d10162005c789809b1e3102c60fb86550b5e0d141ab80b502d2057435b852501a202c20b4c16904223bda109c0d3068d084600b81f7003e017c78c8df104062354789820d840e238c105c5d3116d02d600b80b503ee082c78c4169804207dc0b491ae816b005c05a8f188417081c336832b0c5e153420a88cb12260e4492883670e5107de10081f71ded0806010816503da19bc8d783170de60cb417e8ba70eae0da43c7813283ef049478341eda35e0c5c6228165065a03f40c588da831f0cc48d740c589d2150406288dd042e293438084a2818b150410b818f11ba0c54062418f842e27420bbc13d0041056e2b6883282a70e9417282cc8243005c86f407f80a205dc03f88a4823b16842ac410f82d60082082c4bb13ca082207fc3c7065204740828b1101fd01ee1f582d4808b01441f185bf068a0d74061810f0c8a13442a1807b0a3a146c022815b08aa04840a9415b86ba04740a9ca49031d043e028801b87c6006c24c80b38186139c2cf804481633c9c27a8ee6810b193c0ad408180920e8426f853d0c9e1c842e5842b0c2202c41df40338092020406682bb00661394042816f0116140c05480b3021d025e004825d056e0f3c04b40b386521622054c0a906fa0a0c0818176815329e405481d6812f0c2c0a9407d839a384200cc00907ae048400c402b8006008402583e30b7216fc059859f09ce13d4392813d07d211d404b865110fa2a7c0f6802b00fa07e20f6c08703da011204bc65d0cee07dc3938097008907de5b686e7071e086a062c799052203143b741118cd6150408888dc83cf0b542c6904c807300e401041cf808e022a0a9c1210fe101b60e78e16804f005c0e48139004e07dc03681531e4d01b60a0801f03c2072409c801707ce0804006924f120e01b4102910d22420a8487e406d9532079c88291151efe3b642da87a302b201b2100c1c90272005c0f28a99046a4452013c3ed004d07de85790b910ce3c1a0f0c66d005e078409c81c90cda)))) (q (q (ReplayFast.packedGroup 6 0xe400f8017007e00e400f8017204e00e400f805f05761b2c1b5805500c21c5c02b861e80c30dac1b186b500920aec57989190072007c177829300ce22fc36a86d91421015e38b861516610156017846b020900ce0048620805f00bc02886b7003a015401c801f003600cc0354055828a03ec2cf8072805f00bc01c801f03c6005c1f5805501e61ad404c405581ca3dcc00e8039005e0fac86291070b1a43f433081d11d8a441402a8fb30c86026c024808880ab007401c802f218a235471f858d21fa039400f819f00ae241c0ac80c9102a156c88087c500a9015e08f8367009a174c92880d510d60364189832f0b8224fc361806901ee0ae202ac521013500be00b90df01ca1adc12e80171fc6005c7b780170165009609288e9213d006e01c801f0d6e006c02f8025007d006e017801b034a00c602a802f003602a41e783d7078e00e401880510d6e0fa40f1866704ba2a5c18688bf107a015c33f834b0f1a16940da8559023a0d040494057879e0f5c093922880ab00bc069806080631adc012c0170102272a00dc03903c6074c01780510d6e015c018834506c6006c03f81c1004a199c13e86e110790096018801b0072078c01783e9152e03e402886b700ae01fc0e0806f0c6a061c2478667004a0d1402a8a790dca0a540a9808506420bec3a380a5020e0cdc21980af0b5e0cf425d83f508363e8428090bc815f00c453c8295010a0c8400d80570d6e0144017807f00de02940e08635030e041c1a2835712de0a6418d896c814b186c45a408583d600e203fc63f094a06d200dc02f07d22a5c01c81e300a2007c00e85f70cfe01ac02886b70036015c01c81e303a600bc35b84a5014a2c0c1a980ff010a01fa052c645094a2c0c06184550a2e07ea02ac055094a112202ac0510d6e00e40f181c105be1b6c3998a7903ae0d8c1664031805e014401c8055003e00c4035c01513f100c600b8299002e00e402b802f014a29e40f181d706c60b3417486b70cce1b943c6804506ae0f5c05e86e700a2015405789f9006201ac31a85cb067a12ec14a896f101622847e0406b802e11e426d833d0b5e0a644b7806b007100c646f855f0062117c23c40af8d6e02f41b180170072007c0f182f7066a27e40ea80150eae157c2ac40a5805e014401c801700ae078c0e986b704fa021403f83c70cce20f43c6825503690216017827d0072078c90182cc80af00e40f181d3005e014435b8beb06ce0e4c13e83b1127d00be01c801f00ae0214017805e810b193c04280a4805f015c057802f0072078c35b80bd052e220c01c402f8d6e015c00b802f017a02bc02280bb1db2435c4b991248177014435b80390f864422057c057015e005c0ba408584960212057c12d0072011402b8017017602940578f131e623c9c4b98e68815f015c02280390176005c02886b710ce02f40c98ed1221a25cc88e40a5802e029202bc05704a6011402b80af016719541a285af06ae45c475e40af80ae193c7f140938efe0cda037c4f703bd01ae18d9171114239ba02bc06f0caa16e41a2835d00722e1c02b805106c61adc12e801f01e601ac7ef8ff90b1a06fc7f880931c0501ae03786550b7216bc1a2835d00722e1c02b805106c60d5c022801f01e645c475b858d037e02cc76c8ded1da201ac3308645107a02bc078809b22ce1dac3e240b380a200e400f80f3008a015c1a2835700de19542d791711d6e06fc2c685b906ba2e1c1b186b704ba37ac7678ed7012701ac3308645107a02bc15c80f102121152037c057008a01bc3a187f7034e14e43fd912680df1adc12e8039003e03cc4b781a700a6206c888406b8caa16e401c801f0972126458181670165015e0228057003a444403586b7003a00e400f80f300a209d40c8866d0d6e007412e824b001a01bc247913f12dd01ae00e81a680af01ac35b825d008a0d141ab87431ff645c42d7852900ad01160d48045003a3dfc7b48f73002e3dbc46b8e6a808b030402286b7012619542e285b901be3de47bf8df50cc20d141b1835d01c6067c08f8e6b00ce126439b80af01e2026c08b84a504fa1b9a08bc0171ede3dec24e83f90a6e06e429840e3868a0d741b180391e7a190c76f81a5105a2e1c1eb883c81bf005c7b680df1efa195406085b90b8a00e43308df31e820d141b1835d01c60f5c0cf883d1e760ff43ea81a51db9038e1a2835d06c617142dc803900ce038c79d811f093202bc078810981362dcc49940f180a20a9c1a1808a81c73d0401c80e70faa20b476e40df808a3dda060c01d002e3dbc46a8f6880b7045c0d440458072007c02d8205008a07a2049c01d1ed1011601c801f00b6081432640398072001400080070072275c2a087b500ce0ac41b184af0396095a01cc039000d00ce35b8045006604d2039c01707c618ac36f40618cd20092020c5450eae167429840258c9e014435b8055095211140da863f0bca1e340e08bd5056d001e103905d0406001c011c0e51eaa086474b40078416081c82e8007038e3d540dd8e97008207dc24781610c9e0d142d7892d1fa5001e80380071dee272c005800f1c2e3d5421d820c800f001c83a8e97093a0102003ce970082001c2478f5502e241443ca82811606385c0398a78800f010424e90750cd6003c0038e1708760fdc29b89cb1dee024c012802303fe04240ee80df04c2) (q (ReplayFast.packedGroup 6 0xdb40d68113066a0eac55a800080b32434008403f805e42bc01f802f1d520bfc1ab82fb060200bc0728fdb1ebe04048b1403f80b20bfc1b2827305f601ec042820f007e08b4008886b117e1ccc035843309ce1184363817e80d721ac10783ed0cbe004435283370cae1d243a3808b0dc614cc24784b11112046404d4059841e00bc84f403f83c60164008802f007e37943428ea4807f004401788d7092e2bf4711401180d60042011c021005e005c34183310046066c0d6819f06260bfc1d3806c8023015401f801d002211ac03f8683002e23ec29b801700223af458e90be807f0c4c180805500fe004423580170162001401f86f5011a00bc100830d00e602c4333801d002e02245268a3b0cae23ec03385490e9a1bac3728735096102360178201061a01cc058801723b62d7c1448089149a28ec17788fb00ae1d345b6808d0f720552044c02103f22e4c039407f810201fc043c3d7064e22fa03fc01108d6011e4ac81ed004202240238081002e019c039807f05fa023c43d808702aa0bb405585c1058a008440181f90ca2195c29184ee811f08e43b2818880ff07b4010808f048a022402382f701b206642dd8093100607e4328865700fe073c17682f50dce00745b5407f802e28bc277807f0a222c7c298409383da008404782f703320ebc0448081005e005c0f891db07aa0bc40e7809314fe13ba049c01700fe1444298874d0dd1023e044804705fe224c26682f1058a073c3b2815481130204341833102d6065c5378273047d02061b291e08023004410781208023048400b802f212a004400b80b1204d004600b80110096034c2fb812b010206b47d740818d5e004402583e30376034c4e58017005e039c0778015005605bc14a80f480030004047407f8c6e1c2a039c2ab057a019a01ac5bf0255008e11c85770bc10016002801d013e008c82e801d004600bc0929088804b00bc0504023805e008c84f8023005e14347544023800a027c0928022800b009401a80e5024a00140398006800b21ac0ec87c9062e0bf41ab800500021f8c0a7403580fe00bc80a8081004a02140178035002e022484a4091805e4142044c02f0b1a42bc330807b0ce60244180808b038a07fc04486a70e1a026a048cc4505f60dcc098408980f61984435878b01161d4405183fb0a8a1cb4044408b802e1de43a485310a6617042c2408980d206543614085803a00bc844408180e601fe06e801f006a009400e802f03da411c7c58f4f235e1a4c1908e891c1a125c0c04035805e427c01a812520cd00d601a80738cf600841608777161600941f5923d003a0394196839d1722005201ac02503da0852012c035004a01cc03cc18b100501ce012801f000d015600b9060806b00bc1008035004a005c00f9060806b009400f802f006a08048334035805e0804012801f11d23bda012c035004201cc01281251dee23a4833402580e600d4010801d005e0fac04d8025208e079c02a4025805e0092039c02f002e425401a802100e304940034055805e419c502904e806b0074017805500f600d4038807321120494434905680e73ff4092900880b300bc00b906700b2049446a8e1c80e3015403d80710a6e00d4017807320ce04943e6407380e62814017850d1d4501ce092855680e3005c47d4061802e0f640aa40578472068a01ac05500f61984072801d002e2c2c401824505820cb447d82230d86227c099884f0ea61a6c00a872500ae02340aa80350411015e03c81ef016d01560728907003a00bc00b817300aa1cfc33d8803051a12cc0ff805700c201c416b8f6b1d72436c0ac849d136501c6038858d09ba070a038c01720421634814406f8b1a42a2030c0170a1a2814766858d1d75015e01780572182405c1cd907c80af015c804901b1e8a20fc73e405780ae420c5e68e9880af1f3c61e8eb080ab0074017806f00c201c402b80551ff901c600e802f024a01c48049081210e248c7c94071805e16342868ea080df00bc00b805900d6005c829850d1d1901ae017801700e101860179067024a41f42c6909880af14342c68e9080ab411c21f8e8a805f0fac01c805500ae0184040809b0092007403586b5035e00bc3e18fa4805f020404d806b06d60d8c15d80490d6a2bcc1f581af12321b2c01c802f08d6007c0cf8ba50a42019c40b8b8705de021c04586190472136410487510ae2225a035c02f003a0184037806a80c301ac017806111d2026a030c07f0072015403085d3060207140ff830711ea0c4c18680730172015c017801f01aa040c5da8a4b0922205c0d8407f810201fc04d408180d623a4017407f80c201ac46a805701aa37f2030c06b005e11ac474809b020a01fc15d806104220dea03fc06b005e23bc0a8407380d616341f580e5008a06bc7bc406b805e005c00e80cf217d0176339837712821c4a02bc03901ce0154017846b003e005c02b80e5008a220c039890711f614dc2a2806b0192458c0ac8585060206f402e82390c260bec17e809106420d5c0f58137052a023404d407380aa00e4073849280d7015c035801d005e005c75588ef1d6501be47790d680af01ac00e805507d6015c0d790ce80d7039c017846b00d601bc365810511d2026c02482bb06d6213c047406f807200bc286806b11de23a404d804901123b5a035c10d005d015e450803880ab) (ReplayFast.packedGroup 6 0x38447198e39000200940178a271c8900be00080790005009600080030002004c71484971bd1004600080390016412c7478693087e0452005c0010006048c005803b042e00440ae8b0d0f3201cc0b481f4802f00040928977002e003c0008049004a014c49e8022804b0004871801d0002007c0d38497104644340178025222900be000802b8276246435a836b05760e040b1805d09da2922012c001034e125c51340238002392200ec00121e9005e3a181e3001e0c4400b80490039005e49e801701b6008a00bc93d002e008e88390d900023e0412781a6802f078c00b801d821600ca00bd1070002196c32c801f04ba025c0d3912710a203b2007c00f002e008c092802506220004092804b07d2036c00e40258002012c1f490a5002a391a011c001004a41ac0118e46804b00940658310804b00040124017802e1d0c0008e490002272c00580258006080a011c3050005005e000812512ee00043a1804b07d2005c06d8e48803b005c4bb401581b6005a007c00100560054007802f00460004015802f024a0074000804b002a003c0158025017e00bc3a181a0805f00041888e468057000400a800f004a02fc02583e901b6005c017802b20d60494852402b802a003c01280bf0496012c1f480db0056005c01780330872042c3d48f528067417c0929092805f0004017812512ed00be0008743209610fc747402b8002014a00bc001002d00960658001003e01f2011c7431c21003e000804b0006272c1ed800b001e38cc6f48e29087202c43ed8e42801f0004001800b001e24843a18df30f0638ba010c18f1bf500763a18e1e802b005400086f10002012c1f480db215e005e066801a802b000409280170002000c00a89ca802f41c43a19068802b002c3784011800220bc0014005800207b4001400180020014017801d002100160128001824a001c0008015013604f40024015805e019410040018046000417f82fb002a19dc0fe4015800e00bc00b801d024a0046008908900563aa2000c001003a00bc00a8125002e4224754802b216900560038023000200bc0198021003a0b9c077803d0029005e01a8023030a005a01ac0170066008401a803d8046088c3d383f1065a0c9c1228067036e0004017866105ce03bc361817d176a02b402086b900ee17dc0344035802e008c0198021000200bc00e82e701de005635c8015139500ce0b28022802f00bc00b9095024a0152011c01d0046005c8758023002e42fc01980230002005c07590e521ce09bc24e8b2a806700bc00b9095004700740198023006a03cc0008128806b00d401e818f0002008c019803f002e43640218095013a39b2021c179138d00fe86890cb1c5a056c7d3403d8a820004017800b042e1c8c0ae8123007a0c545da4035800e0494019c0850047163476883ed0002008c0158033006a0084079803f0086143487b404380560fb4000802f087e0994411403f8002005c06b8ff4806b00ac01180011fea07b4019c0330056000483a403380560004017812500dd00ae24e8c850056008c29985af144a00bc7ed802f0b8a427a015c49d04de018c25e87db08fe212c4189263093a2bf421a8439121209bc1dc82d3014e22b45bf86c4804700ac24e83f9004600ac24e852507ea12741378437097a44fc0af8062805700ac0388022805700cc286802a8067008c000858d087e4474068803e8057008c000858d087e43dc068902a8047008c000802f216a001c24e802b215e06dc502804315fa427c2198e2701ca0804173822313aa091405681aa805700bc00087d92169008e00f802f202a004424e802f04ea2bf4713913f00663d7a008c001005e42d2000c06b0e7e004405880f3004610fc0358011008e00d4036802b09861a1476d8ded13e200044558e74805700ac7624047803a3adc011806b0e7e0044058843f01e500d60358081010e00ac023806a80032afc072806b05ce00ac01782010e7e007400b805900f602245da806111f60cb40f981f10a8a015c00084628057039403580b1005e0804333801d0d5e083c4e5804b07c6016400a8035005606b4020816f062601ca036c06b0e7e004405880f3004610fc035873f1db101ae038802280c301841044059878e0f3c1b48b64807f05dc079402380461cfc01f8090804700fc003802300d60164010406b80da199c035406d841e0074017806c80d7008c00e802f00d601fc044832d00ae022c036d0b900da427a045c059005e0fac357802b0cba07cc5d5408980b200bc00b82fb04e60bfc44982d10512023c1b483a50cae28543a688fb00562eaa03fc02300d60074198807b0b12012c2fb812a80b319ac02c407b805e057419886050d0609cc449819b051215dc50a874d02860b3a035c65f010a00fc008802f07d6001c85c86770cba3aa435788d7213d008e01f802f20a202c4077802300d601ec0178f9e80f700bc7138011003a00bc0c6908880d70074017908700d63892011c02102d6008a035c8d50021016608880c5042e0af451d403f807e0044017801d0b1a422201fc02f007e42bc190802f00f6007407290b900da427c02c85370a8a01aa036c011005e3aa446b908880d700bc357820f1d5242247af8fdb22ce0fe4064809b091e108c0954059805e01ec85c83210022078c29885330ab6182c8b3809b00b2427c107812b1396))) (q (ReplayFast.packedGroup 4 0x400b81a68013002c00480190072007c0f1801d116600da00cc0011eea00e40f189d30092013400c8319026100260058039003e00ac017803101fe016c0048641023605241e8868e80630004005804d13a606a2017c02b007202e400e80370d960c1c1b3804d0072078c2e98083127e013c9288ad50da100ae00083e70072012401680db008a007401b8367060e051c5c7814d088e05b42e3401d8002007401581a71106125c0de913e805700040e281a7040a250c33a910c8037005420b80050002006c87a8f2700023b2c24b882a803700e400f8743050a241c365910708b644a200ac02300a20fa406d801b00021bbc35b80510072007c00a805f0f8604bc000801500560a6200ac05107d20052015c74300a21adc01c801f04261f0c1f4802b035e448a015c0010072007c109805107d2036c01840238622008a012c0010072007c015805e8043004c01c8021003e00940744021804200964438038804300040638038802f28942938b1c802700044bb4011862e0bf4058818b01a2076c1c080fc801f00040a0801b027606ca005c2410002438a002c001000a000c00b8202800b004400b81cd002200140058920800b00440078005001620e2002c0110016009400980051c01004e0098e2f07de0082012c7430023000400b800f0022) (q (ReplayFast.packedGroup 3 0x14000811500062172002c125000200240098005007207240028013001600e409c800d00720794441400d80720f9c006813f004d002e00980e1000b004c01c801f0016001400a83e5001e19b400b80190036241c00e80011e4d0076000801d09920a8c3ea91670f8a01d437d83210ab605ec3b681071f75007600091148037000401c83e50cda005c9288321016a459c88a401984be002c1bc800b220a052c88340058026001400a83e5001619b401c801f002e221c07940178002043a00ac0010013014c00980210072007c0f18009002a002c0798025017d005601c801f00be00b40144009802a008c00d80090466) (ReplayFast.packedGroup 0 0x5000e00240008002801306ec00480110002002400f82028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39458 : (runProg 6 (evenMask 217) (s39458,get4 s39458 0) p39458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h61 h67 h70 h73 h89 h122 h123 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39458 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7494,(R u65 Z20 65)⟩,⟨Z991,Z5189,Z991,Z991⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨(R u48 Z2407 48),(R Z6791 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z341,Z4741,Z7646,Z341⟩,⟨Z1128,Z5312,Z1128,Z1128⟩,⟨Z1911,Z6152,Z1911,Z1911⟩,⟨Z2628,(R Z6952 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4863,(R (R Z7811 u61 61) u125 125),(R (R Z560 u67 67) u73 73)⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6352,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,Z7113,Z2822,Z2822⟩⟩,⟨⟨Z737,Z5055,Z737,Z737⟩,⟨(R u96 Z1547 96),Z5751,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2238 u123 123),(R Z6564 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3103 u123 123),(R (R (R Z7292 u61 61) u123 123) u125 125),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3759,Z7531,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1024,Z5217,Z1024,Z1024⟩,⟨Z1796,(R Z6024 u123 123),Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z6823,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z372,Z4762,Z7668,Z372⟩,⟨Z1165,Z5374,Z1165,Z1165⟩,⟨Z1950,Z6198,Z1950,Z1950⟩,⟨Z2675,(R Z6976 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z605,Z4907,(R (R Z7839 u61 61) u125 125),Z605⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R (R Z6398 u61 61) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,Z7153,Z2864,Z2864⟩⟩,⟨⟨Z772,Z5072,Z772,Z772⟩,⟨(R u32 Z1582 32),Z5794,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),(R (R Z6600 u61 61) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3261 u125 125),Z7353,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3864,(R Z7562 u123 123),(R Z190 u67 67)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5255,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1828,(R Z6056 u70 70),Z1828,Z1828⟩,⟨(R u112 Z2479 112),Z6863,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z478,Z4782,Z7743,Z478⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z1988,Z6258,Z1988,Z1988⟩,⟨Z2750,(R Z7010 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u32 Z1431 32),Z5624,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u58 58),(R Z6444 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2892,(R Z7200 u123 123),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5107,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1638 32),Z5836,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2334,(R (R Z6650 u61 61) u125 125),Z2334,Z2334⟩,⟨Z3341,(R (R Z7387 u61 61) u125 125),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4172,(R (R Z7604 u61 61) u125 125),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1863,(R (R (R Z6100 u61 61) u70 70) u125 125),Z1863,Z1863⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6894 u70 70),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z508 u73 73),Z4817,Z7777,(R Z508 u73 73)⟩,⟨(R u32 Z1221 32),Z5477,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z6302,Z2017,Z2017⟩,⟨Z2780,Z7061,Z2780,Z2780⟩⟩,⟨⟨Z680,Z4961,Z680,Z680⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨Z2202,(R Z6486 u123 123),Z2202,Z2202⟩,⟨Z3005,Z7251,Z3005,Z3005⟩⟩,⟨⟨(R Z934 u81 81),Z5148,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1657 96),Z5883,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6710 u61 61) u123 123) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,(R Z7459 u123 123),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3654,Z7502,(R u65 Z63 65)⟩,⟨Z997,Z5194,Z997,Z997⟩,⟨Z1757,Z5994,Z1757,Z1757⟩,⟨(R u48 Z2411 48),(R Z6804 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z348 u67 67),Z4745,(R (R Z7651 u61 61) u125 125),(R Z348 u67 67)⟩,⟨(R Z1142 u70 70),Z5334,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1920,(R Z6164 u123 123),Z1920,Z1920⟩,⟨Z2648,(R Z6959 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z565,Z4875,Z7819,Z565⟩,⟨(R u89 Z1335 89),Z5538,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2045 48),Z6366,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,Z7128,Z2829,Z2829⟩⟩,⟨⟨Z741,Z5059,Z741,Z741⟩,⟨(R u96 Z1557 96),Z5764,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z6572,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3182 u61 61),(R (R Z7319 u61 61) u125 125),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨Z178,Z3763,Z7540,Z178⟩,⟨Z1030,Z5227,Z1030,Z1030⟩,⟨Z1812,(R Z6032 u70 70),Z1812,Z1812⟩,⟨(R u48 Z2465 48),Z6841,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z379,Z4769,Z7673,Z379⟩,⟨Z1178,Z5386,Z1178,Z1178⟩,⟨Z1956,Z6208,Z1956,Z1956⟩,⟨Z2679,(R (R (R Z6981 u61 61) u70 70) u125 125),Z2679,Z2679⟩⟩,⟨⟨Z616,Z4914,(R (R (R Z7851 u61 61) u123 123) u125 125),Z616⟩,⟨(R u89 Z1389 89),Z5574,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,Z7159,Z2869,Z2869⟩⟩,⟨⟨Z777,Z5083,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5814,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6612,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7360 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3876,Z7570,(R u65 Z232 65)⟩,⟨Z1071,Z5261,Z1071,Z1071⟩,⟨Z1845,(R Z6070 u70 70),Z1845,Z1845⟩,⟨(R u112 Z2483 112),(R (R Z6868 u61 61) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4792,(R (R Z7753 u61 61) u125 125),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1197,Z5426,Z1197,Z1197⟩,⟨Z1996,Z6268,Z1996,Z1996⟩,⟨Z2763,(R (R Z7020 u70 70) u123 123),Z2763,Z2763⟩⟩,⟨⟨Z660,Z4937,Z660,Z660⟩,⟨(R u96 Z1445 96),Z5666,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2168 122),Z6456,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2988 122),Z7211,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R u96 Z1645 96),Z5852,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,(R Z6668 u123 123),Z2343,Z2343⟩,⟨Z3397,(R (R (R Z7397 u61 61) u123 123) u125 125),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z309,Z4620,Z7612,Z309⟩,⟨Z1101,Z5288,Z1101,Z1101⟩,⟨Z1870,Z6112,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R (R Z6900 u61 61) u70 70) u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z4823,(R Z7792 u123 123),Z518⟩,⟨(R u96 Z1236 96),Z5484,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z6322,Z2021,Z2021⟩,⟨Z2784,Z7083,Z2784,Z2784⟩⟩,⟨⟨Z697,Z4992,Z697,Z697⟩,⟨(R Z1516 u125 125),Z5707,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2207,Z6534,Z2207,Z2207⟩,⟨(R u57 Z3012 57),(R (R Z7256 u61 61) u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5160,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5919,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6724 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3510,Z7470,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3675,Z7508,(R u65 Z70 65)⟩,⟨Z1015,Z5203,Z1015,Z1015⟩,⟨Z1761,Z6004,Z1761,Z1761⟩,⟨(R u112 Z2431 112),Z6811,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z353,Z4750,Z7655,Z353⟩,⟨(R Z1146 u70 70),Z5353,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1928,Z6176,Z1928,Z1928⟩,⟨Z2662,(R Z6965 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z579,Z4882,(R (R Z7826 u61 61) u125 125),Z579⟩,⟨(R u89 Z1339 89),Z5547,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2058 112),Z6376,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2834,(R Z7135 u123 123),Z2834,Z2834⟩⟩,⟨⟨Z747,Z5064,Z747,Z747⟩,⟨(R u96 Z1561 96),Z5776,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z6580,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 Z3203 122),(R (R Z7331 u61 61) u125 125),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨Z182,Z3829,(R (R Z7545 u61 61) u125 125),Z182⟩,⟨Z1037,Z5232,Z1037,Z1037⟩,⟨(R Z1817 u67 67),(R Z6040 u70 70),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2471 48),(R (R Z6847 u61 61) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z401 u70 70),Z4773,Z7678,(R Z401 u70 70)⟩,⟨Z1185,Z5394,Z1185,Z1185⟩,⟨(R Z1972 u70 70),Z6218,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u113 Z2714 113),(R Z6996 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z622,Z4920,Z622,Z622⟩,⟨(R u89 Z1400 89),Z5581,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6422,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2878,(R (R Z7166 u61 61) u125 125),Z2878,Z2878⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5092,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2304,(R Z6624 u123 123),Z2304,Z2304⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7375 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R (R Z7577 u61 61) u125 125),(R u65 Z239 65)⟩,⟨Z1082,Z5265,Z1082,Z1082⟩,⟨Z1850,(R Z6078 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2506 113),(R Z6876 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z500,Z4798,(R Z7761 u123 123),Z500⟩,⟨(R u32 Z1203 32),Z5430,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R Z6286 u123 123),Z2006,Z2006⟩,⟨Z2770,(R (R (R Z7026 u61 61) u70 70) u125 125),Z2770,Z2770⟩⟩,⟨⟨(R Z667 u73 73),Z4947,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1452 96),Z5679,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2172 122),Z6466,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7217,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z924,Z5138,Z924,Z924⟩,⟨(R u96 Z1649 96),Z5862,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2347 u125 125),Z6676,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3434,(R Z7421 u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4732,(R Z7621 u123 123),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6122,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2558 113),(R Z6927 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4843,Z7799,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1244 96),Z5495,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z6332,Z2025,Z2025⟩,⟨Z2795,(R (R Z7094 u61 61) u125 125),Z2795,Z2795⟩⟩,⟨⟨(R Z718 u70 70),Z5015,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u32 Z1523 32),Z5727,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2219,Z6542,Z2219,Z2219⟩,⟨(R Z3074 u58 58),(R Z7270 u123 123),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z971,Z5171,Z971,Z971⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z5956 u70 70),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2387 112),(R (R Z6747 u61 61) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3533,(R (R Z7478 u61 61) u125 125),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3710,Z7524,Z158⟩,⟨Z1019,Z5208,Z1019,Z1019⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6012,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2435 112),Z6819,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z359,Z4755,Z7661,Z359⟩,⟨Z1160,Z5360,Z1160,Z1160⟩,⟨Z1933,Z6186,Z1933,Z1933⟩,⟨Z2671,(R Z6972 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z591,Z4903,Z7833,Z591⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5558,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2067 112),Z6386,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2838,(R (R Z7144 u61 61) u125 125),Z2838,Z2838⟩⟩,⟨⟨Z765,Z5068,Z765,Z765⟩,⟨(R u32 Z1578 32),Z5787,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6588,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3235 u61 61),Z7336,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z186,Z3860,(R (R Z7556 u61 61) u125 125),Z186⟩,⟨Z1041,Z5239,Z1041,Z1041⟩,⟨Z1821,(R Z6048 u70 70),Z1821,Z1821⟩,⟨(R u112 Z2475 112),Z6856,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z459,Z4778,(R (R Z7684 u61 61) u125 125),Z459⟩,⟨Z1189,Z5407,Z1189,Z1189⟩,⟨(R Z1976 u70 70),Z6234,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2731 u125 125),(R Z7001 u70 70),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4926,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1420 32),Z5585,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2145,Z6432,Z2145,Z2145⟩,⟨Z2887,Z7184,Z2887,Z2887⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5100,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5828,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z6632,Z2326,Z2326⟩,⟨Z3333,Z7379,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z263,Z3884,Z7593,Z263⟩,⟨(R Z1090 u81 81),Z5271,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1854,(R Z6086 u70 70),Z1854,Z1854⟩,⟨(R u113 Z2513 113),(R (R (R Z6883 u61 61) u123 123) u125 125),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z504,Z4805,(R (R (R Z7768 u61 61) u123 123) u125 125),Z504⟩,⟨(R u32 Z1215 32),Z5463,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2013,Z6294,Z2013,Z2013⟩,⟨Z2775,(R (R (R Z7033 u61 61) u70 70) u125 125),Z2775,Z2775⟩⟩,⟨⟨Z676,Z4956,Z676,Z676⟩,⟨Z1474,Z5693,Z1474,Z1474⟩,⟨Z2184,Z6474,Z2184,Z2184⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7229,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R Z930 u81 81),Z5144,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1653 96),Z5871,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),(R Z6694 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R Z7432 u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z330,Z4736,(R (R (R Z7632 u61 61) u123 123) u125 125),Z330⟩,⟨Z1121,Z5306,Z1121,Z1121⟩,⟨Z1901,Z6138,Z1901,Z1901⟩,⟨(R u113 Z2613 113),(R (R (R Z6945 u61 61) u70 70) u125 125),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,Z4854,Z7804,Z545⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5505,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2029,(R Z6344 u123 123),Z2029,Z2029⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7108,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z723 u70 70),Z5030,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 Z1533 32),Z5744,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,⟨(R u122 Z3092 122),(R (R Z7282 u61 61) u125 125),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5183,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5970,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2402 48),Z6772,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3615,(R (R Z7485 u61 61) u125 125),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7497,(R u65 Z23 65)⟩,⟨Z992,Z5191,Z992,Z992⟩,⟨Z1753,Z5982,Z1753,Z1753⟩,⟨(R u48 Z2408 48),(R (R Z6792 u61 61) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z342,Z4742,Z7647,Z342⟩,⟨Z1130,Z5318,Z1130,Z1130⟩,⟨Z1912,Z6154,Z1912,Z1912⟩,⟨Z2645,(R Z6954 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R Z561 u73 73),Z4867,(R Z7813 u123 123),(R Z561 u73 73)⟩,⟨Z1321,Z5529,Z1321,Z1321⟩,⟨(R u48 Z2039 48),Z6354,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,Z7114,Z2823,Z2823⟩⟩,⟨⟨Z738,Z5056,Z738,Z738⟩,⟨(R u96 Z1548 96),Z5752,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2239 u123 123),(R (R Z6566 u61 61) u125 125),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7303,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3760,Z7534,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1025,Z5221,Z1025,Z1025⟩,⟨Z1797,(R (R Z6026 u61 61) u125 125),Z1797,Z1797⟩,⟨(R u48 Z2458 48),Z6825,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z375,Z4763,Z7669,Z375⟩,⟨Z1167,Z5376,Z1167,Z1167⟩,⟨Z1951,Z6200,Z1951,Z1951⟩,⟨Z2676,(R Z6977 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z612,Z4910,(R (R (R Z7842 u61 61) u123 123) u125 125),Z612⟩,⟨Z1380,Z5564,Z1380,Z1380⟩,⟨(R u112 Z2076 112),(R (R Z6400 u61 61) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,Z7154,Z2865,Z2865⟩⟩,⟨⟨Z773,Z5077,Z773,Z773⟩,⟨(R u96 Z1599 96),Z5807,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z6602,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u123 123),Z7355,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3873,(R (R Z7563 u61 61) u125 125),(R Z191 u67 67)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5258,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1834,(R Z6062 u70 70),Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z6864,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4783,(R Z7746 u123 123),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1194,Z5422,Z1194,Z1194⟩,⟨Z1989,Z6260,Z1989,Z1989⟩,⟨Z2754,(R (R Z7014 u70 70) u123 123),Z2754,Z2754⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨(R u32 Z1432 32),Z5638,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,(R (R Z6446 u61 61) u125 125),Z2164,Z2164⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7201 u61 61) u125 125),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5110,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),Z5837,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,(R (R Z6652 u61 61) u125 125),Z2336,Z2336⟩,⟨Z3393,(R Z7390 u123 123),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4212,Z7607,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1096,Z5285,Z1096,Z1096⟩,⟨Z1865,Z6102,Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R Z6895 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z509 u73 73),Z4818,(R (R Z7781 u61 61) u125 125),(R Z509 u73 73)⟩,⟨(R u96 Z1229 96),Z5478,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6310,Z2018,Z2018⟩,⟨Z2781,(R Z7066 u123 123),Z2781,Z2781⟩⟩,⟨⟨Z689,Z4965,Z689,Z689⟩,⟨(R u89 Z1503 89),Z5702,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2203,(R Z6488 u123 123),Z2203,Z2203⟩,⟨Z3006,Z7252,Z3006,Z3006⟩⟩,⟨⟨Z936,Z5152,Z936,Z936⟩,⟨(R u96 Z1658 96),Z5895,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6712 u61 61) u123 123) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,(R (R Z7460 u61 61) u125 125),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3656,Z7503,(R u65 Z64 65)⟩,⟨Z999,Z5196,Z999,Z999⟩,⟨Z1758,Z5996,Z1758,Z1758⟩,⟨(R u112 Z2428 112),(R (R Z6805 u61 61) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z349 u67 67),Z4746,Z7652,(R Z349 u67 67)⟩,⟨Z1143,Z5336,Z1143,Z1143⟩,⟨Z1922,(R (R Z6166 u61 61) u125 125),Z1922,Z1922⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6961 u70 70),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z567,Z4877,(R Z7821 u123 123),Z567⟩,⟨(R u89 Z1336 89),Z5541,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2047 48),Z6368,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2830,Z7130,Z2830,Z2830⟩⟩,⟨⟨Z742,Z5060,Z742,Z742⟩,⟨(R u96 Z1558 96),Z5765,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),Z6574,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3184 u58 58),Z7320,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z179,Z3764,Z7541,Z179⟩,⟨Z1031,Z5229,Z1031,Z1031⟩,⟨(R Z1813 u67 67),(R Z6034 u70 70),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2466 48),Z6842,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z385,Z4770,Z7674,Z385⟩,⟨Z1180,Z5389,Z1180,Z1180⟩,⟨Z1958,Z6210,Z1958,Z1958⟩,⟨Z2680,(R Z6992 u70 70),Z2680,Z2680⟩⟩,⟨⟨Z617,Z4915,Z617,Z617⟩,⟨Z1394,Z5576,Z1394,Z1394⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6414,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2870,(R Z7161 u123 123),Z2870,Z2870⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5087,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5815,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6614,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7361 u61 61) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3877,Z7571,(R u65 Z233 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z1846,(R Z6072 u70 70),Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z6870,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z497,Z4793,Z7754,Z497⟩,⟨Z1198,Z5427,Z1198,Z1198⟩,⟨Z1997,Z6272,Z1997,Z1997⟩,⟨Z2764,(R (R (R Z7021 u61 61) u70 70) u125 125),Z2764,Z2764⟩⟩,⟨⟨Z664,Z4938,Z664,Z664⟩,⟨(R u96 Z1446 96),Z5668,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2169,Z6458,Z2169,Z2169⟩,⟨(R u122 Z2989 122),(R Z7213 u123 123),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z921,Z5122,Z921,Z921⟩,⟨(R u96 Z1646 96),Z5857,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u125 125),(R (R Z6670 u61 61) u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3399,Z7399,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z310,Z4628,(R Z7616 u123 123),Z310⟩,⟨Z1102,Z5289,Z1102,Z1102⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R (R (R Z6916 u61 61) u70 70) u125 125),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z4825,(R (R Z7793 u61 61) u125 125),Z519⟩,⟨(R u96 Z1238 96),Z5487,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z6324,Z2022,Z2022⟩,⟨Z2785,Z7087,Z2785,Z2785⟩⟩,⟨⟨Z703,Z4993,Z703,Z703⟩,⟨(R u32 Z1520 32),Z5711,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2208,Z6536,Z2208,Z2208⟩,⟨(R u57 Z3015 57),Z7257,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5161,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5938,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2378 112),(R (R Z6729 u70 70) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3512,(R Z7472 u123 123),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3677,(R Z7510 u123 123),(R u65 Z71 65)⟩,⟨Z1016,Z5204,Z1016,Z1016⟩,⟨Z1762,Z6006,Z1762,Z1762⟩,⟨(R u112 Z2432 112),Z6814,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z354,Z4751,(R Z7658 u123 123),Z354⟩,⟨(R Z1147 u70 70),Z5355,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1929,Z6178,Z1929,Z1929⟩,⟨Z2664,(R Z6966 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z580,Z4889,(R Z7828 u123 123),Z580⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5548,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2061 112),Z6378,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2835,(R (R Z7136 u61 61) u125 125),Z2835,Z2835⟩⟩,⟨⟨Z748,Z5065,Z748,Z748⟩,⟨(R u32 Z1575 32),Z5777,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6582,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u125 125),Z7333,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z183,Z3830,Z7547,Z183⟩,⟨Z1038,Z5233,Z1038,Z1038⟩,⟨Z1818,(R Z6042 u70 70),Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6849,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z403 u70 70),Z4774,(R Z7680 u123 123),(R Z403 u70 70)⟩,⟨Z1186,Z5396,Z1186,Z1186⟩,⟨(R Z1973 u70 70),Z6220,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 Z2719 113),(R Z6997 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z628,Z4921,Z628,Z628⟩,⟨Z1403,Z5582,Z1403,Z1403⟩,⟨(R (R Z2134 u73 73) u121 121),Z6424,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2879,(R Z7168 u123 123),Z2879,Z2879⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5093,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2310,(R (R Z6626 u61 61) u125 125),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7376 u61 61) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3881,Z7588,(R Z244 u70 70)⟩,⟨Z1083,Z5266,Z1083,Z1083⟩,⟨Z1851,(R Z6080 u70 70),Z1851,Z1851⟩,⟨(R u113 Z2507 113),(R (R Z6877 u61 61) u125 125),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z501,Z4799,(R (R Z7762 u61 61) u125 125),Z501⟩,⟨(R u32 Z1209 32),Z5453,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,(R Z6288 u123 123),Z2007,Z2007⟩,⟨Z2772,(R (R Z7029 u70 70) u123 123),Z2772,Z2772⟩⟩,⟨⟨(R Z669 u73 73),Z4948,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1456 96),Z5681,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2176 122),Z6468,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7225 u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z925,Z5139,Z925,Z925⟩,⟨(R u96 Z1650 96),Z5865,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z6684 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,(R (R Z7422 u61 61) u125 125),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4733,(R (R Z7622 u61 61) u125 125),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1112,Z5303,Z1112,Z1112⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6130,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2602 113),(R Z6928 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4846,(R Z7801 u123 123),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1245 96),Z5496,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2026,Z6334,Z2026,Z2026⟩,⟨Z2796,Z7095,Z2796,Z2796⟩⟩,⟨⟨(R Z719 u70 70),Z5020,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u32 Z1530 32),Z5728,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨(R Z3075 u58 58),(R (R Z7271 u61 61) u125 125),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z980,Z5173,Z980,Z980⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5958,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2388 112),(R Z6762 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3566,(R Z7481 u123 123),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3715,Z7526,Z159⟩,⟨Z1021,Z5211,Z1021,Z1021⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6014,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z6820,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z360,Z4757,Z7662,Z360⟩,⟨Z1161,Z5362,Z1161,Z1161⟩,⟨Z1934,Z6188,Z1934,Z1934⟩,⟨Z2672,(R Z6973 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z593,Z4904,(R Z7835 u123 123),Z593⟩,⟨Z1350,Z5560,Z1350,Z1350⟩,⟨(R u112 Z2070 112),Z6388,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2839,(R Z7150 u123 123),Z2839,Z2839⟩⟩,⟨⟨Z767,Z5069,Z767,Z767⟩,⟨(R u32 Z1579 32),Z5788,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),(R Z6594 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7337,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨Z187,Z3861,Z7557,Z187⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨Z1822,(R Z6050 u70 70),Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z6859,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z471,Z4779,(R (R (R Z7687 u61 61) u123 123) u125 125),Z471⟩,⟨Z1190,Z5414,Z1190,Z1190⟩,⟨Z1977,Z6238,Z1977,Z1977⟩,⟨Z2734,(R Z7004 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4927,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2154,Z6434,Z2154,Z2154⟩,⟨Z2888,(R Z7186 u123 123),Z2888,Z2888⟩⟩,⟨⟨Z883,Z5101,Z883,Z883⟩,⟨(R u32 Z1632 32),Z5832,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,Z6636,Z2328,Z2328⟩,⟨Z3335,(R Z7381 u123 123),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R Z7595 u123 123),Z267⟩,⟨(R Z1091 u81 81),Z5272,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1856,(R Z6088 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R Z6887 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z505,Z4807,Z7771,Z505⟩,⟨(R u32 Z1216 32),Z5464,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6296,Z2014,Z2014⟩,⟨Z2776,(R (R (R (R Z7036 u61 61) u70 70) u123 123) u125 125),Z2776,Z2776⟩⟩,⟨⟨Z677,Z4957,Z677,Z677⟩,⟨Z1480,Z5694,Z1480,Z1480⟩,⟨Z2189,Z6476,Z2189,Z2189⟩,⟨(R u122 Z2998 122),Z7232,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R Z931 u81 81),Z5145,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1654 96),Z5872,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),(R Z6696 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,(R (R Z7433 u61 61) u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z335,Z4737,Z7643,Z335⟩,⟨Z1122,Z5307,Z1122,Z1122⟩,⟨Z1905,Z6140,Z1905,Z1905⟩,⟨(R u113 Z2614 113),(R Z6947 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z548,Z4859,(R Z7806 u123 123),Z548⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5507,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2030,(R (R Z6346 u61 61) u125 125),Z2030,Z2030⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7109,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R u32 Z1534 32),Z5745,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,Z6554,Z2233,Z2233⟩,⟨(R u122 Z3093 122),(R (R Z7286 u61 61) u125 125),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5184,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1749,Z5972,Z1749,Z1749⟩,⟨(R u48 Z2403 48),(R Z6777 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3616,(R (R (R Z7488 u61 61) u123 123) u125 125),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R Z7499 u123 123),(R u65 Z30 65)⟩,⟨Z993,Z5192,Z993,Z993⟩,⟨Z1755,Z5990,Z1755,Z1755⟩,⟨(R u48 Z2409 48),Z6798,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z346,Z4743,Z7648,Z346⟩,⟨Z1134,Z5330,Z1134,Z1134⟩,⟨Z1918,Z6156,Z1918,Z1918⟩,⟨Z2646,(R (R Z6957 u70 70) u123 123),Z2646,Z2646⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4868,(R (R Z7814 u61 61) u125 125),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5534,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2041 48),Z6356,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,(R Z7116 u123 123),Z2827,Z2827⟩⟩,⟨⟨Z739,Z5057,Z739,Z739⟩,⟨(R u96 Z1549 96),Z5760,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u123 123),(R (R Z6568 u61 61) u125 125),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3180 u58 58) u61 61),(R (R Z7306 u61 61) u125 125),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3761,Z7535,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1028,Z5224,Z1028,Z1028⟩,⟨Z1799,(R (R Z6028 u61 61) u125 125),Z1799,Z1799⟩,⟨(R u48 Z2461 48),(R Z6827 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z377,Z4767,(R Z7671 u123 123),Z377⟩,⟨Z1175,Z5379,Z1175,Z1175⟩,⟨Z1953,Z6202,Z1953,Z1953⟩,⟨Z2677,(R Z6978 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z613,Z4911,(R (R Z7845 u61 61) u125 125),Z613⟩,⟨(R Z1383 u25 25),Z5565,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨Z2866,(R Z7156 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z774,Z5078,Z774,Z774⟩,⟨(R u96 Z1600 96),Z5811,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6606,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7356,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3874,(R (R (R Z7566 u61 61) u123 123) u125 125),(R Z192 u67 67)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5259,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1840,(R Z6064 u70 70),Z1840,Z1840⟩,⟨(R u112 Z2481 112),Z6865,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4784,(R (R Z7747 u61 61) u125 125),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1195,Z5423,Z1195,Z1195⟩,⟨Z1990,Z6262,Z1990,Z1990⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z7015 u61 61) u70 70) u125 125),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨(R u96 Z1440 96),Z5649,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2165 122),(R (R Z6448 u61 61) u125 125),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2984 122),Z7205,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5111,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2339,Z6656,Z2339,Z2339⟩,⟨Z3394,(R (R Z7391 u61 61) u125 125),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z300,Z4512,(R Z7610 u123 123),Z300⟩,⟨Z1098,Z5286,Z1098,Z1098⟩,⟨Z1866,Z6106,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z6896 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4820,(R (R Z7786 u61 61) u125 125),(R Z510 u73 73)⟩,⟨(R u96 Z1232 96),Z5480,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z6312,Z2019,Z2019⟩,⟨Z2782,(R (R Z7067 u61 61) u125 125),Z2782,Z2782⟩⟩,⟨⟨Z694,Z4971,Z694,Z694⟩,⟨(R u89 Z1504 89),Z5704,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2204,(R (R Z6490 u61 61) u125 125),Z2204,Z2204⟩,⟨Z3009,Z7253,Z3009,Z3009⟩⟩,⟨⟨Z941,Z5156,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5903,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6719 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3465,(R (R Z7467 u61 61) u125 125),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3658,Z7504,(R u65 Z65 65)⟩,⟨Z1005,Z5197,Z1005,Z1005⟩,⟨Z1759,Z5998,Z1759,Z1759⟩,⟨(R u112 Z2429 112),Z6806,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z351 u67 67),Z4747,Z7653,(R Z351 u67 67)⟩,⟨(R Z1144 u70 70),Z5337,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1923,(R (R Z6168 u61 61) u125 125),Z1923,Z1923⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6962 u70 70),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z568,Z4880,(R (R Z7822 u61 61) u125 125),Z568⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5543,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2048 48),Z6370,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2832,Z7132,Z2832,Z2832⟩⟩,⟨⟨Z745,Z5062,Z745,Z745⟩,⟨(R u96 Z1559 96),Z5767,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),Z6576,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 Z3201 122),Z7322,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨Z180,Z3827,Z7542,Z180⟩,⟨Z1034,Z5230,Z1034,Z1034⟩,⟨(R Z1814 u67 67),(R Z6036 u70 70),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2467 48),Z6843,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z386,Z4771,(R Z7676 u123 123),Z386⟩,⟨Z1181,Z5391,Z1181,Z1181⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6994 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z618,Z4916,Z618,Z618⟩,⟨(R u89 Z1397 89),Z5577,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2110,Z6416,Z2110,Z2110⟩,⟨Z2872,(R (R Z7162 u61 61) u125 125),Z2872,Z2872⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5088,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5816,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,Z6616,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7368 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3878,Z7572,(R u65 Z237 65)⟩,⟨Z1077,Z5263,Z1077,Z1077⟩,⟨Z1847,(R Z6074 u70 70),Z1847,Z1847⟩,⟨(R u112 Z2485 112),(R Z6872 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z498,Z4794,(R Z7757 u123 123),Z498⟩,⟨Z1199,Z5428,Z1199,Z1199⟩,⟨Z2002,Z6276,Z2002,Z2002⟩,⟨Z2768,(R Z7022 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R Z665 u73 73),Z4940,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1450 96),Z5669,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2170 122),Z6460,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2991 122),(R (R Z7214 u61 61) u125 125),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z922,Z5133,Z922,Z922⟩,⟨(R u96 Z1647 96),Z5859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u125 125),(R (R Z6672 u61 61) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3432,(R Z7409 u123 123),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z320,Z4692,(R (R Z7617 u61 61) u125 125),Z320⟩,⟨Z1103,Z5291,Z1103,Z1103⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6118,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6922 u70 70),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z522,Z4830,(R (R (R Z7796 u61 61) u123 123) u125 125),Z522⟩,⟨(R u96 Z1241 96),Z5493,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z6326,Z2023,Z2023⟩,⟨Z2786,Z7090,Z2786,Z2786⟩⟩,⟨⟨Z707,Z5001,Z707,Z707⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,⟨Z3018,(R Z7263 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨Z1712,(R (R Z5951 u61 61) u125 125),Z1712,Z1712⟩,⟨(R u112 Z2385 112),(R (R (R Z6730 u61 61) u70 70) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3514,(R (R Z7473 u61 61) u125 125),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z3680,(R (R Z7511 u61 61) u125 125),(R Z87 u70 70)⟩,⟨Z1017,Z5205,Z1017,Z1017⟩,⟨Z1763,Z6008,Z1763,Z1763⟩,⟨(R u112 Z2433 112),(R Z6816 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z356,Z4752,(R (R Z7659 u61 61) u125 125),Z356⟩,⟨Z1148,Z5357,Z1148,Z1148⟩,⟨Z1930,Z6182,Z1930,Z1930⟩,⟨Z2666,(R (R Z6969 u70 70) u123 123),Z2666,Z2666⟩⟩,⟨⟨Z588,Z4900,(R (R Z7829 u61 61) u125 125),Z588⟩,⟨(R u89 Z1341 89),Z5550,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2064 112),Z6380,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2836,Z7137,Z2836,Z2836⟩⟩,⟨⟨Z749,Z5066,Z749,Z749⟩,⟨(R u32 Z1576 32),Z5778,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z6584,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3228,Z7334,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z184,Z3831,(R (R Z7551 u61 61) u125 125),Z184⟩,⟨Z1039,Z5234,Z1039,Z1039⟩,⟨Z1819,(R Z6044 u70 70),Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R Z6854 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z404,Z4775,(R (R Z7681 u61 61) u125 125),Z404⟩,⟨Z1187,Z5404,Z1187,Z1187⟩,⟨(R Z1974 u70 70),(R Z6226 u123 123),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2720 113),(R (R Z6999 u70 70) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z634,Z4922,Z634,Z634⟩,⟨(R Z1411 u123 123),Z5583,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6426,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2882,(R (R Z7169 u61 61) u125 125),Z2882,Z2882⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5094,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5826,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,(R (R Z6628 u61 61) u125 125),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7377,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3882,Z7590,Z261⟩,⟨Z1088,Z5267,Z1088,Z1088⟩,⟨Z1852,(R Z6082 u70 70),Z1852,Z1852⟩,⟨(R u113 Z2509 113),(R Z6879 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z502,Z4801,(R Z7764 u123 123),Z502⟩,⟨(R u32 Z1210 32),Z5455,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,(R (R Z6290 u61 61) u125 125),Z2009,Z2009⟩,⟨Z2773,(R (R (R Z7030 u61 61) u70 70) u125 125),Z2773,Z2773⟩⟩,⟨⟨(R Z670 u73 73),Z4951,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1458 96),Z5684,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2179 122),Z6470,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7226 u61 61) u125 125),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z926,Z5141,Z926,Z926⟩,⟨(R u96 Z1651 96),Z5868,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R (R Z6686 u61 61) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,Z7427,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4734,(R (R Z7626 u61 61) u125 125),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1114,Z5304,Z1114,Z1114⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨(R u113 Z2604 113),(R (R (R Z6931 u61 61) u70 70) u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4848,(R (R Z7802 u61 61) u125 125),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1247 96),Z5502,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,Z6336,Z2027,Z2027⟩,⟨Z2797,Z7097,Z2797,Z2797⟩⟩,⟨⟨Z720,Z5023,Z720,Z720⟩,⟨(R u32 Z1531 32),Z5733,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z6548,Z2226,Z2226⟩,⟨Z3077,(R (R Z7277 u61 61) u125 125),Z3077,Z3077⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5177,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5962,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2389 112),(R (R Z6763 u61 61) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3579,(R (R Z7482 u61 61) u125 125),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3733,(R Z7529 u123 123),Z160⟩,⟨Z1022,Z5213,Z1022,Z1022⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6016,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),Z6821,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z365,Z4758,(R Z7665 u123 123),Z365⟩,⟨Z1162,Z5368,Z1162,Z1162⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨Z2673,(R Z6974 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z599,Z4905,(R (R Z7836 u61 61) u125 125),Z599⟩,⟨(R u122 Z1351 122),Z5561,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2071 112),(R Z6394 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,(R (R Z7151 u61 61) u125 125),Z2840,Z2840⟩⟩,⟨⟨Z768,Z5070,Z768,Z768⟩,⟨(R u32 Z1580 32),Z5791,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),(R Z6596 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7339,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3862,(R Z7559 u123 123),(R Z188 u67 67)⟩,⟨Z1044,Z5248,Z1044,Z1044⟩,⟨Z1825,(R Z6052 u70 70),Z1825,Z1825⟩,⟨(R u112 Z2477 112),(R Z6861 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z472,Z4780,(R Z7739 u123 123),Z472⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨Z1981,Z6242,Z1981,Z1981⟩,⟨Z2748,(R (R (R Z7008 u61 61) u70 70) u125 125),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4928,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1426 32),Z5597,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2157 u58 58),Z6436,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2890,(R (R Z7187 u61 61) u125 125),Z2890,Z2890⟩⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R u32 Z1633 32),Z5833,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2330,Z6640,Z2330,Z2330⟩,⟨Z3337,(R (R Z7382 u61 61) u125 125),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3886,(R (R Z7596 u61 61) u125 125),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1093 u81 81),Z5277,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1858,(R (R Z6094 u70 70) u123 123),Z1858,Z1858⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6889 u70 70),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R Z506 u73 73),Z4812,(R Z7774 u123 123),(R Z506 u73 73)⟩,⟨(R u32 Z1218 32),Z5473,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z6298,Z2015,Z2015⟩,⟨Z2778,(R Z7051 u123 123),Z2778,Z2778⟩⟩,⟨⟨Z678,Z4959,Z678,Z678⟩,⟨(R u89 Z1497 89),Z5695,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2193,Z6478,Z2193,Z2193⟩,⟨(R u57 Z3000 57),(R Z7236 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z932 u81 81),Z5146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1655 96),Z5875,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),(R (R Z6698 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R Z7451 u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z336,Z4739,Z7644,Z336⟩,⟨Z1125,Z5309,Z1125,Z1125⟩,⟨Z1906,Z6142,Z1906,Z1906⟩,⟨(R u113 Z2617 113),(R Z6949 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z557,Z4860,(R (R Z7807 u61 61) u125 125),Z557⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5508,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),(R (R Z6348 u61 61) u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2819,Z7111,Z2819,Z2819⟩⟩,⟨⟨Z735,Z5046,Z735,Z735⟩,⟨(R u32 Z1535 32),Z5746,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2236 u123 123),Z6556,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u122 Z3094 122),(R Z7288 u123 123),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5185,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u48 Z2404 48),(R (R Z6778 u61 61) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3617,Z7491,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3653,(R (R Z7500 u61 61) u125 125),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z995,Z5193,Z995,Z995⟩,⟨Z1756,Z5992,Z1756,Z1756⟩,⟨(R u48 Z2410 48),Z6802,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z347 u67 67),Z4744,(R Z7650 u123 123),(R Z347 u67 67)⟩,⟨Z1139,Z5332,Z1139,Z1139⟩,⟨Z1919,(R Z6162 u123 123),Z1919,Z1919⟩,⟨Z2647,(R (R (R Z6958 u61 61) u70 70) u125 125),Z2647,Z2647⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4870,(R (R (R Z7817 u61 61) u123 123) u125 125),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1333 u58 58),Z5537,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2044 48),Z6362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,(R (R Z7117 u61 61) u125 125),Z2828,Z2828⟩⟩,⟨⟨Z740,Z5058,Z740,Z740⟩,⟨(R u96 Z1556 96),Z5762,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2241 u123 123),Z6570,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7312,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3762,(R (R Z7538 u61 61) u125 125),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1029,Z5225,Z1029,Z1029⟩,⟨Z1808,(R Z6030 u70 70),Z1808,Z1808⟩,⟨(R u48 Z2462 48),(R (R Z6828 u61 61) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z378,Z4768,(R (R Z7672 u61 61) u125 125),Z378⟩,⟨Z1177,Z5381,Z1177,Z1177⟩,⟨Z1955,Z6206,Z1955,Z1955⟩,⟨Z2678,(R (R Z6980 u70 70) u123 123),Z2678,Z2678⟩⟩,⟨⟨Z614,Z4912,(R (R (R Z7848 u61 61) u123 123) u125 125),Z614⟩,⟨(R u89 Z1388 89),Z5573,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u57 Z2089 57),Z6404,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2867,(R (R Z7157 u61 61) u125 125),Z2867,Z2867⟩⟩,⟨⟨Z775,Z5079,Z775,Z775⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z6608,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7357,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3875,Z7568,(R u65 Z231 65)⟩,⟨Z1070,Z5260,Z1070,Z1070⟩,⟨Z1844,(R Z6066 u70 70),Z1844,Z1844⟩,⟨(R u112 Z2482 112),(R Z6867 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4785,(R Z7752 u123 123),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1196,Z5424,Z1196,Z1196⟩,⟨Z1993,Z6266,Z1993,Z1993⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7017 u70 70),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z659,Z4936,Z659,Z659⟩,⟨(R u96 Z1444 96),Z5652,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6454,Z2167,Z2167⟩,⟨(R u122 Z2985 122),Z7207,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5114,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z5851,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2342 u125 125),Z6660,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3395,(R (R Z7394 u61 61) u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z308,Z4536,(R (R Z7611 u61 61) u125 125),Z308⟩,⟨Z1100,Z5287,Z1100,Z1100⟩,⟨Z1869,Z6110,Z1869,Z1869⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z6899 u70 70) u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z512,Z4822,(R (R Z7790 u61 61) u125 125),Z512⟩,⟨(R u96 Z1235 96),Z5482,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z6314,Z2020,Z2020⟩,⟨Z2783,(R (R Z7081 u61 61) u125 125),Z2783,Z2783⟩⟩,⟨⟨Z695,Z4974,Z695,Z695⟩,⟨(R u89 Z1509 89),Z5706,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2205,(R (R Z6492 u61 61) u125 125),Z2205,Z2205⟩,⟨(R u57 Z3011 57),(R Z7255 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5157,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5907,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),(R Z6721 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3467,Z7469,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3672,Z7505,(R u65 Z69 65)⟩,⟨Z1014,Z5202,Z1014,Z1014⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z6808,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z352 u67 67),Z4749,Z7654,(R Z352 u67 67)⟩,⟨(R Z1145 u70 70),Z5339,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1924,Z6174,Z1924,Z1924⟩,⟨Z2661,(R Z6964 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z569,Z4881,(R Z7825 u123 123),Z569⟩,⟨(R u89 Z1338 89),Z5545,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2050 48),Z6374,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2833,Z7133,Z2833,Z2833⟩⟩,⟨⟨Z746,Z5063,Z746,Z746⟩,⟨(R u96 Z1560 96),Z5775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),Z6578,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z3202 122),(R Z7330 u123 123),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨Z181,Z3828,(R Z7544 u123 123),Z181⟩,⟨Z1036,Z5231,Z1036,Z1036⟩,⟨(R Z1815 u67 67),(R Z6038 u70 70),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2468 48),(R Z6846 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z398,Z4772,(R (R Z7677 u61 61) u125 125),Z398⟩,⟨Z1184,Z5393,Z1184,Z1184⟩,⟨Z1971,Z6216,Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R Z6995 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z621,Z4919,Z621,Z621⟩,⟨(R u89 Z1398 89),Z5580,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2130 u121 121),Z6418,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2873,(R Z7165 u123 123),Z2873,Z2873⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5091,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5823,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R Z6622 u123 123),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7369 u61 61) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3879,Z7573,(R u65 Z238 65)⟩,⟨Z1078,Z5264,Z1078,Z1078⟩,⟨Z1848,(R Z6076 u70 70),Z1848,Z1848⟩,⟨(R u112 Z2487 112),(R (R Z6873 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z499,Z4796,(R (R Z7758 u61 61) u125 125),Z499⟩,⟨Z1200,Z5429,Z1200,Z1200⟩,⟨Z2004,Z6280,Z2004,Z2004⟩,⟨Z2769,(R (R Z7025 u70 70) u123 123),Z2769,Z2769⟩⟩,⟨⟨(R Z666 u73 73),Z4946,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1451 96),Z5671,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,Z6462,Z2171,Z2171⟩,⟨(R u122 Z2992 122),Z7215,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z923,Z5137,Z923,Z923⟩,⟨(R u96 Z1648 96),Z5861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u125 125),Z6674,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3433,(R (R Z7410 u61 61) u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4720,Z7619,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6120,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6926 u70 70),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z531,Z4839,Z7798,Z531⟩,⟨(R u96 Z1242 96),Z5494,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2024,Z6328,Z2024,Z2024⟩,⟨Z2787,Z7091,Z2787,Z2787⟩⟩,⟨⟨Z716,Z5007,Z716,Z716⟩,⟨(R u32 Z1522 32),Z5720,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6540,Z2217,Z2217⟩,⟨(R Z3073 u58 58),(R (R Z7264 u61 61) u125 125),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z969,Z5167,Z969,Z969⟩,⟨Z1723,(R Z5954 u70 70),Z1723,Z1723⟩,⟨(R u112 Z2386 112),Z6736,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3531,(R Z7477 u123 123),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3708,Z7523,Z141⟩,⟨Z1018,Z5207,Z1018,Z1018⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R (R Z6817 u61 61) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z4754,Z7660,Z357⟩,⟨Z1154,Z5359,Z1154,Z1154⟩,⟨Z1931,Z6184,Z1931,Z1931⟩,⟨Z2670,(R (R (R Z6970 u61 61) u70 70) u125 125),Z2670,Z2670⟩⟩,⟨⟨Z590,Z4902,(R (R (R Z7832 u61 61) u123 123) u125 125),Z590⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5551,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2065 112),Z6384,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2837,Z7141,Z2837,Z2837⟩⟩,⟨⟨Z761,Z5067,Z761,Z761⟩,⟨(R u32 Z1577 32),Z5785,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z6586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3234 u61 61),Z7335,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨Z185,Z3859,Z7553,Z185⟩,⟨Z1040,Z5236,Z1040,Z1040⟩,⟨Z1820,(R Z6046 u70 70),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R (R Z6855 u61 61) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z405 u70 70),Z4776,(R Z7683 u123 123),(R Z405 u70 70)⟩,⟨Z1188,Z5405,Z1188,Z1188⟩,⟨(R Z1975 u70 70),(R (R Z6230 u61 61) u125 125),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2726 113),(R (R (R Z7000 u61 61) u70 70) u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4923,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1419 32),Z5584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z2885,(R (R (R Z7172 u61 61) u123 123) u125 125),Z2885,Z2885⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5097,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5827,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2319 u61 61),Z6630,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3331,Z7378,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z262,Z3883,Z7592,Z262⟩,⟨(R Z1089 u81 81),Z5269,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1853,(R Z6084 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R (R Z6880 u61 61) u125 125),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z503,Z4803,(R (R Z7765 u61 61) u125 125),Z503⟩,⟨(R u32 Z1212 32),Z5459,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,(R (R Z6292 u61 61) u125 125),Z2010,Z2010⟩,⟨Z2774,(R (R Z7032 u70 70) u123 123),Z2774,Z2774⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨(R u122 Z2182 122),Z6472,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7228,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z929,Z5143,Z929,Z929⟩,⟨(R u96 Z1652 96),Z5870,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),(R (R Z6688 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,Z7430,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z329,Z4735,(R (R Z7629 u61 61) u125 125),Z329⟩,⟨Z1117,Z5305,Z1117,Z1117⟩,⟨Z1900,Z6136,Z1900,Z1900⟩,⟨(R u113 Z2605 113),(R Z6942 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z544,Z4851,Z7803,Z544⟩,⟨(R u89 Z1281 89),Z5503,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2028,(R Z6342 u123 123),Z2028,Z2028⟩,⟨Z2807,(R (R Z7106 u61 61) u125 125),Z2807,Z2807⟩⟩,⟨⟨(R Z721 u70 70),Z5028,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2228,Z6550,Z2228,Z2228⟩,⟨(R Z3078 u58 58),(R Z7281 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z984 u81 81),Z5178,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5968,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2390 112),Z6767,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3614,(R Z7484 u123 123),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3758,(R (R Z7530 u61 61) u125 125),Z161⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6022 u123 123),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),Z6822,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z366,Z4760,(R (R Z7666 u61 61) u125 125),Z366⟩,⟨Z1164,Z5372,Z1164,Z1164⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨Z2674,(R Z6975 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z600,Z4906,(R Z7838 u123 123),Z600⟩,⟨(R u122 Z1353 122),Z5562,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2073 112),(R Z6396 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,Z7152,Z2841,Z2841⟩⟩,⟨⟨Z771,Z5071,Z771,Z771⟩,⟨(R u32 Z1581 32),Z5792,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),(R (R Z6598 u61 61) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7342 u61 61) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3863,(R (R Z7560 u61 61) u125 125),(R Z189 u67 67)⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5252,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1827,(R Z6054 u70 70),Z1827,Z1827⟩,⟨(R u112 Z2478 112),(R (R Z6862 u61 61) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z475,Z4781,(R (R Z7740 u61 61) u125 125),Z475⟩,⟨Z1192,Z5417,Z1192,Z1192⟩,⟨Z1984,Z6246,Z1984,Z1984⟩,⟨Z2749,(R Z7009 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u58 58),(R Z6442 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2891,Z7198,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5106,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1636 32),Z5834,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,(R Z6646 u123 123),Z2332,Z2332⟩,⟨Z3339,(R Z7386 u123 123),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4148,(R Z7603 u123 123),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1094 u81 81),Z5279,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1860,(R (R (R Z6098 u61 61) u70 70) u125 125),Z1860,Z1860⟩,⟨(R u113 Z2549 113),(R Z6892 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z507 u73 73),Z4816,(R (R Z7775 u61 61) u125 125),(R Z507 u73 73)⟩,⟨(R u32 Z1219 32),Z5476,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6300,Z2016,Z2016⟩,⟨Z2779,(R (R Z7052 u61 61) u125 125),Z2779,Z2779⟩⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨(R u89 Z1498 89),Z5697,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2201,Z6480,Z2201,Z2201⟩,⟨(R u57 Z3002 57),(R (R Z7237 u61 61) u125 125),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z933 u81 81),Z5147,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1656 96),(R Z5879 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),(R (R Z6700 u61 61) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R (R Z7452 u61 61) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z340,Z4740,Z7645,Z340⟩,⟨Z1126,Z5311,Z1126,Z1126⟩,⟨Z1907,Z6146,Z1907,Z1907⟩,⟨(R Z2626 u123 123),(R Z6950 u70 70),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4862,(R Z7810 u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5524,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2035 48),Z6350,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2821,Z7112,Z2821,Z2821⟩⟩,⟨⟨Z736,Z5053,Z736,Z736⟩,⟨(R u96 Z1546 96),Z5749,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,(R Z6562 u123 123),Z2237,Z2237⟩,⟨Z3098,(R (R Z7289 u61 61) u125 125),Z3098,Z3098⟩⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R u48 Z2405 48),Z6789,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3618,Z7493,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39458 ok39458)
