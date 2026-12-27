import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s21361 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8855193846986918133790) (lf 1204363) (lf 1204363)) (node (lf 11879702701) (lf 137448483930126) (lf 11879702701) (lf 11879702701)) (lf 51132995625029) (lf 139105067245757)) (node (node (lf 97316510998665) (lf 7822347323339725979692) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 8781695095570539806740) (lf 101717107957927) (lf 101717107957927)) (lf 8255135827) (lf 3539273)) (node (node (lf 120958896808076) (lf 5460866824533992112136) (lf 120958896808076) (lf 120958896808076)) (node (lf 12685058221) (lf 135254024044626) (lf 12685058221) (lf 12685058221)) (lf 135255904026790) (lf 7600815242275805528080)) (node (node (lf 102815948431499) (lf 9002956938666584981512) (lf 102815948431499) (lf 102815948431499)) (node (lf 737358) (lf 8560235103986494619698) (lf 737358) (lf 737358)) (lf 1085497268139327664) (lf 8855364980474223640600))) (node (node (node (lf 110511187435657) (lf 9371873817837565493278) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617462112403) (lf 8560172033800502018062) (lf 100617462112403) (lf 100617462112403)) (lf 134705007206611) (lf 140204578889967)) (node (node (lf 46182978224149) (lf 8855392014166615818286) (lf 46182978224149) (lf 46182978224149)) (node (lf 3825655849) (lf 93468555034646) (lf 3825655849) (lf 3825655849)) (lf 14832853197) (lf 3490145)) (node (node (lf 98967590600869) (lf 9076437670186895654920) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325111) (lf 137449960325156) (lf 12819325111) (lf 12819325111)) (lf 1117024664621220008) (lf 7822347307946563190800)) (node (node (lf 130304007577771) (lf 97865930522636) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298815684) (lf 127557442535506) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 69827109511255) (lf 9371657643955939688476))) (node (node (node (lf 41784394874893) (lf 7822239234749645635624) (lf 41784394874893) (lf 41784394874893)) (node (lf 103915996995749) (lf 9076870019049658892302) (lf 103915996995749) (lf 103915996995749)) (lf 65426781003799) (lf 3490065)) (node (node (lf 47832447000599) (lf 7896161326730020814902) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 107763280150566) (lf 16711622809) (lf 16711622809)) (lf 8523604047) (lf 3506557)) (node (node (lf 22542605918217) (lf 107761266884616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548473) (lf 9002956955159259398182) (lf 1548473) (lf 1548473)) (lf 138554371571884) (lf 6420178589958019465240)) (node (node (lf 26941189349391) (lf 7748515293456293724172) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 135255903092846) (lf 5436465225) (lf 5436465225)) (lf 66528440393833) (lf 7379517370382741323804))) (node (node (node (lf 43433863667727) (lf 7896161319033439420456) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 8560036929110215540756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973385241) (lf 3522857)) (node (node (lf 119307280507017) (lf 9298239987019668127816) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004373065261234) (lf 129754318340146) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 761937) (lf 8855121781696298680336)) (node (node (lf 97318121808009) (lf 107761266884616) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 137450362978346) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 7895990173451506008088)) (node (node (lf 131403384971407) (lf 6124985643284297842702) (lf 131403384971407) (lf 131403384971407)) (lf 8855378520966094717072) (lf 69277487677498) (lf 7896161312436369653788)))) (node (node (node (node (lf 319497) (lf 7822203200455068467230) (lf 319497) (lf 319497)) (node (lf 11879686313) (lf 6567788565847425204238) (lf 11879686313) (lf 11879686313)) (lf 64327135158293) (lf 1139548161054703836)) (node (node (lf 936845489248256136) (lf 9298122878036193493036) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642841239) (lf 107762206408726) (lf 105015642841239) (lf 105015642841239)) (lf 122060556427474) (lf 3391829)) (node (node (lf 122606218043535) (lf 76974940848136) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091053) (lf 137454792163436) (lf 16980091053) (lf 16980091053)) (lf 65978214719560) (lf 7379481334988652527632)) (node (node (lf 102266125508746) (lf 9003083039456151584776) (lf 102266125508746) (lf 102266125508746)) (node (lf 7315497029) (lf 115461874925636) (lf 7315497029) (lf 7315497029)) (lf 68177774944340) (lf 9298122867041077215256))) (node (node (node (lf 109961364504713) (lf 9298122870339612098590) (lf 109961364504713) (lf 109961364504713)) (node (lf 100067639189650) (lf 127552879132686) (lf 100067639189650) (lf 100067639189650)) (lf 134704470319253) (lf 140204578824383)) (node (node (lf 99516339626131) (lf 9371909855430677545006) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 107762206408726) (lf 3825541145) (lf 3825541145)) (lf 16980353237) (lf 3408241)) (node (node (lf 1368103) (lf 8559955857719852957704) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 9002812839971183280166) (lf 12819292335) (lf 12819292335)) (lf 62129722466349) (lf 9298113855443775946768)) (node (node (lf 130303739125901) (lf 135249326424076) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 135254024044626) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 69277286588470) (lf 7600815248872875294748))) (node (node (node (lf 112711552868493) (lf 9371765736944066543656) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 7748308132271480815636) (lf 134702322573477) (lf 134702322573477)) (lf 135804653068499) (lf 3424537)) (node (node (lf 819742003801809042) (lf 9298239977124063477814) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67623924949035) (lf 107763548586026) (lf 67623924949035) (lf 67623924949035)) (lf 14967070927) (lf 3408255)) (node (node (lf 57727112241161) (lf 134149546344456) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9224173771055123808298) (lf 1613893) (lf 1613893)) (lf 62129856700463) (lf 7895918115857467949080)) (node (node (lf 61027123585067) (lf 129751768203276) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436416017) (lf 137455463252086) (lf 5436416017) (lf 5436416017)) (lf 13872496543862660726840) (lf 9297978754052024352796))) (node (node (node (lf 927828394321764490) (lf 8855401018067335692328) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424767508531) (lf 9002776801278559600660) (lf 65424767508531) (lf 65424767508531)) (lf 14564384969) (lf 3359035)) (node (node (lf 972878684850667668) (lf 9371909873022863589454) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094124085) (lf 1605700) (lf 4094124085) (lf 4094124085)) (lf 1827033) (lf 7379400270195359711248)) (node (node (lf 128104447385737) (lf 9002893888271801679880) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 9002956957358282653738) (lf 114912455598217) (lf 114912455598217)) (lf 13577312605488510795824) (lf 7600878297068635340824)) (node (node (lf 8781442908838841073806) (lf 8781316789903305113614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6040485971) (lf 1144052860663316666) (lf 8855401011470265925660)))) (node (node (node (node (lf 1179963994568507400) (lf 7600878300367170224158) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 16174686377) (lf 93468018163726) (lf 16174686377) (lf 16174686377)) (lf 102762974726248130400632852) (lf 1139544861982818492)) (node (node (lf 14161191059) (lf 8855256906177794457646) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 129752439291926) (lf 135801968418967) (lf 135801968418967)) (lf 6241869909) (lf 3539285)) (node (node (lf 122058542669966) (lf 6124958618387998687240) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228341807) (lf 93469494558756) (lf 4228341807) (lf 4228341807)) (lf 16712081641) (lf 7379517363785671557136)) (node (node (lf 59926672416811) (lf 78074720927756) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 134153572876356) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 9372080980121890029592))) (node (node (node (lf 9597722763) (lf 6715398561528040243240) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 135249460641806) (lf 64325255864371) (lf 64325255864371)) (lf 134705007206597) (lf 1148555359906676926)) (node (node (lf 810733705035423890) (lf 7527109351664846848054) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639145) (lf 134150485868566) (lf 12416639145) (lf 12416639145)) (lf 16980353181) (lf 3539313)) (node (node (lf 29689901285415) (lf 6124994647185017716744) (lf 29689901285415) (lf 29689901285415)) (node (lf 17114325167) (lf 127554489745446) (lf 17114325167) (lf 17114325167)) (lf 61579966644268) (lf 9298239956233342550032)) (node (node (lf 103915460010125) (lf 91268860657676) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 134155988795496) (lf 7449731087) (lf 7449731087)) (lf 140204444672183) (lf 9371702679952213475356))) (node (node (node (lf 918828891648401546) (lf 7896107275837910876200) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996881045) (lf 115458653700116) (lf 103915996881045) (lf 103915996881045)) (lf 1108007568621101266) (lf 3391773)) (node (node (lf 963870386419851410) (lf 9371927876426256826426) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 103916399648939) (lf 129753781469226) (lf 103916399648939) (lf 103916399648939)) (lf 17114587351) (lf 5756068777307456864272)) (node (node (lf 89464347826477860678582280) (lf 91268592222216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5637767237) (lf 9002893906963499352106) (lf 5637767237) (lf 5637767237)) (lf 61580100878382) (lf 6715371531134182948888)) (node (node (lf 97318524510351) (lf 137448349712396) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 9076870056433054236754) (lf 16174948559) (lf 16174948559)) (lf 1121531563521802424) (lf 7896107269240841109532))) (node (node (node (lf 1187857) (lf 9372026945722454507560) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 127553281785876) (lf 30239992635415) (lf 30239992635415)) (lf 16711885013) (lf 3408193)) (node (node (lf 33537050976269) (lf 9371909876321398472788) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 1720402) (lf 8389107765) (lf 8389107765)) (lf 1777873) (lf 8855139796094808195088)) (node (node (lf 8560118009301034123400) (lf 127552476479496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044953874766045380) (lf 9002893911361545863218) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 132507192107185) (lf 9297978751853001097240)) (node (node (lf 1450033) (lf 8781325797102559870990) (lf 1450033) (lf 1450033)) (lf 120410953375891) (lf 68727732084845) (lf 9372026939125384740892)))) (node (node (node (node (lf 22541666230281) (lf 7600959365160463040542) (lf 22541666230281) (lf 22541666230281)) (node (lf 3624304691) (lf 8781451897892126474254) (lf 3624304691) (lf 3624304691)) (lf 119311307530437) (lf 14093884496544902529086)) (node (node (lf 945853788350218387) (lf 9298059828740921819182) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925142) (lf 137449020801046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820701) (lf 3375457)) (node (node (lf 3489988645) (lf 7748272096877392019464) (lf 3489988645) (lf 3489988645)) (node (lf 8523341879) (lf 129753378816036) (lf 8523341879) (lf 8523341879)) (lf 136905372803273) (lf 7822320286348798918672)) (node (node (lf 59926403964941) (lf 81373255860236) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 8707809066472044118084) (lf 130306960629957) (lf 130306960629957)) (lf 136355885252788) (lf 7822131141761518780444))) (node (node (node (lf 1155085) (lf 7895990182247599030312) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 8781596013080202592270) (lf 64325255864357) (lf 64325255864357)) (lf 9003002018649834406036) (lf 3547567)) (node (node (lf 954862087519273109) (lf 7822347328837284118582) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622745) (lf 9002956946363166375958) (lf 12416622745) (lf 12416622745)) (lf 8523604059) (lf 3391869)) (node (node (lf 12282355879) (lf 8559964864919107715080) (lf 12282355879) (lf 12282355879)) (node (lf 1441185969646010416) (lf 135251071254566) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 139104127393965) (lf 7822122132363240767512)) (node (node (lf 6936768500368374268044) (lf 97865930522636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130856783577295) (lf 134156257230956) (lf 130856783577295) (lf 130856783577295)) (lf 17114783927) (lf 7822203199355556839452))) (node (node (node (lf 25840603766799) (lf 7896134297435675148328) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 6125057704176870785044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401673) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 8855392028460266979400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610995) (lf 107764085456946) (lf 138001528610995) (lf 138001528610995)) (lf 17114587295) (lf 7379382255796850196496)) (node (node (lf 92919941079177) (lf 9224137723566407106568) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717765) (lf 129753781469226) (lf 14228717765) (lf 14228717765)) (lf 16175194287) (lf 9297915701458217795608)) (node (node (lf 96218744414351) (lf 9224317869750525509644) (lf 96218744414351) (lf 96218744414351)) (lf 14027432081) (lf 68727731871803) (lf 7822347314543632957468))) (node (node (node (lf 10035389090457605734408) (lf 7600869300864496861228) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424633159703) (lf 135249863294996) (lf 65424633159703) (lf 65424633159703)) (lf 16711884953) (lf 3522881)) (node (node (lf 121506572181645) (lf 9298239994716249522262) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 1998964) (lf 12685107381) (lf 12685107381)) (lf 1908903) (lf 7822131135164449013776)) (node (node (lf 3892674603) (lf 135249057988616) (lf 3892674603) (lf 3892674603)) (node (lf 1044953874766045320) (lf 130853829984306) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1085498367919587536) (lf 8855337958876459368472)) (node (node (lf 3288702993) (lf 1163278) (lf 3288702993) (lf 3288702993)) (lf 119861130453138) (lf 14020088513050138345532) (lf 7379454321087469649950))))) (node (node (node (node (node (lf 1196170) (lf 9297915704756752678942) (lf 1196170) (lf 1196170)) (node (lf 11879702697) (lf 6125057700878335901710) (lf 11879702697) (lf 11879702697)) (lf 51132995624981) (lf 139105067180253)) (node (node (lf 114908697043081) (lf 7896134299634698403884) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 9003083046053221351444) (lf 135802102669491) (lf 135802102669491)) (lf 12765696389844770185298) (lf 3359055)) (node (node (lf 990895282651824268) (lf 6124949611188743929864) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058205) (lf 137453047332946) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 7895963147455695224848)) (node (node (lf 837765199746654346) (lf 9076743914961557405704) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 9076743938051301589042) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 7896161310237346398232))) (node (node (node (lf 110512261177481) (lf 7896161313535881281566) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816485367955) (lf 8707745986390446866446) (lf 102816485367955) (lf 102816485367955)) (lf 121510330785941) (lf 140204578889951)) (node (node (lf 46182978256917) (lf 9298113871936450363438) (lf 46182978256917) (lf 46182978256917)) (node (lf 3825655833) (lf 7748398205363540017174) (lf 3825655833) (lf 3825655833)) (lf 16980353243) (lf 3514795)) (node (node (lf 11544101029) (lf 6051198663690790535176) (lf 11544101029) (lf 11544101029)) (node (lf 12819325103) (lf 93469628776486) (lf 12819325103) (lf 12819325103)) (lf 1941613) (lf 9298086833846011674640)) (node (node (lf 103915460059301) (lf 1146892) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989720716) (lf 129756465823826) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827109511223) (lf 6420223628153316507676))) (node (node (node (lf 95118293049483) (lf 7896026211044618059816) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996995733) (lf 82473304375316) (lf 103915996995733) (lf 103915996995733)) (lf 12618104422856315822102) (lf 3522833)) (node (node (lf 47832447049751) (lf 8855392018564662329398) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1359910) (lf 1531963) (lf 1531963)) (lf 6375989279) (lf 3539325)) (node (node (lf 57727112241189) (lf 1114120) (lf 57727112241189) (lf 57727112241189)) (node (lf 1548465) (lf 7231925411090868355114) (lf 1548465) (lf 1548465)) (lf 1957999) (lf 7379409281792660979736)) (node (node (lf 61026184060971) (lf 8560172032700990390284) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965263) (lf 137454926381166) (lf 7583965263) (lf 7583965263)) (lf 66528440393785) (lf 7822239228152575868956))) (node (node (node (lf 96216999387275) (lf 8855392010868080934952) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 7231889370199221420052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973286937) (lf 3359031)) (node (node (lf 101715094446217) (lf 7896161339924160348238) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004373065261226) (lf 130853829984306) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 729169) (lf 9297843639466133225488)) (node (node (lf 128104984289445) (lf 7748515291257270468616) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101460473106039078920) (lf 8560235099588448108586) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 62129856946281) (lf 8855220865286147522584)) (node (node (lf 105015105872015) (lf 7231790287708884205582) (lf 105015105872015) (lf 105015105872015)) (lf 1728595) (lf 140204578660539) (lf 8043735265026314502172)))) (node (node (node (node (lf 188431) (lf 9297942726354516951070) (lf 188431) (lf 188431)) (node (lf 11879686289) (lf 91268994875406) (lf 11879686289) (lf 11879686289)) (lf 48933972254741) (lf 1139548161054703804)) (node (node (lf 936845489248239752) (lf 9372080991117006307372) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505322675) (lf 1228822) (lf 135802505322675) (lf 135802505322675)) (lf 137453853442267) (lf 3424597)) (node (node (lf 104464276177038) (lf 9002641686692668473352) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980091037) (lf 137455329034356) (lf 16980091037) (lf 16980091037)) (lf 65978214719528) (lf 7822203192758487072784)) (node (node (lf 102266259726474) (lf 9076870015751124008968) (lf 102266259726474) (lf 102266259726474)) (node (lf 5167947789) (lf 127556503011396) (lf 5167947789) (lf 5167947789)) (lf 68177774944308) (lf 9371909843336049639448))) (node (node (node (lf 109962438246537) (lf 9371909846634584522782) (lf 109962438246537) (lf 109962438246537)) (node (lf 102266662445202) (lf 129751902421006) (lf 102266662445202) (lf 102266662445202)) (lf 134704738771141) (lf 140204578693311)) (node (node (lf 99516339658901) (lf 9298239972726016966702) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 7748515298953851863062) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 3457393)) (node (node (lf 30239724216359) (lf 8781316786604770230280) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 107763280150566) (lf 12819292319) (lf 12819292319)) (lf 68726792233005) (lf 9371900831738748370960)) (node (node (lf 97318390243469) (lf 137448349712396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 137453047332946) (lf 1695823) (lf 1695823)) (lf 65978684325942) (lf 7822176177757792567324))) (node (node (node (lf 112711552966797) (lf 8043618178033072422952) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573461) (lf 93468420816916) (lf 134702322573461) (lf 134702322573461)) (lf 122609976631447) (lf 3490073)) (node (node (lf 963857191877664914) (lf 9372026953419035902006) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11585104751533025091634) (lf 1392682) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 17114587355) (lf 3441023)) (node (node (lf 57727649128485) (lf 137448081276936) (lf 57727649128485) (lf 57727649128485)) (node (lf 46184589230149) (lf 107763548586026) (lf 46184589230149) (lf 46184589230149)) (lf 69826438094895) (lf 9297870665461944008728)) (node (node (lf 61026049810447) (lf 130851279847436) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965201) (lf 8781695129655400267858) (lf 7583965201) (lf 7583965201)) (lf 136905775554793) (lf 9371765730346996776988))) (node (node (node (lf 927837190414786698) (lf 9298122875837170237480) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65424767508519) (lf 97866467393556) (lf 65424767508519) (lf 65424767508519)) (lf 16711885015) (lf 3391803)) (node (node (lf 972878684850667656) (lf 9298239990318203011150) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094124077) (lf 115461874925636) (lf 4094124077) (lf 4094124077)) (lf 1827025) (lf 7600761199080276983824)) (node (node (lf 8560118009301034123428) (lf 9076680864566774104072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 9076743933653255077930) (lf 128107668906181) (lf 128107668906181)) (lf 13577312605488242360368) (lf 7822239225953552613400)) (node (node (lf 8781505959783715651726) (lf 7231799294908138962958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6040502355) (lf 138555311210682) (lf 9298122869240100470812)))) (node (node (node (node (lf 1122313) (lf 7822239229252087496734) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 7231925395697705566222) (lf 16174686353) (lf 16174686353)) (lf 102762974708232082422267924) (lf 2089087)) (node (node (lf 12013723795) (lf 9150404811357684154414) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 130851950936086) (lf 105015642742935) (lf 105015642742935)) (lf 8389369947) (lf 3359063)) (node (node (lf 999903581552427150) (lf 6272532570977943535624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 97867541135396) (lf 8523341883) (lf 8523341883)) (lf 16175145129) (lf 7822239221555506102288)) (node (node (lf 24741897609229) (lf 8559928838321111941132) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 135253084520516) (lf 130306155323589) (lf 130306155323589)) (lf 139104664330421) (lf 6420178592157042720796))) (node (node (node (lf 11476770955) (lf 7379481348182792060968) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 137448483930126) (lf 29140480991253) (lf 29140480991253)) (lf 121510330671253) (lf 1148553160883421374)) (node (node (lf 954848893111279762) (lf 7822257256844736544822) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639129) (lf 135249997512726) (lf 12416639129) (lf 12416639129)) (lf 1826911) (lf 3449251)) (node (node (lf 100617059377319) (lf 7231799291609604079624) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 129753513033766) (lf 17114325151) (lf 17114325151)) (lf 68177036410924) (lf 9372080975723843518480)) (node (node (lf 130304812884133) (lf 93467883945996) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879407095822) (lf 135255500439656) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16712130775) (lf 7895981168451274506268))) (node (node (node (lf 918828892453707914) (lf 8855337967672552390696) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460773) (lf 127553281785876) (lf 134702859460773) (lf 134702859460773)) (lf 1108007568621101206) (lf 3473693)) (node (node (lf 1253401) (lf 8855365006862502707272) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 134151828045866) (lf 138001394393267) (lf 138001394393267)) (lf 14967038111) (lf 5829855753602429288464)) (node (node (lf 89464347826477860678565896) (lf 7748380183268449107976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747322053) (lf 9224254835848416624682) (lf 117111747322053) (lf 117111747322053)) (lf 69276682272814) (lf 7600815246673852039192)) (node (node (lf 131403519221931) (lf 8560235083095773691916) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448465) (lf 9076897078030818508882) (lf 14027448465) (lf 14027448465)) (lf 1121531562716496056) (lf 8855337961075482624028))) (node (node (node (lf 44531361898505) (lf 9372080988917983051816) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 129752305074196) (lf 65424633258023) (lf 65424633258023)) (lf 14564368537) (lf 3440961)) (node (node (lf 1279072875734867988) (lf 9298239993616737894484) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4094009373) (lf 1900648) (lf 4094009373) (lf 4094009373)) (lf 122060556402896) (lf 9297861653864642740240)) (node (node (lf 1400875) (lf 129751499767816) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 115460666966066) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507057856689) (lf 9371765728147973521432)) (node (node (lf 3288719405) (lf 9002686725987477143566) (lf 3288719405) (lf 3288719405)) (lf 119861130461395) (lf 68727329366077) (lf 9372080982320913285148)))) (node (node (node (node (lf 40133852274697) (lf 8855337962174994251806) (lf 40133852274697) (lf 40133852274697)) (node (lf 3892740147) (lf 9224173755661961019406) (lf 3892740147) (lf 3892740147)) (lf 134704738771155) (lf 14093884496544902398014)) (node (node (lf 1220629) (lf 7822347324439237607470) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 90170020102166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369933) (lf 3408225)) (node (node (lf 3490021413) (lf 8559928836122088685576) (lf 3490021413) (lf 3490021413)) (node (lf 4228243487) (lf 130852890460196) (lf 4228243487) (lf 4228243487)) (lf 136905372803241) (lf 7896107262643771342864)) (node (node (lf 59926672416781) (lf 6124994649384040972300) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 9076743947946906239044) (lf 121509793800333) (lf 121509793800333)) (lf 138554908508340) (lf 7895918118056491204636))) (node (node (node (lf 24740957921293) (lf 9297942731852075089960) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299797) (lf 9002956941965119864846) (lf 64325524299797) (lf 64325524299797)) (lf 9003002018649834291348) (lf 3358983)) (node (node (lf 1237015) (lf 8855364996966898057270) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9076743922658138800150) (lf 16711622837) (lf 16711622837)) (lf 6376054863) (lf 3416479)) (node (node (lf 100067236446375) (lf 8707538817509052563464) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564861) (lf 137450094542886) (lf 1564861) (lf 1564861)) (lf 138554573168844) (lf 7895909108658213191704)) (node (node (lf 8707709976289488486540) (lf 7748434228663000907788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855844044942) (lf 135255768875116) (lf 130855844044942) (lf 130855844044942)) (lf 16577650871) (lf 7895990175650529263644))) (node (node (node (lf 43432789811215) (lf 8855364989270316662824) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 90169885884436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8120901719) (lf 3490079)) (node (node (lf 10330573028832560971784) (lf 9298113886230101524552) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 1458226) (lf 138001528610987) (lf 138001528610987)) (lf 778333) (lf 7600743184681767469072)) (node (node (lf 128104447402149) (lf 7231925392399170682888) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228750533) (lf 130853293113386) (lf 14228750533) (lf 14228750533)) (lf 17114718415) (lf 7895981166252251250712)) (node (node (lf 131403384971431) (lf 9224470992137856385036) (lf 131403384971431) (lf 131403384971431)) (lf 16174948553) (lf 69827243499579) (lf 7896134290838605381660))) (node (node (node (lf 79724190736521) (lf 8043591158634331406380) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 137448886583316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1794139) (lf 3547567)) (node (node (lf 103364630315148) (lf 9372081014206750490710) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685107373) (lf 2015350) (lf 12685107373) (lf 12685107373)) (lf 2023663) (lf 7895918111459421437968)) (node (node (lf 3892690987) (lf 137448081276936) (lf 3892690987) (lf 3892690987)) (node (lf 6107553869) (lf 134152364916786) (lf 6107553869) (lf 6107553869)) (lf 1085498367919587504) (lf 9298059816646293913624)) (node (node (lf 3288670225) (lf 127552879132686) (lf 3288670225) (lf 3288670225)) (lf 1744981) (lf 14020088509751603462204) (lf 7600815249972386922526))))) (node (node (node (node (node (lf 122889) (lf 9297933719155262193694) (lf 122889) (lf 122889)) (node (lf 11879702673) (lf 90169483231246) (lf 11879702673) (lf 11879702673)) (lf 64327135158341) (lf 139105067180221)) (node (node (lf 792713258540826760) (lf 9298086849239174463532) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717107859607) (lf 91269531746326) (lf 101717107859607) (lf 101717107859607)) (lf 138003542139091) (lf 3457359)) (node (node (lf 10551960982613777367054) (lf 6272523563778688778248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091061) (lf 134155988795496) (lf 16980091061) (lf 16980091061)) (lf 62129453998121) (lf 8855193839290336739344)) (node (node (lf 102266259734699) (lf 8781695088973470040072) (lf 102266259734699) (lf 102266259734699)) (node (lf 7315529805) (lf 9224434984231558283314) (lf 7315529805) (lf 7315529805)) (lf 66528305913909) (lf 9150539907251877609496))) (node (node (node (lf 110512261243017) (lf 8855392005370522796062) (lf 110512261243017) (lf 110512261243017)) (node (lf 837769598330101906) (lf 9076680867865308987406) (lf 837769598330101906) (lf 837769598330101906)) (lf 134704470319301) (lf 140204578889919)) (node (node (lf 99516071190675) (lf 9371900848231422787630) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639543) (lf 7231925400095752077334) (lf 8120639543) (lf 8120639543)) (lf 14832853149) (lf 3539297)) (node (node (lf 12080971941) (lf 6124985639985762959368) (lf 12080971941) (lf 12080971941)) (node (lf 12819325087) (lf 7748398214159633039398) (lf 12819325087) (lf 12819325087)) (lf 68727060930637) (lf 7896161305839299887120)) (node (node (lf 95119232770189) (lf 127552744914956) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 130855977467986) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 66528440148023) (lf 6715371533333206204444))) (node (node (node (lf 112711552835723) (lf 8855256902879259574312) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460787) (lf 6272568606372032331796) (lf 134702859460787) (lf 134702859460787)) (lf 119311441748119) (lf 3375385)) (node (node (lf 100615582834835) (lf 9298113876334496874550) (lf 100615582834835) (lf 100615582834835)) (node (lf 33539064487979) (lf 130853024677926) (lf 33539064487979) (lf 33539064487979)) (lf 8523603999) (lf 3359103)) (node (node (lf 26940786663433) (lf 127552476479496) (lf 26940786663433) (lf 26940786663433)) (node (lf 1515697) (lf 97867943788586) (lf 1515697) (lf 1515697)) (lf 69826572574799) (lf 7600770210677578252312)) (node (node (lf 25841409253391) (lf 115458116829196) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 135256305746036) (lf 5436465169) (lf 5436465169)) (lf 66528440295513) (lf 7896026204447548293148))) (node (node (node (lf 96217938911371) (lf 9298113868637915480104) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 93468420816916) (lf 1499191) (lf 1499191)) (lf 8120901657) (lf 3424567)) (node (node (lf 119307280490633) (lf 8855392031758801862734) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126003273486450858) (lf 135251876560946) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1585318752055656528) (lf 5829873768000938803216)) (node (node (lf 101716168319113) (lf 8560172030501967134728) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098593320968) (lf 8707809052178392956970) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 62129856946225) (lf 9297942723055982067736)) (node (node (lf 131404458745999) (lf 81373390077966) (lf 131404458745999) (lf 131404458745999)) (lf 50033618231379) (lf 139654890217690) (lf 8855392004271011168284)))) (node (node (node (node (lf 319503) (lf 9371729702649489375262) (lf 319503) (lf 319503)) (node (lf 16174686381) (lf 7748380186566983991310) (lf 16174686381) (lf 16174686381)) (lf 51132995510293) (lf 1139548161054572732)) (node (node (lf 10134659219) (lf 7379517380278345973806) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 115458787917846) (lf 100617327796375) (lf 100617327796375)) (lf 137453719216338) (lf 3473749)) (node (node (lf 122056462221454) (lf 5460875831733246869512) (lf 122056462221454) (lf 122056462221454)) (node (lf 9298010295745849426076) (lf 137455463252086) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 61579698176040) (lf 8855220860888101011472)) (node (node (lf 1417261) (lf 5460875833932270125068) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 129755526299716) (lf 7315628109) (lf 7315628109)) (lf 65978550091828) (lf 9298140881439586730008))) (node (node (node (lf 109962438312073) (lf 9298239963929923944478) (lf 109962438312073) (lf 109962438312073)) (node (lf 102266796662930) (lf 130851414065166) (lf 102266796662930) (lf 102266796662930)) (lf 119311307415701) (lf 140203773386943)) (node (node (lf 117110136316053) (lf 9372026949020989390894) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 115458787917846) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 3482023)) (node (node (lf 3691323431) (lf 82472499068936) (lf 3691323431) (lf 3691323431)) (node (lf 17114325175) (lf 7748515307749944885286) (lf 17114325175) (lf 17114325175)) (lf 68177238007884) (lf 9298122862643030704144)) (node (node (lf 130304007577765) (lf 90169349013516) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 129757942218856) (lf 7449747535) (lf 7449747535)) (lf 69277219209270) (lf 7895963154052764991516))) (node (node (node (lf 774704907479523466) (lf 7600959370658021179432) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101716973625493) (lf 107762072190996) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 3522841)) (node (node (lf 963870386017198226) (lf 9372080996614564446262) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11585104751533025091626) (lf 115460130095146) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 14967070879) (lf 3506559)) (node (node (lf 57727112224777) (lf 7748371176069194350600) (lf 57727112224777) (lf 57727112224777)) (node (lf 5100863557) (lf 7748515309948968140842) (lf 5100863557) (lf 5100863557)) (lf 69276749652046) (lf 9371657641756916432920)) (node (node (lf 61026049777679) (lf 134149814779916) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 9076843034835289964626) (lf 14027448525) (lf 14027448525)) (lf 136905775554777) (lf 7600959364060951412764))) (node (node (node (lf 927837191354318991) (lf 9371909852132142661672) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307680295) (lf 107762072190996) (lf 34638307680295) (lf 34638307680295)) (lf 14564384921) (lf 3522875)) (node (node (lf 972878684850651272) (lf 8855401042256591503444) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094124061) (lf 134153572876356) (lf 4094124061) (lf 4094124061)) (lf 1810649) (lf 7822122127965194256400)) (node (node (lf 8560081976655523119240) (lf 9224254817156718952456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 107764085456946) (lf 119310502109321) (lf 119310502109321)) (lf 13577312604388730732592) (lf 7896026202248525037592)) (node (node (lf 8781505959783715618958) (lf 82472901722126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 120410953392339) (lf 139654822838458) (lf 9371909845535072895004)))) (node (node (node (node (lf 4899151881) (lf 8855256897381701435422) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 97866064740366) (lf 1466419) (lf 1466419)) (lf 102762974726246480931749908) (lf 69827243729007)) (node (node (lf 14161207443) (lf 7600959373956556062766) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 134150485868566) (lf 135802505322647) (lf 135802505322647)) (lf 6241869853) (lf 3359067)) (node (node (lf 1351717) (lf 6567680476157833232392) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 107763145932836) (lf 4228309039) (lf 4228309039)) (lf 16712016073) (lf 9297978747454954586128)) (node (node (lf 59926403964965) (lf 81373255860236) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 137452107808836) (lf 114912724033677) (lf 114912724033677)) (lf 138555110105300) (lf 6715326497336932417564))) (node (node (node (lf 11476787339) (lf 7527055300772736909352) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 8560235084195285319694) (lf 64324987412517) (lf 64324987412517)) (lf 134704470204565) (lf 3482023)) (node (node (lf 954862087250813074) (lf 8043618185729653817398) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622839) (lf 8560235088593331830806) (lf 16711622839) (lf 16711622839)) (lf 6376087639) (lf 3506553)) (node (node (lf 11745435815) (lf 82472499068936) (lf 11745435815) (lf 11745435815)) (node (lf 9371806279240076607646) (lf 130853024677926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104396091597) (lf 5829873772398985314328)) (node (node (lf 130303739076749) (lf 7748398199865981878284) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 137454523727976) (lf 131405666967695) (lf 131405666967695)) (lf 16712130743) (lf 6715398554930970476572))) (node (node (node (lf 918828892453732493) (lf 9298059825442386935848) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460757) (lf 129752305074196) (lf 134702859460757) (lf 134702859460757)) (lf 1777753) (lf 3490077)) (node (node (lf 13745439023113) (lf 9298086864632337252424) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393259) (lf 135251339690026) (lf 138001394393259) (lf 138001394393259)) (lf 17114587343) (lf 6420151563962208682000)) (node (node (lf 97318121824421) (lf 7231889363602151653384) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 115460130095146) (lf 116561924391109) (lf 116561924391109)) (lf 17114734831) (lf 7895963151853741735960)) (node (node (lf 97318524477583) (lf 8707809035685718540300) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 9224471030620763357266) (lf 14027432137) (lf 14027432137)) (lf 1121530463204868280) (lf 9298059818845317169180))) (node (node (node (lf 10035389090457605750796) (lf 7895990184446622285868) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633258007) (lf 130851816718356) (lf 65424633258007) (lf 65424633258007)) (lf 16711885001) (lf 3473729)) (node (node (lf 1279072875734867980) (lf 9372026969911710318676) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8389107757) (lf 1933420) (lf 8389107757) (lf 8389107757)) (lf 1958121) (lf 9371648630159615164432)) (node (node (lf 32438747504683) (lf 130851011411976) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249731208) (lf 127555295051826) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507057660081) (lf 7822320290746845429784)) (node (node (lf 3288719401) (lf 97866064740366) (lf 3288719401) (lf 3288719401)) (lf 117661972979858) (lf 14020088513050675347548) (lf 6420223629252828135454)))) (node (node (node (node (lf 40134926016521) (lf 9298059819944828796958) (lf 40134926016521) (lf 40134926016521)) (node (lf 3892756531) (lf 107761669537806) (lf 3892756531) (lf 3892756531)) (lf 119311307530389) (lf 14093884496544365527102)) (node (node (lf 46731190542357) (lf 9298086850338686091310) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 91269531746326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3440993)) (node (node (lf 99517413531813) (lf 8781289765007005958152) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 134151425392676) (lf 8523341871) (lf 8523341871)) (lf 132506789159081) (lf 8855337954478412857360)) (node (node (lf 59926403915789) (lf 6272568601973985820684) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9224317900536851087428) (lf 130305886822541) (lf 130305886822541)) (lf 1135043461982617780) (lf 8855148809891132719132))) (node (node (node (lf 42333143965709) (lf 9371729708147047514152) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 9076743918260092289038) (lf 64324987297813) (lf 64324987297813)) (lf 1761367) (lf 3440913)) (node (node (lf 30238650343447) (lf 9298086854736732602422) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 9224317875248083648534) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 3441021)) (node (node (lf 1384489) (lf 8781325793804024987656) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 8560235097389424853030) (lf 1564857) (lf 1564857)) (lf 138554573168812) (lf 8855139800492854706200)) (node (node (lf 1433647) (lf 8707664920497642422284) (lf 1433647) (lf 1433647)) (node (lf 130856783569038) (lf 137454792163436) (lf 130856783569038) (lf 130856783569038)) (lf 1144050661371592886) (lf 8855220867485170778140))) (node (node (node (lf 43433863553039) (lf 9298086847040151207976) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759956) (lf 8560027921910960783380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401625) (lf 3522847)) (node (node (lf 84122774184073) (lf 8855401035659521736776) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 115460666966066) (lf 138001260109995) (lf 138001260109995)) (lf 778329) (lf 7822104113566684741648)) (node (node (lf 97318121824393) (lf 97865662087176) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 134151828045866) (lf 1646665) (lf 1646665)) (lf 17114718383) (lf 6715398552731947221016)) (node (node (lf 105015105904783) (lf 81373390077966) (lf 105015105904783) (lf 105015105904783)) (lf 14027399313) (lf 69277555056698) (lf 8855364982673246896156))) (node (node (node (lf 97316511015053) (lf 8043600165833586163756) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855654) (lf 8707809040083765051412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241869907) (lf 3457353)) (node (node (lf 120956816359564) (lf 9372081028500401651824) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685107357) (lf 2048122) (lf 12685107357) (lf 12685107357)) (lf 1958055) (lf 6420223621556246741008)) (node (node (lf 102816082665643) (lf 8560235080896750436360) (lf 102816082665643) (lf 102816082665643)) (node (lf 639052) (lf 135251876560946) (lf 639052) (lf 639052)) (lf 1085498367919390896) (lf 9150503878454858579992)) (node (node (lf 7583703081) (lf 134149948997646) (lf 7583703081) (lf 7583703081)) (lf 48933972369477) (lf 139105067245805) (lf 7822176178857304195102))))) (node (node (node (node (node (lf 188425) (lf 7379481342685233922078) (lf 188425) (lf 188425)) (node (lf 16174686383) (lf 8781388847497343172622) (lf 16174686383) (lf 16174686383)) (lf 46734814781461) (lf 139104664527037)) (node (node (lf 936845489248256140) (lf 7896161321232462676012) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015642841255) (lf 97866601611286) (lf 105015642841255) (lf 105015642841255)) (lf 138003676356819) (lf 3375445)) (node (node (lf 105014031999119) (lf 6567671468958578475016) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 135255768875116) (lf 12684992669) (lf 12684992669)) (lf 66527500509225) (lf 9297915697060171284496)) (node (node (lf 95669055742090) (lf 9224434961141814099976) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448781) (lf 9003083062545895768114) (lf 5436448781) (lf 5436448781)) (lf 68727329169461) (lf 8855401009271242670104))) (node (node (node (lf 92369178460297) (lf 9298113863140357341214) (lf 92369178460297) (lf 92369178460297)) (node (lf 102266796671155) (lf 115458251046926) (lf 102266796671155) (lf 102266796671155)) (lf 117112149942421) (lf 140204578824415)) (node (node (lf 117108257235091) (lf 9298122879135705120814) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639465) (lf 97866601611286) (lf 3825639465) (lf 3825639465)) (lf 14832804045) (lf 3375473)) (node (node (lf 12081004709) (lf 81372987424776) (lf 12081004709) (lf 12081004709)) (node (lf 17114325179) (lf 97867675353126) (lf 17114325179) (lf 17114325179)) (lf 68727060930605) (lf 8855391997673941401616)) (node (node (lf 130303739125925) (lf 134149814779916) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815628) (lf 134154512400466) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 69826975031351) (lf 7379454319987958022172))) (node (node (node (lf 112710479126669) (lf 9297978760649094119464) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517816152213) (lf 82473304375316) (lf 99517816152213) (lf 99517816152213)) (lf 135804250415255) (lf 3408153)) (node (node (lf 118208171548823) (lf 9371900852629469298742) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576115755) (lf 135251071254566) (lf 34638576115755) (lf 34638576115755)) (lf 14967070935) (lf 3383707)) (node (node (lf 31338833174537) (lf 129751499767816) (lf 31338833174537) (lf 31338833174537)) (node (lf 104466222612656) (lf 8707664936990316838954) (lf 104466222612656) (lf 104466222612656)) (lf 69826572574767) (lf 7822131139562495524888)) (node (node (lf 61026049810471) (lf 127552744914956) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 137455329034356) (lf 7583965257) (lf 7583965257)) (lf 66528440295481) (lf 8855256896282189807644))) (node (node (node (lf 783713206245908618) (lf 9371900844932887904296) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772796967) (lf 7748398204264028389396) (lf 31339772796967) (lf 31339772796967)) (lf 14564384981) (lf 3522871)) (node (node (lf 828746454143238280) (lf 9298122896727891165262) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998078634) (lf 137450899849266) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1827037) (lf 6420169578360718196752)) (node (node (lf 128105521160357) (lf 8707745983091911983112) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 8781596028473365381162) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761) (lf 7379517368183718068248)) (node (node (lf 8781505959783715651750) (lf 8559955861018387841038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5772050515) (lf 139654890217658) (lf 9371900838335818137628)))) (node (node (node (node (lf 319511) (lf 7379517371482252951582) (lf 319511) (lf 319511)) (node (lf 11879653521) (lf 8781397854696597929998) (lf 11879653521) (lf 11879653521)) (lf 64327135043605) (lf 1139548160517701820)) (node (node (lf 12013707411) (lf 7822239238048180518958) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 127553416003606) (lf 135801968418983) (lf 135801968418983)) (lf 137453853434066) (lf 3490133)) (node (node (lf 122058542669974) (lf 6051171642093026263048) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564735) (lf 91270471270436) (lf 1564735) (lf 1564735)) (lf 65977744687144) (lf 9297942718657935556624)) (node (node (lf 26941055131661) (lf 5534662810227242549260) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315496973) (lf 130855037943876) (lf 7315496973) (lf 7315496973)) (lf 68177573347380) (lf 9298239960631389061144))) (node (node (node (lf 900812294652559497) (lf 9372026940224896368670) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 134149948997646) (lf 1482805) (lf 1482805)) (lf 134704738771093) (lf 1148555360443547838)) (node (node (lf 117110136348821) (lf 7379535399074901999670) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 127553416003606) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3506545)) (node (node (lf 3691372583) (lf 6051207670890045292552) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 115459861659686) (lf 12819226783) (lf 12819226783)) (lf 68177238007852) (lf 9371909838938003128336)) (node (node (lf 130304007577741) (lf 6567788564747913576460) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 130857453863016) (lf 7449862223) (lf 7449862223)) (lf 17114800375) (lf 9297915703657241051164))) (node (node (node (lf 918820095555379338) (lf 7822320299542938452008) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702591025317) (lf 1212436) (lf 134702591025317) (lf 134702591025317)) (lf 135804653068439) (lf 3375389)) (node (node (lf 963870386419859607) (lf 9150566947541339553850) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104750433446281258) (lf 127554758180906) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 14967038159) (lf 3539327)) (node (node (lf 57728185999369) (lf 9076536749378697986056) (lf 57728185999369) (lf 57728185999369)) (node (lf 5637734469) (lf 8707746001783609655338) (lf 5637734469) (lf 5637734469)) (lf 69276749652014) (lf 6420223625954293252120)) (node (node (lf 97318524510375) (lf 135249326424076) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 9076861049233799479378) (lf 14027448521) (lf 14027448521)) (lf 136905641238745) (lf 7822320292945868685340))) (node (node (node (lf 927837191354310794) (lf 9298239969427482083368) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65425170161715) (lf 115458653700116) (lf 65425170161715) (lf 65425170161715)) (lf 14564368585) (lf 3375425)) (node (node (lf 1286173) (lf 9298122900026426048596) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 137452107808836) (lf 8389107771) (lf 8389107771)) (lf 1810641) (lf 7895909104260166680592)) (node (node (lf 8560118005452542083208) (lf 115457848393736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 8707746006181656166450) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107241) (lf 8855256894083166552088)) (node (node (lf 8781505959233624260750) (lf 7748308128972945932302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 120410819158163) (lf 2072701) (lf 9298239962830412316700)))) (node (node (node (node (lf 4899282953) (lf 9297978755151535980574) (lf 4899282953) (lf 4899282953)) (node (lf 32439284441139) (lf 7748434229762512535566) (lf 32439284441139) (lf 32439284441139)) (lf 102762974726248130400518164) (lf 69826975227967)) (node (node (lf 14161436819) (lf 8855337970971087274030) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 135249997512726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369941) (lf 3473755)) (node (node (lf 2953117733) (lf 78074452492296) (lf 2953117733) (lf 2953117733)) (node (lf 4228309023) (lf 127554355527716) (lf 4228309023) (lf 4228309023)) (lf 16712016041) (lf 7600959357463881646096)) (node (node (lf 59927477723179) (lf 6567707499954620760076) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323533) (lf 8560235113882099269700) (lf 130306155323533) (lf 130306155323533)) (lf 138555110105268) (lf 7600770212876601507868))) (node (node (node (lf 93468018966667) (lf 7822203205952626606120) (lf 93468018966667) (lf 93468018966667)) (node (lf 64324987412501) (lf 8707809036785230168078) (lf 64324987412501) (lf 64324987412501)) (lf 8117540287063797563540) (lf 3514795)) (node (node (lf 954862087519248530) (lf 9298059833138968330294) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622761) (lf 8781596017478249103382) (lf 12416622761) (lf 12416622761)) (lf 6376087631) (lf 3375485)) (node (node (lf 12282306727) (lf 7748308125674411048968) (lf 12282306727) (lf 12282306727)) (node (lf 466993) (lf 134151559610406) (lf 466993) (lf 466993)) (lf 132507057627309) (lf 6715317487938654404632)) (node (node (lf 130304812884109) (lf 7231925394598193938444) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 130857722298476) (lf 131406606491791) (lf 131406606491791)) (lf 17114783959) (lf 7600842270470639566876))) (node (node (node (lf 1171471) (lf 7822347321140702724136) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 135249863294996) (lf 134702322458773) (lf 134702322458773)) (lf 5973401685) (lf 3522845)) (node (node (lf 10330573028832560988180) (lf 7896161336625625464904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 137450362978346) (lf 105015911276715) (lf 105015911276715)) (lf 14966972575) (lf 6715299469142098378768)) (node (node (lf 101716168335525) (lf 93467615510536) (lf 101716168335525) (lf 101716168335525)) (node (lf 13691846853) (lf 127554758180906) (lf 13691846853) (lf 13691846853)) (lf 16175194319) (lf 8855193843688383250456)) (node (node (lf 105015105904807) (lf 8781596011980690964492) (lf 105015105904807) (lf 105015105904807)) (lf 16174948557) (lf 2056315) (lf 9371846795140289593372))) (node (node (node (lf 10035389090457605750792) (lf 9297942734051098345516) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65425170161703) (lf 134150351650836) (lf 65425170161703) (lf 65425170161703)) (lf 14564270233) (lf 3506497)) (node (node (lf 10478164998020038557708) (lf 9372081013107238862932) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8389107741) (lf 1949806) (lf 8389107741) (lf 8389107741)) (lf 2023657) (lf 7379409277394614468624)) (node (node (lf 3087368235) (lf 134149546344456) (lf 3087368235) (lf 3087368235)) (node (lf 1044953874296242312) (lf 129754318340146) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132506789224625) (lf 7896107267041817853976)) (node (node (lf 7583703087) (lf 107761669537806) (lf 7583703087) (lf 7583703087)) (lf 119860996235410) (lf 14020088513050675216444) (lf 6715371534432717832222)))) (node (node (node (node (lf 40134926082057) (lf 7822347315643144585246) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619602099) (lf 7748515294555805351950) (lf 102816619602099) (lf 102816619602099)) (lf 121510330785989) (lf 14093884494345342271550)) (node (node (lf 46732801187861) (lf 7896161322331974303790) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7231889371298733047830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832853205) (lf 3473761)) (node (node (lf 98967590600869) (lf 9002650693891923230728) (lf 98967590600869) (lf 98967590600869)) (node (lf 8523341855) (lf 135250937036836) (lf 8523341855) (lf 8523341855)) (lf 136904835670185) (lf 9298059812248247402512)) (node (node (lf 97318390292645) (lf 82472767504396) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 9003074065242245660740) (lf 130306960629901) (lf 130306960629901)) (lf 2023543) (lf 9297870667660967264284))) (node (node (node (lf 41784394776589) (lf 7379517376979811090472) (lf 41784394776589) (lf 41784394776589)) (node (lf 101716973740197) (lf 8781695092272004923406) (lf 101716973740197) (lf 101716973740197)) (lf 65426915254355) (lf 3457297)) (node (node (lf 47830836387863) (lf 9371873831031705026614) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 1343524) (lf 16711622825) (lf 16711622825)) (lf 6376054815) (lf 3473789)) (node (node (lf 31338833174565) (lf 91268592222216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564849) (lf 8781596026274342125606) (lf 1564849) (lf 1564849)) (lf 131957301805228) (lf 6198817661073102192664)) (node (node (lf 26941189349415) (lf 107761535320076) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 134156391448686) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 9297942725255005323292))) (node (node (node (lf 5301985295) (lf 9371873823335123632168) (lf 5301985295) (lf 5301985295)) (node (lf 9002839869819446395028) (lf 91269397528596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973385289) (lf 3424553)) (node (node (lf 101715094462601) (lf 9298122893429356281928) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221098) (lf 127555295051826) (lf 855787295844221098) (lf 855787295844221098)) (lf 761945) (lf 7895891089861657165840)) (node (node (lf 101716168335497) (lf 8707664918298619166728) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 135251339690026) (lf 44535120437257) (lf 44535120437257)) (lf 1144046262788145326) (lf 7600842268271616311320)) (node (node (lf 131404458746027) (lf 6051198666989325418510) (lf 131404458746027) (lf 131404458746027)) (lf 16174948497) (lf 68177976049722) (lf 9298086840443081441308))) (node (node (node (lf 114908697059469) (lf 9297978762848117375020) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 9076743921558627172372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376087635) (lf 3490121)) (node (node (lf 120958896808084) (lf 5239505895649074839560) (lf 120958896808084) (lf 120958896808084)) (node (lf 16980091067) (lf 127557442535506) (lf 16980091067) (lf 16980091067)) (lf 2023591) (lf 7379454313390888255504)) (node (node (lf 96218878664843) (lf 8781596009781667708936) (lf 96218878664843) (lf 96218878664843)) (node (lf 737356) (lf 137450899849266) (lf 737356) (lf 737356)) (lf 1085498367650955440) (lf 7896134288639582126104)) (node (node (lf 7583703057) (lf 135249460641806) (lf 7583703057) (lf 7583703057)) (lf 48933972369429) (lf 139105067245789) (lf 7895963155152276619294))))))
set_option maxRecDepth 524288 in
private def p21361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340e2b1850c949b2bb42048a4c99e309d46784011802218ea680c36f06b133ee6678ceb99d62b0c67d8abe9973158c2a7837f02f614b4309847b058632e267fc52d0a9e33f62f786130bd133ee0ca8cf982ee071c57b467d8282045a30bc47f075e0e020a7c56306c6126c0c88197071a053a24dc1c90c2e153a1b1c56302f205dc29785310622070c24d82ef029f0e1433c869b0b8e19f4284850b029e0d8a67bcb311996254267ac37d0a9214c2424c19510912ca613b826b0cf11a16342869a94130b0c653423987120df20e0c2e90622282459482cb038208e4335c66b0ce12f5e5eb85f70d721aa2675c4f519d533ce06e802c99e308d410c4ceb99d62b0a677c35d07f60d62675cceb15e533b6161822699d7327455f49c7938e2f6c514484997c22122674c1950235339e03d802a982b0c1460a484982f214cc161884899cb0dfc1f48c0587060fec1ad42ed8cee30141764ce3831a338c09e812299c70e0c294835706ba1432670c38306b60d5c1fd835d0a49337e1b08942823f056408f4cdd845e336e2e0858c99b309246078c1f181a049a4c2c0051309335e169822a981f093c6074cd5846e0862669c251024d33461cd835a999f13f457b4ccb832a332a3afc75f02752a6e2208a9a999b0e2420383509997053408b46b382f2046c16186b28d1f07dc3474cc986121842663c2330431331620483e69987024c146822c99830bec0dd4cbf880a0f9a65ec0dd016532ee13a821d058632a265cc5ef0bd132de0cc838f191205e41bf8cb58bde0b0c23d85ea99671704204858c9963086c0bc822f031a049a645c38906a132260cc838f0a6514962e085890a4a1422640c38306ad30c61c7837c982f0e241a6475f84ca32a2363c09304591aee117811a8d6708bc11546ad8ad21a96355869a8d4730c43af469f88c2322a34ec093190119ee15b8c168cdb19ec33646578cf6195a33fc6a30cfd196e351865a8d0b1ab4342468b8d661a2a332c6b30cc919ae35d866a80231b1c00844e58d4a139234dc69f09c91a6634e84e48cef1a6c272463b8d32139219cc6770671004631d8010892b0f1c64442ed892a0bb21b9c46f06e530a61ea8c2884b70adc12d4caf894a02a2612c307184932b61ae85088cbf1acc32f48498bde17aa33cc33909ca212433c4cab886a0d6a654c5ad07d6184c653c47b0bd919be3378338994b0ce433d86789947184c2f64ca1806201ec0284c9f80f601a264ec143077b065408b43bb89020e020f7c3bd09d60eea0f4c1e9067e07ba0ecc03503b116ae2e085aa9937017403086fa993306540bc45e18c2a178264bc19302f1325630a855299270eac1be4c91833205e2647c159024532360de81769917027415480da991307f4282856c990f082c0434c85899618ca641c4d108a1038e07180b499030a24116832501910dde1ef821301110dd61ba84f106ed31fe1ea84a109e531f61ee808698f7164c254860c98f3082c0dd4c77812e0fe263ac2f70bf131ce26c833309ee18ca638c4e709d60e9a637c469099e0f3c2794c5989ca316408242ed85da03ca636c53906b503de179803b01ed31ae11a823d14d51a06048842907ed18fe272863f01ad07660ec818a8c87190c33d868098d31abc320c6a30c81319e21a835898cb127462e85fb0cbb1b0432ac6a30ca918e631c865c98c7087c1704c61806a000a339c33901b219cc324c6b30c911a3e33983388c7b1924359863c8c6f18dc34746678c72199a331c6c70cc51ad635a864b8d46192a62fc1f70ad9317617b80f698b702441fa4c598cb21a6231fc6490d661a7231ac6350c7d315e35386598d8e1962621cc430d15194606d865101ed31560ac812498a7037404680cc98a30dbc1ab4c4f8c72190a626c2c302f1312e04b80028ca3194435d86468d5718d4355467d8d5a19f2624c0330005198631c8660988f05a40914045808a000a622c1ff079615b235cc6bb0d71310e35986bc8c9b18e43264c41823a05aa61fc38b06fd30f611e811a987713542794c39894a040261bc32502210dce1ea8372986b139430d86c50d3102a618180a901fd30ce1fa84889863017402d8740985f08040dd437386a60dca616c46f087130ae1ed858098530d4c25383a2984f127c250835a8ebf1d1402c875e8ce319c419c48958ac6154240cc0c30ed1201e40c805d00b6201a40cc81900b22252611cc230671212631c86a49063212418e8830984b12bc02581008d131aec34446a18c6e1a842724c238cde1b1636386c4984311d42e94c1f85b20a1c1134c1d85b20a1c1164c1b8a3e175260cc209060204740dc425b823a0c0412d4c17860208241a34c15895a1842609c32105bd30461268c0f82ae0492606c1b103560d1a085c3250215301e17b8c06981712f430f46698d8e19a2604c2dd0315301e24e833901ee19c4602c6bb0ca119d62b583390d561ab433a469589ca1a5436386988d271b1c34946838d4e1b1c3414c0384ae049a600c23502352ffe20283e88a8f152c2a388ba97fb08bc10d4bfb838e05da5fcc08d00052fde11a8bf5828604625f9c09507e92fc61c7837e97df02440014bed84e608725f5c23504352fa611b821a97cf06340bc4be587060dfa5f1c38317c311ec1bf4bdf87120dfa5eec03100f601aa5edc03100052f660e3817a97af0f1c0fe85050ad5) (ReplayFast.packedGroup 6 0x2e044e98b3d011e33646168c2719d516861c1835706ba0d6c1fd83e707d211041bd85a115be024c547490b82ea09ac653813f0006242c0c68199024e048c09e89fd006226844d282490ac6142c2e089a693fb27d44fd82490ac6142c2e089fc921704fc001817504d605dc67a838f142e00c44d089a51216338412489a6942f05dc67a8ca7027e33dc51a8a1719c2242c1248a3a99ef0e0c1ab835d06b60fec65383e707d227ec1bd85a082eb09ac09f8cf702ea2bca67bc26b0bae05dc67a838306ae0d741ad83fb071a070c0bc82c7058a0d2467b8aff0ac63384284852f0b8e33ee2fb86718d7219c267bc61707ce10fc6834ccb88820f9a2d0c5630a1216842a64363887e0d8a0bac18d19c6049c65c822f02ea086a653c3b103960a9e1538176993b0e242114c9380ba01da28fc51f0b3132060c68127045e0e0c295835b187b0fec2c74c2b841206ea611c07d02e1305e04a8bda97af043c0374b9785720abc08880c8970f0c04100834684ef17bc13b49938bda179c251867c84d709ac57b466b8b82143a2c5c4050b1d0b2e139821884ef17042c5426b9506264c09f85d702ee05ec0c68191032e048c09e8b41026209dc135866b05952d06139813090932124108835707ae1602596c24119ad2b160928aa5845e0862541c4fd158515f6106857c950300244b7499395ee13d44c94a2184722ba234ac6950905271e5ee896e93272bdc4c981bd196e271c4ebcaf313462ba411c83ab17ba247c4a149c789fa2b0c0e289f8932713f4561813f038a06f42918cb7132627e44d18bdd138700244a149938756156c1be8381070611ec1ad85ed0bca0b0c17f84a902f218440c68593024d254e611861c923f0d8460b490b824e08ac0c68c4c92030adc0b848ff849208a2424cc2b04220834091475f88823312309c00512a1059e0b3824d024914a60b3824f024913561ec8c8687df103c64542a786fa14a42a8413f827e2afa14fc097045904fe09f819502ee33d41c4829f054e0fbc04a809701221d7a1f7c13f054e06540bb8cf507120e3c0e58a1d17b626fa1c2c1c716550a9e14f813f032a05dc67a838f0706072c0e381bd02f20b0c2a185230b3e0a9c0008ac309f20d6c20f842507de17ac2f685ef0c2214bc19d83090616158c319805309aa13640378992854f06540bb8cf5071e0e0c0e581bd02f20b0c2a185230b3e0a9c27c861308f60e042a489c70a5e17bc1ab887b06ba0e1409d461387ee0fe42f585ed083e109430884d119950a9e0ca8cf5071e072c0e38a0b17b626c214fc13f032a05dc0e382a70b3e2cbc0ca8177037a05e41618543022e13e409e8ba10276158c682887a827f04fc3098b1a83830fec645413f827e13e43098195053e175c0e08b8f032a05e4161884907060d6c1ab842506ba23fc61e811b045e08cc2928b8691ff10942138a81150521ee2f585e7065a32123afca6d15522db4363c275198d19f618286108ceb0ad42e8461389fa04fa292c09704550a7e09f82a709fa2e9214dc29f067a0a6a09fc13f157d108e1bf847b07ee0fec1a843118122108c1fb413f8bae065409f81c187120dfc2998531069a0d4408d811709220bc42c38bd6827f0a9c0e0813f0622149427a8b8e8a4b065433e84f50a4a0e0c424452598a20d6c2138425125630f44c44311838213d4562427987ee11ec0dfc37f07060d6a09fcb89032a05e40bb8311037a13d459f867d038a06fc4bf8a39027e0dbc4eb8c8119262f720e0c59f0a4a070413c8500827f06541c78041007e322408b837d0a620bdc1e28143027e19d213cc19502ee07140de81790586212465b838310f609e423d83810756184c64e8a2117ba270a309c1950cfa32744b24279996e06540bb81c5037a05e4161867d0bda184c313862904f21d7c36383f900020254087806f193a2882363c59f087a119c2d6845304ca09cc363895b136e2f74509427987ee0fcc04a8097087a16b413c8273154921ee33e887b06ae0d6c2378427084a0fbc47f836910f123fe47f8bdb120230f448548ff923e30f4486487b837a19f429185ed0bd6184c31386290ebe0d5c2cf887b087a11a42d6845304ca09cc04a86c710fb26e45ed8a1490f70fe41f98bcb00020254237841f0c22043c185830900de13cc029836911fd07060e08b3490f3121424384f2838314945958849070606540bc82c30b3e1d7c1ab835b03820fb423485ed0c4e114c04a83f7083e21ea0e0c849070606540bb81790a46167c5e5887906f60704242848706b611bc43dc4f306d233da0e0c1bd0586065429185d70bda17ac1fc83f30c4e18a40008095012e107c087829f0c2201bc182830910f621f410b81c090f30b0c1c0847b0bd60fe41f980970122107c308830506122cdc63588788ebf0eac2ad8ca7070114961538525172e32745964525854e1d7c2928c9d174114960ca8177037a05e41618b3d12a621241c1835706b60d741b4836d07f614945a0843109e6189c2f685e7099217bc2af85610a5d332e19d863292a72cf4665895299d712a42f54a8187f6109c5404bcb884a0d6a540c52515011d7e1538b3f193a2f2a153c2a7157d0e1609e8d02854f33ac67d819502ee33d40bc81c30392185c08b811b027a0a9c1748385032a05dc0bc82c3037a1d7a1c2c385071a10fc33c4d07829e2bca682c5ef0a5d)) (q (ReplayFast.packedGroup 6 0x7fc67d456b83ee15aa6afc2b11abd346e0eb8d1a855b11941564569879615a20b7c49d1ad5029e23980a682db05bc1a2816c86d70dac6b84da7833205da63ac49d18e9317624e8c5c9b1b024c6d345c9864e1722025c3070095361e2388d8c866700d46c341138666044a60dc475183536de04b83f499ff0b0467f462f864e18ba682c4ad1a09149e23b85269b6b069c0934db3857a03a26d8c3091b5f12a430743cf879e0d5a6d6c42506b136ae194820303ce07b414e8297068e00d404982d1045619ec0c44da9812608a267dc3cb00ea31a42b4448f830e00d467d448d891e139c2464cfb800203746298cfb0191369e14882289b4b128c3064689857202b412e4631836a048a2b5c5490ad517262f184cb0c610ab615685c88c8f027406d84170d12191a339c465055a19ca2fdc49d0bf5368e24985f48d4b0f2c3528c449b4313ec2bf4d9f834e06126cec193023519b633686c28ad307fc2b446ad83fe0f2c35645ad8c2a16b2329c65300f1193e16686690c9d366e117859a9b3312041bf4d9787620df266cc4c519b1029e05380e8813f027c1a84d95894a03fa6c9c2d1045600040c44d91857202b46c7c47301d9139627a86328207116425d84e48097012c0814d8d857616442ea4d8b8416022a6c4c42b086213ca6c3c1e10315361618082589b0717f42f54d8189420e9a1e8c55707a215fa6bfc1b51aca0e7468cc53f1a3215026bec3fb016d35ee2028cda9af309242cd4d7783ba07441a34d75846635ce08d821b031a0b0c0c44d218642049c69081249ae310641ac4d6f85b20a2c14f4d6d849204926b5c2f70bed35a60c6811a802b028400a834e9acf0d841a74d65836a049a6b1c24702490ea60b2834703460ea40c44b3d893e131c59e4d61804e00b41ee8c869abf0abc0924d5d805a009c23483dd09e5356e0ff83cb0ad518f631e80769ab3016418d810489b30ac4101813302e1044e26c81128c2700343094d5782160c94088844b099a0fe263dc1b3035a0d1a636c30518f51676636859c9aa7354c15c81249aab00cc0d281889aa7009c63e89fc9aa3182c30884e7094618cc2f64d4f942a0ec45bc4d4d8312062c0d1819f1a97075c1a34a17834a285a675c1a70a7d285e0c3818919d6285a317c4cb0bc618ba6a4c47508e20d626a3c4c709e611a4233835898df31bc267835908ce13ca69fc38b069934de0d385408a5b134c2964a17834a285c69b8d3f024d35164d285f69a8712041f44d418312061c09181271a7a0be46a04d3f85f234fa6a0c3231a7f080c1a34103895e040a69ec127056e048a69dc165024934e61b0834c9a6f069450b82b7024d34d6233845287b70f6c2bf4d33860a3452698c1591a5f048c18081249a5b068c1a1833b030a062401a8127024607b4182815b1a290ea617c8126874b0ea427783a49a5711ac2ea4d2982be04ea693c309068d34961d883809a4712841d14d218562347268fc18b030e347610482fb068d346e09d832103153466182853518f60d6a68bc53d0a7e0c14256860c9a2b1504689c53d1a230f5c2bf4d0f864a13340874d0d8492089a685c03100f63284027830701fd342623585d29a0f025422683f498370afc60d4d05861214e43074d0388f20b040764245848a089a67fc47901d133ee2698c3699ef0e741ab4ceb8066061c191818885cf128425383f685cb15bc29f426185ca0cec173425f84c20d0412f45798afe15e410381a1030d338e164821a99c310241f44c35898a0c7c61a4cd9863e18725c0c4c5063e19e23cac79b017a1cea39bc795017e1cda59ec3ed09112c1603d80288ca718d43294aff827a143a1a5c38906952b7e0bc852b0bbd294e3ff885900b61c0a51dc0ff00a90fae22083ea9443072c0bd4a17834a048a4fec1590059275e164817a93a708f408c49c7835200cc0c349a787160df24d2c6b90ced26861648bec9283064c08b493385920872485c2b50ba5185e34d86990c6a192403b833701b5171e07e8101060602d22e2c4ab05fa04022d0c49f0915162e18381ba8a5b0cbc0884527804a0af4076449b8ac614c21c6c009001e24ca0bac5c10a15053e0a784f902e90726102808a82eb04fc0a7826b02ea2cbc0e38177031a048c0b48a8082eb09ac09f8175071233341bf847b039205dc0bd818d058633fc2938127045e162c5278c0315f10e16004800f1269072613581c7158505d609f814f02ea07240bb818d1656048c004816912c10d8e0048940839309ac0ba8384829f09ac0a783630712072411c83ab0712329c0de8cf503322e8448f8a27138e27121b1c175029e2e220e4ccb91741070e049822a829f05d41358ca7038606640a789f915e6275c0de8cb8829f28841c4861706f6053c57941c384d6185c0bb8cf5071228841bd8af306c60faa0a7c3eb087e053a0cbc46d01d905d609f826b02ea065c0c6812302b605a44e18ac2832f05dc0e3819189f22b0a0bac26b027e05d448581c3031a06440cb8127024604f40e48aff0ac6338c285849b0a5a0df41bf85c70b8a124c1d783ad0cf1072630b85a106fa0dfc1d6847d0392158c285849b0b8e171433c41c995be024c0478249151e294c3af8b048387242c0ba826b027e175c0bc81770586071c0e481c319ea0e0c1c7838d06b60d5c1ae85a11342158c67085090a5e171c1778cfa9343) (q (ReplayFast.packedGroup 6 0x166a195c467095213ca086c32b019a0432306c3050c193b1e763810f819a043a772caf11dc7120457e40fb820203ea770c3d7074512be10581b8808f011c2574edf800208aa0d2c033034a060a76ec19f1db705840914eb584923ad22c5c2090b153b6610581229daf10841fb4dd5855e375207cc2af1be603e46044ed58bfa360c2f384cb093e1222255c0dd1ac1040605880b509560402769c0ad01d1074e0ef81d29da30a1c09d4ecf812e0fda141c23f05063712766c24902413b2e27c8d149d930ae40644ec78126043a762c00118113b0e195822c9d8313b42294ebf8346062275bc1551d6d3af61ef857e8d9f12c408046678cce1b3a75dc4ab01fd12be25781009d730a3409d40ab815603fa75bc19f02453ad6690822a9d67166c2ca84750576174a758c0ed01913abe21283f48297052c08c4b3f855e0ad42cb41c5838a072c59f4a67880a299a6b1c1691ac53ab612b8124875305841d446478932191a6b5c1391ad5354e1a28d528ad70f0c2b541d383a60d1a184c209061206ea754c2fb05bd3a862fe85e49d1b0e2c4e84e8586fe0e2c4d84e57834e300a50bc033142d1ad60b481248a0f00d40c4417b9d1a3a9c7468e87080e141c55f8e5715e605ec6668ac315ea1ad41b083510716268c73bcea11285395e27c8ac302f73a340bd8afb1d0e101c7428273199a2bd45f68cd505862be472b83e882f73a342838abf1d0e101c04d82151d0a13ec57b8ea90a4639dc27f8acb1586071c5fd83e902f6063423d82c3024e34f46c185eb1d570c1412e4ea99d1a39cc74345079d1a3aa45798e870466101c742850706a2046c6668af90706063474a8af49d533a3474384f715f63a6c0c84ea79c662b6a752c38b06a13a8e5a2809315413a860ac86309d3f069c2fe853c9d3b093c69d4e9b84660b2a74ccaa1011a2992748cd3102b2323c0cf8e909d1b3a6470e84071d1a332c57d4e999d0a3a3457d8cbb888232ea552caa50b3539f659b84f917612ce673e8b389d2f063474ac5fd0a810b3633482cc9d0b2bf474284071a853a4e092812702ae3032748cd1b068d3a3e00389429d1b003c745c4ff15853a167438e851c393a260078e87949e02345454e85801e2b0c27f8afb04ea11042d68cce9d0700345194e7f9cfe0fa2740c5cb0b292a9e0078aa69cff0fec6cdc21b1b36177a73ec4f9176539ee27d8b7c9cf300345914e7795ea392c55f4e7582d218c2739cccd15e939c60078ab29cdf09246b6812702ca303416c8e6d85163432735c1b5180539a62778d0a9ccf083c0444e658bfa360c2f38d15067e3212731c2491ac925fe002897e9cb3165c69d8e589cc3071451c4983800e260a71fc5fd1c7e360a72fc5fd0b35397631c8c11068d396e2028d669cb311c42e94e5788f6360a72ac15b0245394e00081b50c62008c028450f845e143c2cc4e51827a18c2727c693088539360da8ca09c9700046a0c1a71a8139262408bfe9707345c0934abb9706024c55d4d73800235ca563c275158d295e580809114ad2a4e5718093152518e60d18cd28c3f187c08286390d9d391e0d281269c8b049c6d8c5991b62165a721c5990b2e17fc21b4e41800e251271fc5e51c7b0c9c3194e3b84a6049a71cc00d1ae138de2cd85951c6b0aec6844ac7952e09c45634d9b8bde366a2dfc5bf0b2d38ce0498a8a9c6300344fc4e2f951602545784e2d953a00344f64e2b801a285258ec237163938a60a18e029c4f0874097817a9c4b0be412e4895839a225217ec2fd01f5141e207823d0a0d299e2078a669c470ec45d24e218722066424d4e1f87c6053a70ecadb011e293a70dc00b13c938660078ac29c2f09945524e138706126a1d0c4ed09e20e846854a8995b2024c5444a8d951a025404b8a86948b291404a8e12948b2a8c0488a449c2b17bc2c74dcb95d60254544411380f637b2085cdcb0216044c2f646b5880e0d3a156c2ad0d6a0362528ce1501222942336c66d0599385652880951485384e0468a66951b2a340498adc94a329440468a8c9c2318842f64e0f82862502706c39106a1382e0138c7d005929a62038a689c1319343614e0782a219843584a69880a29a2702c46f08e62c12701c2330231143e2df850e99d308cc6744e0180f6009a6ffc07b009937f606980a09bf7050c4e94df9801e282a6fbc007122d37d611b80a095572aac5564df180f637c26f9c2dd031137c65828db39b6600aa6f7c4e709de0ee26f6c0e7004d2aae003896e92c72aac0038962926f003c49b4deb881e0d426f3c0011bcd37a6202840714ed379e03d8bdd00d23796197810e9bc7354443d40e781ce03a423b802a9bc3013402884af01fd377e26485a09bbb0aec2ea443b88ce10ea6edc5f10b1d37662f885de9baf097c13182dd055e0a7a07cc329170d020e1cb808300a1014e1cf80f900a5375619083469ba70bf407f4dd184ea08626e7c4e709d210ea6e6c4ef09e210ea6e5c4cd021937262518608836f06dc0d783469b8f025c6e3450782320d3c283858c9b8f0a3c1144da9851a36a24f8c00f13e1371604b82289b870b0c2924dc1801224626dfc009122d36f622283f49b770b742924db989022f7a64cc2c9193136ae00789ec9ae3003c4f74d6b856236aa247c48f0309191e230864682070f040814d5382b2354a632c2f718c90f3e1e683ce99f7) (ReplayFast.packedGroup 6 0x14f41eb85951ee61284279846b1eeb316c2444e658932125c3f54cd988221a1c31b86c50d8217d44148cd911f515e62bf833f0af20b7a317c5fd0a7a18bc2aa8e649ee7397c12a85fd0a7a165415d8ea11b060c9c1a385710b5e18ca7b8ce950bfa14f41eb85951cbe0aec2748f711d4218ac3138573068d3dc627484e71d2a17f429e83d70b2a397c15d84cb0bce0e8c28885d31b420cfc10389c705bd3dbe0078aac8b930dbc68086b502d202b4017447386da0d64239802885230a442268dc518ee36dc2e484f71b0d3db678480f91b753b1e2668ec69ed70e3c24d4eeb99ee0e746b281b50c620da41b68eeb0046015418180af1d753b4e15c8ed29ca733dc1ce8e529e370b6c1a34ceb9e1a14746754ee98ea23ba478ac3dd06ad3b7e10183290266079a6f2cf471d7135f60b4836f1e29302e16e8edf181117fe2fe85ff074d299e2fe83571d2a3c6c29d45db8bb6154a035c0691bca01aa530c0011e4d03be020835101de35f23b9c141029a29823a6c77301861d32427ca67109d199e349864484ff169c18c82a30182302c333827e9817169c6054f01879219da649c0bf0182204a534c7c30fc2169c3f3496583ca01ba313c6230c4e174c1a2857e92530c6c2624925842205aa491c1f50032324a48ec929124a248a41ec96502f625f225ec4bb097a217a160c4790582174a418c83106320c5441e47758eea3c0438c4775803a00643ba472b94d21c4c02e854b0e5628fc48e81490ff929a6433812b118d1cae18d854b098a28fc48e81490e7d1c4e39586f90dba1c4c18e80bd0989298e5318a6916d1035e04e80d698170c646054f69897a21627b3c31f0c353d9611e8cda9227003448945c9853e16f427d85c89ec710941fb4eff84ae300c7568eff0b31090e1218cd68ca707e43294f61836a0e5c74a444f87aa0e9a223c447089e13ca7afc4f706f1111604a844501c203327aec0dd01913d6e1928dc69eb3092c1144f57848e35927aac0011806095c2148043016d3d4e123822b1a4208a27a8c2471b513d3e263848a9e9b023c31e4377859205e207fc05501fe1502044c37701120f6429f4f4b812e18f2512c16302450a7614e8155068d288e19f828702e10a6614c833b04b9287e5118a251c3e287a7a4caa9001628727a3c23f170d11de23b84731e8b13c427683590745035e15180c101ad34ce1a38c7b1a66049a2fbc5f7188610426eac2f91ba905f60be82231d513d0e26483cd09e5347e1018345067e347a685c3531a153d0611b82ca9e7f075409d4f3d873a31426dec41d1b790ad615a85b51843145461049a78762269a79dc21f10f53ce6092802d1da60d621e9c06707a601ba66fccdf15e53cde06e8e07805a009c1ee837095bf0d844b745c785922b7a059c5c70165318e158834696330be41908c628ca703dc01d86528a37084428d8da092630a84095827e8d070f0458c463f8932027431f42e985d2176c4a9461f892a00742828e06898b1314030854b0c3d15ae2b58061063624c21d9c3c30a9215ac34183b284fb186c333827c9d6b0b642f6832d0459118e18b84c302090b8600d82a308c60362130c2e104c20c8c0c34e19883e0d6a6adc00912f531a670c8a8a935b356c63489ac8c7b3ad447f40db8c7a036a34dc6350d353cd615f834683770bec1a382db037517ee17b85fa9e6713041e086a0934b12744d28c748a3b084428e83da9e6314646104f2b972a0b245a54c9b811a2f6a441c4cd022121d64418c9b10e9070e14b81c30539315e1e2805b1087130c62c40eb858211e407547f787aa13ca3a8c3d91e2d1cfe39f87f70eaa030c3a847f7817a02fc421473f8ffe1cfc06087f6963312ec1d949ad87963caa0cec9ad18ae2d640ce89b2935b2c644d68199162132265ab8b590ac62d6a62bc19503262722592c3190c3528362cd8c1a82db17540b681710412300a0e2ca0d038a2c922efc2f906460d1a2c3c21b07d2161c2ef4a5d833232242ec817887a70f4c774493198ae0412497c939125e050c4984a5994b2052452e492582862492797c36116d9299e5548aaf06c224d232ec39d06b50436086811081e719740794a6394ce2d342048a6294d329a45a84f2d803a01e2795c1ff00ed109e1a1834504b90c1e048842704f103ee00080dd0162010c18380fa8567032c06884730565153e2b1854e8963023406e80ca82bf05740af834681ff12c418580fe9e530d9c1ab4ddf87ea377c1fc4f27884a09e24d5c9ab00622802792c341056e0402233c46708a13c8e58182c915b93c860068a109e3f0be41a34f1d8a76150478dc20d07b53c66148822c9e2f01246c54f15824604941ab83590a6e148427b84710b220aec2e84f13835a3c46108812285670acc0764f0f8f2a1f12786c1a702453c2e16e822c9e130b7414f474f90661bf400d874e9e0f20ec42e806110053c162128d069e0731341154f01803e1b72216c42d086613ca77fc2bf1dfb08240b84efb894e10e277cc157047e0492693c125024e05546934ef79a92174a77ac2490b313b0e04b83251d8511b623680e89b8f049468e81268c17182c308848509523b3a695c0971de6371c6c382491a5636da779c5d31a1211c41fa4ef18c6632142688c7688db11b423983f49da711cc7694eef88da0342776c15b02493bae1ad83709dd3083c0454ee7823a)))) (q (q (ReplayFast.packedGroup 6 0x179c265848909da13bc25085d30a761884106857e85eb128424484eb07450bce18081b5036e0b6412c42df8cee1ae42fa42b588b23c0206bc45701ad095627384a11c7d081e061856a83e70a84095831504f507161988b8681570a84095861e80e73a8425084cd0911011e25084c709e500ee7508d830c563c7a010c5fd0a7a16542888e95038a3a842508e5f0bfa179c023853d07ae165415d85230b06175c15a85d31e8613cc2cf8da10a3616d42d984b3099a07c4103821300da008412582231ba6105406880ab007627b406980f707fe100c04e84790bea1adc35e86c10d8a192435080730dca3d9c37a407380e60f1406c82a90f5103de07b81f3103e016444d41f380b6017440440f78e421c4c38540d38d461b6c36980610da900ee01d83ff0806030404e80f70f121dfc06986de81ef1d3407b80c3186a1b5c1e2876881ef1b4c3a5874501a70f144d240c19e1e1cdc06180c10e6902ae0368e1b148d00ee12a8c930e8e030c3b540219d2a071475084a1056a3d0c2fe853d07ae13cc26685951cbe0aec2e98da1040e084c03681f1067e12cc2d985b509f6167c2f382f9058608bc29185830bae07cc2bc82df04b200044e3809b0156034461c83a301a603ac1a48c6700260d7401d802105e6131423c8499082e1a1c34886c50cae11ac07b887f1116201444282f510ed131624b8417188617d223cc7df0fe61e7c3df87c905eb0c64262402189e612cc2eb84df09c6115c01085f50d6e1afc36086c50c6a195423c82f50fda2c943e244798df63d9c39742f581ee21d403b403b8436353c4dc87d90e4200ec44042f385e6399424c84970f3e030c3e442f3882e1a1c34886370d8a195c36085f505e60bd423580f70fe62c943e4446b8e662c9438a42f590fe030c40242f391121cb407b87ea856b3a540e28ea1008e13a425083e3091107e673282f2838b3a542fe853d07ae165472f81c50942132c27985cf0b9a18ba0e2ce950bfa14f41eb82bb1b060be419383470ae615c40e285af1c7d07162748626808f17f429e85950a22011c2f585e70b5e18ba023c047087a071462d8af08157397c12582f90bfa165429e85111d2a0aec1a38571040e07e40558ea083f30f5c25082df0af2271c00080b2838b397c17c82c30bfa165429e8511008e10f474a83d70576148c2eb81f90942374c15a8db7043e088c16e82d9068e15c410882070426105476380cf08d601b417a81c5156e2a8c51089ee838b10f439f831d018603042e9874109fe071217ac43d1d8e36dc2fe85950a46175c17a8737063a13cc2598a6f08ea1dac36b87690ee20f1422b89a488eb0274649431d88aa11d418e446b89421324244441588f233fc06884cd09e50bd66db8ec700da033c4f78a49156e2a8c0e5875d111e02743da42b59d2a397c2fe85950a7a07e42508dd305f21444023843d07ae0aec29185d704b207cc274845508f211d46a482b50ae2155c27e83471baa0c94067812302e20bd41fa83a31bce38b418ec31d018603043a287430e6a104c3a5431d8e6e105425f80bf0ece1da418e8770882b20444078817082712ec18ec3c113490bd62508488856b0f5c788857e83e73a5472f85fd0b2a14f428883d70576174c28d8122808f3a542fe853d07ae165472f82bb0a46011c0fc84a103e63d0c43c84f30996133426385e705f2374c28885d30b3e13fc27d8da10a3616d40f8820704260ad40918258856b01b42eb822305ba0344074825514de0ad404e87ed0f761f6c3e2879b063a1e5426242b58ec21db43aa81c5825607120f9ce950bfa14f41eb85951cbe173c0f9834305f215fc2aa85e683e7397c2fe85950a7a011c0fc85fd0b2a1734235847508f2173c22a8e95094214f41eb8e5f0576148c2c185d70c5e179c6e982b5068e0f446ea85df0afe0c942a182f511de23c4443889f11ae1e0c3f088e31182208c17b81f3093a104a17ace6519b20bcc3f587ed0fa21cec3d987bb0fb61f143cd82f503e6104e1e082a317010bce04e87770f161e243bf85f51e661b0215ac1f10422081c10982551cca0ad446f88890f1221ac39687eb0552007c01d82f3013a194215ac5f50d7a1afc361868b0c6a104415a873b0f661eb43dd82f50552329418e87ec856b02743bb875b0dbe1d5401d83c91e59095647788f1110e218444f87830fc20bd4154831d0ce231d20fcc2bb1d42360c19382f9068e15cc2b880ab8b5e174c2748e3e808f17f429e85951cbe0aec12a82b508aa011c7508d83064e0d1c2b985af0ba5011e15a84df09ba115472f825501363a542fe853d07ae165415d85230b06175c25084f309961334263804711de208c47885f50d6e144436285d30b3e3d9a023c3d708aa128427984c7099a3d0c27184df0b06175c22f8461004217d435e86bf0d821a2c31a8655082a0d241d1803918ba104c05580470eb61d243bf86df00b607e403a44138fa214641b840218576237c44487891e623d7c055802100261fac329872c856b397c12b824b04aa026c74a85fd0a7a0f5c2ca82bb0a46160c2eb8f7309663dc41a48c67073a3cc428c859f0c4613fc7508925099a131c2648c391b420ad40f8820709c2254c20986870c6e1b1436085f510523d9c47d49539182227c47788e311e2218444383190a960bd4150895289c3138473288ef134a1f827b9ce950bfa) (ReplayFast.packedGroup 6 0x165428a85fd1cbe165415d80bf1d0213e427a81050a06008429185830bae01cc07b83bf0826071410388590ffe2144430886b0986082a103c207097612fc3fd4207840e137c42e886f10763c1c1d9420790821ff441b8857040e218a209c0f7077e02fc27a80730bfa397c2ca82bb1d0213e4082853b0042148c2c185d70bce0ffc6128831095e12f423c8413082e169c3d2883f098a210220bc41710cd12be42c886d10a2218443584c10417117c16f40f7817e13d403980f7041617f429d8e8104aa397c2ca82bb09f204142e785030042148c2c185d709e612cc26585e7184a0ffc4188479074600e40db804905e60b64036809b095e21643ff883910d2353c0dc856a895f104c63287b10b4e1e92209c8730b4e211a07bc5fd1cbe165415d80bf1d0213e427a81050a7600846808c670ea203da105c0bf09ea01cc2fe853b1d02095472f8595057613e408280211d42360c71f832709d600ec0db820b0746340463380f79a061cfc07b4073817e17f429d8c730bce3a840398bf31a1d041679d887b06420a5a07bc0bf09f217f429d80210b2a397c15d85230bae033c08285e71d42128461283ff01ee01b44f640f78b06294c54e84bd01a63c1c07b845d077e269431743ff86462e1a07bca530b06034c78380f708ba026c633862f18ca043e01c83a2820b033c01785fd0b2a008472f82bb038a01b44f68005125903de0698a5308ba291c3178413013a073441b40bf8bfa14ec72f8595057603dc2e98e351d66041408780be81b71f7406d88ea843f12ec16f87ef1156126404e805d0c2d036e34f8e0918e902fe72f85fd0b2a0aec010835909e213b42bc83a3064e06da030c499013a018438e88dd11a6225c40d831b017e315a030c0db0e121c5c37b83c30636018438d84bb017e316206dc1fd0552006440383cb01b5043e1ff8e5f0bfa165415d8021020a071407b85d308aa13a47598e35058214ec18085230b06175c6db824b1af2012c2b98327043e088c16e82f30cf618cc08784af0a8613f4017841309c214142b4862b8dd21f4c3e687d10faa1f3c1e584bb09bd1416067862b003e1414060892e8a0b007c04e89450a0a191c476894f15362532323c143127d18ae036855b01a60074488891b0286243a2b9c5fd1cbe165407b8e350576174c27484ed0ae617aa2b4c61f0bf615a431386d88c3f1dec04e88da8ad31af435f86490d5615a43bc88d900321a7a209c62f08261bfc42a885110a6213424e861e8827104c31583c90bf6269435f86ab0ad221a425d885a88271c0c38084130e0d18be3d487a70f561eb43d784bb07820b7a315c86510d6217443784990c3d07fe25d81fe8c4f027439287210e52104c38c46238de20274393462198ea0274479461f89761ab22adc6df0da21b6c36c84130dc50ffe2fe80f71d66397c2ca8e350576174c29d80210ab615e46db83fe8af3397c01083010bfa165415d8359080606d412c8c5b07fd156e08285fd0b2a397c15d80f70ba613a4193855b0c6515ce6db8488882b1f042d387d683ff0f0426f41059cbe17f42ca82bb004214ec07b8e350ba613b427485e71d423acc0828f44837309d455241059eea0bca052c45708d61adc36286930c36029408280c3088504163d0882f082a2082052c8bf0f961054465404586020aec1a3830f0b06011405d80a508d61adc36286590c3623a441588a900c20412052c8a7105223ec49488e6808b0c0467f8257014a01140dc40ab83fe02aa03ac46b18ca1afc3ed87bb0dde1e6c3e8863500c207d41e480748a370c0415d8347061e160c2ab851b11de23b446087e10bf607f415082f70ce1155e2ab82a10ae6186c3f388a511ee23d417b89310cca1a3a2b9c6c90d961ae433289310f7231d44514557918e204c44789291171146e18082bb068e0c3c2c180bb19fe026c12b81b90072012428d87c318ca231228dc0c305421be43cc8827104a07fc603447988f2218442087fd0186052223cc4170c361b2436686b90cb611ac435884710063c1c42e80c308c5105e436887310be21c43d88457082b0f0c4d240d78d921b2c35c864908d621ac23c875901ae211a0a4c8670ffa20dc494885681ef397c2fe859500420c0415d853b01ee0d1c3128148817b0aa43238c93104602f4460414997c63a8207bc021040213ec1058209034206b419f85fd0b2a173427f859f0a76397c2c1841706920e641c984f30c46179c7508f43008e13346128ea900da087c125822301a210540a4837900260164523873f018203dc4f089df0286279a07bc0d301ee0aa4323405980da146c4f680d301ee016404e85570c3d146e03680c10ae627e20a4c06d005e146c0a4805913da11d606084750efe20643a2447588ea0274471405981a603dc04e87970dd601643db414980da05242bc89ed01a603dc04e861f8f26016c373457980da03046fc857381a6027407b414980da155c4f681490e7d155e06980f700c2017404e86e4829301b4060814912e2035406989fa829301b40a489510e56050c04e80d3121d052603680d5029a05240698a028a37291c39f84e1923a1dcc52c44178bfa165420b85af0bcd137e22b82de882f17f42ca853b0b66105a262c45f134911ae24b85f485bf125c16f4417804206840d7833f0bfa16547548db705ea16bc750440389da13c41d143ff8bd6)) (q (ReplayFast.packedGroup 6 0x1af432f81510eea02743c3878f0f0212ec20940a58ede230c04e87c6808f397c2fe85950576008401d809b05e614ec0258301017e173c740820b040e0ffc1e684f909ea041428a851701ee140c29185830bae03ac7508047098e0efc228845307e202ec0528c7b068e36140f8821500f2031c6ab80570156043c07886b70cc6051c0a2876f013a230a0a2c2a1028a04ac13d4147914202743b14145862a0c64456410f8fba1fbc3f887d30de21f943de873d092e130422f869b124503c631085fb0f1d02ae08780750d5e1aa435c85fb06ca06a430f81af013a1264799879080f3026c0368073008a027424c814706ca27e40a280d304aa340c35386af0d62004c3318641036e02ac150827b0256329438780f100f106de45b88cd08be3cca0a3c2f718ea1adc35f86c30d8a1aac03a8147194a0a8446588bb112213042a3861c828f02ac465831f102902ae18a831706322032052c3ff05b60c940368037000501160d48c750d6e1afc32c86ab00ea0112039c073014a1f5437987ef0f7e02ac3e440eb89a238f201dc0bf09ea17f4740803b01d6050675084d11c7d03ae01d85fd0b2a397c15d8021060214ec05f85cf1d02082c10383ff079a13e427a81050a2a145c07b85030a46160c2eb8047098e178c61283bf08a2114c1f183f1017603ac0a08365035212640a380c7035e1044348868d189e1aac03a87311156248c3c741af88c2117c3bd414780da051a0d4c8db11e6231439480ab1145051e2c18499028a07f412a86af0c6e104422f889907861c7a0a2c82d11c21cc4455831b00b6117c42141418176148c24e8c750d6e1af435f86590cc61a2c355814100ea011420884dd08be1c7444b8d591035011647288251186011439341418176148c0638325068e07c40d0856d1d5208540a088a103e6230a0a0c41108c2117c3bc40eb8176160c07580c7064a355c1a3805703e2043c3ee87ef0fe21f4c37887e50e7a130422f801d092e185a087c56d0d4e1abc35486c50c821ae40a0846b021e0d920a0c6ed0eea01da087c7f30f920c6426085450c3903ae2c1806d00e602941b286f30fde0f0c3df40a58bea11ac26d87e50fb21ee42b5879880e71adc35f86590d5601cc03ac1fd0ad901ce3ee87c70f3a1bc4022c05b08c500ee2fe85951cbe0aec010853b017e3a0410583cd09f213d408285150a2e00ec2758e3f00e6309402284891866316c04a802b01d6030452340458bfa14ec2ca80bf0b9e3a0410582071cbe0aec01083ff079a13d401d807300da13ac71f810f0a2a13e428b80f70706148c2eb82f718ea1b0c2448db718b636140158c7b08f20c3c52f8147028a329201dc5fd0b2a397c15d80210a7602fc2e78e810416081c1ff83cd021e13e427a81050a2a145c07b85230b06175c27984b307b200ec2658c25008a340401783a3007206a40db81af061e050428d80a500e9050663282b4808b00842fe853b0076309405f8e81041616542e784f309960f642598e5f0576081c1ff83cd021e13e427a81050a2a145c07b85230b06175c0a08c67074600e40d481b7035e3194187804512f20ad6534846b092e01d435f86b9082a1aac24a82b50de101162c182f50176033c2578557014a0112257cc6514d211ac03a86bf082a1aac24a801d0de10bd6632806d01d603043ba89ed00ea0294069801f0829050601085fd0a7600ec05f85950b9e21e472f82bb0a2a0bcc1ac82f4807717f429d8595017e173c740820b040e397c15d802107fe0f3427983d900da13e427a85150a2e03dc1c1803b035e06b41d18d0118ce297c23c814114b511e64958d971219105e6d1846b0bf61f8a209c9a509be116446c43d989ea31cc2668ea0879b0f6478b80491a020e8a087ce5f0bfa165415d802107fe02fc74084f909ea041428a853b0b9e082c103851701ee148c1b2810f0a4617f429d8595017e173c740820b040e397c010851701ee145415d84f909ea04141ff83650a060efc2758e3f00e6178c03682df11f222ac464882d11fa030c2d3892885bf07f4170856d0d5e19fc16f83c38a9201741e189ad141e095c0a08a0686cb235445e889d0e4602ac475410f817e17f42ca85150a76173c740820b040e145c07b8503021e238439888f31156117c1e0801d03f601741b2864300ed043e2fe8e5f0b2a0aec05f8e8109f213d408285150a76173c10582070a2e03dc281852305c20d6408743c38a9201744f442e18e2a1c3c09585491669043e0fe82550d5e19fc1e1810f05bf228c453889908ae00741b2410f8a9201740878cfa854717ac26585e684ab0f0c2b6420b89ea0952103c3cd1e8630ec75040f78bfa165405f85cf1d02140c29d8e5f00420c0415d85230b06175c07b84f509f2145408282550416179c75083ff184a011c26383bf07b2114c05d8207018e0c941a381f105be0b84432887310aa211c3d7875908be0a8c42e84c10c7d0b8623585fb0f550b7e35e86bf0c921aac2b688530eae1c1417088448417140c29185d718e6071426884f308a60efc1ec80bb184a081e10384db04161aa435c85f510ba130c401420b8416130c3808c4510b5082e4008c5f0fe9081e10387a9109a1c0442d885710ba127422f86a4840f082c103886f107615ac401420b8ffa20dc2b58862840f11ac16f86b708be19643fc88331ab21bfa07bc0bf0bfa) (q (ReplayFast.packedGroup 6 0xca476f816b03da00d41d441dd8012256a0e8c1d103ba2e1c2ef8506839f073c12ac2d1068d090e30a854e840b001c4814063805a009c031820518f9087e00689908427025c305830519ad08360ae8f3e8417030c79b42078b1a162417885f88093012426a4201800a25ba0ffc5c10b5107f6302853c83f7335c1148281068d07e611685eb04560c14157834683eb17bc2df41f3801e2aba0f8c00712910716002892a8373024c0dbc00f155106be0cc8f6a8353001c4b041898586328a05ccc25017105f6130818882df165c2cd8471121505b61d283a70b02129c68041538bb219b42fc4151840208146f04149811e3d4a0a3c14d0231051618c827c81b73b5400c403d81b600f2095cf3d1dd5043e158829c81ef0abc14c40f3857e05b2078cf2f12b9036e05d8ac681af3464093404585ee011206ac33d1445034e191817c818f3be469540c3812236f2060c2571a4102fe1688ebe817b023c12140ab81263c62052ceb71cb9027667b839d036a18c428e853e80f30f740118e6680ef33ac1ab4075865e0ca406440739b22165a00dc069076e006a030c27104e60ab202ec19917f5016e19781e6805f00bc5bd8c6b162501661098ebc8097021c01440478686079a010c4bb004101160b7849d01e5010e0a78ba2807b2a141398a9680770b34337402f805e08cc11a8a76805f2c7452d402188b20f0400ece4f0c75006e1da84f2803317f42ca80210032083400d851107a1006e72f8021003208342fe859505760c041a380431baa0c941938ea1003a006c1ef85111b4215fc2e982c11c6a13f427684e918823dd4179802d1b15007601085fd0b2a006410685191d6613ec1ed401b8042006429b83551cbe0c042fe8595057608341a3801f0a46160c2eb801d00da011401d84fb09fa0b0471a8c410e7e00bc067884f125a1d3c00d89ed14a63c1c02e81ff0dfd006e426870100361d4a01dc5fd1cbe00841808595057600641068347003e0074022806d00860c9c750830f0a6e148c2c185d70afe00ec27783bf09d6167c27f8c410b663dd41798dd3028a1cfc067814901ae011c01e804b0c32186c2a58f68809721b443984bd09bd00f641a87a3007a1bf2023c98f001a266a022c5fd0b2a144400c40438bfa179c31286290a2200ee2bf84f10ba5007e19883230bcd007601080191cbe0c042fe8595057608341a385230b06175c00f856f0c52179c75084fb09fa174c1608e3509da13a422a80cf1eea374c01d877500860c7400e81f9149d010e0048a9c8077008472f83010bfa165415d8019041a0d1c00f86290bce0b642b784fb1c6a04f4160802f019e24d409e8595058200bc036800b124206e448a401f80da04f401080190a6e0d5472f83010bfa165415d820d068e14442bf84ef09d613c42e9859f0c4a16cc2f38ea108f63dd41798dd3028a033c02c8a4700160dfc4c6838b13c5007618080c1195e30e402180028033397c01085fd0b2a0aec29185830bae14ec05f85031d02173c10582070a2e03dc27a84f90a2a041400c85eb0bce0a8c63981c5190a13cc1e6830f077e007c641845307c602ec6128073008a00ec04d809d028a034c023807718ea0cdc15086bf003a1b5a023c3650e961e3c02387648077126401d836500961044343868d0cb21aac03a882d1192118c02d87308097137422f881d11c215ac44c403b893201dc17b8c75054217dc35b84dd08be1964388880f1ab2223200fc5fd1cbe165415d80bf1d0213e427a81050a76082c2e78019054613cc2f583bf0bce32141878021040e07141e68c730a2a145c07b85030a46175c00f8f750289007e0368583184a00ec154804b00ee0d940d481af013a018416f801f0e62087c47c407785ee31d435f86c30d56329403a81f503f61c32025c0c100e500ee069804b007607ec00e86bf08d617ec39c404b86ca1d2c3c787710f121d940618047898615aa01dc55b0dbe115c36e40198bfa397c2ca82bb017e3a0427c84f5020a145429d85cf0416081c010851701ee140c18085230b06175c1ff83cd0076026c0258047003231cc19385e309ca31ec1a384b31b0a07c411180d119fe00bc055807901a601dc355801d00ea1b8203bc6bf0d2e105c3c681a90f1212441f28482803b18d4355807700ea00743bc4079815601e405e80a506ca105c35f86ab00ea036c47240a592a2031c03a80a5025603c2063c6af0d52190435c80771246105c02d880a817b188c03a86a90d72105c17083648157138c05e855b0c4e01e405586ec817b0f241e583c511a500660238e5f0bfa165415d80210076026c179853b009602fc2e78e810416081c1ff83cd09f213d408285150a2e03dc28185230b06175c7508145005e00641df84e309e60f6403680cf07460d2402c80bd01a6156c4f683c508e902f60678079015629a405e892c8157027431583c70782036a03cc775003e027431540198136012c15d83ff0602148c2eb80c703fa01d405586b10d52015c33086b9021e034c154807904b204540a98775003e0064235871e80f30b642eb852305760ffc04d804b018e07f40558057021e034c1798c7b1b0a08541118c3309d60e8c03c83490182035405e40c7818e07ec0fa86230da905160158d02821f133461b40c7814a031c078c1470f79031e150812b018e1fa43ee87f10e7a152c13f40c781e2) (ReplayFast.packedGroup 6 0x2a0c745850109c62b6c26584c31892268a271c2dd1e1236ec09c822f093b35a40c24445888a2b6a07cc03d028e2afc07c8adb028611167018421801a135c527846513f1097e2148018847b04a428040f9812e03e47844189860e097a0a3c17d15e500f60be8abf047a06245798acb007a3a2c0be8abf047a06245798adb15d22bec1838a4f0a3608cc17982e10432051c2b782651286111417882b5812a0ad201ec129028600f4574830718d23c14282403d82520f8c2108091012a00f409f800f092a372c17984e68843050c4a0800d10fa380c1decae9060e293a0c4c3e3031213fc27d8acb15862bdc1de849d17f600642fe800f031a064c210841b0a822a2c71789a3072e0ad20c4caf307c62b2c2718a83031202447178adb15f61b1c527418989862bdc26083b10396062469244e387c6136c04a800f17ea1514543423d847a137e27f829118d108f604b8abf02fa2bec57984df158613f460e8af71de214545748307149e113c57c823d09c6336a28acacb012e130c26085371a49137e5798acb012e136e0a181cd801a250426041899442154c23d818882fb13e456184df02fa2afc0e68afd1dca2bc426d817b001a30fc26044db89b62ba20e6c4f7039a2bec5788adb04e6086410e8233058632a4006844113f213867438c60839b1474288417d89f22b0c55f84e109be13dc28a8307039a05f457c8afb15b63d0452741cd89ee13d404b8afb15ee31844fc81cd0ad9145628a84f715f62ba456d8273001a15cc04884d08a2b025c27a84f715f62bf457b8ae9098613041d881cd192905f653084251b5a14542cc859517960c14682817c89c313e456184e109ee2bea270c4df157e13d427b84f909c22ba41838a4f04be3a6c56d425f9eda36ec530825e89c3138456d800d0ae6132e04884cb1ae513867b680970066130c4d144df89f2152c26f84e115862bf426d8af089c313e456184f715f62afc2a58acb027e2bd427a8af700122fec4a181931e7a268a26fc4f91586152c2c08abf060e2bf42ce800909be13822cec4251a02270a2c0c4f909ee0c1c55f8ac315f62b2c004813f15ea0bcc26f457989860034260454b8af22afc574858100ae13d427c8ac315962bc457b817b0a962fea2bcc4f90b4e16742bc45a7812a31a22cecae900ae15ca2c0c4f90af338c45614573898613022b7ca8b19e22be22b6cafd15ee27e41d88c948577174433a82bb045115ae1ce8ca089bb08d426e43eb9dc60faa2b4ccdb15e5127e24f85e8892f125c565451981b60b0c28c455b8882332c65f855787f6006457c454f87620eea2a5c1930981146e28d8a4e8a93072c5108d250762176a2a2c23314a114de5048a208623121418844bf897e046a296c2131b763cec78441bf87f606fa28ec09309ad146e5658af519d22b6a070c36f01c1136657e8af709b22b6a28cc01907f60d441c18e9702f1111e2238c528a2303e478543bd95ea2bcc0a183bd159511960468c6080c3119403044db8012136c4a1450f9b3230146a144db89b63402282ca4f13a62be2273ca8f152a37ec52144e5812e0c72271c3fb04f1138657a8a4f12862be42f8823d187a340226fca4f1596250c57c823d1e7a36744d1431d884a3abc7b1831d1e9d13761fd8cda89b70fec6a144d9838e275a01ecb01012e025452b8ae5007a331a26bc00f151513560a18117043a00340c682c30a0e27e2268cadb0432132e1198a4e81f303e4262c0351c61130e1c58422898327e45ed89a2897b0e2425e44bf845e370a07cc2dd01f208aa25ec35106fe12ee1fd847b1d9d12be1ae80dd160912765798af917ee2b6a24cc35d19cd125e09f8af4892b003c548448387f60062058c03301ba03ec05880b50b8a061223cc0c90a5a033223ac257180610d42ce446b9df231ec7664463869e0fec287811888c3041c0334459806a350205cc2571806319c01280b881c333cc01680e104c102e621a80b906b5115e123841488a3133425843ff82b2323c1ff813a889f2984625441787f6337220acdc51a421492087c24911fe05bc06a828d021e0bfc1154413849a34ea18ac4851dad08361d8823882bf0db418a415d97b608340af8003068e04ec15c8062805336cc0144081810205740134411801a27aa086c48115b9032e08680ca87e32b8456883e585922c221efc1a70a0d0f6e202858c85cb06d417240d7834e035a1ecc6091b92107c767430b86161b3a023c323008e0b8a1e8c2ff1b5d0f3623d8d9a878f019c26b83b88787025463043bf88de11a46db43b589ce13a421c42b3812a0aca1d4c87907e50e4e682860f060a049a1b2cacb15b60b2457e4355884a0fca1a0c1271a7a389219bc3d506e10cbe5e18bb70be22efa18fc20919810c7671b84ad17950c6e2128bcb062e1fdc1ac43198686082451d4317883e3342075c5eb01d6179218ac36909e50bd65e5844f1b590726035808b03920cfc5eb42f187260bc2179c42500310816102899a85e30da41ab42e18732386216fc3931e510b36207858e856b13cc43c844b07f1097e12f8dd71e120d041828104855b11345f083f885532bbc56482c915b10a865128346853b05540ab8346853305540ab8e9304a60d1a13fc3890a65092e125822a84fb14d460a427b8c02165a138ca7f029e29f2130c3591df60d5a12cc2091e6905ae15884d90406))))) (q (q (q (ReplayFast.packedGroup 6 0x146e04a851a855b025415640b1811a02c230cc47b17e116062c08a048c2f12042c34433873210cc1ad4083833a2fea029c0530106111a308c2dd07d5107620e80b28b0316fc2c041cf8646073c171460b800a2622304c0eb07f63852300c5df13d903fe03c80fe8bf713e453845f9800a25ea2fbc1cb1b4d17d61c58b8c8bd7001400589348bcb388c51345e3880e2e92031c063027517860028d2512e9177e0058df68bb7001c55c407d80fa378228ac5db0a290c2e2ed835a81fb0c2c17e80fd0bd5176e2188d0a8bb321ec09d4195832a30022e8c4f91741173e1648c968b8b2d6c2f08b5e8b7f04a40ae45b786ca086a2d5c1950d6510e627784f10871166e129859a8b533aec76745a788f630fa2cec42517960d641b4836d10f20ea422485b7063617fc2f2456f812a15ba2c5c17b18c116060068b0e89530e54794443b880a38320a0c3f907ee050407584a9087515ce7678d3518ed15be22683f88adb0d6461085988ab71014752439f88120e7a022c045008112e60e384b882bb00f40ae40b784ae02da2abc38f1b31154e6bb818a8a970e2c6cc439f846e336a054c11d03090136000807b036a3594650804d073e02a22a4c9d7025e24ca2a2cd65024e069c01b453b801225b200bc5c10ac605d400b85088a6f0b2454c44b984e62b1409e8b408927084468a4463860609721b0c40f0b110c661648a208503049477e8126816f02dc092858b024d07ee140828703f60d1c1828f3a862718c46b2824105390b4675b834704820b44292414d829a0d84231415b800a262a087c15b021d05b61eb816c82a7124c0a942a586260a92107c20f063107e675a81f882a30d0c0a843d9857a3c92170c09505c1084e10983d882d704cc0b541cf83ae073a1c9c4ad072507ee60e81fa817302e475644a5811a3d7207ec4a501f90ba60478f588497023c12540bd822a02f2082c2af02090a9625c82e880c30a94030452d8762225219bc3371cd20dc228dc44d1a0e03341fd8dfc831700d40c543bf877e0de21e3c3cf078d146600489068a2b38146f8451186de339a282c009126d139e253843689cb003c4ce44e386220ad226fc00912d113764b38e1f12d5136e004892689b300244af44d592f213ec4ba44d1843204b408c44cb803217f4614853a894717f400f449d801a003c04a89ec85c30bc4170849784f2106415a4445946213ec516443f859628c2210c5e709461842208c00912a90fae4c9822a877b00244824387800a255a18ec00f08210bae004891284df16e41134269801e3a8a10ec00912ad081e0068a2a83c300346df41d9801a289a0e6c00d1b5506fe0068a1c829716dc2f24147801a370209fc00f1541045e0be803d157e2bcc0a1800f15ee04fc26d8acb001a045c4fc818d006a07840c3413f839a3a9a01ec1890a8602f401d817d007a04fc2cf8afd1dca14041f585e11a4a2a2c16189f903b2330c1b2403d831200ec05e817d157e2bcc57e8ee5007a05ec6a181bf15d100f669289f918c200f209fce8b15f502f605e814b027e051c56d815d157e07360a181cc827f2afc103814b000202f401d817d15e22bcc56d8ac3027e13fc6ba8afb19763a1a103c14b017a2afc0a3814315b607367018e88834310d400c4193831a384a0a5c14b034205720a5c03b02fa06840a3814b0a86175c5788ac309fe2bec0c98ae918c227e41d88d2506fa11f423f838300060d6c01983fb13460f9c1c78387087e2bd43508a670d822be42e082068327000c01980351346269c4fc414b957e051c0d0813f817a2b6c2a1817d15862b2c27f8afb027e2bd40e68ae90296268c1ce8a6706b6137457c414b807636740c9823502f2052c57c41cd827e2bd401d8af10a322be411a8d7a83432afc05e81470286111401e414b8586036a09cc4071d4902f601d814b157e02f40498001042a068416e8df31812063456181390d76089a0d0cac309fe2bc457d8a8b1c3a125c665875f0aad02f605e8f0b05ba08ac1178abf02962b0c09c849c817b052c05e815d999e2b0a05ec14b1d162bec01d8abf02fa2bcc2a18501039a2b2c578813f183a2bd457c81a11516156c2208ccb000e1d7c57485ab07f6250c527826506b602f40018229073a057401b41a18342330a0e6c17d0a861404565818915f604fc57a81cd00320fec66541cd957e00ec57a8a8b01b606866d482c3045e28846ce84c0831300ec578414b8a3a05f455f851115e600f60a181cd159500ee01e84ff1586052c01d803d09f6051c55f814315b6136470184211595052e26f803c81f30a4426b403d95f62afc0c483e3034205f401d8147157e00f40c480f915d20c74183814a81f30f8c07c81a181222b6c26882751c5d062657d8097007a00ec07c8ae9007605f42728abf028e0c1c04b814b84f20fec5278f6515f103e657e8a8315ee130c4d185730a923124565403d8076051c55f803d15f62b6c13984d506ca087201ecabf028e00ec0be803d060e13940a18504807b2ba404b8578807703e454180f91d1600f40b9817d157e051c07c84cb0312175c57d83bd15b608cc08d821904de09a40a5821b05d600ea0c4c2dd1eda3c246dd82af031213fc2dc8ac10bce0c1c530830504c506267848dbb055e3db401a809705ba21ec1828189183a330c09c8347030a0684296844f1e9106260c48ac08997) (ReplayFast.packedGroup 6 0x5ec070800d00a62f6c50d40539aca08bc0da803901c2003c1658219043600241328b0d129626ac029853686970eec1ec805101c22c2c0708405069605e40c68127045e086c6458b8486970384573800d080a0384007800907ca252c29b8a01095e0d2a1ddcacd044a01442408bff15a508960708b6080a310b401283d906f6105c11281b51aca18c4117824715d634f40948ce3001a36645098383006232846118050844b10cc01280e1001a04a42408d9907760eac217808f048e0494093818d02f205dc16181bd044a0ac44fb8bdd0501105e20b8433804a2baa20bc37b085a00941ec8481086606d46b28c47048e111c20b81dc888f311c26f4433804a10cc6b1836288670dec240842d004a03846cc842f885e2dc42e38b9e885f105c5b782a91bb110b60128b4d01c22d4c2408b5107b210846ec8587169e3d5c5a14421804a0b0c210808f048e04940938225035606c4158800f068e0a2454f4421804a038415444178592161a209c0e10c75104607080250a750f660a4841116f610441ec8b730ab626e2208c3d901c2104c20b84110a922f52208c0e108220e2c6cc80e1178d105e1ec8413082e03842a48baa882f0384202855b1a862742209cb5d16aa03845ff848115ad10462a489da87b300941ec8b6c87d300940ee43d9804a2e44175802517120dec164861686f700940708b9485d700945a542db806a2fba153c62902cd03860708091004a15e4574427f871603ba070c14901c22b6a12cc025082107ce606812281c3038426b84651c6106fe2b181be836f06ec2a9418b811a037423c848e825718e476e8413068d03ce16d862502cd0386578812901c204ac12c80f3004a09fc0db81f3001e2acc0c58ab084ff04a4070812b04b203cc13f8af300120bac153822f05962bea175c97912ee062e1398bed0586062a13fc025172609cc10c8009045e0a9c4b0425995e204ac13f8c031d5a095c2fe80190366165c1fd82590c4a3a8423d83e884ff135c09580e1011a02e4579800d05d60f64209827f06f6094408383b287b300244bb84051ace250a175c08d145e101465f8d67087a0bac48b43b398f63b6c1a3437b811a09fc70b84a485d709fc70b8c52854f023413f42a598f6048a13fc1270366359406e810081e73ab412b85fd0032165c2178e5901e504ae0958c03031a2b2c05c8af504fe2f7c65a8178846313ec57b41f58712003411c8bdf096e05dc1d98530837f14bc0fa850a8257038409580b915e22bec1398bed05862bcc57c818b880a17045ff81ff0b1211ec67e412b89f603842cf81bf017204ac5d28ba303162e82095c0b90b3e003c09541bf804a2d745ac8b55169610145ef838907ce0d2c23e837d001e0082095caf7038e04aa0c5c389038e32e20b3c4210bd903860c58167034e038462381e082cf062c31c8a1702ce06fc6018ead033e06ec0b4855303c106fe0c5802501c213dc50b81bf03ee09cc10c822f0d6a07820fbcbc5139e2eec21d8ba883a300244b98e1f12dd062e27a8acb15ee2fec0c68c47138504ae57c8af5080a32fc5ff82a7069611f401040b9804a2ba2059ca1116b602c65ac820d169500961838025022d01de65c82a706f63392025ce7b16f10096012814915b5009604d80250096003c270404b804a062c0258433138602cc05c81290162135c57d8af903a22bca025c02500ae18d404d8acb001e3a1c57a8cb7098100960598635025201dc0f0812b03ee012c01241f783c202cc05c812901620734006829b144e28c45088a2f14522fb409e8ce504e612e416581ff02ea2d0411881f705490b961ce81b50c6234f429f8f1302e101de0948635016202cc0a482e5142e18e40f084131dba0d1c16d807703990b960068a271462284470f8a2a815b02b404e40b982ce04a405880b9138502ce0598e310317326c26b40b389f602cc0c58d41006a0784012cd41006a00920c5c0b309ee026c0078e8718c213ec57b89f915ea14b457940b381662bc207dc1c71cc102ce094809b05ca10cc27b82eb001e270c7438a8b01ba03ec0c580af01650bae27b84fb001e00344f681e108260a6c2238161052a34ca172c4fb05ca2b2c02b809b001e3a1c2608af500ba2bda172c4fb05ca00344c88a2b00ba28b2172c4fb05ca33945ab8a1116b20f645ad837b11290b962e482ea83a3023407d80dd082e02ca0c5c2f1088e18742dd842d021212c2070c63902ce07446bb834705b6062a05cc0e10c4d02c605880b8853712ac09140b9886a02e477f4079815e01e402a425b842205c2058c43518ce3ab412b851e815b0e74172402588660092025c4130172052405640259c96012c0128358815b18e476e81d3068e0b6c31480770536042c19a4077811a03745fc80750162382c12d818480973b746da807705e202b41a9804a854331ec15040259e1a00940594635860e18d20e8c19f1449061e0e881868c7700244ac463797b60baa223c43305e2111a31acee519ca2bc21eccb5b1b2e284207dc127011a2fe407d83d888eb10d46018c671d5a32ac12b84751a0a28321ecc3d9024918be1648c9087b30f64140462b88ca3dba313c16906de3ce2311c50f15f903860b480e08c430b5c115461f9a9217522e4cc51188e01242e442ef89fa3b2a087c159021d054e177815285a33be4168461d811a32f230dcd530b7d)) (q (ReplayFast.packedGroup 6 0xcd216dc5c1178d0b1e1ab8c2d06b50aa66a48ddc844b13b4238860f1af107be023863d012614120dcc225037207bc118c17b0c7907be0fb8224837308940f781b90c79089611281ef055208c41638bc71b3236e41c1800d00122ee45178e4d12ed0b1e7718bfe857700c403d8de0855308940f7805104620a6c53b8e4914f50a6e2038d431d1a0d42118c05114da2e442048d43172908960f78225008e01441188a6e84b308fc69d4231808e2e9c0238231081e096414a81690d6a08bc5d586311bb60d3c0068499146d0a560238a8084b3011c12c8deb07060e245d181b51942076212cc40f069e095656f8ba08463011c5c4422580a2011c0f78a6f008e2e9c0238b891bd60e2c4e241ef83de147431e41ef83de0144527850f178e3b8c67041f78c7a024c0238f6e83eb024c1c241ef808e2bc20f2c28b0459058e1da8c7106b503e670684bb17bd01b61c78a5d06fd011e7a58af903ee011c20a823f048208bc04b82790832107c1fd8f4b001e2a2c0f78291056a0d1c57d82bb19b62bcc1b3857702c61482023c1f7082a08bc7a5804700da2be404b827907f62bf46ed8af4808f3d2c57c81f7082a08bc04b827907f607940948afd1bb62bd40238af319b603e457d402b80560e1206bccb7160d022e5678cdb15a9011e6be804680db105411f82411e96069c06b8f0d1a2e3c4c2898d110ab20d1c16b8d9e808f105411f8241012e0b7c27a82a1067e3b0c0458225008e0a7c194806c808f011c036c06d03e9089613c841f18de377a0fbcae91e962be40288a4f081e079475289a283eb00dc62540ad815a0b920f7c09705120b6411641e5812e2f6c71841df9b2a16a203ec031181a01f41a341dd83ca0edc316855e831f0d1c6068eda831701044dc804103162dfc2878b72831701045b68b7f0a962dca015cd7d0055039e0b48c470d6a34bc0138c790572039a020c041159500ae0b48c4706de34bc63c802a80830104080c051149d01064e18041001e04040c583e31c5e063c793827319aa2be20c7c9a315162bec170856f0c322bd20c5c9a3031e12e40c7800f00262bc457d84f715e606bc57a8bd905860b1c16280db03162be20c7c18f0b3e053c57a8d7d1e822be406d85fd00320b0c5fe8e58831f08c457d418b97f608dc204858d031e19cc6fa404195d2268c0208139801e027c261412f949e2a2c28d8afa8083010471382c7058a0e2c09c822f06fa0dfc1a88219096e1244133812f069a05dc1e0845f031e19e209cc051024e06345fd83510bc629d2020c101008232c204fc17b1c5d01061618051031604e41398219045e049c0c6838b06fa34fc61f8351008200fc1e484b708be124404f82ec8317169c708414797da2ea2048c0911d2904e65d4813914f104ae00681d902722792080c54915f9037617980dc81c302d41bc40dd884a3c9c5e58359012a31c41ea8d81074e17fc1aa84ed0b2a114c2e5837881730e4c1b98594816b13a4234848b06a9024620184e680a3014422b8adb00a2024405a8c49017202d426b80e100a218e40488c6101ba04ac080822f001a10fa072c0e5028d02d626b80e100a202e409580e106ca02d20a3c09109da1072013c1231a5e31e4013412b8ade341c22684510b4102e656d80b903c20b6c02840b981c20874004854912f502d65f68afa80a715ec0f783e080a302e4029808f028e014412386210255014e0288a17028e0144070812b1dba014c0d38d411cae311c09380351a2e01d40ef8d9f0642062c05a8f6e80a7014c0ee805080a702d40a38b73016a014431c800f155a023406e8101045e095c029821904e607da0a3c051028e077605a862a828f02d40a341a585ae0952077c19f0246080c0c140b59c6205ec630805080eb15fc68884ef0c1a34da029c12b01ba0a540648075064a069414d811d091d01460288f4d016a014c0708051180606347918178816b2b34029c0e100a2300c07781b5031a009402980b502f20aa41f883891b322b9a05ac0e1180606341bb8afc80a703840288c0301de06d4012805316862d246dc8b4680a703840288c0301de014c756820904ae04a400781dd02f602d415e817101ba2a8205ac0b507f6350c56b41dd81c201440128b530842120473f405381c2014460180ef036a063412b85030d6a014c0ee83e903ea12045ef84d883eb07d45c241dd80a603840288c0301de06d412b86b50a0606341bb8411001207d44c3405380a203bc12b86b500a605ec31b40ef83ba2b740288c03031a03bc1bb822481df07740288c03031a095c012809b136a2d341c5800f148a03ba112c0e103ba0144601818d04ae00945ce89d90716003c55e808d01dd07760ee805118060634112848104b20ddc13fcc3f13710966112805103ba300c0c6802506ee2db2112c05101c20dec0bd89d11806063412b827e83bb01440ee822509023ab4601820904ae04a4175817b1a860fec05a82bd02e2037461f84e483bb096402882570d6a300c0c6834b06ee07742a5851883bb014412b86b5004a300c0c6825906960ddc0ee434b81c2014412b86b51ab5096602882570d6a104c12b86b500a6152c1de405384ae1ad412c4051877601441238127031a023c781405180a6014456e40538776014c165c2c91961014602883bb00a639242a48b7a80a7014c0708b0280a70eec02883d90696) (q (ReplayFast.packedGroup 6 0x11c0dc804300ba00ac16e80f3034e392c1ef8d9f045a048c19482b10406074c0f6405d849217f42cb80db05b2049415f8dc6805706e4021805d00560964049808b165a0eca015c13f0372010c02e802b04b2311c06b8c7a8057010c02e8259005606e4094808701ce359412083b3011602ac07d80fd009a05ec18e40fd8372010c02e825901ce359412083b3011600ac0948087015603ec16c863102c2011c0fc822d08f60ca479d8603091213245ee831d001a003c5ff89f281f706e402182591aca09041d9808b0c62058409e8087008e03ec0268e3881f70b640fc822d04ca0ca479d8603091213245ee80fb026102ae12c8d6504820ecc04580ab0c4a01340f4810b05bd039e028802b008e010c02e81b901ce021c11e40e784b203f407782d9051618942f685e70c06122427484c70baa16f2043c04304b206e402880871aca06d412083b30576022c0e64087808606e4023805101ce000404980fd01de0cfc16c86290bda179c301848909d613a426684c906e200a44b2808681cf010c0dc8259165a0ecc06bc08b09ad0176021805d1aca08fc12081b901ae010c02e8d65047e090431880510252240419f807d03c1035e150808b070901760158051052a00241b189091bd23a92015c05d008604a40158d7d0a0206e4021804700a2039c0498e5301fa03bc16c86290bda179c6138489076a0d6c29a81dd039900ae0fa81bb0252010c056805d03722cb406b823d0542022c01541bb83ea13d42a181290376014406b8281045e002426d897112ee32cc26a41bb80ba010c09481bb052a35f428041bb8372010c0238051052a039c72980fd01de0b6431485ed0bce309c24483b506b614d40ee81d881df09641d98c7b05a60904302830c81cf096459683b305b218a475a822b045a179c613832909120ed4264835b04fa157a06bc23f1abe08a202ec1b90086270c27b825905e202ac02e82410552088411183b30c4a17b42de8c271a8d0176093805d18f502ae12c8b2d01ae0eca021c1b900860b7407980ab049208ac6868c0b00020ca40778c631ad902ae0dc804301e60b740b381bb01ce02ac3198d51054502ae0dc80ab008506fe16e80f302ce06ec6aa81630156039c31941bb865a0cc47628f0a81cf0b7407981670aba302c0c2823f033e039a079c2410346364a073c2a7068d02ae16e80ab000202fc6f98c0902ce03cc7a3826e815718442dc8f0a80872b2c02181b9008e02ac12484f70d6a0742055c043037213d40dd86b5188e09040c680ab01ce024c0458c4d037d02ae02181bb188e06340738c4d0155039e12c816900a2073408980e6837706ec0f341bf9bc608b20ddc4f70085035e16c81e48087010c31e82690086035c11881f70085035e0dd80d7037e070c0dc800909b9070e0df81bb008609240dc804700a204a412c8d6d024e00340e18271143d06fe021863d012609240928127031a06ec0288129001a07bc0df82591dee070c77a851517f627c20dfc2490c7a024c092813d024e0634004800f127a24e40df893a83df010c12481251092049c0dd820881af011c0dd81b903de035a138c3a10ba6390a0f7c0430c7a024c1248127008e00340928051025207bc12c8ef703863bd428a8d708413011c0dc812903ce09640e1856d181a10c416c86290bda343424483290992157a0f3c2ed037106ee0dc804304923634028804703760e34124805d1cde09646b68127061234746bc85971a1a17342d8849f086d06ee09481b90086092402e84fb024e049410481e70c7a00046c6804704e239bc12c81bb18560c24686827b1af216c421885e909121334264806f039909c6124827081af2e6c0a78b98808706e4094804301ae0a2418f8259024e04940e18c0d011604fa18fc21d051306e402180d7042a04a4144831f04b2049c092818d0386303416c822b17f6003c549431f808604a418f42898372010c06b804702520a240e8431f824e0494140818d056233b40bc428984b2049c0928289038730ac18f833b0386089a176c04703a300240e84289981a06c419040d79596010c27d80d7024d09c66c6838480bb0b641458226808706e4120823f138601740c78335008608bc0288a4f05da2bea045c2d905110176565827100ba010c117808b00a2293c176caf9081215a2138c05d138608fc12081b9066a0d1c76d80d7831a33e2045c9cf17822eec0d78bb280bb010c11784fb00ba01440458a6480bb06e427d8043045e014402e8a55196e265202ec05d1c3e2eb46598bb880bb035c4d44043938608fc120822f0372011c02882ed00ba063c19a804316d62da45b28b6316ce158c2e08cdb07f6298c6568358808708fc0dc89c3048201740c7833505da06e4023805104e20d2c0dc804700850d2e02381b917a62f345e78bd107de071c5fd8b9b190232e219ac2d90c4a264a02ec04716aa0bb402389c5174a01745d142ed938608fc12081b909f60bb40c7832185b20a9a176c04716aa06e40238b0105da32dc5d142ed829e2752045cad30812022a0e8c1d112f1089612482251ada049c28b8db0844b08941248d6d05da049a112c2491b6a3b7412c8127034636c41a3822505ae39b42e942ed85020afc6d840e989e203a2175c3cf07710a26049828885cb3644076847706b50b867728bf085130a241164269842a09a216fc2230442) (ReplayFast.packedGroup 6 0x34222401b8046285c565801b0046002450b812900a202b405189c300562bcc57b81c700ee2bd2015c12900a202b45d08ba51746071c2b18551025201441d585e517ba00c403d806902a2016a00dc01d0012008c028802b1386006c71840a38252007405180b9084a0d645e58395062e0db40af83a90892140205cc01d1e4e02541c240a3803a3c9c04a8a17027e00742a18f27012a04a402880ad014609ac24a40a3803a13ec79380951ce102862fe8d650c6206d4038853d049e096a03ec5fd003206d47b0853d0836155443c8ea080e317f431881b51ec214f40b0857e80d717f431881b5092614f2026c5fd1aca18c40da853d049e15c40b8404b988e05a435a8d0106de15f4035404180f600c41e38bdc803701ec239803100822f2c212831706360e541d484d3003500260118a17001202ac74182cb1e4100260118a1700460074028804b00e20024623804d036a042a004c0230156012c03e80091aca08bc01585b680130d8c0048a81199a25ca03ecc17070901c60258023006202ac00e805100e201ec014807d1aca06d41298de080fb00ac0504071803a01440948385182e01c46b2863104a6093c480833f00f9028602e809986ca32c2048cb57169634e44ab407180ba0b2c6ad405d96b22d546668b4a8097008c02589c302d21442025c051004602ac00e804b159615243118baa8097012c026c07b00623a74023804d02d200a45e584250726166c7738de080972f2c2128317072a03841ac4047982e044a014cc1700f601341d0833700510106018807b000611cc04c804106160d5a020c031072a0e6c27981090035008e0238023003a0144038805d0096010202ec0a1008e01c4048805100ba0e2c020801d06a200240958407014625ba050c047012204e402ec9c9199a0172048c071008e0144011801d0082012c006836301462872038c023008e2ba4038838b06fe0d4423d83fb1dca0fdc04a84d680e30a6c02ec9c5001a2644020800f0786267a023c0510046007401589b916da01745bf8047168a012c5bb8ccd17be322c0078b7308f60fec54683f6808f0e2c00e802b008e120c1a8406198f638ec1d9405d871600ac6cc8b7301f60254211404b834e00640488e4b034e3a7c18a8ee11d29008e06b8023098a3502011caf50046012c718801d1346002401a85230aae2bf44a180d90141008e0258523003a008c030805d150101ae2c8852080c33c9c5e5842506d6025463883591a0231fc06e80b906aa172c2294023804601840358ba1174a14b4513406b803a12747934061803a148c07981d880470074291804b0156037c1c780f500462a0476e8e9d00c200fe772837e8047012c01a838f0a4600747938bcb084a0254638835907aa0ee40e4806b00e2008c091818d007d03d6291801d09f60ccc161814701e713ec21280fe81bf27147938bcb084a0254638835907aa36041d3835509da12b422985b30b2903660cf8d1f0245028e76e80a19d3a018601a8061034606da030c187024d017676e81690d6a3144680836f0b2205b4290404b808200ac02589b9168a32dc0c5404b80820074793809501f50076028801d149d00b606f802c808734f4755402d82ca057c0164021857a048200ec1c315f2008409780f30086007402581d308123a92025c45903b100760218021025e03cc025800f00ba0074103858b171901765d183ef1711012e079802b001a003c5b98b77199a284c5448c608087008409780f30086350401a821e808700ac028805d009600240078042809727541f789c08087102411b8ce1198a33542c684b504e6099c22d8df50886199c06c402195f2010c079812f02e6012c0078af1003a102411b821919c209b407a821a803b102411b8ce1198a0e3c66a858d08fa11fc1be8273001204b422d8df5003a008403085670a19012e0798173025e010c05189c4808700ac07980510086069c0dd8e2a8087010c015800d0012003c5bb802b025e2dcc2048d4301e605cc028812919c233141c7847d08fe0df40a9804b03ba0284117823b024e04940c6813d007e14c41e589ad19ea159459481308143167c2c6858f0142170c2d285f301b2191432586490c9a19a434c8103059e0f1401f818d03360d0469e8339061e0a5c45888b306a622ba0eec38f19b608bc0938125031a04f47b5803f0cd61a0c1e486848097012c1d6801c82a7115422d845d04c2163411781250a4e306c3c28efb0ef903d60a9858e814710246a1823719c233545f4847d04da028c2c782f70c9e03d20e1ca1701e504be09780f3001a003c51783c3156104be09781c283a7003422c8a1c825f08dc0288219001e0994139812e838700ac1f180f3001e00345468c61142906ee1a0850681ff0d641ad827918e20f546c08095074e3b041f940ad815a03f631881b5073a03fc67b40f381e62b2a056c1b50ad602b207dc02b154d03ce07980d71aca00ac0288631056e097418181b5138603ec71840f381e603f40dcc05102172bc45278e7315d103f64e180d701e602ac0078cb1059238c4028807b17b611cc57e8af51c5e098470f836f15f62bcc27d8af7038e01da07dc0311bfd03ce06b83e3007200340078e2f098101360268bda81cf0d14213828081af0104055c02b15b5021e1c785f480bb265c4dd89bd199a26da023ccb716ed010e4dc802b8252)))) (q (q (ReplayFast.packedGroup 6 0x4f462a817b011e019c05080fd07f60d641ae866b03e103f6048816f199638ca050ca4d07cd019e048817b15d2042c05085bf1df20cec0b98c1f01fa073c1928e33024a049c62a84ff000204ac7318ee900ce177a0b9c16f021616fc27c8091011e024c117824902e6290c5478cb3152905ce08584f915e6042c2df8249045e05bc048817b011e06040b98aed149a336a0c0cad31966292a0b9c10b0b7e08840b98181024505ce08585bf049208bc0b7813d02b201440f8416f821605b627f8afa82570924095410b80522b0a053c17b165502460148097165e025c10a85bf1df213fc0488abb014e048c092822102762e1c0f1800b13f1029e2df81591305024604b816d012602442df824918aa2aaa050c5bf1ada0554124812709fe3be427c8e9302160d1c68e830902de0912048c4f90122061c050813d014e025c27c809317422b7c4b140a1812e16fc77c809302460494110813b170e078c05040a7812e05cc05341878b7e31546478159031d06060c6818a814f060441e4091812e16fc27c8091014e065c09e8159030d065e2df8123024a063e0c682210317323409d418782e625f40c0c66b130105ce04980970bb619ac0038ab4814f16fc77c809306ba0d6405389fd0126025c555416d812e2d520b4c5b50b2d059e6368da51d9d05965ba89b916da03c469f4161800a24244ba89a712c1057e1a8834d1bd209520a9ce951aca150469e860504b904be5338357025e3c720a8c27519a903762a0853d07ae348a05ac2d901de0964169818f05f900ae5e580b5005610941ac846900760d642eb80dc828f0e1459340b5807636b401585d7084a0d6c1aa84a1016a037606e813980122b0a07fcb790c2a2df2026cbcb095a0bd2024ceb108a500ae024802b084a0d645e5804d0b7e03761ea84f9181e0de464784ff1a0a3bdc2ca404d884a0d6401584ed016901260158139167500ae09c8307009a3c9c5e5809501ba00ac2df8c8f02b2303c024402b8272013406e89f91e4e025401540dd884a0d641b4836d07523c9c04a8a610b3a114c07f84d3099e327a026cbcb070601344fc81470c260bcc27e85bf09fe037450b8bb7178209ac5ad4147809a365c4fc404d884a2f2c1ac838307aa013427c837908d22f841f9404d81ba305c026413f94be08cc5934139804604e42278b7e82730c1c53d8425027201846808d5a827300247148b2081ff109417980fe826b00a4593404f872a3c540274131880a0d42097c603058d01a61fd835906ba08bc2c28068825b0ae415b8e00825713e477c8ef71c8a165c60f8d26821f3be41438ed9068d042677c8093051a36a41ff822c81fb0a1c68640eb91fe043c143846a818f069c5c140ab82ae0a7463d81fc80e3304463d80ab0245006e2df84f90bfa01c400d815918aa186c19f84a30146176200ec01d0035027604b85bf09f223fc12480c7050e08ac2cb859905c6181c1e8407981fa35943188cf7073a06d403c865c8117186c12e40779df2056462a8c8f048e02e2025c095060e3c9c13c8003083e04242758037072a0d5c1ee808b0362012c08e812b183a3792025c09504f2107c084839506ae3c9c27e809d00ee0c1c092852700962cf4075412b84ba0cf45cb408b824e048c69e80550116118a090c1350309012e04a804b07f1045e75b80d7020502ce77c84f901660a92089cef902063adc0d2410b824a049c0d9829c82073adc0818d9f1a5a352a02ec05d1645029675b80a501ae075c6cf4109812a125a081c1db1b3d008606480d1032e0ae4010410183c6118207dc0011dde032207ac1550245039e14080e704ba05c469740f3860a150429e84fd1a2103a61578ec881c3303c14c81f281bf069c6898d3681b3353406bc2d51e35035606a80330c3605647868eb7191e34c40bf8181068e04ec196829302ce3ab405c40d59d22285c30d40cb819637341fb40cb87ee0fe46e7832a809301246f640b99bda35840748c868167055463d829d0c0a3452045c08b198636a417c829c815b357c1498c7a81570a7463d8cd2814737541ff40a18bbe2ab2048cc0f049235b427c8091183e0a746e3827b1a1a0a3c77b40918492049c62a8d6d0c7a13e40008215181e13fc77b8e451dea165c03d842b1a0a03541ab8d0d026a0de47ad83cf00de177c546407b981e31ec091812704a60a7203bccc90cfa049a034caff024901860048b17017a2ed202ec009162202f45b0405b80522a0a028ccdb19de19aa026ca9d000e2542025c4870195011e0158a0a806304540ae402b80162a72014c009022d008e05e8009157d007675083271b05006e74e8060801304040118a170036002400e863102d2087200ec0290046285c004801d16962d64666800f16aa02cc60b8aa0803b00740118a170052002400d84a900960872004c01d0046006c004802b0bfa18c40da85130a7900ae00e8023003614a405580510056270c0b486b509ee08bc006843f008e042a015c02900360024011801d0952012c27b80b903a100a627a801b803a008c00481290056028400d81b90036008c02889c3005238c2015c01b003a008c0048a1700a204a4018802b16962d641c4805d00a202440148f20806317f400c8d65036a013403e8541094e094c1278437031e13a431484891d4100ae00d81b9003600242a1802300a2270c014820704d6) (ReplayFast.packedGroup 6 0x3adc00f81591a62048c00180b902fe029409d4021806605745618017181e13e401a8eb70042068c1a381d70086029409d811d1b6201be6818d09015500860218ac302ba3adc00b8c0f024e094c1a381d7006a02940c283250041010e0498066806705745618017181e2a0c27c8093006a3adc0d38d4101be3c342a28103022e323c303829d16320c9408640179506057456184f90126005c08980431a81005e042803313f2080404289f9002e17e40ae8075158634c4240806f13f22a0c692860a80eb0574561807d18aa391c03a407d9586057475b800300fa0d1c14e80ec80fb00d4561833d04ba0a1c16b809480eb01bc4fc8a83010e182a037c9f90902338401a8a83010a153c0e2401780662a0c0ae8ac309f200d450b807d09fe01bc03a8087145e02a451e8919146e005c51a40a9945e27744ff89fb073e27d2043c3b1000a251c618890880eb01d44bf8ae314ea182c0ad839f130901d65178a391482286451f839f13d101be561815d1d6e03fc037403382ba2b0c27c80750006024c5418043010a00cc043818d015200144fc40a992e625c44848f6b12e902961428293068d021e01a8087000600cc042815d1a7a049c1728ac300ea0d040918093030a04cc0524087950602a2042c00300662b0c049803502ba05640918087010902a60ae8ac30006024c01980c718aa02a2063c00302ba2b0c063815701db34f4157817f0275031e117815d158613e403a8003006600d412e833b034634c40768265018d03b601a809301da0574086c02100cd03b6088888309a60282021c0351586057475b81a701be010c2a240c784320592054c16113f102960768066810f00d40ae8ac30212007c0498c551a62022a042c61b017101d6168828705ae0a7a01ac01f02ba00d45618127034e063427e8eed15ee2bcc4d18f6b15e900d6001808515062b0c0ae8eb7049a09441a381d7048e095c01a8075010e0294117815d15860864132821b02760b0c05440a59a9e0e040868ae6810f2b0c0eb815d1d6e035c4c98185065a047409d407582ba2b0c27c8eb700e902160ae8003158613e40498eb7010a01d60d38e5709fa15140528d3d022e01d2042c09315060c1c0434053874a02141ba8052810f021c4fc83b115ed021e1be8087134502960ae8ac3034e395c0638d3d014901260188a0a8003000402440e9800203a2010c001004102de00080b68197000406540eb800203aa085c0010281040600085aa81ff00040fd40fd80020faa076c00108f1038e000831481c3000426140d9800223fa06ac0010c79034e000827881a3000423640cf80023bca066c00105cd03260008b2c818b000464e40c18002038a05fc001183902ae00080cc814f00041fa40a380020fda050c00107f1027e00080c8812f00040684095800208b2049c00118c102464d88391166501de084807680fb03542df406b80fa01aa023c1cd008d02360d0847480ff00ac109406f80023c2a01ec24b05d203042df403180022f6a001c0010005007e0008c48801f156c59b40018002003c018801f0079013e5f38c8e807b00f456d402d95f6054457c401f957e2b0c00f8e8f0001007e0008c5509fe08bc6e88afa8003042c7178a8b012200b40008af513f2143c57e8005003e250a01fc07915e900060488a8b0b7e023401e807f000235fc0da839d02a50006545807f012e16fc27c803d000213fc091818d015a04ec0de81e300f638bc0bb8b451d322d5c5af839f16b900065458095012201fc2df84f9011a00040aa815900de01ec02784ed09e20b1c1c184fd0afe02ac01f407f95ea00b6717802d199d01be0f1810707a500b627c8af3012e00b45658057835e268a027c08d012a098403f84ef07aa0b1a016c04f0a860244545802d13f2015c037407f811a02541bc826080df16fc07084ff09f200f47438af315b62bec1cf8af880af0234000833d0526078c080810700fe01bc1758def18de13a407680ce805b16fc62a815913f204b401681f2809f150c04b8091151616fc27c8129011a00f402b8093013e31540ac8c8f1a6213fc0c681ab014207cc12e80a3052604ec198804f06b60e0c24d8af2809f08bc0468095007a000475d8d87009e36242c984b305460d94772848d11a2233c45a821b109603fc15585a30289028619e828503d634a204fc0051285024e29180971516024c00289570bee242204bc4f9007a38bc7438af315b6025c57c839f02d9025e2df8e2f012e00046078a170082268c2ab8afc812f16fc0008d4115e9010675b80d8805b078c020401f812a16fc27e8c8f02b2315427c808d015a04bc09d83990a72007c0698b87054600b2049c5bf02b2323c6988027185e031409d4091813e2ba2008c389041a0df46458d39075a0ebc206840b0021023e08a85be80cf17ac300403d80b6023c08a8067042a00f4549408f957e0024033809101262a72033c091001e019c04b8b2e80cf003c0ae808f0122019c72582251ada019c02d800118120b74686816b09ee35aa047c00f0122023c053409180ce00042df8eb71df202fc1a382d7050e075c68d8227023a060a047caf9011e024457d875f149d02460478a4f00ce13ec0008ce115ee02446a0803c8123019c27d8af7011e025c01e81bf1dc9019e08585bf09f205cc62a8e331c8205bc0488e330882042c2df8173024a)) (q (ReplayFast.packedGroup 6 0x46538af480ab00040198b5b176e2cd427f826b1781010e019804316b62f0c51682c9009616fc002804f12e9012e0148b3480870004019804316c232245ab8a111cf200cc508800116b213fc5af86150486017c2a6404380860b240008ce3063208bc50e8a2914562f6464c8179123e282c2c0818d023e245a021c001177a329c519403b8b7e00cc27f804a806b13fc0188ef90292007406984151b1e090403e803509d600ec2d0857280773ae434e829c806b034c20f8001077e0e9c1ab4027817e000403f84ff1df2032420a8347053a3cec79f401d9df20004019815918aa0424013824701a1006e0348588802b3be405f80c9010d00060148ac3003613f400a84ff000205740758313036a359419d8e5502ce0072016c0330b8a2d8200dcac3003600546e28525000200cc14382e305f60bfc1a182ee80372b0c27c8ac300360d0c18080f280372b0c00d8015000200cc04e401b803616fc0198c19002a3be463d801f06463b4200dc001002a059c00d84fd003b3454789853c803713f4000801502ce345468b8541068a15d406683a3060e098a00ac0010066007409a80150012006c59d4015803a04d400a8001006600b45918b11169600d401c84f716bd00e6019836517d900d6005803316ae050c08c822f046a08cc5ae8a6508520534683859912ae0304067402d803a04d40008035005a00a459d82c919c62fac09f8b370d0210a41e6403582fa007401a8029161d00d600e8135000200d401c85cf1c1e018201cc1350b9e2cea01ac01d026a000401a8029167600c4505831909f62cd201ac029136100b65878b2113422c7a00ec5bf00662b2c56d80010066026200ac02b002a045400e81351586009401784d1158500760478015802a16fc00a8adb0002007427c84fd014a27e40168005059625ea016c033070d007600a8001003a002c5898d7f0059007600a802b00d62afa00ac001006604d400a8b3b161e006e1658b22802b04d40158001001200945908035005e338a000c3e3031204e427e80590002002c56d400189f2000427e84ff0066012c001809300c9000601d8001002a13f402c4015800200ec004801500362cdc2fe824902d2036200dc0010076005414180c91ade0a440a48ae9003600242c1801d08f6121461f8205068e18c45f2820e803b0284065814a802b00ec000814915d2002400a8039003a297c1c58deb166d007601d8001029217f4124804301b214940858b3f05b231ec06e401580760004004801501aa2cda00ac01b007600040a48ae90012297c20789511362359411780148037000401d80c90292077c00480ef017e297c01d8001019205240ef80ef017e00245748415045e3d2c59b80b5012a0cb42f385ef0599000601d8001003a015427f84fd02b2315400d863100d6018c0728e071da60212031c03b0002015427e801b00d605643188c551a6213fc085825d00c6121424382b91aba029a035c1590c62000c62a8d3100ea00840454055827200ea00ec00115d200ec00484f909ee13d473a86b5045e007459b8055014218240514055801211ec742401d800200ec35a8e75188e13d427b84f915d2002400c85fd003a0fb408280a908f6025c61f800b135d00860ac8064800300ec0048a8300d6008401d813909f200045be8b7516f605940788e510cd5000601d802100d604e402a8033001600ec27c8003006e01940ab8155026e34cc083809701f6112c000806f0015015600584f9036a359460b80f51a7a27e468a80890c06181412e80c3056a0e5c02a80af014611ec2f0406b80422ba401d84ff09ee01ac0da86311a7a05c407382110a7e0e5c09a800b0186138a035c06b07160ab4634406b801226c2010c03b006617f403984ff09ee01ac056856f01ba06cc05585e718263aa41928020815b002c0a340ab8bfa18942d78c7b049e165a039c0190836097c01d804300e6042c7b0887880e7097c039800b15d200ec021810b08f609fa039c019083617f4071825f00760ad47b0804302160fb406e80730a020acc054c03318e602a2039c4f9015a02ac16080728153179c1928ea880b302fc059401b8006056431884ff00360164032c1231a5e0494056813b00fa019407440a5801608540158003014a048c0928d2f01a602b4344813b00ca027a052c00b012705640aa8157060e034c6c781371a66041c04f4087853a07ca042c0a3014e121c229402d805613fc183806301a5002e005802d1345002e01889f900162a2a016c0e1005901f60ea81e3068d016627e803302b213e474e8ead01a237b44fe802700b2132a016cc6900fa2afc0168a8b09fe2e4c6e8822f18aa06a2016ca8b00560c1c042802d149d018e0ac800318aa03dc7698062810b13fc634407d811e31a2023c031008d01d627c8159060e082a037c009158613e427f8afb15e6000c183831101862ba415a80e1018a268c57a8d65036a0e5c7aa822f0a8209dc57c4053961e009458a404d827a19aa021c4fd027101060148b2a806b2c44019c017012638c2010c44d012d007e1438094802f2b0c0ae8eb7002e303c745801f0042035c0198121024500ce0498a831586005c0ae8e8b003e008460780411d6e285c01984f9006a068c0bf8067014a04ec08e806f0b32165c6c780ab013e134c1958467009a014a00fc15d1586005c6078093006a) (q (ReplayFast.packedGroup 6 0x34e42e84009800e0014009838b001600340048131001d0026003800b000a0e2c00480151a72004200ac009149e002c002838b000e091c69c81311dda2ec2008c03d0bf5003e06a89768017000c56d400980062b6c04d8007001613e40008013000e0034002838b02bd001e000800500060024597800f026900160048ac300062b6c57484f9000e27e40028013001a17e4000801101aa004c0068d9907060d5c1ad846f06f2052421c40118002001c4fc8013001a0802003c00115e2000406a80050006005c772800715f22a2c6708f51149d003600a8076800b000406a84ff1df2007c0098149017e032402d829d068e048c0c681ad02c618cc00e4003827208540028215001a13fc62a822f0026000c0198afb006e37440108a8a800b00144a18ae909f20e2c69c8af2800b2b6c002800115e100164a1850f00320e0c1ab835d15fa003427f801115f62be4002800709f2000c4fc8a8b15e601340324019803e250c006862309fe004457d8af906fa32c40028007075613e400189f915162bcc032839f0b8204f40ab8a4f0a16014430f84fd00e2158410b8af703c60a4c449854703fd0046000800d002600cc008807b181e036c00c8d8f06760c946098007013e2a2a006caf50002004c019800d00362dcc4dc8b6d199a10ec7068a6b004a2dea00dc00d0036000400f8013138a2e241c78e0d17be08e41a6806d092212dc1e0845f0d29006e00680130066006c4df8ccd0712266409889cd038202da00dc00d0046006c574838f001210ec69c8e7c8037007c004802708762cdc036801b178d008e1c7801f033200342c18023004e333403680450a65009e00f800900662cac4b0804f00363caa011c01f001a008c2ab8cb71729008e2c18022804b0fec05b4023871e007c0cc8c8b17be0d341fe840100da05e4299847f06be0b146a2401b8002007c00484fd029e13fc59c81af17810036006801b0026268a006c0010026003400082e0803732dc00f401380022bc401281390026009c27f80d50292008c5398a7114f229dc6b2801b0b8208bc1ed8a6c804f00ac00980250046007c0138a7314e229ac0da801b14da34e46b382cb070637a474a8a7a804f00ac012802715ea008c7358ae915e6396c57c4013802600ae0128af51cee04e200dc03100f1004e01380130046006c5744027804a00c401f402580b600c400f805915ed008e0048190803f00cc565401b880e337c1a7401780522b0c4a1801515b5003e06a800e802b16fc12c8159002a04246988ded00fa043c09d40158b7e091c62a4011804a005c21a808d016d00364e2850f13a1002e06a85be800300a456184fd001613e40008033002a2d6c02e8b230bae0024588801116be00e409a801b04ca16b4006843d14220284018847b033a12fc016401b802200540198b2300122c4402e85d716be00e409a8b5b00022d6430a829f1b8a0b0c117802d0bba11ec2f88ecf16ba0fec0158041023614ac1a84015809600a400a80011666329c0244015802a000459989b103320e3c67a8176802b002400080330105004627b800b80522b0c00f89f90022005401580010036002c5df8ca71771006e00f89f9002a00045d68ca7175d002e008800b0036105411784ff01a60fec00f89f9002a000466d8bc1194e2eea00fc01b001600440138034803b05e416180fc8037002c00a8047005200042df8b32802b0004008802b006632245ad8b5716ba00545918009004a2c446fd8a64802b00ac0198b5d0002006c5ac400b80020044015803300162d146448b5916b62d5c5ae80151646006e27f85bf16be17040ba8509027a0d74091819306ad00560198009004a2c447148a648017000457a8001002200ac0058b79175e2efc00a812909fe01542df8bc117860cbc2e0801b19c5005659a8009004a2c6c6748a748017002c09c80110056002c09a8015157e065405e8bc6802b04d4015834919c600bc64c805280170044579856315b6002c00a803b0062015a00ac02b09fe16fc00a818d0246049c09e822f0a16338c16d8bc8802b00cc1b2817880230044011801d002a2dd45bc800116ee158c01889f90396353c2a84015802a007c00084bd176d007e021801d0046017c4fc85bf02923be451082c30a4a0a7c00f8241051a0d1c068808100cd017e018801c808f040455f4015808600740118b8b002a00c44fc401589fe2e4c5c78001171a072c2df8243002a2e5200ec0230022000400e8b7716da26e45bc8e2116e9007602180230002011c5c78baf176e272c1c881011a722c6c00e8974808f008c000804717162e340d789be808f038400084bd1391010e0118029000201045988b351666158c021805f182e011a02fc00100522ccc59a8059994e27e2011c03300b227e473c803316ae00445a285bf00be008c4d9405f806613fc5af8b4b00022d6400a80d502922d845ae8a650be217041b040598066008c01889b2804700cc0088b4500022d6407c8b4a80230004019801116b203145a540118002008c0188011171a03844e4401180b2008c018812915e6004402a89cb0c5e2f0a008c00b0b7e00c409480bb035e26fc008891f1332242407281591e6d0166011800b000200cc0148b31166a2ccc5958b230ac6305c021c9b1012206642984039842a00cc01c8b5e8047010c011805513f2000401980b113f2) (ReplayFast.packedGroup 0 0x2902ba004c4d180010026000c002800700122dcc1c5800d12de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21361 : (runProg 6 (evenMask 217) (s21361,get4 s21361 0) p21361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h35 h37 h50 h51 h53 h57 h66 h77 h99 h101 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u16 := (R (R (R (R Z6313 u13 13) u35 35) u77 77) u99 99)
  have u80 := (R (R (R (R Z6314 u13 13) u35 35) u77 77) u99 99)
  have u64 := (R (R (R (R Z6315 u13 13) u35 35) u77 77) u99 99)
  have u128 := (R (R (R (R Z6316 u13 13) u35 35) u77 77) u99 99)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21361 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5204,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1229 96),(R (R Z7081 u13 13) u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2141,Z3191⟩,⟨⟨Z391,Z5481,Z391,Z391⟩,⟨Z1388,Z7279,Z1388,Z1388⟩,(R u37 Z2312 37),Z3660⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6714,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u96 Z1556 96),(R (R Z7472 u13 13) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u115 (R Z2626 u99 99) 115),Z4791⟩,⟨⟨Z1076,Z6866,Z1076,Z1076⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z7712,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R Z2892 u128 128),Z5032⟩⟩,⟨⟨⟨Z185,Z5291,Z185,Z185⟩,⟨Z1283,Z7131,Z1283,Z1283⟩,Z2168,Z3248⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5568,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1418 32),(R (R Z7334 u35 35) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2376 112),Z3762⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6746,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1599 96),(R (R Z7538 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2680 u114 114),Z4876⟩,⟨⟨Z1125,(R (R Z6935 u13 13) u77 77),Z1125,Z1125⟩,⟨(R Z1971 u101 101),(R (R Z7776 u35 35) u99 99),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z3005,Z5072⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5356,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1338,Z7168,Z1338,Z1338⟩,Z2205,Z3397⟩,⟨⟨Z522,Z5687,Z522,Z522⟩,⟨(R u96 Z1458 96),(R (R Z7413 u13 13) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2409 48),Z3878⟩,⟨⟨Z992,(R (R Z6783 u13 13) u77 77),Z992,Z992⟩,⟨(R u96 Z1648 96),Z7615,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2785 u114 114) u117 117),Z4923⟩,⟨⟨Z1151,Z6994,Z1151,Z1151⟩,⟨(R u48 Z2035 48),(R (R Z7792 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3054,Z5128⟩⟩,⟨⟨⟨Z320,Z5397,Z320,Z320⟩,⟨Z1358,Z7221,Z1358,Z1358⟩,(R u48 Z2255 48),Z3515⟩,⟨⟨Z600,Z5784,Z600,Z600⟩,⟨(R Z1515 u77 77),(R (R Z7439 u13 13) u77 77),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u48 Z2462 48),Z4747⟩,⟨⟨Z1027,(R (R Z6839 u35 35) u99 99),Z1027,Z1027⟩,⟨Z1834,(R (R Z7659 u35 35) u99 99),Z1834,Z1834⟩,Z2840,Z4973⟩,⟨⟨Z1190,Z7040,Z1190,Z1190⟩,Z2079,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5172⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5228,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1238 96),Z7096,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2146,(R Z3205 u128 128)⟩,⟨⟨(R Z404 u80 80),Z5497,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1398,(R (R Z7297 u13 13) u77 77),Z1398,Z1398⟩,(R (R Z2343 u77 77) u101 101),Z3708⟩,⟨⟨Z768,(R (R Z6722 u35 35) u99 99),Z768,Z768⟩,⟨(R u96 Z1560 96),(R (R Z7482 u13 13) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4816⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6878,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u37 Z1930 37),(R (R Z7734 u35 35) u99 99),(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5045⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5301,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z7139 u35 35) u99 99),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2172,Z3252⟩,⟨⟨Z491,Z5576,Z491,Z491⟩,⟨(R u32 Z1430 32),(R (R Z7353 u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2386 112),Z3827⟩,⟨⟨Z936,Z6758,Z936,Z936⟩,⟨(R u96 Z1603 96),Z7585,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2750,Z4887⟩,⟨⟨Z1131,(R (R Z6944 u13 13) u77 77),Z1131,Z1131⟩,⟨(R Z1975 u101 101),(R (R Z7780 u35 35) u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5080⟩⟩,⟨⟨⟨Z289,Z5362,Z289,Z289⟩,⟨Z1342,Z7181,Z1342,Z1342⟩,Z2227,Z3434⟩,⟨⟨(R Z559 u67 67),Z5703,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1484,(R (R Z7424 u13 13) u77 77),Z1484,Z1484⟩,(R u112 Z2429 112),Z3882⟩,⟨⟨Z999,(R (R Z6790 u13 13) u77 77),Z999,Z999⟩,⟨Z1712,Z7642,Z1712,Z1712⟩,Z2797,Z4931⟩,⟨⟨Z1163,(R (R Z7004 u35 35) u99 99),Z1163,Z1163⟩,⟨(R u48 Z2048 48),(R (R Z7796 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3077 u64 64),Z5136⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5404,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1364,Z7235,Z1364,Z1364⟩,(R u112 Z2273 112),Z3589⟩,⟨⟨(R Z614 u80 80),Z5827,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1520 32),(R (R (R (R Z7444 u13 13) u35 35) u77 77) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2473 112),Z4758⟩,⟨⟨Z1031,Z6845,Z1031,Z1031⟩,⟨Z1857,Z7670,Z1857,Z1857⟩,(R Z2864 u64 64),Z4994⟩,⟨⟨Z1197,Z7049,Z1197,Z1197⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z3155 u117 117),Z5179⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5250,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨(R u96 Z1245 96),(R (R Z7109 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2159,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z441 65),Z5528,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z7302 u13 13) u77 77),Z1402,Z1402⟩,(R u48 Z2349 48),Z3715⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6735,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u32 Z1574 32),(R (R Z7503 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u115 Z2659 115),Z4839⟩,⟨⟨Z1099,(R (R Z6892 u35 35) u99 99),Z1099,Z1099⟩,⟨Z1943,(R (R Z7738 u35 35) u99 99),Z1943,Z1943⟩,Z2988,Z5056⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R (R Z7143 u35 35) u99 99),Z1311,Z1311⟩,Z2179,(R Z3261 u128 128)⟩,⟨⟨(R Z506 u66 66),Z5654,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z7367 u35 35) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2390 112),Z3832⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6766,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1607 96),(R (R Z7599 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4899⟩,⟨⟨Z1138,(R (R Z6962 u35 35) u99 99),Z1138,Z1138⟩,⟨(R u37 Z1993 37),(R (R Z7784 u35 35) u99 99),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3032,Z5087⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5376,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1350,(R (R Z7195 u13 13) u77 77),Z1350,Z1350⟩,(R Z2236 u99 99),Z3452⟩,⟨⟨(R Z564 u67 67),Z5746,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1497,(R (R Z7429 u13 13) u77 77),Z1497,Z1497⟩,(R u112 Z2433 112),Z4733⟩,⟨⟨Z1014,(R (R Z6809 u35 35) u99 99),Z1014,Z1014⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7649,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4940⟩,⟨⟨Z1177,(R (R Z7008 u35 35) u99 99),Z1177,Z1177⟩,⟨(R u112 Z2064 112),Z7828,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3101 u128 128),Z5151⟩⟩,⟨⟨⟨Z353,Z5414,Z353,Z353⟩,⟨Z1374,(R (R Z7259 u35 35) u99 99),Z1374,Z1374⟩,(R u112 Z2280 112),Z3615⟩,⟨⟨Z688,Z5842,Z688,Z688⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7454 u13 13) u35 35) u77 77) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2481 112),Z4764⟩,⟨⟨Z1040,(R (R Z6850 u35 35) u99 99),Z1040,Z1040⟩,⟨(R Z1865 u99 99),Z7694,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2870,Z5000⟩,⟨⟨Z1201,Z7064,Z1201,Z1201⟩,Z2122,Z3163,Z5189⟩⟩⟩,⟨⟨⟨⟨Z158,Z5269,Z158,Z158⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7124,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2164,(R Z3233 u64 64)⟩,⟨⟨(R Z455 u77 77),Z5549,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1409,(R (R Z7306 u13 13) u77 77),Z1409,Z1409⟩,(R u48 Z2361 48),Z3758⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6741,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1579 32),(R (R Z7534 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2671,Z4861⟩,⟨⟨Z1105,(R (R Z6908 u35 35) u99 99),Z1105,Z1105⟩,⟨Z1967,Z7749,Z1967,Z1967⟩,(R (R Z2996 u114 114) u121 121),Z5066⟩⟩,⟨⟨⟨Z247,Z5334,Z247,Z247⟩,⟨Z1322,Z7154,Z1322,Z1322⟩,Z2185,Z3339⟩,⟨⟨(R Z511 u66 66),Z5680,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z7380,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2404 48),Z3874⟩,⟨⟨(R u115 Z980 115),Z6773,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7603 u35 35) u99 99),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2780,Z4914⟩,⟨⟨Z1142,(R (R Z6983 u35 35) u99 99),Z1142,Z1142⟩,⟨(R (R Z2024 u99 99) u101 101),(R (R Z7788 u35 35) u99 99),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,(R u115 Z3043 115),Z5108⟩⟩,⟨⟨⟨Z308,Z5391,Z308,Z308⟩,⟨Z1354,Z7202,Z1354,Z1354⟩,(R u48 Z2247 48),Z3460⟩,⟨⟨(R Z590 u16 16),Z5770,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1505,(R (R Z7434 u13 13) u77 77),Z1505,Z1505⟩,(R u112 Z2437 112),Z4741⟩,⟨⟨Z1018,Z6828,Z1018,Z1018⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7655 u35 35) u99 99),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u115 Z2820 115),Z4950⟩,⟨⟨Z1186,Z7021,Z1186,Z1186⟩,(R u112 Z2071 112),Z3115,Z5165⟩⟩,⟨⟨⟨(R Z379 u16 16),Z5435,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1380,(R (R Z7263 u35 35) u99 99),Z1380,Z1380⟩,(R u112 Z2287 112),Z3619⟩,⟨⟨Z715,Z5858,Z715,Z715⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7458 u13 13) u35 35) u77 77) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u115 (R u113 Z2605 113) 115),Z4777⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6854 u35 35) u99 99),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1869 u99 99),(R (R Z7701 u35 35) u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R Z2887 u128 128),Z5017⟩,⟨⟨(R u32 Z1215 32),(R (R (R (R Z7073 u13 13) u35 35) u77 77) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2135 u97 97) u121 121),(R Z3182 u64 64),Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5206,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1232 96),Z7082,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2143,Z3192⟩,⟨⟨Z392,Z5482,Z392,Z392⟩,⟨Z1390,Z7287,Z1390,Z1390⟩,(R Z2318 u13 13),Z3680⟩,⟨⟨(R Z723 u80 80),Z6718,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u96 Z1557 96),(R (R Z7473 u13 13) u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2628,Z4793⟩,⟨⟨(R Z1089 u81 81),Z6867,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1924,Z7716,Z1924,Z1924⟩,Z2946,Z5036⟩⟩,⟨⟨⟨Z186,Z5292,Z186,Z186⟩,⟨Z1286,Z7132,Z1286,Z1286⟩,Z2169,Z3249⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5570,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),Z7336,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2377 112),Z3763⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6750,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1600 96),(R (R Z7569 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2734,Z4881⟩,⟨⟨Z1126,(R (R (R (R Z6937 u13 13) u35 35) u77 77) u99 99),Z1126,Z1126⟩,⟨(R Z1972 u101 101),(R (R Z7777 u35 35) u99 99),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3006,Z5074⟩⟩,⟨⟨⟨Z281,Z5357,Z281,Z281⟩,⟨Z1339,(R (R Z7173 u13 13) u77 77),Z1339,Z1339⟩,(R Z2214 u35 35),Z3399⟩,⟨⟨Z531,Z5689,Z531,Z531⟩,⟨Z1466,(R (R (R (R Z7414 u13 13) u35 35) u77 77) u99 99),Z1466,Z1466⟩,(R u48 Z2410 48),Z3879⟩,⟨⟨Z993,(R (R (R (R Z6784 u13 13) u35 35) u77 77) u99 99),Z993,Z993⟩,⟨(R u96 Z1649 96),Z7633,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2787,Z4927⟩,⟨⟨Z1152,Z6995,Z1152,Z1152⟩,⟨(R u48 Z2038 48),(R (R Z7793 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3056,Z5131⟩⟩,⟨⟨⟨Z329,Z5399,Z329,Z329⟩,⟨Z1359,Z7228,Z1359,Z1359⟩,(R u48 Z2260 48),Z3572⟩,⟨⟨Z605,Z5817,Z605,Z605⟩,⟨(R Z1516 u77 77),(R (R Z7440 u13 13) u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u48 Z2465 48),Z4749⟩,⟨⟨Z1028,Z6841,Z1028,Z1028⟩,⟨(R Z1840 u35 35),Z7667,(R Z1840 u35 35),(R Z1840 u35 35)⟩,Z2841,Z4975⟩,⟨⟨Z1191,Z7043,Z1191,Z1191⟩,Z2083,Z3147,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5233,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1241 96),(R (R Z7098 u35 35) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2151,(R Z3206 u128 128)⟩,⟨⟨(R Z405 u80 80),Z5508,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1399,(R (R (R (R Z7298 u13 13) u35 35) u77 77) u99 99),Z1399,Z1399⟩,(R (R Z2345 u77 77) u101 101),Z3710⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z6728,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u96 Z1561 96),(R (R Z7487 u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4819⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6879,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u37 Z1931 37),(R (R Z7735 u35 35) u99 99),(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5046⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5302,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z7140 u35 35) u99 99),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2176,Z3253⟩,⟨⟨Z497,Z5582,Z497,Z497⟩,⟨(R u32 Z1431 32),Z7355,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),Z3829⟩,⟨⟨Z941,Z6760,Z941,Z941⟩,⟨(R u96 Z1604 96),(R (R Z7588 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2754,Z4888⟩,⟨⟨Z1133,(R (R Z6945 u13 13) u77 77),Z1133,Z1133⟩,⟨Z1977,(R (R Z7781 u35 35) u99 99),Z1977,Z1977⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5081⟩⟩,⟨⟨⟨Z293,Z5368,Z293,Z293⟩,⟨Z1343,(R (R Z7190 u13 13) u77 77),Z1343,Z1343⟩,Z2228,Z3437⟩,⟨⟨(R Z560 u67 67),Z5704,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1489 u13 13),(R (R (R (R Z7425 u13 13) u35 35) u77 77) u99 99),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2430 112),Z3883⟩,⟨⟨Z1002,(R (R Z6792 u13 13) u77 77),Z1002,Z1002⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z7643 u35 35) u99 99),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,Z2807,Z4935⟩,⟨⟨Z1164,(R (R Z7005 u35 35) u99 99),Z1164,Z1164⟩,⟨(R u48 Z2050 48),Z7819,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3080,Z5137⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5406,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1369,(R (R Z7239 u35 35) u99 99),Z1369,Z1369⟩,(R u112 Z2274 112),Z3591⟩,⟨⟨(R Z616 u80 80),Z5833,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1521 32),(R (R Z7446 u13 13) u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2474 112),Z4760⟩,⟨⟨Z1037,Z6846,Z1037,Z1037⟩,⟨Z1858,Z7671,Z1858,Z1858⟩,(R Z2865 u64 64),Z4995⟩,⟨⟨Z1198,Z7058,Z1198,Z1198⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z3156 u117 117) u121 121),Z5181⟩⟩⟩,⟨⟨⟨⟨Z141,Z5251,Z141,Z141⟩,⟨(R u96 Z1247 96),Z7118,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2160,Z3211⟩,⟨⟨(R u65 Z446 65),Z5529,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z7303 u13 13) u77 77),Z1403,Z1403⟩,(R u48 Z2351 48),Z3716⟩,⟨⟨(R Z775 u80 80),Z6736,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1576 32),(R (R Z7513 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u115 Z2661 115),Z4842⟩,⟨⟨Z1101,Z6895,Z1101,Z1101⟩,⟨Z1962,(R (R Z7739 u35 35) u99 99),Z1962,Z1962⟩,Z2991,Z5059⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5330,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R (R Z7144 u35 35) u99 99),Z1315,Z1315⟩,Z2180,(R Z3262 u128 128)⟩,⟨⟨(R Z507 u66 66),Z5656,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z7368 u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2401,Z3861⟩,⟨⟨Z967,Z6769,Z967,Z967⟩,⟨(R u96 Z1608 96),(R (R Z7600 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4903⟩,⟨⟨Z1139,(R (R Z6973 u35 35) u99 99),Z1139,Z1139⟩,⟨(R Z2002 u35 35),(R (R Z7785 u35 35) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,(R u115 Z3033 115),Z5096⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5378,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1351,(R (R Z7196 u13 13) u77 77),Z1351,Z1351⟩,(R Z2240 u99 99),Z3455⟩,⟨⟨Z565,Z5764,Z565,Z565⟩,⟨Z1499,(R (R Z7431 u13 13) u77 77),Z1499,Z1499⟩,(R u112 Z2434 112),Z4734⟩,⟨⟨Z1015,Z6811,Z1015,Z1015⟩,⟨Z1749,Z7651,Z1749,Z1749⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4944⟩,⟨⟨Z1178,Z7016,Z1178,Z1178⟩,⟨(R u112 Z2065 112),Z7830,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3103 u128 128),Z5153⟩⟩,⟨⟨⟨Z360,Z5417,Z360,Z360⟩,⟨Z1375,(R (R Z7260 u35 35) u99 99),Z1375,Z1375⟩,(R u112 Z2281 112),Z3616⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5848,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7455 u13 13) u35 35) u77 77) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4766⟩,⟨⟨Z1042,(R (R Z6851 u35 35) u99 99),Z1042,Z1042⟩,⟨(R Z1866 u99 99),(R (R Z7698 u35 35) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2879,Z5001⟩,⟨⟨(R u32 Z1203 32),Z7065,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R Z2130 u97 97) u121 121),Z3176,Z5192⟩⟩⟩,⟨⟨⟨⟨Z159,Z5273,Z159,Z159⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7127,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2165,(R Z3234 u64 64)⟩,⟨⟨Z459,Z5559,Z459,Z459⟩,⟨Z1410,(R (R Z7311 u35 35) u99 99),Z1410,Z1410⟩,(R u48 Z2362 48),Z3759⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6742,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1580 32),(R (R Z7535 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2672,Z4862⟩,⟨⟨Z1111,Z6919,Z1111,Z1111⟩,⟨Z1968,Z7752,Z1968,Z1968⟩,(R (R Z2997 u114 114) u121 121),Z5067⟩⟩,⟨⟨⟨Z261,Z5338,Z261,Z261⟩,⟨Z1326,Z7155,Z1326,Z1326⟩,Z2188,Z3340⟩,⟨⟨Z512,Z5683,Z512,Z512⟩,⟨(R u96 Z1452 96),Z7381,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2406 48),Z3875⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6774,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),(R (R Z7604 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2781 u114 114) u117 117),Z4915⟩,⟨⟨Z1145,Z6985,Z1145,Z1145⟩,⟨(R (R Z2026 u99 99) u101 101),(R (R Z7789 u35 35) u99 99),(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,(R u115 Z3045 115),Z5109⟩⟩,⟨⟨⟨Z309,Z5393,Z309,Z309⟩,⟨Z1355,(R (R Z7206 u35 35) u99 99),Z1355,Z1355⟩,(R u48 Z2248 48),Z3465⟩,⟨⟨(R Z591 u16 16),Z5772,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R (R (R (R Z7435 u13 13) u35 35) u77 77) u99 99),Z1507,Z1507⟩,(R u48 Z2456 48),Z4743⟩,⟨⟨Z1019,Z6829,Z1019,Z1019⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7656 u35 35) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u115 Z2830 115),Z4960⟩,⟨⟨Z1187,Z7035,Z1187,Z1187⟩,(R u112 Z2073 112),Z3121,Z5166⟩⟩,⟨⟨⟨Z380,Z5438,Z380,Z380⟩,⟨Z1381,(R (R Z7264 u35 35) u99 99),Z1381,Z1381⟩,Z2295,Z3620⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5862,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u96 Z1547 96),(R (R (R (R Z7459 u13 13) u35 35) u77 77) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u115 (R u113 Z2612 113) 115),Z4778⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6855 u35 35) u99 99),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u37 Z1873 37),(R (R Z7702 u35 35) u99 99),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2888 u128 128),Z5019⟩,⟨⟨(R u32 Z1218 32),(R (R Z7076 u13 13) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2136,(R Z3184 u64 64),Z5200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5220,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1235 96),(R (R Z7086 u35 35) u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2144,Z3193⟩,⟨⟨(R Z400 u80 80),Z5486,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1394,(R (R Z7294 u13 13) u77 77),Z1394,Z1394⟩,Z2327,Z3684⟩,⟨⟨(R Z749 u16 16),Z6719,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1558 96),(R (R Z7476 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2647,Z4795⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6870,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u37 Z1927 37),Z7726,(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z2962,Z5039⟩⟩,⟨⟨⟨Z187,Z5294,Z187,Z187⟩,⟨(R Z1301 u81 81),Z7135,(R Z1301 u81 81),(R Z1301 u81 81)⟩,Z2170,Z3250⟩,⟨⟨Z488,Z5571,Z488,Z488⟩,⟨(R u32 Z1420 32),Z7343,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2378 112),Z3764⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6751,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z7571,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2748,Z4883⟩,⟨⟨Z1127,(R (R Z6940 u13 13) u77 77),Z1127,Z1127⟩,⟨(R Z1973 u101 101),(R (R Z7778 u35 35) u99 99),(R Z1973 u101 101),(R Z1973 u101 101)⟩,Z3009,Z5076⟩⟩,⟨⟨⟨Z283,Z5359,Z283,Z283⟩,⟨Z1340,Z7176,Z1340,Z1340⟩,Z2219,Z3432⟩,⟨⟨Z541,Z5691,Z541,Z541⟩,⟨Z1471,(R (R Z7419 u13 13) u77 77),Z1471,Z1471⟩,(R u48 Z2411 48),Z3880⟩,⟨⟨Z995,(R (R Z6787 u13 13) u77 77),Z995,Z995⟩,⟨(R u96 Z1652 96),(R (R Z7634 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2795,Z4929⟩,⟨⟨Z1160,(R (R Z7002 u35 35) u99 99),Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R (R Z7794 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3060,Z5132⟩⟩,⟨⟨⟨Z340,Z5401,Z340,Z340⟩,⟨Z1360,(R (R Z7229 u35 35) u99 99),Z1360,Z1360⟩,(R u48 Z2261 48),Z3575⟩,⟨⟨Z606,Z5819,Z606,Z606⟩,⟨(R Z1517 u77 77),(R (R Z7442 u13 13) u77 77),(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4751⟩,⟨⟨Z1029,Z6842,Z1029,Z1029⟩,⟨(R Z1843 u35 35),Z7668,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2844,Z4977⟩,⟨⟨Z1194,(R (R Z7044 u35 35) u99 99),Z1194,Z1194⟩,Z2084,(R (R Z3152 u117 117) u121 121),Z5174⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5234,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1242 96),Z7100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2154,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z434 65),Z5522,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z7300 u13 13) u77 77),Z1400,Z1400⟩,(R (R Z2346 u77 77) u101 101),Z3712⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z6731,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1570,(R (R Z7488 u13 13) u77 77),Z1570,Z1570⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4822⟩,⟨⟨Z1095,Z6884,Z1095,Z1095⟩,⟨(R u37 Z1932 37),(R (R Z7736 u35 35) u99 99),(R u37 Z1932 37),(R u37 Z1932 37)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5049⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5308,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z7141 u35 35) u99 99),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2177,Z3257⟩,⟨⟨Z501,Z5583,Z501,Z501⟩,⟨(R u32 Z1432 32),(R (R Z7363 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z3830⟩,⟨⟨(R u3 Z944 3),(R (R Z6764 u13 13) u77 77),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1605 96),Z7590,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4892⟩,⟨⟨Z1134,(R (R Z6950 u35 35) u99 99),Z1134,Z1134⟩,⟨(R u37 Z1980 37),(R (R Z7782 u35 35) u99 99),(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5082⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5374,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1347,(R (R Z7192 u13 13) u77 77),Z1347,Z1347⟩,Z2231,Z3439⟩,⟨⟨(R Z562 u67 67),Z5707,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1490 u13 13),(R (R Z7427 u13 13) u77 77),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u112 Z2431 112),Z3885⟩,⟨⟨Z1005,Z6799,Z1005,Z1005⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7645,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4936⟩,⟨⟨Z1167,(R (R Z7006 u35 35) u99 99),Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z7821,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3081,Z5149⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5407,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1371,(R (R Z7248 u35 35) u99 99),Z1371,Z1371⟩,(R u112 Z2275 112),Z3596⟩,⟨⟨(R Z617 u80 80),Z5839,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1522 32),(R (R Z7450 u13 13) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2477 112),Z4761⟩,⟨⟨Z1038,Z6847,Z1038,Z1038⟩,⟨Z1859,(R (R Z7688 u35 35) u99 99),Z1859,Z1859⟩,(R Z2866 u64 64),Z4996⟩,⟨⟨Z1199,(R (R Z7059 u35 35) u99 99),Z1199,Z1199⟩,Z2110,(R (R Z3157 u117 117) u121 121),Z5182⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5254,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1254,(R (R Z7119 u35 35) u99 99),Z1254,Z1254⟩,Z2161,Z3222⟩,⟨⟨(R u65 Z447 65),Z5543,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R (R Z7304 u13 13) u77 77),Z1405,Z1405⟩,(R u48 Z2352 48),Z3733⟩,⟨⟨Z883,Z6737,Z883,Z883⟩,⟨(R u32 Z1577 32),(R (R Z7522 u35 35) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u115 Z2662 115),Z4847⟩,⟨⟨Z1102,(R (R Z6902 u13 13) u77 77),Z1102,Z1102⟩,⟨Z1963,(R (R Z7740 u35 35) u99 99),Z1963,Z1963⟩,(R (R Z2993 u114 114) u121 121),Z5061⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5331,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z7152,Z1316,Z1316⟩,Z2182,Z3335⟩,⟨⟨(R Z509 u66 66),Z5658,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1446 96),Z7377,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2402 48),Z3863⟩,⟨⟨(R u115 Z969 115),(R (R Z6770 u35 35) u99 99),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1624,(R (R Z7601 u35 35) u99 99),Z1624,Z1624⟩,Z2774,Z4904⟩,⟨⟨Z1140,Z6975,Z1140,Z1140⟩,⟨Z2013,(R (R Z7786 u35 35) u99 99),Z2013,Z2013⟩,(R u115 Z3034 115),Z5103⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5380,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1352,(R (R Z7197 u13 13) u77 77),Z1352,Z1352⟩,Z2242,Z3456⟩,⟨⟨Z567,Z5766,Z567,Z567⟩,⟨Z1501,(R (R Z7432 u13 13) u77 77),Z1501,Z1501⟩,(R u112 Z2435 112),Z4737⟩,⟨⟨Z1016,Z6819,Z1016,Z1016⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7653 u35 35) u99 99),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u115 Z2818 115),Z4946⟩,⟨⟨Z1180,Z7017,Z1180,Z1180⟩,⟨(R u112 Z2067 112),Z7831,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3104 u128 128),Z5155⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5425,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1376,(R (R Z7261 u35 35) u99 99),Z1376,Z1376⟩,(R u112 Z2285 112),Z3617⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5849,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u32 Z1534 32),(R (R (R (R Z7456 u13 13) u35 35) u77 77) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u115 (R u113 Z2602 113) 115),Z4767⟩,⟨⟨Z1044,(R (R Z6852 u35 35) u99 99),Z1044,Z1044⟩,⟨(R Z1867 u99 99),(R (R Z7699 u35 35) u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2882,Z5014⟩,⟨⟨(R u32 Z1206 32),(R (R Z7071 u13 13) u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2133 u97 97) u121 121),(R Z3179 u64 64),Z5194⟩⟩⟩,⟨⟨⟨⟨Z160,Z5275,Z160,Z160⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7128 u35 35) u99 99),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2166,(R Z3235 u64 64)⟩,⟨⟨Z472,Z5564,Z472,Z472⟩,⟨Z1411,(R (R Z7323 u35 35) u99 99),Z1411,Z1411⟩,(R u48 Z2364 48),Z3760⟩,⟨⟨Z920,Z6744,Z920,Z920⟩,⟨(R u32 Z1581 32),(R (R Z7536 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2673,Z4864⟩,⟨⟨Z1114,Z6920,Z1114,Z1114⟩,⟨Z1969,Z7753,Z1969,Z1969⟩,(R Z2998 u114 114),Z5069⟩⟩,⟨⟨⟨Z262,Z5339,Z262,Z262⟩,⟨Z1327,Z7156,Z1327,Z1327⟩,Z2189,Z3394⟩,⟨⟨Z518,Z5685,Z518,Z518⟩,⟨(R u96 Z1456 96),Z7382,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z3876⟩,⟨⟨Z989,Z6775,Z989,Z989⟩,⟨(R u96 Z1644 96),Z7612,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2782 u114 114) u117 117),Z4917⟩,⟨⟨Z1148,Z6987,Z1148,Z1148⟩,⟨(R (R Z2029 u99 99) u101 101),(R (R Z7790 u35 35) u99 99),(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,(R Z3048 u121 121),Z5111⟩⟩,⟨⟨⟨Z310,Z5395,Z310,Z310⟩,⟨Z1356,Z7209,Z1356,Z1356⟩,(R u48 Z2249 48),Z3467⟩,⟨⟨Z593,Z5775,Z593,Z593⟩,⟨Z1510,(R (R Z7437 u13 13) u77 77),Z1510,Z1510⟩,(R u48 Z2457 48),Z4744⟩,⟨⟨Z1021,(R (R Z6830 u35 35) u99 99),Z1021,Z1021⟩,⟨Z1818,(R (R Z7657 u35 35) u99 99),Z1818,Z1818⟩,(R u115 Z2831 115),Z4967⟩,⟨⟨Z1188,(R (R Z7038 u13 13) u77 77),Z1188,Z1188⟩,(R u112 Z2074 112),(R (R (R Z3127 u53 53) u57 57) u189 189),Z5168⟩⟩,⟨⟨⟨Z382,Z5449,Z382,Z382⟩,⟨Z1382,Z7273,Z1382,Z1382⟩,(R u37 Z2300 37),Z3656⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5871,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7460 u13 13) u35 35) u77 77) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u115 (R u113 Z2614 113) 115),Z4785⟩,⟨⟨Z1070,Z6863,Z1070,Z1070⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7703 u35 35) u99 99),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R Z2890 u128 128),Z5026⟩,⟨⟨(R u32 Z1219 32),(R (R Z7079 u13 13) u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2138,Z3189,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5225,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1236 96),Z7091,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2145,Z3202⟩,⟨⟨(R Z403 u80 80),Z5488,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1397,(R (R Z7296 u13 13) u77 77),Z1397,Z1397⟩,Z2333,Z3707⟩,⟨⟨Z767,Z6720,Z767,Z767⟩,⟨(R u96 Z1559 96),(R (R Z7481 u13 13) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2648,Z4797⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6877,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u37 Z1928 37),Z7727,(R u37 Z1928 37),(R u37 Z1928 37)⟩,Z2965,Z5043⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5296,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z7138 u35 35) u99 99),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2171,Z3251⟩,⟨⟨Z489,Z5575,Z489,Z489⟩,⟨(R u32 Z1424 32),(R (R Z7344 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2385 112),Z3826⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6755 u35 35) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1602 96),(R (R Z7579 u35 35) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2749,Z4885⟩,⟨⟨Z1128,(R (R Z6943 u13 13) u77 77),Z1128,Z1128⟩,⟨(R Z1974 u101 101),(R (R Z7779 u35 35) u99 99),(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z3018,Z5078⟩⟩,⟨⟨⟨Z288,Z5361,Z288,Z288⟩,⟨Z1341,(R (R Z7179 u35 35) u99 99),Z1341,Z1341⟩,Z2225,Z3433⟩,⟨⟨Z545,Z5692,Z545,Z545⟩,⟨Z1477,(R (R Z7421 u13 13) u77 77),Z1477,Z1477⟩,(R u112 Z2428 112),Z3881⟩,⟨⟨Z997,(R (R Z6788 u13 13) u77 77),Z997,Z997⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7638,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2796,Z4930⟩,⟨⟨Z1161,(R (R Z7003 u35 35) u99 99),Z1161,Z1161⟩,⟨(R u48 Z2047 48),(R (R Z7795 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3061,Z5134⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5402,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1362,Z7231,Z1362,Z1362⟩,(R u112 Z2269 112),Z3579⟩,⟨⟨(R Z612 u80 80),Z5826,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1518 u77 77),(R (R Z7443 u13 13) u77 77),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u112 Z2472 112),Z4754⟩,⟨⟨Z1030,Z6843,Z1030,Z1030⟩,⟨Z1856,Z7669,Z1856,Z1856⟩,Z2852,Z4992⟩,⟨⟨Z1196,Z7047,Z1196,Z1196⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z3153 u117 117) u121 121),Z5177⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5248,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1244 96),Z7103,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2156,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z440 65),Z5525,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z7301 u13 13) u77 77),Z1401,Z1401⟩,(R (R Z2347 u77 77) u101 101),Z3713⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z6734,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1572,(R (R Z7492 u35 35) u99 99),Z1572,Z1572⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4824⟩,⟨⟨Z1098,Z6885,Z1098,Z1098⟩,⟨(R u37 Z1934 37),(R (R Z7737 u35 35) u99 99),(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5052⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5309,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1307,(R (R Z7142 u35 35) u99 99),Z1307,Z1307⟩,Z2178,(R Z3260 u128 128)⟩,⟨⟨Z504,Z5653,Z504,Z504⟩,⟨(R u96 Z1440 96),(R (R Z7364 u35 35) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),Z3831⟩,⟨⟨(R u3 Z953 3),Z6765,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1606 96),(R (R Z7598 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4893⟩,⟨⟨Z1137,Z6960,Z1137,Z1137⟩,⟨(R u37 Z1991 37),(R (R Z7783 u35 35) u99 99),(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R u115 Z3030 115),Z5086⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5375,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1348,(R (R (R (R Z7193 u13 13) u35 35) u77 77) u99 99),Z1348,Z1348⟩,Z2234,Z3451⟩,⟨⟨(R Z563 u67 67),Z5744,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1491 u13 13),(R (R Z7428 u13 13) u77 77),(R Z1491 u13 13),(R Z1491 u13 13)⟩,(R u112 Z2432 112),Z3886⟩,⟨⟨Z1009,Z6804,Z1009,Z1009⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7647,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4938⟩,⟨⟨Z1175,(R (R Z7007 u35 35) u99 99),Z1175,Z1175⟩,⟨(R u112 Z2061 112),Z7825,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3092,Z5150⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5413,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1373,(R (R Z7258 u35 35) u99 99),Z1373,Z1373⟩,(R u112 Z2279 112),Z3614⟩,⟨⟨Z671,Z5841,Z671,Z671⟩,⟨(R u32 Z1523 32),(R (R Z7452 u13 13) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2478 112),Z4762⟩,⟨⟨Z1039,(R (R Z6849 u35 35) u99 99),Z1039,Z1039⟩,⟨Z1860,Z7692,Z1860,Z1860⟩,Z2867,Z4998⟩,⟨⟨Z1200,Z7061,Z1200,Z1200⟩,Z2116,Z3158,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z5256,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1255,Z7121,Z1255,Z1255⟩,Z2162,Z3229⟩,⟨⟨(R u65 Z452 65),Z5547,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,(R (R Z7305 u13 13) u77 77),Z1408,Z1408⟩,(R u48 Z2360 48),Z3738⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z6739 u35 35) u99 99),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1578 32),(R (R Z7533 u35 35) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u115 Z2663 115),Z4860⟩,⟨⟨Z1104,Z6906,Z1104,Z1104⟩,⟨Z1966,Z7748,Z1966,Z1966⟩,(R (R Z2994 u114 114) u121 121),Z5065⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z5333,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1317,Z7153,Z1317,Z1317⟩,Z2184,Z3337⟩,⟨⟨(R Z510 u66 66),Z5670,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1450 96),Z7379,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2403 48),Z3873⟩,⟨⟨(R u115 Z971 115),Z6772,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u32 Z1636 32),(R (R Z7602 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2776,Z4909⟩,⟨⟨Z1141,Z6982,Z1141,Z1141⟩,⟨Z2023,(R (R Z7787 u35 35) u99 99),Z2023,Z2023⟩,(R u115 Z3042 115),Z5107⟩⟩,⟨⟨⟨Z300,Z5390,Z300,Z300⟩,⟨Z1353,(R (R Z7200 u13 13) u77 77),Z1353,Z1353⟩,(R u48 Z2243 48),Z3458⟩,⟨⟨(R Z588 u16 16),Z5768,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R Z7433 u13 13) u77 77),Z1503,Z1503⟩,(R u112 Z2436 112),Z4739⟩,⟨⟨Z1017,(R (R Z6820 u35 35) u99 99),Z1017,Z1017⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7654 u35 35) u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u115 Z2819 115),Z4948⟩,⟨⟨Z1185,Z7018,Z1185,Z1185⟩,(R u112 Z2070 112),Z3105,Z5156⟩⟩,⟨⟨⟨(R Z378 u16 16),Z5429,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1378,(R (R Z7262 u35 35) u99 99),Z1378,Z1378⟩,(R u112 Z2286 112),Z3618⟩,⟨⟨(R Z697 u16 16),Z5852,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u32 Z1535 32),(R (R (R (R Z7457 u13 13) u35 35) u77 77) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u115 (R u113 Z2603 113) 115),Z4774⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6853 u35 35) u99 99),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1868 u99 99),(R (R Z7700 u35 35) u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2885,Z5015⟩,⟨⟨(R u32 Z1210 32),(R (R Z7072 u13 13) u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2134 u97 97) u121 121),(R Z3181 u64 64),Z5196⟩⟩⟩,⟨⟨⟨⟨Z161,Z5285,Z161,Z161⟩,⟨Z1281,Z7130,Z1281,Z1281⟩,Z2167,(R Z3236 u64 64)⟩,⟨⟨Z478,Z5566,Z478,Z478⟩,⟨Z1412,Z7333,Z1412,Z1412⟩,(R u112 Z2375 112),Z3761⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6745,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1582 32),(R (R Z7537 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2674,Z4866⟩,⟨⟨Z1122,(R (R Z6923 u35 35) u99 99),Z1122,Z1122⟩,⟨Z1970,Z7760,Z1970,Z1970⟩,Z2999,Z5071⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5353,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1335,Z7159,Z1335,Z1335⟩,Z2192,Z3395⟩,⟨⟨Z519,Z5686,Z519,Z519⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7402 u13 13) u35 35) u77 77) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2408 48),Z3877⟩,⟨⟨Z991,(R (R Z6780 u13 13) u77 77),Z991,Z991⟩,⟨(R u96 Z1645 96),Z7614,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2783 u114 114) u117 117),Z4921⟩,⟨⟨Z1149,(R (R Z6992 u35 35) u99 99),Z1149,Z1149⟩,⟨Z2030,(R (R Z7791 u35 35) u99 99),Z2030,Z2030⟩,Z3052,Z5113⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5396,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1357,(R (R Z7218 u35 35) u99 99),Z1357,Z1357⟩,(R u48 Z2253 48),Z3510⟩,⟨⟨Z599,Z5777,Z599,Z599⟩,⟨(R Z1513 u77 77),(R (R Z7438 u13 13) u77 77),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R u48 Z2461 48),Z4745⟩,⟨⟨Z1023,Z6834,Z1023,Z1023⟩,⟨Z1831,(R (R Z7658 u35 35) u99 99),Z1831,Z1831⟩,(R Z2837 u117 117),Z4971⟩,⟨⟨Z1189,Z7039,Z1189,Z1189⟩,(R u112 Z2076 112),(R (R (R Z3130 u53 53) u57 57) u189 189),Z5170⟩⟩,⟨⟨⟨Z383,Z5452,Z383,Z383⟩,⟨Z1385,Z7276,Z1385,Z1385⟩,(R u37 Z2306 37),Z3658⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6713,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u96 Z1549 96),(R (R Z7468 u13 13) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u115 (R u113 Z2616 113) 115),Z4789⟩,⟨⟨Z1071,Z6865,Z1071,Z1071⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7704 u35 35) u99 99),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R Z2891 u128 128),Z5030⟩,⟨⟨(R u32 Z1221 32),(R (R Z7080 u13 13) u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2140,Z3190,Z5202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21361 ok21361)
