import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26040 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3416479) (lf 2113540) (lf 2113540)) (node (lf 1384489) (lf 6715425577628246376478) (lf 1384489) (lf 1384489)) (node (lf 14832738507) (lf 1098956382189010958) (lf 14832738507) (lf 14832738507)) (lf 140203773452463)) (node (node (lf 95118293049477) (lf 7822230214356251344912) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670225) (lf 8855337970971087274030) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1098993765584617492) (lf 1744981) (lf 1744981)) (lf 140204578660539)) (node (node (lf 1252047977422454807) (lf 6641611576436974796824) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 945844442500841494) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 7453232293481722200100) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 85837127537679366701088780) (lf 7822131141761518780444) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516129) (lf 8781559980984648679432) (lf 516129) (lf 516129)) (node (lf 778333) (lf 1071967769371164722) (lf 778333) (lf 778333)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 878301993096364056) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 9298059819944828796958) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1071934784559497230) (lf 114912858267791) (lf 114912858267791)) (lf 137455330025682)) (node (node (lf 1216014783430656015) (lf 9298239956233342550032) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 91269531746326) (lf 48934106587159) (lf 48934106587159)) (lf 16980549853)) (node (node (lf 84628054252200188107210772) (lf 8043591147639215128600) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 91270270599206) (lf 16845873339) (lf 16845873339)) (node (lf 138003407855771) (lf 115459727441956) (lf 138003407855771) (lf 138003407855771)) (lf 3490073)) (node (node (lf 86441664369572614550765582) (lf 7822194192156302082076) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 8781388846397831544844) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 13556957258) (lf 2105561) (lf 2105561)) (lf 3342675))) (node (node (node (lf 110512261177481) (lf 1144034165206794330) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992677) (lf 7600869298665473605672) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 90163309215764) (lf 1712209) (lf 1712209)) (lf 1135041812513849524)) (node (node (lf 82209907429036952849072140) (lf 6715326495137909162008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 725162012505718792) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917878962176150) (lf 7453376400973216923670) (lf 999917878962176150) (lf 999917878962176150)) (lf 9445881521099197104318)) (node (node (lf 50031738740763) (lf 8043618169236979400728) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 16778535034) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 9224317882944665042980) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 270353) (lf 7822257242551085383708) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 693632409685622798) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16175128745) (lf 8781596046065551425610) (lf 16175128745) (lf 16175128745)) (lf 3211631))) (node (node (node (lf 1155085) (lf 9371648630159615164432) (lf 1155085) (lf 1155085)) (node (lf 11879702671) (lf 9371873823335123632168) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 115454224252948) (lf 14027399313) (lf 14027399313)) (lf 1153058410180837560)) (node (node (lf 29138736029701) (lf 7379454317788934766616) (lf 29138736029701) (lf 29138736029701)) (node (lf 104465954168982) (lf 1125988426924900364) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384921) (lf 91269800181786) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 120409073901723) (lf 9150512885654113337368) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309039) (lf 90169080578056) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 8781559997477323096102) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 99517413499013) (lf 9298239962830412316700) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 9224047654872394416142) (lf 50033081294923) (lf 50033081294923)) (lf 16980222125) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 8043591150937750011934) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 111060204470286) (lf 1695823) (lf 1695823)) (lf 1080995317645164718)) (node (node (lf 7526974222789667537028) (lf 9297978747454954586128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 9298113871936450363438) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 134148338384916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135045111048782010)) (node (node (lf 118208171548823) (lf 7527055291976643887128) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 1098966830100152346) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 747687706016137252) (lf 121510733439131) (lf 121510733439131)) (lf 3490065)) (node (node (lf 846764701413228684) (lf 9150296715071022415900) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 401441) (lf 675616911396077580) (lf 401441) (lf 401441)) (node (lf 663585) (lf 1098993765584617522) (lf 663585) (lf 663585)) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 963877532842246168) (lf 13745036271621) (lf 13745036271621)) (node (lf 102266259734666) (lf 8855392005370522796062) (lf 102266259734666) (lf 102266259734666)) (node (lf 131406606491851) (lf 693636807732150292) (lf 131406606491851) (lf 131406606491851)) (lf 8121131061)) (node (node (lf 113811198828687) (lf 6420169582758764707864) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661834773) (lf 9298140900131284402234) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 10066739222) (lf 47834326425623) (lf 47834326425623)) (lf 69827243729007)) (node (node (lf 119307280507017) (lf 7379517368183718068248) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001528610971) (lf 108862456250418) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 137449960325156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277083)) (node (node (lf 105014031999119) (lf 7822203199355556839452) (lf 105014031999119) (lf 105014031999119)) (node (lf 9445588753034933305504) (lf 1098955282677383180) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990887) (lf 14093828178) (lf 1990887) (lf 1990887)) (lf 3473749))) (node (node (node (lf 900812294652502148) (lf 6715299469142098378768) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1548461) (lf 8855256902879259574312) (lf 1548461) (lf 1548461)) (node (lf 5436448841) (lf 945846087204503572) (lf 5436448841) (lf 5436448841)) (lf 66528440148023)) (node (node (lf 97316510998665) (lf 7600770210677578252312) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 10805641224) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 909809596020375574) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 1270064576834289691) (lf 7527172385566955733016) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107357) (lf 76974940848136) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 1125990074984349732) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 1319057) (lf 9297996768450533867548) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 891790796242714638) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 9003083075740035301450) (lf 16712081609) (lf 16712081609)) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 7379409277394614468624) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 9371900844932887904296) (lf 11745419407) (lf 11745419407)) (node (lf 185823237144659) (lf 13556596756) (lf 185823237144659) (lf 185823237144659)) (lf 68727731871803)) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 141298250317844) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 1098962979258777626) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 8043618172539944263826) (lf 8043744270026546003992) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341871) (lf 9127215112) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 13288128562) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 98967322140804) (lf 7379454321087469649950) (lf 98967322140804) (lf 98967322140804)) (node (lf 181425459019851) (lf 90169483231246) (lf 181425459019851) (lf 181425459019851)) (lf 16913105068) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 7822257243650597011486) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 9530425358) (lf 43435743043599) (lf 43435743043599)) (lf 13577380161132323012656)) (node (node (lf 7527046286980976582788) (lf 8043681215233716191248) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206611) (lf 6125057705276382412822) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025499227619388)) (node (node (lf 118209782210711) (lf 8043564126041450856472) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 91270270042150) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 909817289648783396) (lf 122610245066955) (lf 122610245066955)) (lf 3326229)) (node (node (lf 1302559) (lf 6862945485923151052828) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 9395404812) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 115462009143366) (lf 1827025) (lf 1827025)) (lf 3457357))) (node (node (node (lf 40133852209157) (lf 954870334929666092) (lf 40133852209157) (lf 40133852209157)) (node (lf 12483674250) (lf 9371927861033094037534) (lf 12483674250) (lf 12483674250)) (node (lf 122609439662223) (lf 909809593067159572) (lf 122609439662223) (lf 122609439662223)) (lf 7852433461)) (node (node (lf 927837191354318991) (lf 7600761203478323494936) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 9298113886230101524552) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1071939182068645910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138711704186097745982)) (node (node (lf 972865490711134344) (lf 7896026202248525037592) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 13557309514) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 9224263839749136498724) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 8191075032088930599054) (lf 7822230220953321111580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 115458116829196) (lf 1630279) (lf 1630279)) (node (lf 958501) (lf 137454926381166) (lf 958501) (lf 958501)) (lf 3318163))) (node (node (node (lf 1155211) (lf 7895891089861657165840) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 7600959370658021179432) (lf 11879686285) (lf 11879686285)) (node (lf 7583965201) (lf 91262820859924) (lf 7583965201) (lf 7583965201)) (lf 1684412239320891446)) (node (node (lf 7674638256168252850312) (lf 8855148807692109463576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 1071945231127920648) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 1125982378402955286) (lf 5973385289) (lf 5973385289)) (lf 2105597)) (node (node (lf 120407194837147) (lf 8043681219631762702360) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091061) (lf 9126969352) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 115459861659686) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 29139809902597) (lf 7822347314543632957468) (lf 29139809902597) (lf 29139809902597)) (node (lf 1477229061658451976) (lf 1098956382188765198) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136355549855944) (lf 9224471026222716846154) (lf 136355549855944) (lf 136355549855944)) (lf 3457393))) (node (node (node (lf 9887652997286160605188) (lf 7379454313390888255504) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452239) (lf 9298239969427482083368) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 966676) (lf 133605361377491) (lf 133605361377491)) (lf 1702428837122097210)) (node (node (lf 10182981059645284720644) (lf 9297915701458217795608) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639543) (lf 108862456250388) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 115459056353306) (lf 67626206978123) (lf 67626206978123)) (lf 3482023)) (node (node (lf 1286173) (lf 9298239960631389061144) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 111059801817096) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 16375513138) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 161631296618535) (lf 8043537107742221467678) (lf 161631296618535) (lf 161631296618535)) (node (lf 981896882577490058) (lf 738668412133474318) (lf 981896882577490058) (lf 981896882577490058)) (lf 62129856700463) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 9297996769550045495326) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 9002920913168100835342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974449)) (node (node (lf 43433863553039) (lf 9298086833846011674640) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 8855392018564662329398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134155184283858) (lf 7453223278585886048278) (lf 134155184283858) (lf 134155184283858)) (lf 16980599029)) (node (node (lf 963870386419859607) (lf 6715425574329711493144) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924949019) (lf 891803996489564198) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245001371) (lf 90167872733220) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 52231030431771) (lf 9297915703657241051164) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 675616917838544908) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 137452242026566) (lf 1810641) (lf 1810641)) (lf 3195219))) (node (node (node (lf 40134926082057) (lf 981891933633462330) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 7379481348182792060968) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781587041621250719886) (lf 82471291109396) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 139104664330421)) (node (node (lf 26939175854089) (lf 6198817661073102192664) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 9298239990318203011150) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 130851950936086) (lf 118211661586583) (lf 118211661586583)) (lf 140204578693311)) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 16375881844) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 9224281854147646013476) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 1318945) (lf 7896026204447548293148) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 137448349712396) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911047) (lf 8781560015069509140550) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 6862891436130552741904) (lf 13624270987) (lf 13624270987)) (node (lf 12684992653) (lf 7822347321140702724136) (lf 12684992653) (lf 12684992653)) (node (lf 14027448465) (lf 1098969576328445972) (lf 14027448465) (lf 14027448465)) (lf 13872528070710259286072)) (node (node (lf 14161240211) (lf 6420223625954293252120) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 141296639574028) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 7748371185964799000602) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 120407060603019) (lf 9371846792941266337816) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564735) (lf 675614714251886600) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 137450094542886) (lf 1826911) (lf 1826911)) (lf 3309875)) (node (node (lf 3020201989) (lf 8855419025868775440412) (lf 3020201989) (lf 3020201989)) (node (lf 119310502125705) (lf 82472901722126) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549610152) (lf 1098993765719113810) (lf 136355549610152) (lf 136355549610152)) (lf 3211639))) (node (node (node (lf 95117487743115) (lf 7379481334988652527632) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1071967769371164692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067229403)) (node (node (lf 47830836387863) (lf 7379472332187444281368) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 747686058896179222) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 137449289236506) (lf 67626341195803) (lf 67626341195803)) (lf 3178761)) (node (node (lf 33537051025421) (lf 6641539521041959993372) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 9127772168) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1071965570347876402) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094493458444) (lf 891790796242960398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1648379043718479918) (lf 3309947))))) (node (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 6862999530218191224862) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 78073244827662) (lf 121509793849485) (lf 121509793849485)) (lf 140203773255855)) (node (node (lf 112710479093893) (lf 7379517363785671557136) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703081) (lf 9298059828740921819182) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 115456640434196) (lf 64327135158293) (lf 64327135158293)) (lf 1144052860663513306)) (node (node (lf 1252047979033067543) (lf 6715398552731947221016) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 88520753332246) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 7748380198661611896868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 85837127663781805736230924) (lf 7895918118056491204636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056829) (lf 909801899438981128) (lf 1056829) (lf 1056829)) (node (lf 778329) (lf 1098989367538040882) (lf 778329) (lf 778329)) (lf 3490121))) (node (node (node (lf 11074117765) (lf 900827138058944536) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 8043699237328807100446) (lf 11342749833) (lf 11342749833)) (node (lf 122609439695047) (lf 1098956382323769358) (lf 122609439695047) (lf 122609439695047)) (lf 2007157)) (node (node (lf 1216014783430770703) (lf 5829873772398985314328) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339638579237) (lf 8043735281518988918842) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470535) (lf 7305658333195195957270) (lf 52232641470535) (lf 52232641470535)) (lf 16980549821)) (node (node (lf 84628054252200188107210760) (lf 9150395792063801491480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 409633) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 130852890460196) (lf 138003407790235) (lf 138003407790235)) (lf 3522841)) (node (node (lf 87421577519247) (lf 8043555121041219354652) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 91268860657676) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 137452510462026) (lf 1777825) (lf 1777825)) (lf 3375445))) (node (node (node (lf 756688309946753156) (lf 5756068777307456864272) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11611185293) (lf 9371756729744811786280) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 11006148628) (lf 5436465225) (lf 5436465225)) (lf 1135043461982617780)) (node (node (lf 82209907429036952849072136) (lf 6862900447727854010392) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 725164211529007112) (lf 134152768102564) (lf 134152768102564)) (node (lf 972895731106496662) (lf 8781541974282720559126) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061708313116862)) (node (node (lf 1270046982769180699) (lf 9150422813661565763608) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107741) (lf 108862456643654) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1071946879187402788) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 1319071) (lf 8043618171436002656284) (lf 1319071) (lf 1319071)) (node (lf 1035941177416278210) (lf 738668406630416398) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16711999689) (lf 9002956974950468698186) (lf 16711999689) (lf 16711999689)) (lf 3244399))) (node (node (node (lf 15944059559941) (lf 6198817656675055681552) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040468655) (lf 7896161319033439420456) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 130849266090004) (lf 16174948497) (lf 16174948497)) (lf 2056315)) (node (node (lf 46730922074117) (lf 7527028270378879615000) (lf 46730922074117) (lf 46730922074117)) (node (lf 101167352037526) (lf 9529729038) (lf 101167352037526) (lf 101167352037526)) (node (lf 14564368585) (lf 747682208457998362) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 120409073868947) (lf 9298086838244058185752) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309023) (lf 8781388844198808289288) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9224281855247157641254) (lf 8523604055) (lf 8523604055)) (lf 3506491)) (node (node (lf 810742502202318980) (lf 9372080982320913285148) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1486237360290627659) (lf 84671925010446) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16913400012) (lf 3342711)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 7379517371482252951582) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 115458251046926) (lf 44535523139655) (lf 44535523139655)) (lf 1144046262788145326)) (node (node (lf 7527046280383705464964) (lf 8043618164838932889616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 9298122879135705120814) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262509879316) (lf 6125012669280108625942) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1144052310303523002)) (node (node (lf 118209782161559) (lf 7600842268271616311320) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 747687708901818404) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 9224119724561060380708) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 990895282853224602) (lf 9297870667660967264284) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056817) (lf 693631310173995020) (lf 1056817) (lf 1056817)) (node (lf 106390194915959185433296928) (lf 115456640434226) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293515))) (node (node (node (lf 22541129293829) (lf 954870333855924252) (lf 22541129293829) (lf 22541129293829)) (node (lf 12483674284) (lf 8855419026968287068190) (lf 12483674284) (lf 12483674284)) (node (lf 122609439694991) (lf 82466727706644) (lf 122609439694991) (lf 122609439694991)) (lf 66528305913909)) (node (node (lf 783713206245908618) (lf 6641530511643681980440) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 29140480991253) (lf 9371927876426256826426) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 891795194289471510) (lf 65426781003799) (lf 65426781003799)) (lf 69827243663423)) (node (node (lf 119309428007063) (lf 7527091320773662916632) (lf 119309428007063) (lf 119309428007063)) (node (lf 16845856923) (lf 10805493810) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 7453376408669798318116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293467)) (node (node (lf 122606218043535) (lf 9297942725255005323292) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 76973733199884) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 137453047332946) (lf 1892547) (lf 1892547)) (lf 3539285))) (node (node (node (lf 900812294652559497) (lf 7379382255796850196496) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417357) (lf 9297978760649094119464) (lf 1417357) (lf 1417357)) (node (lf 7583965261) (lf 1071946878649925652) (lf 7583965261) (lf 7583965261)) (lf 69826975031351)) (node (node (lf 114908697043081) (lf 7822131139562495524888) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 891801246032773128) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401685) (lf 9002956946363166375958) (lf 5973401685) (lf 5973401685)) (lf 1056889)) (node (node (lf 87421711769747) (lf 7600959361861928157208) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091067) (lf 639585915219591176) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 11140481062) (lf 14832853149) (lf 14832853149)) (lf 3522857)) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 909805195020632078) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081577) (lf 1071967769908330570) (lf 16712081577) (lf 16712081577)) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 7526983229984559317008) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 8855401018067335692328) (lf 16040452263) (lf 16040452263)) (node (lf 185823505580115) (lf 14093533204) (lf 185823505580115) (lf 185823505580115)) (lf 69827243499579)) (node (node (lf 46732801122309) (lf 8043537104443686584344) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825655861) (lf 1318932) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 84670314594330) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 9150548914451132366872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 891787497708077064) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 13556596786) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 98967590576260) (lf 7600815249972386922526) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410416455883) (lf 7453223274187839537166) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 52232104534031) (lf 137448483930126) (lf 52232104534031) (lf 52232104534031)) (lf 1657395039200477232)) (node (node (lf 1171471) (lf 8855337954478412857360) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 120960776315090) (lf 738672805616582678) (lf 120960776315090) (lf 120960776315090)) (lf 114852675792889672658288700)) (node (node (lf 819742003801809042) (lf 9150368770466037219352) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 33539064487963) (lf 11140382753) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356819) (lf 945846087204618276) (lf 138003676356819) (lf 138003676356819)) (lf 3211543)) (node (node (lf 17044242358287) (lf 7600815248872875294748) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 945832893064839180) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 130855172161606) (lf 2105567) (lf 2105567)) (lf 3490125))) (node (node (node (lf 22541666230281) (lf 954870335466537012) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9298239963929923944478) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 945838390622994452) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028053)) (node (node (lf 927837191354310794) (lf 7822122132363240767512) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93089501971846011145191444) (lf 8855401035659521736776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 108861718052886) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711701987074490430)) (node (node (lf 972878685320454294) (lf 8043600154838469885976) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 14094180434) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 7748542328248197529636) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 8191210140627843104918) (lf 8043591149838238384156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834058006599) (lf 130851279847436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 16375529588) (lf 1958119) (lf 1958119)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 9297843639466133225488) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 7896107275837910876200) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 11140382740) (lf 14027448525) (lf 14027448525)) (lf 1684415537855774774)) (node (node (lf 7674638256168252833928) (lf 9150296712871999160344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 88519813808136) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 6125057707475405668378) (lf 8120901717) (lf 8120901717)) (lf 2105593)) (node (node (lf 102814874558611) (lf 8855337958876459368472) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 945830694041583624) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 130853024677926) (lf 16980353229) (lf 16980353229)) (lf 3195187)) (node (node (lf 3557105701) (lf 8855364982673246896156) (lf 3557105701) (lf 3557105701)) (node (lf 14027399367) (lf 78073244581902) (lf 14027399367) (lf 14027399367)) (node (lf 136355549855912) (lf 1126010965705277514) (lf 136355549855912) (lf 136355549855912)) (lf 3482023))) (node (node (node (lf 9887797112474236461060) (lf 7600815242275805528080) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131404458746023) (lf 9372026945722454507560) (lf 131404458746023) (lf 131404458746023)) (node (lf 133605092909203) (lf 16778215444) (lf 133605092909203) (lf 133605092909203)) (lf 1702429936633724986)) (node (node (lf 10182981059645553156100) (lf 9371702677753190219800) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825639465) (lf 111061479538708) (lf 3825639465) (lf 3825639465)) (node (lf 51133398212635) (lf 130852219371546) (lf 51133398212635) (lf 51133398212635)) (lf 3514795)) (node (node (lf 15944730714125) (lf 9372062965723380514840) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 115457848393736) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 966706) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 161631833489447) (lf 8855193846986918133790) (lf 161631833489447) (lf 161631833489447)) (node (lf 981897982089117834) (lf 9224110705267177717774) (lf 981897982089117834) (lf 981897982089117834)) (lf 69826438094895) (lf 3219847)))) (node (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 9371783745845017919518) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300615) (lf 909805197973864462) (lf 114912858300615) (lf 114912858300615)) (lf 16846332147)) (node (node (lf 43433863667727) (lf 8855391997673941401616) (lf 43433863667727) (lf 43433863667727)) (node (lf 168228903354419) (lf 9298113876334496874550) (lf 168228903354419) (lf 168228903354419)) (node (lf 134155184308437) (lf 7748371183765775745046) (lf 134155184308437) (lf 134155184308437)) (lf 139105067245789)) (node (node (lf 963870386419851410) (lf 7379508360984463310872) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 945847192018108454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356763) (lf 1125990074983792676) (lf 138003676356763) (lf 138003676356763)) (lf 3326231)) (node (node (lf 34636696838159) (lf 9371702679952213475356) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 84671790792716) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 115462277578826) (lf 2105565) (lf 2105565)) (lf 3227987))) (node (node (node (lf 9740061028098951421956) (lf 1135020368882270286) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879686309) (lf 7822203205952626606120) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 10334978068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982863572)) (node (node (lf 44531361898505) (lf 6346391613663047041048) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 9298239993616737894484) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 134150485868566) (lf 122609976533143) (lf 122609976533143)) (lf 1153061709118554334)) (node (node (lf 32437673631771) (lf 7379535382582227583000) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 16375619700) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 8781596025174830497828) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 270367) (lf 8855256896282189807644) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 7453376395475658784780) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 909835984299442246) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 1269899) (lf 8043483056850111528976) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 7896134297435675148328) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 91267384262676) (lf 14027432137) (lf 14027432137)) (lf 13872528070710125068344)) (node (node (lf 115459056910483) (lf 6641584554839210524696) (lf 115459056910483) (lf 115459056910483)) (node (lf 105015642742935) (lf 725164211797442572) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 8781388854094412939290) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 120409073885339) (lf 7822347312344609701912) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 82472499068936) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 7748524314949199642662) (lf 6376087639) (lf 6376087639)) (lf 3326259)) (node (node (lf 3557072901) (lf 9150566931048665137180) (lf 3557072901) (lf 3557072901)) (node (lf 13490512009) (lf 7305586271203111387150) (lf 13490512009) (lf 13490512009)) (node (lf 16980517069) (lf 1099009158881902702) (lf 16980517069) (lf 16980517069)) (lf 3228023))) (node (node (node (lf 112710479093899) (lf 8043564121643404345360) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 8043618180232095678508) (lf 3288719401) (lf 3288719401)) (node (lf 8929188018558074372242) (lf 1098989367538040852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067229371)) (node (node (lf 47832447000599) (lf 7600833261072361553944) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 88520752775190) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 747687701452734500) (lf 67626072694859) (lf 67626072694859)) (lf 3211529)) (node (node (lf 51129237069837) (lf 6715326497336932417564) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 137448081276936) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 1098987168514752562) (lf 17114587343) (lf 17114587343)) (lf 3293511)) (node (node (lf 126455515512999) (lf 8043555122140730982430) (lf 126455515512999) (lf 126455515512999)) (node (lf 1495245659191222284) (lf 909805195020877838) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1648386740299874350) (lf 3342715))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 7822230222052832739358) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 1125977980355887118) (lf 13758980237) (lf 13758980237)) (lf 1144046262788341966)) (node (node (lf 112711552966797) (lf 7527091316375616405520) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8043708253324154880046) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 1099009158747635732) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144052860663513274)) (node (node (lf 1252047979033116695) (lf 6862972505321892069400) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 738678859909857306) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 8781397866791225835556) (lf 121510733439179) (lf 121510733439179)) (lf 3440913)) (node (node (lf 103914386186381) (lf 8043492070646436053020) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 639588114242846732) (lf 466993) (lf 466993)) (node (lf 778273) (lf 111058593857586) (lf 778273) (lf 778273)) (lf 3195211))) (node (node (node (lf 90169349832837) (lf 927848735823216664) (lf 90169349832837) (lf 90169349832837)) (node (lf 12416524425) (lf 8043708244528061857822) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 9224470993237368012814) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 6198808653873847435288) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579221) (lf 8855419042361449857082) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641470487) (lf 7748380190965030502422) (lf 52232641470487) (lf 52232641470487)) (lf 9445872513900345000124)) (node (node (lf 84628054252200188107194376) (lf 9371756720948718764056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325083) (lf 1318962) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675210) (lf 134151425392676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195163)) (node (node (lf 122606218076311) (lf 9297933718055750565916) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105529) (lf 9395650572) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 130855977467986) (lf 1712289) (lf 1712289)) (lf 3391829))) (node (node (node (lf 900803498022609028) (lf 5829855753602429288464) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417381) (lf 7379517376979811090472) (lf 1417381) (lf 1417381)) (node (lf 7583965263) (lf 891802890870751252) (lf 7583965263) (lf 7583965263)) (lf 69827109511255)) (node (node (lf 82209907429036952849055752) (lf 7379409281792660979736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 747686057956655112) (lf 134153036538020) (lf 134153036538020)) (node (lf 999917878962077846) (lf 891795197510860822) (lf 999917878962077846) (lf 999917878962077846)) (lf 2105473)) (node (node (lf 1270064574955225115) (lf 9297996766251510611992) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107381) (lf 1098989370558283850) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 9224443983734231646244) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 1035945575462789314) (lf 78068681179150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16711999657) (lf 945866980341727306) (lf 16711999657) (lf 16711999657)) (lf 3260783))) (node (node (node (lf 42332338626565) (lf 6346391609265000529936) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403519221927) (lf 8855392010868080934952) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 7919255572) (lf 1728595) (lf 1728595)) (lf 69827377979483)) (node (node (lf 46732801155093) (lf 7600815246673852039192) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552431766) (lf 10805690382) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885013) (lf 10335174682) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 6862900449933387776138) (lf 9371873814539030609944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 9224110701968642834440) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 945847189132427302) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 98967590600869) (lf 6420223629252828135454) (lf 98967590600869) (lf 98967590600869)) (node (lf 181424653697099) (lf 6125057700878335901710) (lf 181424653697099) (lf 181424653697099)) (lf 16913399980) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 7896026205547059920926) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104534087) (lf 130851414065166) (lf 52232104534087) (lf 52232104534087)) (lf 1144045712428351662)) (node (node (lf 7527046286980976582794) (lf 7600959357463881646096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230484) (lf 84672461881366) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2072701)) (node (node (lf 118208171532435) (lf 7822203197156533583896) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 11007172644) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 11006263332) (lf 121510733373595) (lf 121510733373595)) (lf 3277077)) (node (node (lf 8117414157133615939724) (lf 9371657643955939688476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788214909369626001440) (lf 738667307118788620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 130849803452466) (lf 1827037) (lf 1827037)) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 963877533244899358) (lf 40133315338245) (lf 40133315338245)) (node (lf 11678351498) (lf 9150566932148176764958) (lf 11678351498) (lf 11678351498)) (node (lf 131405532717199) (lf 10066509844) (lf 131405532717199) (lf 131405532717199)) (lf 8389566517)) (node (node (lf 927828394321764490) (lf 6715317487938654404632) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 8855365006862502707272) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907479) (lf 909809593067388950) (lf 65427317907479) (lf 65427317907479)) (lf 69826975227999)) (node (node (lf 119309428007049) (lf 7600878297068635340824) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004373065261210) (lf 13288874054) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 7748524313849688014884) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375389)) (node (node (lf 122608365592719) (lf 6715425576528734748700) (lf 122608365592719) (lf 122608365592719)) (node (lf 1663171) (lf 108861046964236) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 134156391448686) (lf 1990851) (lf 1990851)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 7600743184681767469072) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 9371765736944066543656) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 90167872618516) (lf 5436448785) (lf 5436448785)) (lf 1684415537923154006)) (node (node (lf 7674566190327676371080) (lf 7895918115857467949080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 909815644542287880) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 945838393039405078) (lf 5973401673) (lf 5973401673)) (lf 1056881)) (node (node (lf 87421711769739) (lf 7822320290746845429784) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058221) (lf 6051171642093026263048) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 108862791794726) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 29140078370853) (lf 9298059818845317169180) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477229061658452038) (lf 945833992576466958) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16174882985) (lf 9224444004624952574026) (lf 16174882985) (lf 16174882985)) (lf 3375473))) (node (node (node (lf 42333143932933) (lf 7895918111459421437968) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226767) (lf 9298122875837170237480) (lf 12819226767) (lf 12819226767)) (node (lf 185823505596499) (lf 15972810772) (lf 185823505596499) (lf 185823505596499)) (lf 1702429936701104218)) (node (node (lf 10182836931263069331460) (lf 8855193843688383250456) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655849) (lf 1056788) (lf 3825655849) (lf 3825655849)) (node (lf 16711884953) (lf 108861986488346) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 9298122867041077215256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 909801896485994504) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 14093533234) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 1368103) (lf 7822176178857304195102) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 7748371179367729233934) (lf 120410416439435) (lf 120410416439435)) (lf 69826572574799) (lf 3473785)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 8855274911780210950174) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556239) (lf 7453376396575170412558) (lf 61028197556239) (lf 61028197556239)) (lf 1974511)) (node (node (lf 25840603766799) (lf 9298059812248247402512) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 8043618185729653817398) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 90170020102166) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 14020102025499227422780)) (node (node (lf 963857191877664914) (lf 9297942723055982067736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67624059232307) (lf 11141390374) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066907) (lf 1071946878650040356) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 52228882915351) (lf 7822176177757792567324) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 76973732954124) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 134153707094086) (lf 1826977) (lf 1826977)) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 963877534855512118) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 7600833269868454576168) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781650092566125297862) (lf 1071939182068416532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028021)) (node (node (lf 1187857) (lf 7895909108658213191704) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 9298239987019668127816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 111060741341206) (lf 119311441649815) (lf 119311441649815)) (lf 140204578824415)) (node (node (lf 7969822190145161576584) (lf 9150404799263056248856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 15973228654) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 8781559996377811468324) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 9371756723147742019612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 134149814779916) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892551) (lf 137455329034356) (lf 1892551) (lf 1892551)) (lf 3408225))) (node (node (node (lf 10403045515) (lf 5829873768000938803216) (lf 10403045515) (lf 10403045515)) (node (lf 12684992677) (lf 8855337967672552390696) (lf 12684992677) (lf 12684992677)) (node (lf 14027448521) (lf 909818389160312852) (lf 14027448521) (lf 14027448521)) (lf 2039929)) (node (node (lf 10403111059) (lf 9297870665461944008728) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 1125988426656464904) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385241) (lf 90170288537626) (lf 5973385241) (lf 5973385241)) (lf 2105585)) (node (node (lf 120407060603027) (lf 9150485864056349065240) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091053) (lf 1125974681820758024) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 134151559610406) (lf 14832738461) (lf 14832738461)) (lf 3227955)) (node (node (lf 2751766533) (lf 8043735265026314502172) (lf 2751766533) (lf 2751766533)) (node (lf 114912455614601) (lf 6051207674188580175886) (lf 114912455614601) (lf 114912455614601)) (node (lf 131956832010408) (lf 9003083080138081812562) (lf 131956832010408) (lf 131956832010408)) (lf 3506545))) (node (node (node (lf 9887797121270329483268) (lf 8855193839290336739344) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 909835981346619412) (lf 133605361344659) (lf 133605361344659)) (lf 140204713140467)) (node (node (lf 1237015) (lf 6420241640352802766872) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 17247944724) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978075) (lf 134150754304026) (lf 67626206978075) (lf 67626206978075)) (lf 3547567)) (node (node (lf 33537051025429) (lf 6198817663272125448220) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 130851011411976) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 16778215474) (lf 14967038159) (lf 14967038159)) (lf 3211591)) (node (node (lf 161631833538599) (lf 9297915704756752678942) (lf 161631833538599) (lf 161631833538599)) (node (lf 1679437) (lf 91268994875406) (lf 1679437) (lf 1679437)) (lf 1648386740367253582) (lf 3244411)))) (node (node (node (node (lf 2483200005) (lf 878294296514854936) (lf 2483200005) (lf 2483200005)) (node (lf 11879653541) (lf 7600959365160463040542) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 9002956941965119864846) (lf 114912858300559) (lf 114912858300559)) (lf 16443662547)) (node (node (lf 1215997190170869775) (lf 9298113855443775946768) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 168229171789875) (lf 9298239977124063477814) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 8781388851895389683734) (lf 1761367) (lf 1761367)) (lf 139105067245757)) (node (node (lf 1253401) (lf 7600869289869380583448) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 1071947981584711718) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855819) (lf 108862657576996) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 52228882882575) (lf 6641602571436743295004) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 6125057699778824273932) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 130855440597066) (lf 1810593) (lf 1810593)) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 963886881576763476) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879686285) (lf 9297942731852075089960) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 945840589646282772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135043461982863540)) (node (node (lf 26939175837705) (lf 6420178589958019465240) (lf 26939175837705) (lf 26939175837705)) (node (lf 103366442524836) (lf 9298239994716249522262) (lf 103366442524836) (lf 103366442524836)) (node (lf 999917878962176198) (lf 10067296278) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153061709118554302)) (node (node (lf 50029859676187) (lf 7600896311467144855576) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 17248977012) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9002956954059747770404) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 270365) (lf 9297978754052024352796) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 9002956940865608237068) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 1071965570885075014) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 8855139796094808195088) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 8855364989270316662824) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 409620) (lf 16174948557) (lf 16174948557)) (lf 16712114393)) (node (node (lf 29139004497941) (lf 6715371531134182948888) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552431766) (lf 747686058225090572) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384969) (lf 738675009203240986) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 102815008776339) (lf 7896134288639582126104) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 7453160220494521352200) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 8781541983078813581350) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 10773132750418941878276) (lf 9298140883638609985564) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 972891882211819656) (lf 7453160223793056235534) (lf 972891882211819656) (lf 972891882211819656)) (lf 16980517037) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 8855220860888101011472) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703087) (lf 7379517380278345973806) (lf 7583703087) (lf 7583703087)) (node (lf 8929206032956583854226) (lf 111058593857556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067032763)) (node (node (lf 47832447049751) (lf 7822194189957278826520) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 10805755926) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 91270471270436) (lf 50033349713947) (lf 50033349713947)) (lf 3178765)) (node (node (lf 51131384569883) (lf 6862900449926877265948) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 7453376393276635529224) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 108859570569266) (lf 14966972575) (lf 14966972575)) (lf 3342663)) (node (node (lf 126456052383911) (lf 7379481342685233922078) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432139) (lf 945833992576712718) (lf 14027432139) (lf 14027432139)) (lf 140203907735759) (lf 3375485))))) (node (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 7896017198347805163550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 990906280989769868) (lf 108861181181966) (lf 990906280989769868) (lf 990906280989769868)) (lf 1144046262788341934)) (node (node (lf 6346382602072256233604) (lf 7896026197850478526480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 9298086850338686091310) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 130849803452436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1144052860663316666)) (node (node (lf 118207768879251) (lf 7379481339386699038744) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 10805788698) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 9002758795676143108132) (lf 138003542139091) (lf 138003542139091)) (lf 3457297)) (node (node (lf 121506572230797) (lf 8855148809891132719132) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056825) (lf 78074720927756) (lf 1056825) (lf 1056825)) (node (lf 1056861) (lf 1071972167417741362) (lf 1056861) (lf 1056861)) (lf 3244363))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 8043735266125826129950) (lf 12550791341) (lf 12550791341)) (node (lf 113813078204559) (lf 1125977980356444174) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867061)) (node (node (lf 113811198713999) (lf 6346382606463792283672) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 9150566947541339553850) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 747680009434742806) (lf 65426781003847) (lf 65426781003847)) (lf 2089087)) (node (node (lf 101715094462601) (lf 6863008534118911098904) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845889723) (lf 1056818) (lf 16845889723) (lf 16845889723)) (node (lf 8191345281055680184474) (lf 11006820388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244315)) (node (node (lf 122608365592731) (lf 9371720694350722990108) (lf 122608365592731) (lf 122608365592731)) (node (lf 1450145) (lf 945832893065084940) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 134154512400466) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424597))) (node (node (node (lf 900812294115631236) (lf 6420151563962208682000) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12684992653) (lf 7822239234749645635624) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 909817289648668692) (lf 5436465169) (lf 5436465169)) (lf 69827109511223)) (node (node (lf 79724190736521) (lf 7526983234382605828120) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 88519813251080) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 9002920917566147346454) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056895)) (node (node (lf 1270064576834273307) (lf 9371783742546483036184) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107373) (lf 115459526410322) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1098968476951674916) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 1319065) (lf 9150422815860589019164) (lf 1319065) (lf 1319065)) (node (lf 1035945575865442498) (lf 9529622542) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503794345) (lf 9224317903835385970762) (lf 15503794345) (lf 15503794345)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 6862900443329807499280) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 9298113868637915480104) (lf 12819226791) (lf 12819226791)) (node (lf 50033618231379) (lf 13288128532) (lf 50033618231379) (lf 50033618231379)) (lf 69827377979451)) (node (node (lf 29139004465157) (lf 7822176175558769311768) (lf 29139004465157) (lf 29139004465157)) (node (lf 104465886920854) (lf 90170758299668) (lf 104465886920854) (lf 104465886920854)) (node (lf 14564368537) (lf 945840589646479386) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 7896161310237346398232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 91268592222216) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1098969576463302694) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 94569275629700) (lf 6862945487022662680606) (lf 94569275629700) (lf 94569275629700)) (node (lf 181425459003467) (lf 738668407570071566) (lf 181425459003467) (lf 181425459003467)) (lf 16107798700) (lf 3408249)))) (node (node (node (node (lf 106662426919044) (lf 3408255) (lf 106662426919044) (lf 106662426919044)) (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 134149948997646) (lf 61028197556295) (lf 61028197556295)) (lf 1974385)) (node (node (lf 7527046286980775231620) (lf 7896107262643771342864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 7896026217641687826484) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 693636813906198550) (lf 134704738771155) (lf 134704738771155)) (lf 14020102025499227619420)) (node (node (lf 118209782145171) (lf 7895990173451506008088) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 17248321572) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139035) (lf 891802890870865956) (lf 138003542139035) (lf 138003542139035)) (lf 3293461)) (node (node (lf 990895282853224588) (lf 6715371533333206204444) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 747674506507747340) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 111063962566726) (lf 1827033) (lf 1827033)) (lf 3391821))) (node (node (node (lf 22541666164741) (lf 954870334661230632) (lf 22541666164741) (lf 22541666164741)) (node (lf 12483657866) (lf 9298140884738121613342) (lf 12483657866) (lf 12483657866)) (node (lf 131406606491847) (lf 891795194289242132) (lf 131406606491847) (lf 131406606491847)) (lf 68727329169461)) (node (node (lf 927837190414786698) (lf 6862891440528599253016) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412501) (lf 9298086864632337252424) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 945838390623223830) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894)) (node (node (lf 828750302635278472) (lf 7822239225953552613400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 13556596769) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 8781541981979301953572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773)) (node (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1728707) (lf 111060070252556) (lf 1728707) (lf 1728707)) (node (lf 16242229442) (lf 15972876398) (lf 16242229442) (lf 16242229442)) (lf 3359067))) (node (node (node (lf 10403029131) (lf 7822104113566684741648) (lf 10403029131) (lf 10403029131)) (node (lf 11879686309) (lf 8043618178033072422952) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 1125990074983677972) (lf 7583965257) (lf 7583965257)) (lf 1684415537923153974)) (node (node (lf 7674638256168252850316) (lf 8043492068447412797464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 945844441561317384) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1071939182606008342) (lf 8120901719) (lf 8120901719)) (lf 2105599)) (node (node (lf 102815008792731) (lf 7896107267041817853976) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 78074452492296) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 111061815083046) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 3020234789) (lf 8043699236229295472668) (lf 3020234789) (lf 3020234789)) (node (lf 12101460473106039095304) (lf 1071934784021889038) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711753897) (lf 1098989367672602698) (lf 16711753897) (lf 16711753897)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 8043492064049366286352) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 9371909852132142661672) (lf 16040583343) (lf 16040583343)) (node (lf 120410953392339) (lf 16375513108) (lf 120410953392339) (lf 120410953392339)) (lf 1702429936701104186)) (node (node (lf 10182981046451145187332) (lf 9150341748868272947224) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825655833) (lf 2105364) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 111061009776666) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 9371909843336049639448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 108860778528776) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 15972810802) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 30239724216359) (lf 7895963155152276619294) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 8781388847497343172622) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826572574767) (lf 3506553)))) (node (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 12416524455) (lf 9150422816960100646942) (lf 12416524455) (lf 12416524455)) (node (lf 61028197523471) (lf 891790799464349710) (lf 61028197523471) (lf 61028197523471)) (lf 1974481)) (node (node (lf 43432789811215) (lf 8043708236831480463376) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 9298086854736732602422) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915848402) (lf 7305649325995941199894) (lf 134154915848402) (lf 134154915848402)) (lf 14020102025498824769596)) (node (node (lf 963870386017198226) (lf 9371729699350954491928) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624059232283) (lf 11141128230) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356811) (lf 1098968476816916516) (lf 138003676356811) (lf 138003676356811)) (lf 3277079)) (node (node (lf 52228882915343) (lf 8043537106642709839900) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 82472767504396) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 13288521798) (lf 1810649) (lf 1810649)) (lf 3162451))) (node (node (node (lf 40134926016521) (lf 981891933365026870) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351112876781576204) (lf 6715398561528040243240) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8191291231262545068174) (lf 1098960780235292692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641074869)) (node (node (lf 9346855575561) (lf 8043483061248158040088) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 8855392031758801862734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631495) (lf 115458787917846) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824383)) (node (node (lf 972878685320454280) (lf 9297978751853001097240) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 16375513121) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 909817292601770020) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 7527091322972686172188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 9396207628) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892519) (lf 16778215542) (lf 1892519) (lf 1892519)) (lf 3440993))) (node (node (node (lf 1171595) (lf 6715317483540607893520) (lf 1171595) (lf 1171595)) (node (lf 11611185293) (lf 9298059825442386935848) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 945847186716147732) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950812216)) (node (node (lf 14161207443) (lf 9371657641756916432920) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 88520081440780) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 7453223280784909303834) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 102814874558603) (lf 9298059816646293913624) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091037) (lf 6051207670890045292552) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 11141038118) (lf 16980353181) (lf 16980353181)) (lf 3277107)) (node (node (lf 3557138469) (lf 8855392004271011168284) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 675618012786769934) (lf 14564270279) (lf 14564270279)) (node (lf 136354878521512) (lf 1071972167954841682) (lf 136354878521512) (lf 136354878521512)) (lf 3539313))) (node (node (node (lf 9887797121271134789636) (lf 9371720687753653223440) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781505959783715618958) (lf 7822230229749414133804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8929206034056162730178) (lf 1071965570347876372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204713140443)) (node (node (lf 30238650343447) (lf 6641602569237720039448) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 137449758998548) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905947) (lf 10335731738) (lf 52232909905947) (lf 52232909905947)) (lf 3383707)) (node (node (lf 51129237069845) (lf 6346391615862070296604) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 134149546344456) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 909835981346619442) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493458444) (lf 9529868302) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1648386740367253550) (lf 3277179)))) (node (node (node (node (lf 9463472261) (lf 878297595049787416) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 8855337962174994251806) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 945833994992893966) (lf 131405666967751) (lf 131405666967751)) (lf 16846315731)) (node (node (lf 1216014782356914191) (lf 9298122862643030704144) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 168229171806259) (lf 8043681238323460374586) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587207) (lf 738672810179985430) (lf 48934106587207) (lf 48934106587207)) (lf 16980599005)) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 1098969579348983846) (lf 12685107355) (lf 12685107355)) (node (lf 120410684874907) (lf 111061680865316) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 86441664369572614550798350) (lf 6862963500321660567580) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 90169349013516) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 134153975529546) (lf 1777873) (lf 1777873)) (lf 3293523))) (node (node (node (lf 9740205152083657170948) (lf 981902379597906006) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450157) (lf 9371729708147047514152) (lf 1450157) (lf 1450157)) (node (lf 8781650092016033906830) (lf 747687700647411732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117027414004367540)) (node (node (lf 44531361882121) (lf 6641539518842936737816) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520925860) (lf 725157614459142152) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 137449020801046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153061709118423230)) (node (node (lf 50031738724379) (lf 7896044216647034552344) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 1319030) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 945846089620799524) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 270361) (lf 7527109337371195686940) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 1098955282812141580) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081639) (lf 1098987168649347142) (lf 16712081639) (lf 16712081639)) (lf 3539297))) (node (node (node (lf 1663115) (lf 9297861653864642740240) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9298086847040151207976) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 111055640870932) (lf 14027432081) (lf 14027432081)) (lf 16712114361)) (node (node (lf 46731190542357) (lf 6862945483724127797272) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465954168998) (lf 10805673996) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885015) (lf 9224110711864247484442) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 102815008776331) (lf 8043708241229526974488) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 6125057697579801018376) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 891803993603883046) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 99517413531813) (lf 9371927859933582409756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 9002686725987477143566) (lf 1663051) (lf 1663051)) (lf 16174915757) (lf 3277175))) (node (node (node (lf 112711552868493) (lf 9297942718657935556624) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 7600959373956556062766) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 1071972167417741332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204578857147)) (node (node (lf 1252030385236410391) (lf 7895981166252251250712) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 891801246972297238) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 7305658340891777351716) (lf 67626072694811) (lf 67626072694811)) (lf 3244301)) (node (node (lf 85835946946058649289785356) (lf 7526983236581629083676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 891787500929466376) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 945866977925742642) (lf 17114587295) (lf 17114587295)) (lf 3375433)) (node (node (lf 126456052433063) (lf 8043564129339985739806) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082829) (lf 1071934784022134798) (lf 114912724082829) (lf 114912724082829)) (lf 132507191861423) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc16e47519252246c159893a8e4b05b40278e7b171a0a3c12a83a882bf070c0af8713051e0d1c1d44713810e39ea1c1c1c301ea024c0138383072206dc2c781308db7381438946598cb219a637787e88c5f162c39788010f69122e5268369146d0e0e0e1812e86b714cc1ad41af81ea00b4014802b017202ec0e08093002a005c09c81930f2a06bc1c88399074639b41c188a311720c1417f830d117e230446986cb0566050c39286db0e2604040c584678a62152c2a888cf11960d6e2ad846685670d6c1594383874603d40138e7685ab1b2c15b875d0dda1da43f3838d05aa195a0d7c795032604e4014802b017202ec00a8013002e009c73c81af114622e40e28751071e0e0c0c585510aaa155c46588c711aa310c0ef88bb06820fea243c45b087a173430343f7838a1554042818c87071d441c781930052009c0098015038202ec05c81390f2a39e40d788a3038a22fc0c585310a9615442aa8557119e232c46388d507061b2431787bb0cd21a4c40188050dde1bc43d38791091613f41fb44678996119c2c584871d3f1ed43d2c8010f491eee1ac88c302860db41b987251182235c36d82eb0d8e1c4c1c681010ede132c2b186f38de61eec2c54e9986de3a6446143838a761d441ac81af004e004c0e080bb005200b40c987951cf203d41c183311186050c1b6837306de1c9446088d71cb21b6c04c87130202132c2b1864b0b161ecc3da86f70dda202c3c786af07ee14043714e9986b20dd41be88c111ae3a4636382b28ea3064c0148027002e004c05d80b9005604e43ca8e79035e228c0e288b91d220d3c0c585550aae257c46388d511760d043a843fb8a760fea3a6c58f086d08e636886d311aa234c29e83410c4a134c24682390f4e1fac3a6495f869e0a3c0ef895e9d23009c00b8013002a070405d80b9005600a409c81930f2a39e40d788b91146004445f8e911d323a761a98e9b83d6310a74cc1c503160ea42aa8557051e231c46a88bb067a1d423c9c4c909ba13a427188cd11a6232c17b862b0a7a12b23a8c54107f708e41fd87510f7a1e4a74bc38d1c7e3a563b38e93901a202a748c015002e1b1436786d10da6235c46a88d3067a189c17b82b70eba1bb43b4838d06be0d940a180ff0e4a3a3e3f987129d1b1b1436786d10da6235c46a88d306d23a2e19e82f71cff189c73f41af804e00a409c87951cf203d404981c3035e06c41bd838f0b1a15f40c588a89d13241c04c894a9d0f191c325896a9c93350427e8d3885670cc41758297071a39241594e8590021d72741c91701322592740c903013224b2458c90101322472454c8a9013222c273fc2b7071a39263ae88010ed112b6365848d0f4a1bb43da87e70b1612b432b47278fba1c9a587c2f71c79257e5878b0d07511e567248193027203d401680290056024c00a8013002e009c3ca895f072239b473f88b9171a082c5c74e7f874603d473b495f8f2a39240c980f5005200ac00a8013002e009c4af8e5511722e341078b8e825f03d40974e7d8b9e234a73dc1eb171939e607a8e549ceb0cec73a4e778616399a735c61b0b5d257e09c8093038606bc09c8e6b027e257a15fc1df069a0afa73ac29706b6161e2c382b29ce716f42d74e71869a39be14783a89cab071c097495f872a024c0d8837b0b1e15cc2be8e55122202644af4e6d838606ba735c395012606c41b8837b0b1e15f472a8e69927a02644824e6793d23996275813093cf279c18588c29cc710441da4e618e6a0e34379876e9cbf0054629413591e204d452b4e5d8d6e181a72dc5b70b5d39664fe81351179395e02880870486310a70fce1f0e2504d60e384eb026939560e381348e83387c3a04e538f0e1e6a728c72b1c9f1ec43fc4e4d8146390c3bb4e49805600a40c987951c91392e2dc85ae9c93004c00a8e478e2e2e52722c0a30e86390e3ee8702894b0eb41f944a1894a12842c54e41876a1dd436d878507c91c5e16b87168d671b1c2b386b29c7f1b1c3594e3d8d92150c1c681830ed220043974e3b871a1f443e9876c8f2b05c400880b50f291b8e0a487290dc61e241f44e398f361fd63ee87f48f2b092c02880868ebf014412180868e2f03fc38b86e30e8a07ca398c7cd101a1e522c3c75d0ebe1bb437787690e620e342c381829c6f1f1c38b477b8f621dea375c74908da1bac3d046e78032386c0008def0e4d1b9600086e70dc938d637587489c671d241dc8e318dd61df2717c1930292028c39287018fe61c026ffcdff03e938b625c811a9bfb0b446fe8e1c9c5738841dc4e29875e187c713c5b30b5d38962538e23877211b4710c7751c3f1fcc3cc47878fba1e1a70ec2d1053d1c2e3f8870a9c3705cc0a34e198542385270bc2d1094e382a70ac29d1c1211aa3cfc7b10f3d383e2d88e0e9c27089c2f24e118f8e1e72707c6d50da217941228b0e9c1b0eb42d74e0b88da0a7c704c79f0f621d62703c25d03e938163f987529c0705cc00c80f29c0307cc6ffc7410db61d4c14f4dfd83ea377c3a94dfb85361d4c36d874103e51cf63f8873c9bf30fd42f14df7855a0a726fac2af05391bf63f886fc8eaf1f1c3ab4df387ce37c600087871bdf1f7436e4ded818e01340574deb87d237a63d8878a9bcf103c1f483b91bc61e126f2c04d001d378e3f987749bc312e423f4ddf8fe61d026eec40f0771) (q (ReplayFast.packedGroup 6 0x22fc46085cf11a61b2c15988c308ce15661a48455038a062c0a981570e4a0f721b4c3f7118d0a4e14984670b4d0a4e17b86cb0ab215bc2bd88cf11ae19141b482930bde230c0d3c3310cd6069a2f7c1c506920db41d4429386d20bdc365828f052622ec46883390bde3a5a1ddc45507760f72097c1c5025d1c5e1ba81f6829f053c29347138d961b3447785c911d91bde07a8e648caf0054009801700222e4405a8e568b27026404b88bc8b0f0dbc1d4450389ba12862ba83bb09890bc62b785a682d70bc40bf416982d600240b444878b2616541d443bd8a9a101a1c1c56f08aa0e5c1ca854707d6169c1eb843685e3026404b8e58857f116c392856f07d610da11ac37d06de0dd41de417f91920254485415f8ed20e320aec0fd1259054646080951205053e23c847b0c3e14aa0a6c14d0132025c4fe414d943a025453f414b835e03d40168029005602e405d81c1012600540098017004e00440e1838302a20ba41c88e6d036e15642b985790afe05740a7814b029a057c47988eb11d2237c363835f0cd605fc18182fd11de236c3228331034f1abc0c0ce95071905fe47988e911ba192c638415f83820c1417f83bd001e16442c783ab07b9057607a809303860e440db857f0af215cc2c68559074a0e640e0815d114a23cc47588e90d8e14e41ad818111ce1cb439786f70dda1ebc3da858b0942133c28188ef0cc619943dd88f082bb03d404981c3072206dc2bf857d0af215cc73682e9038202d418282ff061a250c0af82ff061a250c182817f02ba24840d382351d0e24c43228934846b31341218b94834f24944a382b3127105fe02d830502da089c389415f83823a0c45488b11d020cec1b287330b0d05461c181c301ea00a401580930022057c1bd817f02a2207446c809911ca15f40d8814b029a003a0a8c17f02be0dfc1bd837706e20e5c1ac8383038603d40168029017202ec0e08093002a004c00b8011034e15f40d8814b029a054411a89591276241c49483bd12a21b1c335855d030a121c2d384c90e2e255432382f10d5e202c37b87670fca0e3432b83330c460afc47c471789ca137c4a6835b129d121e2ae86c708ae254c2f786b10597202c37b87cd0c2108d622a8725086e0eb400741a782fe057c1c781c3046a16340d3818a846b00a41c1815f06f6005c00a81c101720dc473483771d020dfc74186c7056622c40168e8902fe0e5c0e180f50126004c00881b1029a08d426e84e91d0e31c211ace831d0202d42e782cb046a116c323831b989a2e540ef808a8597169c0c2c187172105fe0af837f06f60ddc1b8839706b20e0c0e181af005a00a401580b903820054009818511c2229447988df11ba23643638335013205fc472872d0e5e15f422a86f70dda1d843b4838d05e20b2c477831b09d219ac33385a711d61524478418582be0e3c1c181c3032206bc07a802d005202e4049801500260614243857d0e2e06c2243c37f06f60ddc1b88359090d1c5e014802b016a00540098011057a077c107862f1c8e2e3a243c1c11d023a247418e6911521b1c19a817f0e5e1bb43b4838d05e2173c11ac9610132244a0c2c15f06fe0dec1bb8371070600b401480b90382024c00a8013002e06141de857d04690ef63c88958846b03d40e181b1032202d400a8013002208d41de8b910112171c24343bd877a1c5a392c3ab001d1c5e0ff802900560054629871718e108d60278b90830b07047408e69115222c41758e7482bf0e0c0e180f5005a00a401580b9012600540098017004e004473681b70b1e16442c9857d0afe057c0a5814d029e06141a783a9046a238447988e50132236414688ed0bda31b41ee85b90c0908d61a783a9069e087415e4185830a207400741858f2a07040c28289116239a41598724830b0ea40c28b9082bf03d404981c3036e15fc2bc85730b2616342ac8383035e00a401580bb03820054009815f046a229447988eb11d21b1c29c835b0302239c396872f0dee1bb43d787b50b161284267850311de198c33586650c6e237c47883450d491e5636389430b9e256211ac0170026005405c802901ea06bc1c1815f046a024c73681c3036e164c738805b045d1cce0e08e8311523a040bf836505963982317c04f010d08d604981c3036e15f42c981c1068a0ea41478289115218bc19f817f0e661bc43a782348e4b0b84740462f91ea026447d415f81ea024c0e181b70afe15e42b98559070606bc0168029005602e405d81c1002a004c00b80110f2a250c0af88db114a23bc47588e9067618ba0afc029070603d404981c3036e15fc00880170026005405d80b9005600b40d78795128615e42b985930ab239b40e080b502be1c9449188aa92871b1c3658972924703d417048ab924239bc19788ab06aa248c1598939126a22b449b835f161d248e4578943124e251c4a282f706ca38f2490c0090e2522ae49088ab123e248c317c53902fe133c31747bf8dea1efa392c011002e004c00a80b5012603d473681c3036e164c0af85730e491e5607a8093038606dc2bf85790ae6164c2c6855903821e5446d88a511e623ac474833b02fe1b1c29c872d0e5e0d6c37b86ed11ce1ebc3da84a10a06198c335866511be23c41a587bb8c661a923cac093038606dc2bf857d0b2639b40e080b502be173c744895903ee1e46363875083ef) (ReplayFast.packedGroup 6 0x62c0a7c15702a6003a09ac2ff025e03d42c9815102fe04d404a80fd120e140c4874135825e164c0bf82ff02a20c3418283a507320ba40e088c5117e234c36582b313ce04d446584d30c560b5419c88bb029e1374466835b095a233c29d815b06d1053e22a83bb034e23341ad88ce826b164c0bf855109c61562097c1c501ea0c2c1808135025e291407e8a5309c204c209ac30b038a03d4733412f838a1bda080c657029600b4014802b017202ec0e080b5012600540098017004e0044080812f1172238404a819b012e23644728135029e2b64574825703cd053e1a7881d038a1c4c0ae88e702d6163c2cb84dd11d203f41ad88dd11d60dd41cb83a9050e08e40e2814f031a0fb41f5808a82bb0d3c22a81c50aa2138c2d3857511d203f446e837507520a1c0f38c42826b03d446d815d0d8a1b4436981351d1623ba0aec8db11c211540e280f50e260574473816b0992163c26e84e911d223bc07e835b05ee18ac46e88eb095a0dd429e853b11e2238c1ab83eb075210ec13282e482d7239c22a81a7077623ac1ad88e882bb238427188e108aa07142a885a70aea23a407e88dd06ea3a741d482871d35040632b81c5029606bc07a802d005202e405d81c1016a00540098017004e004409781011046231404a819b033a025c483894b051205741a78aef075205ac1be836f06ea13242cb8959127624a407e894f09b6137c4a689550c8e161c4a88397046a08e60ac800e846b165c1a78185838a062a0b5c34f051207141d4837d06de0dd44ac893b125203f44a7857502d625543238185129a134c2c38951046a069a0c2c34f038a15442d3818b031e114c0278239011505ae49d81c502d6253461d81850b4e08d62298949046a23e411cc1df188508d619983fa82d718dc330415d8512071448d823502ba0ea436286d10da6255c745895482bb0d241ab89570d921c5c3a841018022009c00b8013002a02ec05c8029005a052c32b812f038a06bc07a81c1016a024c080834f0472066c0ce8097052613242c785970b42137427484e302d60a240ae83a906fa0dbc1ba832f063624c44b7893f1d0e161c4b4838305d50c6e1be8375128603f41788939126a0e0c32282eb99ee056418d416b812a03d40e0816b103e243c489890d0d960d6c23389108527025c0ce819b03820a4c57782ea865f24bc07e896685d70a241a781c501ea0ea41be83750b9e0bac2508965125a17bc4b042eb869e071414483a906fa0dbc1ba85cf1286057422a81a705d60bc4498896b12de24fc4b3896909a63a1c2c342f181fa24bc1ad893285d70d3c0e285510316063c02782f102dd0a4e0ce809501ea07040b5881f0942243c197890d09960a4c36286d10da6245448986250a7a0b2e2c58e9f09190a4e22a81a712220d6c36585cf122508e611c871711820b2c26e84e905250b2e38b82cb05d62322149c29311990b2e38b88c10c4e1b1436786d30daa235c46988d10ace0d9432385ed059638fa313c71711820a241a781c507520df446b85cf11a617be3238c708b0f1b1c299866b099f162c3578e930f6508e640d81c102d608e42c7859709ba13a427188cd11a6232c365835b119e119e1cb800f02b20fb40a74397869e07140aa818a8473115440d84a1119a173c46986cb065e232c1ad88cf034e0e5c11c895f11750cbe1a781c50aa2062c0c7804f001e0bc606c849285d7230425088cd0b9e0a4e469864918e1069e0e282f0820300440138017002a02ec05c8029005a052c32b812f035e03d40e080930202066c0ce8097034e0a4c26485a109ba13a4271846702ba1c5c14481c5099e24c44b5896705d61b2c31582b305aa24fc1978586899f0a240e280fd126a24bc36582f70bde18ac1ad83a9095a24cc29d83831255057607a895d0e2e0572233c0f508cd0a4e14480f5099e0a4c22a85cf09421c5c0e28627126225ac36582b3127e0d241b783a90d9e25bc3238af48c4f03f449a85ef0c4e1b3c49c864515e9189e0e283a906fa0dbc49c89270c8a060449982f18a960bc22f7c2f70d960cbc1ab838d126e1da431386ed0eba0ada149c289038a1c5c49682eb0bde173c4b086cb056624f41a483a90da20a4c4b145ef86fa0dbc4b28e911279133e07a891d0942119e48f80fd0e2e24620d3c09501ea0704049816b120211540d384c90b2e137427484e3121e244c48686cb05ee18ac1ad84ad122214ec48483eb080e01ec04282bf03d607de0aa8cd4834f115404a819d033603d40e085cf12261b2c17b84a1121e03f40a881f7034e1b4448a8293867a39fa0d3c1c5034e169a0fbc54b0aa224441ad890c834f133c17b86cb0ade15ec48889170c8a060448285ef051e23d419c838d0cb21daa0c0c2f70d96069a080c011004e005c00a80bb017200a4016814b0cae04bc07a81c1117e0a4c12d82891d3207dc4608e7d0cae07140a580290172070400a80170d960bdc15981811186028c1a4870307521b7c368871511aa040419e8627099e0b520c0c2f70d96071415988c306920ea436786d10daa235c46a88d106ca191c19e85ed03021aca149c8bf038a03d40e0809302d6396414984c90b2e137427484e30f26233446988cb11aa1b2c17b862b06b60d5c25688cf031614ec0aa8159057e231a149c8bf1d1a11540e283bb119a119c2e788d30d960a4a233c3bb119a))) (q (ReplayFast.packedGroup 6 0x1ce2369c7650da51d6e3b2875a8e371d9438d47118eca1c42395c7b10e551c663d887188e1f1ec4387474f8fa61d3a3b6c7eb0f591d7e400878e8e531f1c394470d8f8e1c3237fc7dd0dfd1bee3f986fa8b171ee42c546e98f6e162a36cc7b50b150e363b7838c8daf1db41c640018dae0002369c6e900011ace36c8000833f06ec0cf40c38382030a0d0c1bb0341113e22781808103020435946598d9e196234ac1c90d2903060e080c0835f1b340d743bd88b60ef2368c0230ebd034e0e480d2819b072406640d183920342067c1c9019d06260e2818887df0eb41f741b7838606da0d9c1c3036511ee1d7847a88f30ebc23c4477875e11da1e2c3ab07890f061d583c087870eac1e1447d875e11f223fc3af08fd04de0e381368263071c0984133838e04ca1f8c3ad07e11b0e36786c28cc31b4c33041b1838606c20dac1c303691b0636786c08d7f1b3c35f46bd8d9e1af235dc6cf0d751a9636886a48f9b01443e64467838e119a1cbc54b072d0fde1a983f68f7f017c2524771871a162c3df87708ecf1d9c1c64773871a1dcc3b8480b8b7210cc016480781aa068c0ae46f180aa1bc23ffc3e91ca611b221fc4a709f6388a21cc43f0b2210e23fbc25b04611fc630e85ae8fa311442c587b90fa61f440d747e980ae09a405943c780ae0f1a3f2c05f04611f7e1d787d98c3e16ba3c5c6731c9e1e2a3e6c24b045d1f0e20b8e228f83016c13486f08dc31b8400047bb84d207fa3d9c05701651ebe05b80a08f4f378c3a9479d82de1e560c880a28f270c446ff479189fe11aa3c0ce4503e91dd625783b88ed713fc23647498e920fa43b2878c8dbb1b7400043f38a3e0fca3b4c3b90ca21de43b0c7c70fbd1d763e387f68ea30364292474b877217e439d87768e431c841dc471d8e3a1dda39dc7dd0f851cde27d87359be20fa2399c4fd1c491cbe35486728e5b14041f44723863204ba390c7770e3f1aa438ec7dd0f8617ea38bc1f50e2b1b943a3471384b637fa384c4a90df11c1e3398e3908d91c1606a81a302351c0e25786f987721bde00087750fe61b6237ac6a90bf51bc60d180b28ddf1fcc3e046ed9c6607d236fc49d07711b5636a886f013621ea36ac097013227fa362c193014600046f787028d670d4c0c741818d9a060234ac291019d19662b886c28caf15dc25e464988b6151c2d346118d9a18420c7c1c5031d191e1a186948c8b15fc1bf86c288cf042c180846686b7162c1ad81a08683162c1a0812088cf13840994135826a07ca1e3c26904610e9606c8466856f1ef438440c1850a114406041838a86060c1d2869682d70adc0b543a5900e1ef439a439f875616d41e342b7848a0e941cf82b68c4f0eac2e3c61b0b8d14c629889df139605044c645318a62286c09e8aaa8c4b18742f7c3ab0b8f16d42d745a18756109c1f9459b8756035c30e8de08b0f1bd439d45599c76184a298c13f027628c2281c50310c201bc43b450380d201ac4d344d39006123637787a70919132602f800e895b015c00744a181aa119e027800e87f71fac38f42b7857a0ada1f6c71f0fd61c121ddc051001d0e0e3de872086d309f430941838686060a1adc31b0f650d0638f87eb0f6d0ce63788706865f1f3418dc80d0e6d0bde2d98606831b06343d342f18ca61d4c175c7f30fb10ba62348e0905350b563a28757053501e603c800e857f162c32d86690f6d0ade36986d10b42166c31e86430c3a124a159c38d0ed61bbc3f4865a85270adc742871c84731bc43e842358fa61e020fbc023001d078e37a874a835f0a142288612834f0d0c2a1865b0d2e1f9c0cec8010ffd066e2e385ae831b1fac401418b8dea1c8a0c0c2830c2505ae36a86d10bc9057602a816e82af11b40a9c0010f3a1f1c37041518b7200b20a7c1a302cd052e3f886f8826b1d2471883b6825f0b3c6ff4101897200b205dc4fb08d502e6367857b0b4d01ee03d83370666269203dc99f06822722016c3ab078d00a60168029005602e405d81c10126005400b8027002206bc0a5865702020ba41d2812f026a22e4470819b033a025c472871308aa053c473816b0992165c26e84e911d223bc07e835b11ba23ac17e88db0c5612b429d88e307d6101c042807b03c607dc15f414f88aa20741d281c50aa2138c2d381a70af615d447588f311d203f446e830305fa23bc46d86450302054c46f4135825e0ba40e08093060a0bfc186813502ae066c0ce809702a2208c494891b12aa1b2c3a8814f03162534269862b05aa0cf44ab855702b9062e2a8815d873206120a8c30d05fe0c1417480f502a205740c58503065e24c448f896b09a618ac16a833911fe0cc4113893e83170c3417f830505d22474496896112b61b2c269862b05660b5449e8339044e23ea0aec49d01fa0cbc4968919126a134c31584ad08aa1b2c298853b05e224ac2b783eb0876101c301808500f624e415f81eb0c8a055466e4151861a0bfc182839901ea138c0ae818b094220a4498891f12d61b2c1598151127d062e18682ff060a0e64412891d125a258436582b302a224f20aec4e30aa20c3417f8305074a0e640e280fd125a208448c893508aa069c2d389330af624e4322818102a2249a0abc30d05fe0c1417481c1117e230446986cb0566279c0ab88cb09a618ac16a8339044e22ea0abc81b02a70e640a8c551038a) (q (ReplayFast.packedGroup 6 0xfba755c2db03fd3aa625484689d4f083401085b711de07a44a88ea583fa0dd417e816a9d3f3a7c751cea3082a105c6bb4ea39b0210446bc4ea1845a000c0f34e9f97fe2fe42078bfa9d3b16dc107830303f939fe1218e7e9d3709142f34e998042088c74bc24503cd39fe116822f13fa39fa74ac28b014e033a748c37d06e61f92746c37d125928de2bd8a369d1739a43df83c3005a169e2b685a69d1309142f44e878af224a273fc0230486256473b8e7f03d522e627d88b89d0308bc11681e703d639ec1a28e809cff0d1473f4e8392ba08b4740c36f1cff0a241624e7d8aaa063a73dc1eb060a079a10fc021043e079a73cc021043e07a273bc2430046256418281ea9ce300841068e709ceb16ec13a81fe9ce3079c1a681e89cdf083c2db81fc9cd3017c1f74e6789f611b2496c57b1259399618581129cc316f40ff403f823e00fa3ffc4fb0ffd397628e88c49cb308c41a3822c8aaf393c2ab81689caf08640fd45a789ba169a729c41507d1393e02d832b0d0e08bc0b483550f9a063a71cc5bd1c71391e1248e41864208ba71ec547080d38e60fd8e390461023612587cd011a0d240ad81849c77017c2de87e503f638e6116836d05fe3882718c2311c4208b2088c3770afa10e421d81b70b7a115408883c49c430a3c1a382c48e231c443d04e0f8392071c010820d008538260e481c31c0b09a40554def8952388a6f0c5e50bce0d4466ec5530d4932c62de83c2972b09ac2dd81fe971f04141dc871b0ef92e3626d8b3d8aea0ea2587c11d058e045a57ac51d07e12bbe1b8857302c206ca574c2cf1279258e06980cd0516258a56cc05907e12aae2d98e6a94ff15dc51b4a4d816202bc2bc811106ee01540d94a3786f21afa518c4ed061e04da50ec29501a504ce27681329437007c0c749ff84d625124fec051045a0dbc11749fb8b66185430449098a8e153423e48d98c2a179a0b5c16b1211144e0b585128d3b05ac34e48b182d622c2324c16b11b1169e0b58648875305ac2d342c582d60ea2161c2c507320b0a4fbc23f0459279e30785e493bf05ac11681fb03fe08fc17f83a89397192c2fd49c989de102425249a789de1efa4b3c967145d260e09e89c892f7237414f493b92761842267c56b06d6133a45ac98301ee22d2456c97b01f222b24d2c2c7093a1e0a4cfce930d61263606c852102cd25ce4bb89fb027e27da4b7c0c7008925ae195822e826b12bc16b813492d30b3c14d4967955204ec4ee4965897211fa4b1c057045925860c8825b01651c1e354870692bf017428f83f092bb017c117495b882239024acc2430046079a4a8c02112a1255616886ec92a308340f3494f8496101a4a6c32b0f9923fe10088fe9297064c0514949884e24ba4a3c25d03e1251612580510459250e0ce86d882d7383c0b58b3c927f016c1958230927b1c540f9493b8472204249ac20d03f524be029840507dd24b630186c28b1707042c586e906720fec0618385024924ae2a2852a92530dec0da492781ae11ea492c61f0a42036423e46f78dee0ed2491c3c90ba9248632a8650923b103c1f2491b8f4e0a6a400c4ab1001245e0b980770dfe1b72489c0d7196124461d785ae921f148406c88c4921b0b4c14f43a5875e0e92485c6e10e520512484c34d050e0ea2483c5b9078524161398e5c92070b4414d4901897a045247fc2a103d123ee3b0874491df16dc47748f98226138425e46698cd2196a47ac4ab05ae0412479c4a7076d115e22b83c291df083c0fd48eb84420ae40f448e38956238a474c22307b61752473c2df0225239624e880091c70b4c40048e18b6a0f0a46fc40f0ee9144e25c8101078a11541e288c507ae144a46ec7570dc1236e5b080151885024604880030119236630f847d08f612cc28948d78d121a141bc865891a70c0c33042e7883e0f4c1e142e385ce0e4417148d184b607d2466c1410145232e277849d118923261128660846b08d42c545138a0e144c2d348c7803a314a462c61f08fd230610b81fa917b16dc10b82d903f922ee00a86e091730fa4132ce5308d5084e2db8265042607ea458c167038a061c2d348ab890611a23d6c4fd0f5922a672983e8914b054c234487b802e1b9243bc2d703e921862048191016520a627783e88c1b18341dc47638e721d8a412c5d50ba20c3426f866090470c444034821802e2d9a40fc2ad0535207600c86e48f7b08040fe469d8f7a1a7240dc3b7101b38842344801823e00540818e370dc11fce37287eb8eb20a6a3eec78d07c91f4e17f82e08f7b0c8c3de469d8c361a2c34486b70d3a0ea23e3c29b01ca11a23dec32907510d5e2ab8357031d1ad635a86048f73005437247b7894e12ac64b460d8812194c353860c8f6b0fa424e840900591ec627e83c3078a102424e87ad87d2394c367478f84ea07ea3c1c483055e0ba203ac0b700261b7437f80748db70eac2dc8e6a81d7015406a800e81c703ac071829b0db6040a3b7c29f0eb61e32326c6a70c991b3e27e846c8c8b10441dc4183837a060a0d3c6c9034d164e367864482ff164c0bf43f380ba0fca323c6c90c8d0da636683688cb71b2c32d46af8d8e1aba358c6c70d611a463648690818b070406246138d9a184a092c1bf024904860df8120824706fc09146938d921a4a34bc6c90d2d1a3e364868e8ecb1ef43c147398f7a) (ReplayFast.packedGroup 6 0x188c32d81c50392070c42a87e70fda067411c81791316176c0d7898680f702fc5168623071a07240e288af1306136417d80c510b201ec0af89bf0cb61f9c3f6819d047206bc4e285db118605e629b868e82bf070c0e2897d0abe072442c88af05f6136436581b9089a14d415f407b83860714062897d0abe072442c838d115e02fc4c182fb09b21b2c5168623037213d403d89bf089a0afa03dc38d09ea070c0e280c512fa157c0e48859115e02fc4c184d90d9628b431181b902be1f9c3f7819d0de611444e285db0bbe230c03d869682bf0e3445780bf13060bec26c86e9145903161c688af017e260c17d84d90d9607240e181b9027a14e443380c51186057c28084f902f2283c2ed87d1142905e622680690db21d7c1fc415f838607244338a2d1dc6188c1c681c50cb61fb411c81af142a176c2ee8091141e25cc0358ae0818b0e3445780bf13060bec26c8a2d0c46069a05fca2d1dc60e340e181c5018a057c4578179027a20e429880bf0cca062c50880df15ed062e0e186371406037457b40bf838607141c68ee302be05e409e88390a62157436381c910ce14e44578623037218cc31a8a111406135406f82f5017d05e61c6815f115e3b8c31181c9038606e40e2885912fa20e42af85310d8e05e43198635138226bc29984d505ea039405fcaf70a0213fc57984890ee21eac3d28ad703161b6405f812482f3070c0e2897d06d6157c0e48859115e071c46186650a6e1a3c3fe88051d2608e435885eb035e27142e585c915aa26420afcee30c460e340e481c3038a071c09f814110aa228c41c85310cd615741af815f13160cdc34887fd100a3a4c11c86b10bd606bc4c385cb0b922b544ba415f8386071c0e288a30c6618d44c0897901ca2bda062ca2d1dc60e342ca81c9038607141ca80c5143205e40bd86cd0d7e14c41af85cf10b60a140d7815f0fae1f3c0ce82b7066e0cc415a89dc8b9f1b341c68a190c4607240e181b902760cd44378285035e1f5c3e78773033a0bd4504863512ce28bc34b42b78c4606e40e286910ee6277417a82b58c6a26ca0afc1c3038a0e3477188390a6226141ae8a190c4606e418b8667063218cc31a89d513660bd4072815f1d0a0ad20bcc0c5145a3b8c0bc417b838607144ec813b145505e60e181c5071a16541ca86bf0a6228640e481c70c2a172c2e4804b02f22a9c0198039112105e60e181c5132e04ec4f840c5945a3b8c1c681c3038a20e429880c51df62a92062c1c3142607141c68a2d1dc620e4298856b0d8e1db40e4888b038e25044e181b9050a11440d787d50fae0adc0bc8a4f0b9e2a7c01a84d7018a05ec379417980660be406281790ee53bee0e4888b038e250430a85cb0b92293c56ac04b00662a9e56a8ad30d522b424edc38d13b62a9a4b3c38d038607144b34ef98d7e14c2516ca2d16713bb62538b0589fa055a516c3a30b4619841ce82c114592a56122822a950b380c3858000945b0e340e181c5145a2a1409f814112f218a44c44a85838607144ed8629141204ec4d949db838607144ed4a2d871a28b45538629152528b60e181c5130618a4501813d135d28960e181c7000a0452496c05307e1225e4968686812b07240e18a25112e02545424a178d7e0bde30a82f6938f16c4582493b885a129241cc595072a1afa406c6a90ca51dc6029840507e10e360e181c502d22c1a1c1c1c9038e088c02141998446079a0cbc233045d065640683b882ef129c4aa412192761ac2060c19508a20a143b8838d02ee05ec15b83830182064c0904195850a06640cb8195071a0adc1c18a2c8edb20e40e18a13038a0dac1b18531152a168c2ca83951dda234a374c6230cb512c6374876d0961260e0e181c5142e04f44e348c3838607144c148af838607140e388af027a230a516c0c102e604824edc9db027628b2517c13b0a8628ba50cc1c3038a071c467813b116d199e0e181c50cd6199c4b34665838607143328983930628623c5c3190a021cb4354878a9def094c1d44ef59a4a3bce2418c429de3139c09b4eef84d207ea776c6bf15561b0a042c0851cf9034e14880d29dd709c4118490782a2169c4834029882a0fa476e878500521c040504ee9878a11540164ee7869a0af2772c3f108a61292771c61b0d321a22770c3af0fe13b7e370870d0eae03cc09f829c9dbb105439a414f800a000c0a7457f8afe1afa76dc02109590fce1d683f2971b09b413082c49213114c30f89090c3e23145c6847c8ec7007c6f246018c361a6434486850b5e0df43008658863b0d7418e8763033d3b6610785d49daf00140444ed586223852769c20f03f93b4612d86f48f7b0b1c3de81dc9d9f0e8c0e18395038e239a766c311053918262dd826b0c113b2e25384a916053b2625482cf1c153b1e1e482010bad3b160e481c301593b0e0e481c3084e02b237dc6fb0d653b0618081fc9d2b116474a4ebf860a0bf40fe4ebd8046095c0f54ebb80aa068c40380d50a9705942a5818e9d730f6c1e1486d90da03dc42844c788221be2230c0490086137423083a886a316b431d863f06a20c1416243ed87da030a261c4c70b1e130a75bc3af0756137425e4eb5812a0d9c0d04eb3889a14ec37442558afe06da129c4e309b60f12127c255049e0b12126c24d04a60b123c7c5bb0f1d3ac624080f29d5f16dc2ea4ead885a)))) (q (q (ReplayFast.packedGroup 6 0x2a4c28b850b07fd0106405843304ea39d43c78a4d00820f0a553c72902912a9620480a2954708b4550c3110e252a7e3cf87e09527129442d83f0951f109c19d8e8a94f70b3c1034a4f859e381a1f5c4a507d60fba319c7470eb218ca2d3caef0f650fae1f58cb10b4e0cda517c2d3101928b665480d71ad928ae241846a944732b406b8d7e943b104439a4a1998c2035c6154a158036284e00e8b909423348406b8c94941f0c9c1184a0983262fa2503cc9501aa3352501c0d901aa32da500cc2d01ae31aa4f8ccf101ae32324eec4a90d9d276e20886c493b306f40df80ec93ab036462449cf84e225124e1c9cf1386035c61449cf827203644e149c98f1a24724e2c9b3173d270e61980d5187927065c980d7171126fe2be81b29367006c00c8c42935f06240b989b0831306241a4835386a608ba103c7470eb2081a4d3cb8901aa2e2a3ebc4831d51081e004863283c7081c0f187d693470074635499799aa007461d49918292262e395875893131d6414e49839c9a0ed24bec51d094922de00488b7094925e625782d3171d25d612d84090d8925ce686896f803a31724b5cc6f003a34924b4c41704ba1b124b3c5230949259609f80f292c7031c043494189de382a495c6f91392055a48fc77d0f421992489c9131b0d0bc616982f08e231c4407949198eb61fea484c6d31dbe1e84235490789fa14c245bc009018e22dc2b980ac920b005c00e8b50916f002445b48e989520ee2461c4a91c563aa245bc0c71bda02b4458c37b036522be25483b6897f129c1dc418589b6124a045c087011615540c24487858a121c2d184be912315bc495488b893a0cda1f3c26507cd219e25c83c487ff014c1ff83a908360fba42dc42307fd216600283db00911ba620286e9125d20e60e281c9010d126e26d849a8fef0fbc2b785288dd315bc4ff86e90b3210f21cbc34d068a2572047c397011d100e1b682c487ff0ffc20147ef884612dc1cf47ed8cfa0d2c35247e7894a3b9459e47d185b239940fe47a58b1a163c24d476d842a07f23afca8f140203e448c40f78ebe281c07b891e8ebf03f407d88be81a30a2c06842b185622f441558c008e9f12cc1eb83168de70d1c04845cf80a2173a12cc26b1cb1094612c825105891ba62b789ff011a116421e42b1855a0ac45e246d786221f32365c4fd07cd1b0670f81028d6309ac0fd4691884a129448383ee896b0f5c25a83c48cd715142a683f08cd30ab44b44667855a240a332c3b9139211b232dc25b1289191e12d81f08c73147457a8909094918de1ed83c4893313f46f944978932165c24b463586561a2a319c29f03ea184618887f68bb710244d345cf848e39022e4c31909fe382a201c403075115fe294807a8abb0c6427f8e148ab314743b845398b1e14a229bc4a9114914d611e8263045914c60a9846a8a5f1b343e8415f8382057a267c1bb099d144e2da85128a5b013c458438380420e0a27cc05f1d050236028808c84fb38e473041838686060a0d3c5b3034d030613e80c08943007c25040d381a6258a27ace3b1cc1136600f896e891b035c4b2444d80ae38221fcc0571c090e362dd890486ff16d447442e78b720b9a1aec5430c8d02161a98084867f015c775433b80b23b0a19bc5bd00590cd62da8eb886670dfc2bf425586fe095218bc5bd07890bee7078ea6857f137c46942b788c6287215ac05b12d504ce18781328103154404042b389de127423f427f83ce000c117423780be0fc20dcc3ab1ce5069e30a85d283170aec0f2417d8a5e1634296417b895e0eda0bcc73b0e8505d62a486a4818b0d2c33d86a4818317c430840bf8a861a5a03dc38d0392070c0dc81c5038e28b43118ee3017e01ec4ed86cb018a05e45098941111620e426c85310ad6030419f833b02fa05d41a18a7b15262aa431c85e115462a842468eb2818301ec0e18179142607141c68a2d1dc620e4298836b017e276c0e3894105f613640e4888b0d96188c0dc80c114f609fc15940c180f605e40dc838d0386284c0e4888b018a071c4a080bf13b61b2c17d81c5145a3b8c41c853106d613640608aa50ad6188c2ee85df12ce2a842a18697089a250a0bcc0c5017e01ec4ed8a2d0c460e3450c84d905f605e40d3896682f30e3403d81b9017e276c062833514320bec0e481c3027621bc0e28a2d1dc620e4298835f02f205ec36585db0bba288c4b9806904fe1b5c3a7823682f31b2c0afc28508a21562062c0bf00f6276c3658a2d1dc6188c1c681c9038606e40e281c71386216c45b898509b20bec41c85310ad6031419983370662268c4ee89b30bc218e44e789d50cd23aca062c15f0386071403d8985071a28b477188390a6215ac4e1835d017e276c0e388b705f613640e4885b0d96188c0dc817904fe0a1406289a302f6259c2ef8691139e067422685410db105e636581b90565057e0e181c5071a28b4771807b107214c44e1898506ba02fc4ed81c7116e0bec26c86cb0c4606e418b8667056603160e281c910b6270c1c6827f050a268c2ee817a80f728b4771838d0b2a070c0e2839500f603143358ef8818b0e3403d813f0386071c0e28141114602fc4c482fb09b21b2c0e48855145a3b8c311859503720e54062897f089a14d432d87ed0fde08e437981af0aba261c29886150d8103160e181c7038a228c4c482fb09b2) (q (ReplayFast.packedGroup 6 0x1b5404a4abf8392070c2048415015a2afa0cdc0450336010a7d5c595038607142ce816702ca0cac2924fa98952055a4a7c5a50b3a253a7d3c02509913e962e2863c9d2b13bc188807a8f6b1e7c6f487b508d919062ba84c08bdb3a54025458989d2234a2c2c0590165154e27084e708f50f3e2db81fe83bf077c32041b186ee045c0d841b3822e06ca1c4c4070aa617921c0c3b3079d04862c48389070216142f681209f4718542d985d49f43014c007415988ba101a0aac15902aa003a03ec07d0d293e7e1ba836d0461051627e814488c70a2c116429588c60a5210dc23b0436079a7cec4ab08d13e6e2de820c9f3312447c6419f86ce067a201c2fd08053e5e34c8ee30d0a15c42a285268ce71bd4354867284e709cc755475f81ee1d7a7b7c26f1edd337e66f8e499c9213f427f8da29c9336ac2808d9a99bf33e467884fb19dd335e7248cdf19b213ec66b4e499c92140427f8d329f2b10e4088857d1252398277bcef708791f9e33587e68f8b017c11646738ce61d743e24f8f9f1e05f27c9c7850dde1bd21a9c05b06a605927c8cd511aaa120c6294f8f8a52151c73449bf84123e3a3b3c0ab137e02ba179c33105e61d9a14ac295019d3e3e11d825f1d413e3630e847c8d6b16e421786b49f17047c00a80f09f1318542f385e306aa153c3524f878b520fc423e847f0a9a1f9e26d87e69f0b0d1415e4f8391ba0a7222bc3d308ae17427bbc2871eed3e0672187ae8c6b18d44b34e718e8e1d6473881f49eff16d45474f7d810639f22abc55712cd393602a8e4c8a1b013c2864edf80ba3b7a297c1c10a5d057e366815e899f1b1c2674f4780ae3d1a501c3ad0fb1041e2da8106807f005401f40418b7201024f8ca0313e1030622280c08a6b014429a4a4d80ba29324b3c05d12cd3ca602d8f28896b16d425a46378b6a18da7bdc405011a1dc27bcc4ab02ad3dde0b7837b04ed2a4e12e8c288a1b143428c8a929eeb10b47b9c27113f53dc60c8816e9e2f13bc0b7450d952614341ff44c9875a1322777c4a9125537961d58de48fa707ac78b81e68f771eec77783c706da1f4a7b7c263058906e630d81b89edb002c2d74f6b8d321a0a077c70d01dd054621281509ed30f6c2eb4f67841e25627b2c2cf1e31399638a82cf1dd639940fa4f6389fe055a7b0c5b7066a18dc1ed82190aea175c26f84c0889b09a4226805704f93d7e1d68f5d8b6e39aa7adc5b7043207f27a3c5b71e8d39fe0288e7e9eb318444864f57881227ea7aac2c712f53d4e02b822e9ea3001c47740c580be091411785e70bca10040624f4f8d3217a27a6c6150ba1023e0028009011d3d2e1228f498d321792272c61b09c939e615c8e789247378c6ef83b5124607c27a3c44d04d20f1c777822d064e085c7104f018c363c027a2c31104613d0e12282b485270a4c0924f418ca20f2432a85d681ff06ec0df80fe8f67064412d87b29e7f13ec2078dee93bb054c4ee45db8bb611b279ec4a70e0d3cee65886e0830719c43648183028d3ce678d87cd0ee215240624f1b84963c6a29cc5970a7123be2db88ee99631d5c3ae829d196219c2374c6e90ee13cde16984ab1d093cd618c872e9e670c6470d4f318446256231ac635127d3cbe3a389469e5b1a642f1466d8d5219b278fc4ab1e3d3cae07a80da9e530924793c31f045d3c9627e83e89e471b4c55448fb91f62032047c771080a095c0478ebc9e4315dc35d4f1f85ae2a7a551caa3045d246648c867289cb1a642724f1d91ba3872491c20112453c6e20285e88cfb092c3e68771080a19f42f44f199d7a256478bc2a1040237ea78ac3111c393c4e0a987909e230c6477544e58c8218f433584e49e1f12ac54f4f0d849610142f34f0b8dca1f22784c6a30c853c1e16984ab05d13c162f3860f0bf13c0e38a8e069c131a647048ee29e031a643204eff85a2381a77ec31909fe1c1a77dc25b13f52a7e27d880d153e11b249ac11f0205216633d85e8820f24d431b8223020e216247fc6e50e8e1d6447f4ef9841e079a365c5490bc5099627e82650d953bae167897a9dbf106c21183a9080214341f84ed18da6055c3c687b49d8737c43964eb989fa1cd2740c00500120914740457f872a16741ce832d0afd3ace12281ea9d4f100428682369d4b13ec76e4e938d1a17926f0cde103d51396272849299c70b4c67145578656148c2ab889698ff0b3c1698d6497a32f4463f4e8d9906035c61c4e85832639d673a86e09d0710247684aa783262a9c37048ff83e623fc4814e759c6e0412739c76110190836707820c9c7f09ac13e481586320a7a2c3ce3f0342161c40a4e71853e399612d83110fc924d611183db126a2162087c10f03f91a6e31f863d0d36124a726c2c5171a08a6192822892a3003473549358266175a106ce71126a08344a881fd03d20a1c1ba8ebf0589390623985ae9c7710cc19a4e39893a2032477c8ef041e07a475281e69c570b5c0f94e1f9d7e05aa704c6831c0b0dcc3614ce3991e0b3c6714cb18d1a0a843204c358caa18f2614c2cf0e2d1db616c876c97a3035c61a4bc586220a7a5c9c6e514f52e2e16787f29543251455087cc97130abc14d4b3d872e3afc15e4af78e2a251a218c43108420ea2570c5230ee12b562bc80ac9323264414f4aa989fa1e843c687b50d9d293629183f08c6b3a3429186348f1f) (ReplayFast.packedGroup 6 0xb424e87ff166603644d88165167e13bc1888672812b04f41d18395012a0b8473040958392070c1fc8ae5074e2cc45a0812f1f5e016c2ca85a5086e2cb42088095166603644d884ef07d21e343698011001d02562ca859d08ca13ec2928094874f2c9418e812f00b604f41d181c9038607141ce83a7072a071c11b8e690a3e13bc2048b330a562b94356825b0fca0c440b186eb162a1bec2438b2d0952055c7058011116a21b4044806315bd1bee3f283111cc21324163801112f51bae18e8ec904ba2cb42128b348d5b0c74592823709de39a4204812f0a3e2ccc29583a7072a1ab421286eb162a09dc16787930fc91bae734812f046e147c2778409166614ac57286fb0dd607240e286d11c1e2b7c4408ac90e273e0436e46fb863a2c941698b3e8dd72c94586894115d600743f946ad863a2ccc20486ac8a570c7419d86ac825f0c742ca81c903860e742ce8395065a01ec277852b1cd21f94204825b164a2c1c5a083191c5e2b941fc812f16291ab66f78b2c8aff006457544c184b6269209dc0d902751256135822c8277070c0e2813a866310241f9431d827a2bf2172c2af0afd00ae02b802a83370abc7c1413b8a3e01740b3402f827a2c1c5728aa715f900ae01582e5164900ae015813b11ce00bc09e85a30b2a187c0cd8005098a3972172c13d074607240e183f9072a0b74015813b005e02ac12d8ec508120e741d381c7090e0c742d4819b00420af41728b14833707240e3819a863b04ec4738331027a036c18e43318656148c03d431d8392070c1fc8b15027600bc0158edb027a0e7473583a305820e9c1ca84870392070c1fc82dd0156096c7628409038e0b9617289410ebd0b9609e8aff0f721c4c376413b875616d42d1802b0c6e04f42ca87d9098100ae0e481c307f204f4375802b067602b4055825b15fa04ec2048b2505ca0b3c0fa87470e8a37a43ab8b3f121a0c44414807a85cb0b3c1d585b51cd62d140fa87450eae2e24579413b962204f457c85b50392071409d8b0b0da22b7459087df05a62c6c2558013092904ee1d585b51cd61bea017c3ad11cd00ae375802b0392070c1fc813d0b46165426287490e8e1d643f08933027600bc58882d3164104ee49986630392070c1fc83a3072a04f41728093038a221c1888231067e096c0fa8b1116422c742578653053628344dc86ad066204ec18e488787460e5409e82e5110e0a7c59548878392071c257890d110e24c4588803303e524ce0e481c307f204f45818af9126607d412d82311e2a2bea499c1c903860fe43dc47498e921baa3dcc13d1dad1d264e386e48e2704f47658b47160100ae375802b0e261d1a015c13d15fe07240e183f916322ca416783a3072a0b745a1874903e61d6401586e48e933d6443b47138f722bc2375c13d1582070c37581c907f22b1456382cf0e2613bc28e87491599239e2ca81c90386169405688e701551d260e481c3015a02ac204825b0e9207d2389c13d158207240e183f9158a2b1c167807b06221c4c05546eb827a2b040e481c307f22b141d18395038e2b3c375807b06220cac16e8ac715860b3c14f875b12662b3419d8acb144b12a448f4933853e1d643cf84fd0d9e264407c89328dd707240e183f9158a04f456084ef0dd6148c49f8ac7159a3eac1388ad1157e37ac53d46eb89de2b3c0e481c307f22b1409e8ac10b2a1674293833b15961bac1888ec9158d1bae09e8ac106762b2c25481c903860fe456284ef0462096c51286eb03e9289609e8ac105ae2b4a37dc5b1163d00ee37d803a938f004c00b80150392071456b86d115cd269638a81f093431024792499d882a3c92473c2710869229e51e8a5f013627d2440cb0915bd03964ce88a701ca268209ec13d164911c615587f2827b04f44d288e71102289423889c691cf269409e80d7075e239c00785950b3a016c264852a91cf04f43ef813d01ae0e8c0e18395038e16dc47349a5827a035c1d181c3073a0e540e3807b134a0cb456d88e69613004c5644adb827a281630f89c7875e396a4d2c1c3027a035c4d249b1838626960e2805b02cd220609e80d71d9d15fe1888f82892b055c37284ef0eb22f1403d413d827a12541d8857f01aa2202480c20503e115fe2bf8495076226944808880934b168c2ca83a303860e540e384bd05be0462480c00d1eb912565968b33092a035409e83a303860e540e3890105be046424e89010afe186c00285a30b3a124c59f8b07162a269415089410c7e07a42e28950934b0b4448187530eb2377c3cf86db0d9e2cd45988e0706762b92480c00d0b7a269224ac4951103168c2ca81c3038e240224ac13d1666070c0e38ecf0226045424e8495058e16f41d58881134b39ac2bf494195d60aac5864881838607140b281670622250224ac1b91f6104f6575813d16662ce406a81c3038e044c4d28114827b0e741d182c10b3a168c24a8b33027a2c241578483138e072444081c513621b4456d8067048a29da09ecb33027a0abc59c413d873a0e8c160859d0b46125409e8483167104f60e181c51362281409e813b1c293ec602d857f8b2a15fa7d7c595038607142ce800b001a0ebc2928166968f12a42578b469da716f47694fad802a1bea017c2cf05ae2caa015c1c9038e00bc01588489daf2c0c57c82d115f51b560e481c500123b5a04ac1c90386))) (q (q (ReplayFast.packedGroup 6 0x8b40f58e7b051220e2467c929023522fe02f83a690cb059c432816c8e63016c4928521056a0cac040816c8b0f016c117822d064a0c7c12f813a88fb332425c8dba807b026401e444f8a3a11f220cc0130dc10d8e3ba84af0ef21d845174341837e14fc06f834083c7113c01b81e2865f15ac04d85f30b0d0306060809b06ce0cba0d0c4450be20304398841882470d8c2b481a0806b00d417784d7024522d62cf84df062e10f244bc56f08752246196836f0459221e1be86be910b081416886ac8c730b443f9458b8c720e52162c36d05890fb61a5813a871700342be857502290e1e2c58387071604961f6812491030c3409d486f865a0dbc4a240bf868602fa436c1bd0a86250c1ae486b90d623dc06f8a7690d703a406e88fc888f06ec22380970ad20d6a432c371036d053e0a780ea90b7153442bc45b02851bce1a486f290ab16bc33c817490730d141b7813a902f09ac11885bb172a0db40e3402986ea00a23f3c05b090d1f6630a86048f8f259c49f85230656225a3e1c2d7095e040a3dcc4a70f851e4e02b81a9034602a41188e59065919ae2928ee509720e54213842308f219ac28942f185e224323c7c4e908aa050a197c32f03411d7e1688d268ea3068c08947499956129c65745798af212f23a0cca3194e129c65246fb8af2044c26146eb895232f236ac5b118451b4618c8f828d5b0aac6fd469d89be3d3220fc41f028506d61028017134906c60d881b48d2b0abc62146919dea3482324cd9f09fa33d2160c39b07420b021cfc56f073d18e60058e4a89cf064c722406f822a046c273806e8b47068c08a41c58b6a040424684b9038a12d42b785a31dd214240a14353863e0d4a317c7530f321f1a2d2c4151f260fa210ac4610991084610882150275168e23d889108fd01e61d5801f0332088c08380790b3b0f6c023459588221ffa2bfc345027500a60148e1e8a5b00a47b7452b80521f9a292c0291f0d100e01484028a2700a477b450d8052143227cc0291ea113d601488ee890f00a471f446380523b7a230c0291d0110c60148e4c87ff00a473f43eb80520faa1fcc02908610ea6014878e874f00a431c43a38052216a1cec02907fd0e56014869084a300a4128424d805209321a8c02906a1093e014824e870700a4230433b80522e3218ec0291c610b7601484f8858b00a4710427d80523a2a113c02909e90726014827c838f00a44ef416b805205aa0e2c0290a25070e014869c82c700a432440b9805202e20a1c029075104ee01482c481db21dc3a08468813f23d44b08876812b016449d409188221bda044c0cf0d2a118a03dc1a30e0a01de08a806f860204da036c2770fc900ee08f803a80d71b943ac890c80d313ec0ab4067916a26e2032c41107c9018e30f8476805f103c396402b823e22ec38680ec805300a42d2859d0056018c017840680c700ac031857f15bd00ae01584ef00f60c4418e86e50eb22c944868b3e805700ac56f8029080a019401483f51be62cc2032caeb002a00745648383161900be57581c9038a00743688b0c805715fc0328b330b3a16940148061080e019c0328b3302760e741ca895d06220cb4015802e80cf16742d2802900c2101c09d8b0700021bf41fa823300d201da032c0650afe024418e40658052168c2ca81c30b4a2b7c033806b00ca253c036800500de14b4583406d863a07240e2862f10722c1c026806c80df2b7c18e806b00ca064c572804d00ce2cc401483f50392070c00880ad081237c41f1406b8b3a019c56f84650b2a149c0278fab02c61f32032c46500c9019e0318ade80cb07140e18985038e233c2d1859d15d6124c06f8a2680c71014014c31d039207140148065149a2c1c0338ae500c62b7c029892d01120fbc2778011081201aa031c06715ca00a40328a4d00c62c1a033c06500520c7402c833b012a2b6457a8b2d081213bc6f78b3280c715fc034806280cb00a418e806f15be0194033832b01b201ec5998aeb09de0064048c15709562cfa032c02900562b940378adf063a070c0e28b07032601944bf806982e62baa032c31d005201940158ae5160e064c598806f15be16540e481c30b3a0914586801b0d661c040318069102e027c1f08415082221bc59a8b2d0a4e16e43ec4063863a1b84394806280cb01bc56f806500520c7401582b515ca064c583406f964a00a418e83a30392070c0e281c70daa02440378023003e00ac0338aeb1dce25045648ae5160e047c0c988be80df07240e28051011101ae55386110d89019e0e181c500b626347d5406580ce0192031c19302863a5403140678392070c0e2806b12fe019c435406b8392070c0e2806f00d621520ccc021033105962808df2827b1404553412f80b23ab204ac0591d8901b60c98ae480cb07240e181c513f225dc034886480c7064c4854029825e016c18e813d074607240e28395164a0e9c01482dd162a0b3c04a83111dd600440448adf00ca221403189b680cb07240e2806d00ca215a04ac595038607142ce807b0ea20592014cb41074e2cc4097831d0b2a07240e185a507f22b9404a825b04d610ec59a8415090e2cb401480d9166613ec6f740298392070c1fc8ae504d62cd420a825b063a016c0e289b102ca13bc113802907d20244564878d15be383c4d986d2890f07240e183f915ca105402d81c50b7a) (ReplayFast.packedGroup 6 0xd3405c852700fe164c2e185ef024200d43318033008f0d3418482bd1462078402340338162188c06180bf037e0be403380fd02b606740d080df0066026401c88a101f22af207ec6c906860d74402880904721dcc0c0827b050221f2033c06702c102fe07d80bf01f9030e4c2815507ed02fe0618281006e201436c80bf116503f60ad88d512e224dc4b6891501fa06be2b480c081870a1442884cb109d00de19c82390186060401b895282ff3c0430d86990c760c240038327049e3b9a067c19d06ba1ff4402831b04720604067416182c205fc4e6885f13c226ac0f189bc835b15dc70241a189aa13444ab419d95622aec54d889d03c62a22067cab714522a64067889a82ff1a3c36c858113ae27444d480c1130105863fe8805063608e40c089d31376261c42e80cf812e048a03fc45f052201fc06781430276101c0d6858481330a0c0b086130faa1d9404c415b955e2a5c543889903c62ae204cc15b0be202645e74161912a227c444887f076607bc2f88d5c82b72a245458a83099600dc1c0414d8d1215c434241218b8a39aa084c61b1c4e0db205cc453125a02e44bf40358c361a6431d865d0bc616fc7808007069a0c243118663024216bc2f78e270b6e170c1b3836d02c21a144bf835b02b605fc2b6844108be131407a814d02120dc409d8279006a06745338a7514ae292c4cc88f10d8e13441778a5f0ace0d020cec6d9017e265201ac803100a0fec11c861314aa23b443a80351491058633185930a4e15dc32b8143098a2494220845f01ea0fdc0a6c14d0b0205843e7819d0d1e297c2b489f482c305842b48873035e29720b0c9f306d227920a6c14d132629444398a5d14b2297c2a184d10a5d05360b0814d14e228f406089f482c327b451d80c114c905360dd86d90d721ff4268831b13d228e475a8870824316fc30d86990c7604842e185ae8243053430d86991e0218ec1848eaf1f460d9c2f180070c46198c0b082570882117c09085270376068452d89ef14a6298c5368569088d06860d085610aca27aa0d0c1c1108e297c5388a57147a229c1d981a08383291c4f68a3b14b215cc53241bb83760704431412184ae11041c38fa302c2186c34c8f010c760c2475783670bc6001c31186630d0a0d6c0ad836102420d9419784450d921144325898f148a2114523445190da29a2090ca5b14de294c5318a6d14d604842b3844789a21ae212bcfa30d32178c1b6861b1e0218ec184800704ae101a222ca750c96292a1c3cfa30d32178c1b6861b1e0218ec184800712fe3b8c70483730b2213b21b6c61b0afd058634c85e30c36164c342897f02c2249c577436791ae0db416f435b86de05aa0a6c61b0d3218ec32e85e307fa10040a181258a2e1efa07cc1bf0ac21ae44f08a8d0a7e037c04c8386806714fc06f803311262acc55a8aad1502287c364836701f2111a019c6cd006621e44468869088a0d9c04d888f037e158407c835a80670a0c17c8033029a1144092428590a2210c426884b1362214a0adc15b07ed078e14281e2865f1abc5318a4713da03f419746af90da1abc4078813033a1ce436c8a6d149627d44538a5f01fa048a436ca6f14ea2984539899b09961b24222886c865f29a44f68a3b065e2962423c4cb0d712116268886c8db314f434746b98d9214f435c4257869a095c15e45418d9211242a086b98db2067434745bf8c361a64780863b0612001c005834d047e04ec19386850a4e08c22bfc58d0a8e38222b9c0fd0181149e1be816a89db094420341e385da07bc0f141618d32186c342897f0a8e15cc0b0852682ff151c2b68142800f3d3c34c85e508ba186c31d80070c2a197470485470285001e2df80070d32179430d863b1e020c242e5861903ce05fc2b88f850d0905fe4bf8ee30d7215fa07dc17f109a211404d884680cf019c45680fd01f6228a099c4ed0266046c2b981429363158422186c910d916fe34c85e50c3618ec2df8e6a8adf16fc2d7450b8ade142c20d8142933f13f476e498d803e379248cc9191219023e20a88cd1ca5014e0298023011e003a463c327027522c64638cfc8ecf0134063876680570054015445b85a207ca1eec45b09d20f72057c0ad116202ba398c3af00b61cc400746fb985e30e42538c328ac7146c345448b875e00341d586fa865f0d9c19743658ac2158c530436189160d941b08a3e85830b040f2435f989232041568c6085e71b1c1af899f05e50dae1b586ae930b0d3c7be469d89ba1a724bfc61b1ed51f662d987d881cf0c6428083e90f121e343948757028e0a7407386d281db12ac0764641878a19041e146ad829e201c1a4818e828b06f40dd8144883f0ab43f94317885e107a087c5bd021e0c5a20cc7290831116610286ac81a311640684977894e11a24b0c49d0c6d253e77d81f48c57129c3b483b9032a18ac48d4943875e389a4a0c94116a2004c5c84941803200545a4474d8b3e1d3249dc191093a046a2d0c0590b4124ce16387f2926311fc349c47b005a3ba42b7854504a6050a201c59f0b2e101a0c6c693031a12221d4c05307510d161a28402925b15bc2298142921713a4330439385120e841c9831c91fb13e472d48f780322a123d3c7750f4e24320fcc16f02ce0d2473e40d1814e034201ec03d03e100a60fc802891eb16f40fe48ef80b6239e1228e97045e)) (q (ReplayFast.packedGroup 6 0xbdc51b89fa8cd7044c74381168cb312ac2b446578f2e1c2c7c5464d9ce61de22b4c569101918d610c83db1f451626204888a86ff3e8c2c481a6814b0b4447f40798042088c19a807906fe167405282948c5f0924115459b9bc6377c1db8ec703e50fe630e80d70d26166a1e1c3f90785184e1228aa300061f4a302cddd081e1c722fec1e30fb2195432645f38a0e3e62237c46f030917c625c80d708f108d611a84790a3e2242091c56d024517161558f828b870b3c65e454b8a9605ba2dfc54b02b90fe625983f88b4712546a745918af61aea2c5ce3303e514a62c885291dc916162d88ce88363103c39a4115836204522c1c5bb0fe106764bf857b033901de25c80d700ed16061cd82768aff1124258441d86320a72184c41d061101de03b811a8aef035c03745478a8e153423c45738d5224622b7c6a9063224622b5c47f08f218743d2454381b2150a2b4c7e10e3224d2285ce690a1608da2b2c3fd05ea15941f7456780ba118c1f7456588360a422b0cd750d5235ba2aec5b50fbd155e2da86171049123624684b90b5200b228bc5b51dd2145c1e2454380ba147c292453f978e00545a742918a220a421fec40107fa050a297c2d71d09149e293801b00262d82293cb9f002e2d22212c3c3005a12ec42b4151884a16d44fd87d90c2a0544443858b0cea178c1fe840111c2145e1eb814282a3037c0a844ed844a069a104c209041604ea273c2bb02750a3e147888089af01640978095085a151c37880b3035614a226ac2d11ce113162538644892b356427d8d5082d70984136816b10723d4a244c57b0d7d11ce4fb813a88bf29fc51b802c88a70d5c0b64451894e113e24188a4888f104421f444580ba03641d3444180be101e253891e87f709742738a4e87ef064c1f6c4a902090f3627786e686d3007c1b443b386de0fb21d4c0550165033622f80cc872b08440fd4369875a3e8217cce750da61df41dc809b0e2d0bd6772836907e100c617c80311a3a0bd469383a9094e002420484a509de11b43cf83948753129c1dc877b072b343416882068627129c40d403180623432184c42b028500c601882f58b6e33f2018c2f91a3a34840188d2705a207d412d83950272002406b8a110b66348c77f8be9046239944e2830911b50a4e18c86e68063349c1ca85b30e8a1d5c70e83190e8e1dec0048a110eea00c42048d3b12fa3512018c7450eae387418982d105361d843a387190ef605ec3e184af0eea135c17a86530ca217cc614862901c200c41494395872a348406c8cd4872b33546938d0d01aa0be43db85b70b660e546978cff188a325c16885a90c6a39c46988719145e040c175862e872b16dc67e80d505f21edc00482d1123e38d43ad838783ea184470e42ed85da0f1c20483110f4d0be617c85b51a42002400685af08ea11cc2528ee507e20f1421183d706d310040a142f986d2281c6868c430b6a0f7c17c8d2709560b4c3c18d2512a234a451787e105d60e1638c83818c5e040a1b4c3df00120da469282f90b6a254469484ff06da10242138be91a4e343418c867304b609740e48cfc86db16d413e436b8e0e349a1b4c3690d2a34321b4cef30c4604e423280091a1a15746948d271e0e325425a8c430586125c1d489af173d0d9e1858e5486cb0b3c1698d0886c30054484430b86163b021aeccbd01aa33da1adc0190dc10d3625582d302090d0e12d81c8868332cc4008d9685f3002417c4339915228aa197c4fd1455056e167815a86130024063876706e202aa17ccd23072a347a177c8bb0e1a3e2a057c009005a2b5405742ed8f7e1fa457783c6858b224411742918a0a050a145c04d0462173c19d428581ae19aa140cf97000d01fe140807e850713a445a40e590d6039203dc0d500f50a0607a8ce284f7155c49f425984b2205a0e2c0d7038909e62db8ed884e716cc34e4053875a014a12bc56b06d508d630f844e843700847cd420d81aa168a0f7c00d0b5d078e2d98f4c83c3008410d41c180420832090c5bb024106fe271885a837b15243f641bb8b6e395a0d7c5bb04e5068630d869a833b186c704418d84be27da0bfc5b7042e197c2e94161804213220adc2d31aad055600482710165048e26f8142824300245ca826b092a07ec46082c50461042600284f481fb0a2c4fe827681f714ec11a83cc80671a6401940f9803a271206fc5750aee1812067cc5d090635b2061c5fd0d8503065cc82cf175502fe1688ca881631d040588d5f09523592058c4ab095e356a04cc2d105ae1d2204bcccd05a232ba03fcc8b05a2323a033c481000d011e2d88dce806f007463840358b6236b2019c37d06de1a12003c0070c361a6431d85bf0add001e2df8f01000e0d3430d86990c760c2431186630bc6197408480b9024200d42d785ef1c4e16dc2e1836702fe1a24342814d0b26149c32c814300fe0d6422080330cae1314232892501ea0fdc0b080cf037a019c06f804701f6025c07e835d070a0bb440280371091025e0ad88d512e206bc48a40678a7e019c0ad809909121e8c3d4831b047206045198a9d0246025c45040998b0613445108ab501822a0a033c53f037a03f41a1835d05da06343fe858309a20c6c4418a0b1d6a29f2019c61b0d323c0431d83090b7e16bc2db8e2706ce178c084865d02fe05340a1868908821a1432c8359000e) (ReplayFast.packedGroup 6 0x22cc5db87b716f122ce00b801d03a211b424e863716a122b65b487b71749229e4538046915314b4507813a83a31e843ad87991bbe116c0e88902914f35a46cb801b11422eb2451c5b11ae1227e02380170036011444f48a185a22a8244fcd8f175e2dc43dbc0510f6d22761ed85b50f61226e2f78c66912b26743c28ddf03aa251a438cc1f1c3a0b4440f80998622220c60e4047808e026460546b78822378c35b83c91cc502664388045008e366c04c874d81220f2435984110cce186c35bc5b307623e8c0f18615061a1984491874d1df5199e7138fa303c6002c1c9830d1c8e04ec29686b705ed02663598ddf0e021b843ab84c7082204e433184cf013209746c382d1103e375430d8666899f131c04884cd0d661c0436987cb0f1a10446eb825d0e92394c05185fb089213cc2674667813209746c382d11c3a207c18882811ba9026624e83b103ea028c16388950131191612e84111bc6377c37786451396381a1eccdc505a23bfc40f8dc1070e370c0058aaa808f21c4023804507b213f43a08907090216c40038c2287b3306c25388a50902001c60c84511795011e0228871111e224c37287591136199c44e80470fc21d1c1ec489d9b0a360c2288c5e91371acc38086d30efa105c12e89691e061be425f80a319922266163893a912b064408d48938272186c140800706221b4c3d0848112ee1b943ac8d85053a0aac63e488f89fa2872446c01f066a18dc2ce8575019610ea445c3ab1c951ede1d587b6870f0b441c348898b62360a333cd811b96199c6e448838c360a02438c8711b2221d6313885a90e30114438887511031b4c2da8aa890ff001c240890690eb1b943ac81391ad621d443ec5b11b3d21d630d8281062238746d048719b1e241c240800710890bce7d1828f03c5080e4128d8080cf0b4477f845b1c3a240c329820305e50116022806710e221d243cc7610bf921d645f804490e70b3c74243bf8aea0efc21e48718c3e00c22acc4170df101160228d2100cf21c42ac804500ce21c45708cf090e3178403388711736006c4248cf690e3019c672408381d6020c0a740458cfa0112435c15f01411fae676815119e501162f0886b008a33523e3c66505561faa022c5e1008a21ac4388ce4808b01144358f7f19d91bb616784a90dd901162f087c7008a21ac438c4d519ed1f1e43885e18a462934195893f056a17843e3837d0d0d1106369844119d521c6672886b8cfa21aa436ce4702760cec4fb486b80ce271443544d580be199426a486b80ce21ac4248d2690d7019c68646658f3e1dec253866490d312040038690806300c40f740678cfa019a2c5c2d7095e162a285c50b1bb1218e30b843c90bf300c4b48d8c90bb0eb445b876290af2aac42c47a58da6101a35dc6d3080e35ca2e1c4091c490226155863880cf019c5d28a1310922eda033c01b03da017c044813900ce215c4248da918e2147430f88bf055605cc06b81ef0d761e940c482c30b8626b242dc5b11b4d215e6b6851d117e1efc51684090e0635ca033c01b0dc21c34369805f080e35cc42b82ab0b62380c0338db290b316c46d9485780361b4c02f884f880e31c235cce29181914be257852e8a172aac6eb43d985a21ae2044c67d109e3dfc022c045109e04940444045909e011429383ad0b6a39ac25a83d917ee39945ec43d9896a05441ec86e50eb236b46b7866919710f6625a882516b639945b44045909e3dfc4278125008a02261fe850a808b213c02f859f01120f640a883ad0b6a39ac31b84e1008a012c008820110a62bdc3728d6f09aa36ba429c5b1181d213e33e884f00362eb2428c5b31b79213e3728d6909aa365a426c01d18cd0496211812490971c5443b48498dca13523d2c4a50b66067223bc7a508ed211e06b88be908b16c46ca484385a23c0a412c20510f63cba40dc01b1761205e02b82710459204e00d8734901f09742d248098ef629ea2e2c01d0b891fb613a87ed0b6e3382402c4151007097437a47ed8fda33523fec5e105891fb667b8ce505a2265c2388c3a8fd320743ac47d585aa07d233ac675172908461338210836313ec0d847d387661b2630a85e482a7054c51542758d921c5c67787d319ee1f5467c84470e3e10fc5f1827519e51f5638b86c90fa6335467b84a719de16c467a8007090211a43cc8de3098a3d1c5f1422b84b208ac7b64275881209d44fd47d399aa33b436484650e2e33bc3e98cdf19ee1f4c3ea45898e6a16240ab47d599f211345f1868f19e6169412d81bb128a149c76e47d383721a6a3e7c2c71e1d1eee37c88cb0e69181e0e387ba84d3117c30341c784d2015c7558e59038d1f0e02887b7803e003a3d4c409079217f23d1c2191ed11e5e16987f28cff0fd446c422b8c2a084c135867f071a2304115824902751a3e3478b948ecf050c1e983c28ecb0aac14d47498da627223a0c4a702ad1ce600e84708e3f103c21f471d9f4623240f1459b85d6166a34ac69508b51c5e66a8ce119ee33941688aa11736006c49e86d983a61fca364ccf119aa0ebc2d887f119e901a631b849d00d110ce2198f728d77035c17146b983ea07cc327c25b04020bdc0d386a70caa193a357c4b907f11a7638f87428b3724842cd43c387860f1234dc5b119e91a561008fa28cff185433f867b1c260bda349c24b10b21f32347c26b0ceb))))) (q (q (q (ReplayFast.packedGroup 6 0x3682033c2cf00cd05be0228c69010a011402387ed0dca1acc3a387590e0205bc633841100b60cac49f825b014606441a9854a82df0eac02d85c70b620e1c64440858302011402387ed038a02141d8861500b60cac49f82b5129a3ca412d826f05e60f2414c82870fb208e430a841113061adc0c8878502de13bc33b8df907c5021602280470fda071430a805b065624fc15a8f2904de0bcc6b486b507a60f5c0a1850f0d3e05b404285e28533001c34c83bd0bc50a1e49f860308aa10dc2c6851b0afa393a11cc5b11801053602d832b127e3ddc15a40338d32186c195893f029a1a1401986c284073b8c0d6897e838b07b402d832b127e0ad44a68f29050e09dc1bd854a8067186c0194181808a35aa033c4a905f1018e3a2875703b60a6a023c04700ce11947148203038a018c00e897318da2f1c1fd864480c70714101804700ce38a406b8465008a08e40c088ed08ca035c714818100021c2c37287590da61df42078ddd0e6a1274277806309022f64167877517a60aac4b2829883031b943ac80090cc6060412b852f13b60b3c12d8c8705563d1414c425797a20aac31c8cce84730ec471480d708ca3a7c11c8bd70e06217a11cc239122614bc42f423992d228b20e2c203008e019c71480d7008a071400e8973185a31b41fd8bc6838b035c0e282390c3e095c574832f0bde305a197c1d30c71095e2f78bda847315745fc41c59c52035c30f8663038a060411c88ff10e6321a11cc5ef1985060636e8e430da61e3437287c90e8e097420a8af71dfe1edc05185f90bf6095c2258811047206020e2ce2901ae187c00281c50aba35e20e2c6dd1c86097420a882515ee252c0508201038a32ac05a859c8407011c0338e2901ae0114101832f003a2f2c6188c79115a317a197c045008e019c10180d70d7238a406b8465001a235c51189691b01080e197889f04050cbe2ae8c14840738a406b861f08ca1b9436e87471c86080c46a832f0aba36e2197c825149e3304460847d0c6d080e6bb820314461e046c04067808e0114033832f07b213dc605801d0bfa07445e945fd980613f42538e251bce1b3c20487991bc60bac1db83c90bfa2f3a27bc3d9065e04e4372875909ee21c45fe44f78da61e3400684fd0e82133c6108aab0da9133e2078f2487b33024197c139065e00741ec84cf09ee3cac006864517a22aac45946458c8a3a3227bc4cf0822007450c81931196362a267c411003a003427e88951c4a321c55585b119110f6644f832f865e223c3a68d6d0cc6369432284ce865f1b943ac8747065e0f646bf432f8dca1d643a380091ad60e1c2d888931b9d019e0228067065e19a400b84f7180d19a63698c070b6a2aa460544f7981622745a7432f808e011403380090cd2081400b882510f61d1c27b85b5065e116c484802d08123ae46d4432f8da61e840068d6d1ade2aac6b8832f18b913de00b84f68cd3011c0228067001a232400e8915124e24b45b98a010c6e064c1fd82cf093a36940828aab1d1e369c3a98668925b2274482492796d2248644e8d6c922b2134464c00d00121b4c3c684f70b6a232448486370b6239ac5bb49098dca1d643a3849d160a23c61c38da891932da46b689a1066913de00684f68f6f10541f244f78da61e346c8899d0b62364c5558d9480cf3024033820510f61d1c6b5845b1b41019e331889f0dca1f843ac87471b362dc46c78b2f1ad618dc24e815709ee019c6d04781866a064c12e8aa48d732f2c5ee887317f502265e38bf701123042023c7b70f02011c35c88c891db30845e7808917fd1ae645b86b911c3103c3dd48c98f0201145e58bfb0556007431c8c1a8f6f1e04023855d180d1e063db8781120907165ac81c516d523065be81c516b901be037847a8f6f1e0402380450f6e23044648e2911c1230602387b71192011c3c08e291181080e1018b6c91830114101804516d91ede3c080470f6e157471488c10d66377c77f88ec91c323545c1882511c123563598ddf1dfe2382460cb7f104a36f2428c5b119751e5671a875b070d1b663598ddf05a21b6422d47818f2a007400d8851008d191620882d104ba37fc3c0864502821e147294851875e1f0c5c843fb882a0fea3cac7951182011c022885090e70aac5c548519192235437087570c3e0ebc47888ff121221cc334849d0c6e21447358dbe92130ebc7138cce91ff187c2f788ec91e31acc6ef8eff149e17bc66248d58c3e07143598ddf11aa23b442887de91db0b443f982ab1c5231da46aceff1b2d1e564608047008a227c46a83af0f2a235e370875711ae25a4297866911c22aac6e7479591aa1e5471488e19b96022463c47958d661c0420b879491ab187c46a88e10bde3302470c6b31bbe293c439849d0c6e38a46dc48d79862022466448d58dc21c341d780f5038a31d43e182ab1776380c240847b0c7211f2460c047008a1edc4b788c918be007446a801d1c521acc38083b11d4636043cac25d0f2a230246accad12d238a46c048cb895e0b5c5c748c988221eea460c4170df23c0c24e82c702351ede023855d1ad1074625381d10d9d011e3db8047116f00745e348b5832625e2459c5b11901229e00d88a117611ede02389a3008e011445387b6915b105c1fd48a7803a227c20884fd1c4a31c244fc01d18d11ede023889f114e13f400b801b115a) (q (ReplayFast.packedGroup 6 0x3cea134c5b501b2069430e8155126208e62598326827b0c643b7872c810316d41ef813d0972035c0168ee9047204f425c85b5005a102404083df04d21fb47618d5884d312e406b84b50b6a00b418b854707f2142417441a5830e33f209ec08119fa352c6ab8ca105a61fcc1558c52810316d41ef80810fda04f425c83c5034a081e2da826b0d622e542e68268834b12e4016840907f2035c1ef8f951c5a0b1c0d28ec31a5106960e8872d0f121d5c40a88a2827b0f0c0d2813d17ce2f545f98bf117de0c642808572827b0f0c0d2813d1a51069610381a50c3a0f546028c2717c23094169841e87ab14045fb8c0d182215bc5ec43c38b6a09ac5ca845f05ed081e0d2861d040d0ea62da87a2840f04f40e8c5b11b6906962da8910827b14040d28319027a3b7465c41a59dba35ba0b3c319027902062da83df075e016c04085af01c71d3c2da80e281030ebc06c805b001e1f9c2da84b9005a3ba445e843b112e161c0d28167010217c2071c61d040e115c3d183af01b2003c07184b703a1038e0a180e300490dee25c837b00590e0606b837b9dd208e2197c257062e14242a382e99f1217c212bc4b90b6a3ba408080d70473225c2b5843a840f1984469821711e9055606c815483a314542b541878b6235520aac5091f31038e02780d90b1a061c284886481c3038c174846901c21b02076c7791bc638dc1c040c181b21cc204fc3d50781018e2408ed480ab092c045404780aa03040768239003a011c031809f003a05544538da882ab38a46368c711012237a04fc01d003627044508e8c80c731ac30f889a808f08e400e80ed018201540238063013e0b3c2548a7b0ef61c644748ddd020a10240c8815518d9027e03180ed0472007400d80550182011412b801d03a231c2031c0ed0472030402a8047008a081c167809f0fda24fc12d806303e9027e27e8009013e29ec2da87b4840f08e400e801b01820154022820704af1fb44a689a6840f005c00e82068473015407680c1008a0cbc11c837b04ae1fb44e180d901aa24fc155809704b61f521bdc055172603b212bc0090b621acc37280011bbe1d6438583871d1a0aac4ec837b0752035c714825687530034285437b8da61f2c3be840f0e92377439a86f70892156c27984cd09621b3436385f4865f08e40768055001a03040238045065e1fb4195893f067e096c2d8837b081e0ea46d6437b8dda05dc1ae432f89fa1d0442b837a847303b411c8054840f2d4444e8c66836b31ac15586391b5103b602a82071c5203040da80ed008e25cc3598ddf1d1e1b4c3be8a2d065e363425782d70eea21dc08284090f650cbe369877d11be35ca103c0ed1ad906d60768d690aba35b2076c0ed1145027e04f8d9681db015400685c7155603040228d6901da060601987ec81db003455584fd030200743a080ec830313f46328c63081e389204fc4ab0d9e1eb43cc84091d1e377c04f40ed8da61e340068aab099e3632060c0451b42060402a82d1040e0114634881d15422eba042c2d10181015602a8085008e0ea449f825b0b6206d45bb405581da0214023832b0e6224fc022805507520cbc42d8047127e096c195833f108a16c46d6840f129a3ca43768ebb19750cbe1d4887c81db0214076893f04b606d45b440ed9146011c042893f04b61cc46b6800709020cbc65480ed1ae50cbe398893f0656201c197850f03090ea6195833f00650cbe0d1820d06a6049c19d405580aa0cd44c680a906a616fa193c5b5096e1d9a143c1d303e50a062a6849282c7096c0c883a8810b058c482804702c6006c00e808513460ebc3b18b9082c7011402381630502015c30f83af038a238437287470eb2389c6b783871b5d07166b581c518d10a06042804700ae0a1c6b6416382c615740b183ab010a171c42d416382c62dbc6b482050dca1d1c22d8d9682c7021402382811c760cd41ed863710ea10842da861f0786058c283854f035b1a0c0d68688850301143f68085008e36441d78763175a35a46338173108a0aac6cb82d105361d643878eb1000d021602287ed064e0cbc0428047050216c44b5432f864e011444f4327808a1fb419784fd064e241c3a08481000e21621bdc6d30f1a133c4838481000e00d2193c32f010a01143f68047050216c44408d94850313f430d8465000e0a04193848106223862197c085008a119437285b10eb2367c30d832f053a0c44140432f855631a2193c61b00ae1a64140863d064e197c436428b894e1baa042c96f008a1fb40c084fd0516021414cc7411ae50a2e1d585c7114502162d8887f1af5019e2e788c70515011e03388b700ce011402387ed010a03545fb8bc710e62f62033c067008a011c4a687ec82df12a42634067808a011c3f6808501b2019c0b7881b00ce036400482878dca1d1c3ac88f082df1fb406c8d6c80cf03540b78a150dca1d643a3800904720e1c033835c8473003400486e50b621d1c3ac8387050e365a0b7cca918ba007449f825b109635ca051c01d00362e12042c085003a006c02280470fda25345c840899cd61b52042c089008a011c3f6894d010a05bc1558639176e011402387ed02de021415582390dca1acc38087590c720a7418882991b2e104402d893f04b6028c40982f383223c5a14cc2ab0c720eac2d882878b8e36ca11cc08502de01140e2c2ab0c72) (ReplayFast.packedGroup 6 0xcdc648437b866200140408c990b6a0dea198c005000612dc1d38507066234a2283c4b71a4e33f40028003074e34a435480110b7a089c13e825b08123c2c2fd44b78102347a071c13301c612dc28783378b6a0cba071c0e304ba04cc0088c2881c7038c2d886251aa9038e099833701c613de2de850f065f001400184b91dd2219c0808423050a147c1978290866f038c0408d4f010216f419b40e3826602040718d4f1aae00441d584f700d616c46708d550a861fc227bc00500060e9c28344b190ca15542898143096611e2071c13309ee00442de80f5000612c40718e0c8a0f16c43128db489ef16f404083ab0fe221f2099c13308af189420f41338a0e04cc2ae84f71a46142c22b8d288a1f1894210406b863201aa22bc46519fa097426480d901ae284466a84571e210cc612e8a4f059e1d0c6ff873b0632349c66a83310de913de28381330aba13dc26480d701b236c46a98c6d19e632e400e8f1089ef142c27b80d701b2141c2ae84650a1e145412e8457152628042758c8c88af265c39184568a2b338445884eb18a5143e06b8d59197e31cc12e801d1851142e31283f88a13127423c4507826613dc00483eb08461d3c2b244f7899204ca279c01d09d70aac36844b18b7a3834113827d0c3a096c20486c50d350eee4ba82268267157404081330776036406b87ed1ad632d46048d1f113e1acc3708ddf0eae12c418c8eeb053a0aac62a44b19ac6293c6e643bb826602041dd8491096234d46888beb1a02210c69b44b1810235ac25884b7810216d419b44b181020eec0998c09010212441d2cd9d1526353a099c0811a3e020409984911ad616f404083371b42041c6344337996a1abc43e413381020eec06b8cb507760e943f680811a3e020444f8133066e1024604865b0d8904ce2de813287770eac1dd4491975e006c68f40818aba0202246c2af1a0d0ab661f82ad18b111f66298019174500de01b8d2688df33f400d8ba288d3397c5b3445f920a236a1c0c44b1a51028e45b8be881030e0403c83ab0102004405180d7001e01444a0445b96ce004c5d1438188b60e0207cc9b301f22e4222dc0a3078712e431b43818756020400880a301ae003c0288526862f343400b8b6885c3208467e40a385c22f64051807905c214fc04040a385c202040518bf517d230441e18bf681470f7c0408011062e0b8405183a50fda0e045f38bf317e20c6428089190d5218d45f7438185c222dc04040a381462fa218bc2e101020c5c5a6801d16950c5e00b801517850b86040838105c20c5c03c8b59002a30aa18bc38100f20b841c0831708b632f41688f1888b70b841c083df0222328218bc2e101022e5c0098b5a85c30e0403c82e101022da400a8c5c85c30e0403c82e107023d944a0808085c30e0417083df02223562170c38100f20e041708b790102005463842e185a60c5c17083df02222d9a170c081002a116c1708c3a88b7020400983df02222e8a1c0c0810702115a16ac2d103aa076c16a845a88af325400e8c2c87870b3c0ea81db05aa38aa1c0c08112e60e041e180808897005c00e8b5487870f0c694801107be27141d287ed03260c6428083170dc60b4c20a8d4287870074639801107be28541d287ed03260c6428083170dc60b4c20a8dae870302041c08973059e00441ef83ab078634a418b87ed01b20f8e02d800e87870b3c5508a14862f064c18c831687030f0c4588080862f14044c8408181020c5c22583df04ae2f6218bc081089616e43ef888b0c3a0f8c5ec40818aba0f7c18b8257062e112c04086e50f9232e465e8805197d0c5e2dc83ab0fe20c5c2dc844b07c632a218bc0810702112c369878d0b72115c08084090e6a0f9427783f50be2094c18b854f1d11115e65e845585a2184a225c0810702112c6b98715048a21dc715825b04023a82225cb8b05420f640018eb2870315741c044499a322a4c6a1442f8756187472543818b6a0e041d587f0870316d41c043d5882a097434e8efe87030f541f1810107be12e41c043e3820212d406b84b90756185418b854711b23e242f1835510aa17c21eac421083e0f8c04083f9059e0f5478186d91dd607b46a2831907b2016c38b43e387c610864288c9487c70f8c20fc8a31a190fee16b88770c9e38aa1fcc85317d10f8e04086e50e8e0b3c57481f50402096c7d181a705ee27ec1eb8661085e0e4435f43d59e060f521ecceeb0c2230a21eacd8d1bb6107c6a143c58b2e163c2598516865f13ac08a41d183a234a2170c0230749041e155879681030f7c0408107022301e41078ed302ce16d40fd874f0221041e6a5808100f216d41ef8107041e1d3c76981fb02ce044645e81010d5e01dc33081110bfe174a0b3ced30b6a083c0fd837505c20bf412281e4820f157408386d30f1a16d41ef8ca10202059c2048ce10e5a35620b3c5b502021abc25a80d709720cba083c081020e35645fa816719c1041e2da86e10eae0f1203cc1070756008403c800e878b091402d8ee1045e0c44486829d1ace0abc62d40818aba020207dc44901f508ae2db822a873f0f4c2ab4285850a1232193c05710d90a0e2c7828285d315b41cf42698a8a11ba11cc3af0b0504ce1d78e40808f072c02340fb89a203ea091c123026506966ac808107be09a43f681a50c3a0c6428085b50e6a102401682390922))) (q (q (ReplayFast.packedGroup 6 0x12a407643c1882e200a1ddc417097d06f60de87cc874f006422843a58a5a11ca0dec4050ee2092c0de85e8873f13fc373439d89fe1d021cac05906120ff41f7438789f63b42178c5a919610b86169865880830b84023833107be010417883871b6e13ec1c4c5b51da10e1e1bd82e085e3005c1bd8b7885c3080c1ef804105c216d4198806b05e2125476842f1840608ae2da82f0840f1e8473342038406005c2da833107be16c411583870fce081c3d887ec870f0cc410180170b6a16c4115838700b60e242268f29031a304c6068c110392099c09d8217117a07f43e78bd88713016c37285890f9213ec6d88db5082a3ca40c681c904b6099c2fc813b0c1e05fa1c3c33107be3c8c3f6422b87be3d1c3138c0f0b121b743248e430456253449f8dad176a096c20a87ae840716d419883df00822de41018b750fce1fb42d887b111162ddc30d8206840716d419883df00820eac2d88b771cd62dec27d844d169e080c2d287ed04b6016c0e4437b85aa1b6219bc06b1b510cc60358d2106620cdc00b806b036a3542198c1ed07be0cc219bc3df008201ac5b9433184360cdc0358b731aa234842de833100d61f9c6d2841500b60d0c2de806b075616c443d8da70f9239ac6d486f51b550cde3f6821b00d62dcc6a88d210b7a0cc403580170b7a0eac2d886d31b4e1e347358e491ca61a3c6d243318c0e302a10dc0a7043635aa053c079014d0c0627d8d74814f086c05383010c6e0cd424e84091a1a011c3ff8d74860301ac6b640a78436029c6a5421b80f2078e0208d1f008236840208c690556086c0238da305a2240c3a9863707b60bac24e880d0ca2367432a81e2843701041804101865e34fa034c62707f1010603c81010436010407c8331066e01a4694433781f20cc431b8335093a10243ff86d91b6d0cc607c806b036a3482020c3ab0082128403585b50c6e0f6c19a86410aea167c26f84e10ba2136430a843a865f1b943a38759070d040610d80790c6e12742da806b03da040402383ab1a4e0b447358d250f06310a020c04100f21fb210dc5b5014e086a178c3ab0261086e10d807919f9086e0358d51075618dc19a849d081204c43ff8d58826339ac0c3411189f61622020c1111ad6044417880411b420cbc16880471b4625842e4404185e2044410d8041022221f2020cd4f0b7a04e403583ab1cd6337c6d183191b46353c6d083311b3a0104098433192c21c1a197c0791a3d086e6a7821b1a3d0c066a780a7814e04c2178c11100d6366a173c13b04ce3aaa088c11100d62482088c89d00f2044471d82e6814f18dc1ed8335014e3d6a173c11100d6369422681011b560cd4204878b1b510ab61888ddf0c8e2a52031c00700c6220a088c0790221025e63f8097194904c6035863707b60cd431a8f611eb608640dd810b111a17b2088c131055a22740358dab1a4235b46a88da905aa0442156c131113a01ac6058d6d00d636ac6d482030c6a3692101c4150f1504c619a81310c6e12ec1ed84b50756080c555871c840710ec2da83ab1cd60e7a0d7c26b035e0e54190862e826301ac31b83350b6a0f6c320859f0aea10ec26f81e28203354403bc0471a4101ae101855d00d604c42da84b502021e4c03b425380ae083438283011f3e0b7a101c3c30261069600c8c5c82cf05cc015414385ae15a2053c2190376119c053413182ce35cc03581a5089a0b8c0b384331a9616d43ef814300f20f1409885b50fbe32a4035843305ae31745b4856104a506960b38d0d02ce1894451416782ce06941018cbd059e184a101c6250842059c0d2806b00ae00dc1ec41bf859e2a8a0d2c16700d611346ab416782ce11540d2416782ce01ac2268ca0834b143c0b3c2d302ce184c169806b00ae2a8407c83d882cf0b4c0358433078a16d40d28079089a1f7c09882e30286059c629825316cd069603584330b6a0eac3ef8143089a1fc417182d3040622c411a82c3034a06fc548428593f6221c3ec4253823e24e211ac2ad05561232101cf7f00d506fe6b086a91ac5059e6a986a91ab1050e79085910059045630f890f0a42249424d869f0359041e27782031189029e053804a81031aa4178406b81020eac02f806b0972035c0b3811480d702040df815100d6041c142808100be01ac28f895f0a8603641f98ee5084621942aa824502863ca44ae84b304a608d208ac00f0fde0cbc08a85a90aa61592142c24504af017c3e2895d06de160444841bf810201ac23088be82cf147c02e8284820f059c03540818102041c6044133921e1484101411186323c72083c10700d60ffc30a82451d360b9c1c44107820e020412b8cb4820f041c035811100f202046b582cf1e3225041d2410780d604440408d4e814b1b943a38759070e000c05240e3803a041a035c06b02a2020468f808100d60544217887c80d701ac22b409f8b7a00441dd827c80d7038c09980050006004404081bf1a6a350c0358c9d065e16a42a1809f0a4901ae0408d35074e351407a806b19b6147c4af8543066209f204fc5110a0a001425c81150aa60a441ce80250836027a198cee5084612c20dfc0e30b6218946d640e38a1604cc002800301c60cc41bd83a7096e34a40df8337193d06fe12e800500060b4477f87430e8a1cec3b086f5101a102424e83c1005a16a429283ef08f614440df44b789ee) (ReplayFast.packedGroup 6 0x15c09c894d004a1c94503836518862d844008d2688373dfc68f436b863a011468140a9815207e2178c05503510bb602d806b0a0d03ae02a80eb035301ac68e40eb9a1a0bc40d48d2901d62fa418c8cfd04ba1d7c6ff40eb85e234a41f180eb043616f4113827d04b61024690831909fe19cc69341a987c60bb4075cd0d01d60f8c0d4836b0fda0c7420d845f17d2267c0748c46883710bc5f9899f1a710dae69083e31a520bc422f836b01d230fc4248c4c86d7117c18c84ff00be089c1f5825b081219cc62680e9863213fc36986e50dc21e843ac872901d21e42178c1a919a903ae6868d2907c606a41748cd70fda0c6418e845f06d6113407586e1120e3b4424082f10d210dae18e8c43073e2e7a174c4270b420ba47c7431d866234ca0a3ce1b1ca21cba074c14701d210720d4c1a907c60bb410d847505e6086c75385b5066a0f6c31b85ef0846106c289846309be18842e885d7044a0b7415e85dd0c850bb67bf821a8353117c1f184490352346c2598d1309f6113467d8157093a34641298f1f192506a61f1844900b604e4198850d063a143c27d8b611dba0bb422483e30272016c286831d0a1e0dac3e68311128a096c125833109ee37f40d4436b8f9a0c4419884fb096a01ec24e836a8a1f342c55082d11a910c7609c805b0a1a0cc4088844d17e6105437286d30f921f744a2824b07ea0c72286c331004a34a427d83310e4a281c7bc8d2689ef30fc64882e11a11112622f83e30892347a075c0eb1a01112628784f719f63dfc5f3825d0a1a3dfc5f380250a2a324c425844889ef143c7bf84f70a1b14342cb80fc89ef143c7bf80250a2a145c27b8bed1a062a4c64d451796be2d345498b5689ef143c7bf80250a2a13dc694451581aa1322287c05b089a089c1f5825b01a210241a6850b8a1a165c7bd434d97d20d345b044f789ee34245f88449193d13de27b850b05c20d947818c3e8a17212464844f797860b845ea44b784b6102421d44b39a26346c7528be688eb0cd41d4828308c50f8e02a8d1c878337c4017405580aa348a018c47500610c7612d8f0485db2f9455082d117e1071e1d785b70fe20fe20d4cc9f037e34220aec1a9065903ae55082d11a6d01560a0846501d600440e380c11a1a33540ae8d1f081e0bb40048a1101f2117c02a8be9116a349a02ac5cf018e0152176c14101d60ebc07c87c308bd071e07581411a1a34a40e38d1f081e0bb406c8c4301ce1fb2176c1c71a3e00441d7840f1a523434693878b07c633520e3cd0d1a5211940e380d91422265c18c83c11a4d071e00884c881d705040758d0d02ba347c20784b708ca28443dd415d81823354232851d117e01143df80d7142233f42048d2705da22d45f440eb838e103c6868d291a4e12cc3c58cd501d62fa40bc84f719f903ae686840f1a4e1e2c66a814103460ebc07580d70df21cd424e84ef029e057423c83490aa2286c2bb42b3898e0acc39a41c79a3e071c6868d291a4e2fa420b817909660c7467e41c7828234346948d27038e12cc64a840907820fcc18c8cd4838f212467e85b7038d141e06c851f07e63b9421e85750ad50c7636987cb063a1bd227bc05b09773ca41cd44959e161bd2233c03307f10c7612d81fa81fb1dc41258405128a03f404641fb917a16dc02f8eab063a07ea228c64d1bb908f611e822c878b0b443ca87e30789050669181411a190f1e25782d70c9a1dd20a0c1411a42119c69483c71a3e103c22884a90f5a335424a82d31a4d11462078d21140e11443d643c788ce34a4690804508a2349c67e83c701ea0b4c176849517d212ec66a43c7808a33f400483c71929119e69084671a3e1c7c69344679a4200242338d2708af12a422b4467940e13fc18c8f3d1a4d0f1e723839b831a0e3e45e85b705cd004e0098734869b10ec5cf42f380be0e3c1cd82771cb105061e3834d08ce0bcc6938d1f081e0502179cd3f1a660b4c257840f11be1da43d387770ef20c443c387570ec20a6c32986290d4e34f430d88290d1505066f789790f4e050418887ed00b637bc179897888cf13dc254846705a634a454f8d1e89ef350469f8d33081e0d8a233cd491e7e34da1a6c3c701ea017c23380450bc213dc254891f0e36349c67e8cd5069a0bb450444f781ea34fc6818cd905da2fb425dc4171169119e02f83c71a4211446938d2908af28bc33287e0879f16dc30343c7879e34842288d2708ae347c207873319aa016c195893f04b6255467e83c717d21ee4263860509de0044353868b0b5a003a22bc4c90022115c2ac8be888af01147a38cfc8857103c75c43cf9a4211446938c951a521c7c68f84d519fa0f3c77e8cd4879f349c690871f1a3e017c1d886650fc20f14163842b17d2105c1e7845688571f042158466897313fc18c8f3c892b310c07688e91bba10244b38d1e878312bc0404115826604520bcceff02f20f02041c083092912de3818d26896732546868d2906c6349a258c6e50eb2243416984af06223dc473a44a18a86244224dc52b08fd125602c851f034607e44af4083875e147c041895e891b011468f447390d20652233c1a311f21c1222bc4510e42349a228cd21094e349a0a1c4af028510ee0098712885f10bc5b243cf84b60f3a217c015189d0e7e18c839e87df105c38443d9863213fc70d43c5894e20321e1c2cf115e)) (q (ReplayFast.packedGroup 6 0x23c0158137187a1fb41558062826f187c0f784b2811f16dc015808f013b1f7c635408f8056027435987010dca1d64369878d055616c43ef87f3053a0b1c18881ff04b6220c6e1808f1ba902761d6806305561f7c735835e80c716c41d687df1cd61fcc66582d31bb100ae00b802b00c61fb42db83ad0b6239ac67a40638b6e018c18886e50eb21cfc369877d013a223c0748c79077631f2074c41b0eca08cc163822f0012012a04ec06306221b943ac873f0da6017c4ae85b1080e08cc20d8f5f1911018e37287590da61df414e829f1bee0aac16385b7009600347358c8507763222025c1ff0cd60c2c09b858f09c2233a015c465002e036c02583110056018c3f6402b911e0c4404e8cb50dc238dc2548fa907ee156409f8297170200ac63c409d88ca036c031c4c90f9a0092025c0170762018c02586e90fd9018e23280db00c63e9c3f64063802e012e447846507621b4c3728759053a0aac0258c310df6017c48f404b89523cdc2ac8c86802f005c68e801700d6012c68980631a36027468884fb04360daa04ec01700960544213404b802e012c028848706c1012e04e804b043502762de852701d20cc41c38063002e34a2039c4ef00021bf43598701016e10ec04e83e1032201cc0b8816881d3149c035801700c605240a8831d1a72311c07487e70fd905260168d3517de2d8c0a48ba0802f005c0f18d6882171ca43ab810a83c7005c0f18c06811713fc18c808a83c7078c00b850683c7005c0f18c66840709ac0dd41e3803a080c00b81e3042e363c11384fb1b21089e02d82591dba364a10bc01d09d61fb2109c61d09363e32101c5b7002e018c0f1820304323d6c0dd83750d1e097c35e8d971b261aa46cb8b3d18ce0aac0718a431966073c087824914f1080e00b8203108a11346c8420383c6005c031805f108a2dbc347887b1b2e364c3e487e10d520a0c65981fb0736096c12486a313ce17da0f1c01700c63662088c05f04b1043e3b682e6802f078c057810f03c6086c00b8d6b062e04420f1c10f0096005c18b81510b7a089c13e825b081235bc37287c903871bd46b941498b7a070a087c01700c635d200bc063002e043c0208c0882173844085410f82a230340358c0b182630442de827d0812089c12d821704262f8a085c31909fe1dac0a4829e802f042c0f185bd00d6018c178810f04f6005c10183870b7a36743f38b95052b09d4163831912f509ee0208b70821f042c03582f103c6018c087801704063a9403582f11b4201ac2de887b0fc21fe413d805b1e5206341c78cb5050712ac517427b99be3cd413a410f96e22dec27d89050b11042e035806302a2012c13d8da500d6012c21185bd1b56017c13e834308121b4c3e586f5066d012e035863704323d6c1ed8f61021e042c0258eaf06d20a5213dc06304f605442de8db116ea005c113827d04b60344204843b1766142c3f580e918d9052644c8148842f089c12f82670b7a09f40a8821684f709ec170837e842f118c79483d7050604ec10b85d685c316c42de827d044e0344170850b071a31bc7bd83a38d423c6a1c6c5bd04fa089c482840904b612540748cf685c324145a48b91004a03a42648b9b176e03541708b9686ff16f413e8409044e034412f825b07022ee42858cf90d8a32fc25a838f0746091c379895c84f716f413e8409044e096c00d843b16f612545bc4213863213fc33941c3844e12dc13e417f800e120430a821302fe3cb40e183f509de0f9a128c21906fe3d6a0e4c615071a05fc1288f48824b150441d41218ee2101433c85e2815f01ac178409f82a20d82031c0631ad202bc031c063013e04841b0409f80c6003404f8f5d1089027e00685bd008239ac43e81210012072413381250d86097c03584f701b606dc13d406380c6027c68e40d38dba390c76e841509de1e7204fc0d300d6027c18e81e308be0d843f387ed1a3e189c3488906813f00b42de805f0bc204940a882270992336c494826704be027c64e87d11c8e04ea034c02d1895018e031850d00d2132433e80248a1b018c313804110f9018e2d880631ebe3652031c507108a319c03187ed006724fc135803280c70aac6c78d91027213f40314507889a211227bce47071d12ce06088bf0fd911d60358d6888d7103c37a4449875e1124451444d875e112630e8e5a885f16ec3ef4427805a3452211c01d002e2d4a20dc2ab0f7a1d921f5c29b0ca20a8461a43d385a6246c46f43a9805a34ea1b5c3170b110d962b08d728407368c1018d7486c300b4691434f81aa1fb218ec31d1a2505060a08d2c869b35d46b9871f1ad50bc66cd83311ad9022e0dc898b1c35021e043834f01150afe257870310c239d2132c0c7003e010a0dcc2ab083905ee2578f4102f5043647d81f4805b17ac01640eb86221cba016c2f107c600b410d80eb008a33f410d8069875218dc7af82bf1eb500b6686802d07c603ac086833100d2105422f83df133e1fb449f825b129a0d32086c02d07c603ac08686271a3e1a441b5804516be30fc11a83610bc2334a086cd1f00be089c1f5825b081219f41a640d383720fe2016c3e301d600b4057c627083d00b61f180eb08360f7c226836b00ae0eac2da86270d220d943f684fd0f62099423583d307ea1e6c3c38f25081200b42d78693004a034c39280af021a02b21b2c44d06d6) (ReplayFast.packedGroup 6 0x1944ad87850792377c34a406392860152025ce2700a900ce00b8cfc805734a42238d1e80531a942c68599086e0a1200bc01700522fa200bc017005201541358675002e00a402a842f0052348400b80290056347c2088d27094e11ca015cd211ebe0eb402a802b04a2389c30a81210a4d00ae02a86e50da61f843be80f31a4d00a601480a3006500a602580330056005c01489ff142900a60318411076210e40144063892227fc1d884391b3a105c014c1db03b2075410c8f5b146a06ec0148a40809700cc00b83b10dd203e2019c0330096071a019c04b0056005c5fb80330266005c015804b17ee00cc6058c0d00c630240478c130e3e3042047c4670065018e0258c0d0096005c5fb808f182601746088f2908ae018a047c0a107f100ce6058be30066304c18c808f181a3d545ca408f89723042019cc0b006630342dd8111035e30244ee8bd88067023c0198c08811f103c3998c108067017c723803300c70e6c5ec404b809611240258d6d00c6012c00b814900ba1aea031c04b002e018c0af87ec81131aec6b64063809603dc00b404b8096018c11c82510055018e0258063002e00ac04486e50f9206ec502844d0b62096c6da8dad08d636ca044c44d10f9012e01582030b6e005c01580630112012c6348c6d18d6104439a842b09de13ec3f6817118e5012e00b802b00c60224155804b1e5224cc0fe821103fd012e1558063002e1fb437284eb0eb2026402540898b6e023c3f6805b1e520634087887d10b605bc210406380560224031823904a1022600b806305da02742d8844d03a20224637409d80be0ec430f851d14061efc772819d087a0efc23b4063802e017c37286d30e7e1d6404e85b700c502764278c6a8067017c777402b920a02745fb809d089200ac00b8169082202746b680330e6e35d2019cb690b76005c20883df083e001c34c8e6b039218542f18ba5080603342a680b701722062015c01702d20274015803301b2078c20f4033802e00ac04e816907be35bc6b6841f00660d320b4c169013a11220b4c09d005605a40bf8d6b01421a3a0bfc09d114505a604e802b002e35ac6b78d6d082e228c0508d751ae6129c390825b03f60fbc654413380b60962092c325091102760158017013a05a410b85b7024a3b846054125824a304c27d81b1181a185460885c30c1104962db8ae307be188c1d8866302661a640038e6b181612040bf86b30dba229421c8c0d1bc61e1c24f84a3081e0ed4092891c84bf0bac3d44133847204ca10bc169013a00ac10b8c09044f1874250421782d200ac00b8c09181601742f08f2918260e6c6088bd90d1e115c60641ef88220aca0f1c4110c3a0aca0b4c09d089a05a2050c61b0a46259c050819c83bb129c2ac416982d200ac02d809d002e00cc7948da907361a3c65b8da5095e15620b4c017013a00ac0b484110e121cd427784fb02e2016c25d8cbe82e30cac771416980560274019868f002e00ac04e803300b605a46d18d9d1e520e6c20b8cb506c636820b4c05b1e520e6c145892a81e7129c25f87a911e50276429802b03ba005c04e85b101e6104402d8f29073632243818c3681e7104406c82ab0dca1b8439a84c70eb21c34277849d053a11e4188848101e605c402d816c813b005c01581dd013a16c4502805b1e52373c1cd868f198e05a438141dd90a6005c369877d03ba16c442d84c51b65077604e887c832f104439b407384b601ca0b4c4170822372204ec02b002e02742d8851f01b201746d98f2909620e6c65d409d8b62005c015885b00ba3ca4369839b144a32ea015c02b062e02720afcd6b111e35b209bc5e711b2218a04ec02b013a04dc0af844d19cd057e015809d002e11043f641378056161404ec02b17ee00ac00b8137029235ac369878d013a28146ba41498da61df46b58d6d027f13146b941378056112400b802b01ef35cc6b680e980be1e92050c3ad0b7616ba04ccecd1105023e43e888f10b500ae482808f178e00ac04c85bb04b22e5402f82948133023c61d85b700560c643728759053e0b1c04781ff04b6026204ec4110e59026600b86e50eb2107415382a30d661c0436987cb18da105c2fc85fb01421aac0af408f8056022637284eb0e7e1d642db806304e900ae015844b005631cc0448b95058e11c2044c02b182600ac00b85b700971acc38086e50eb21cfc155804b00c609d42d887f3053a0b1c0ff825b011210444668a1c8113371c7708dd080c70aac3f9829d058e0c440fe895d040208cc0ee404b8d66378c37287590e7e0aac20d829d04660c444ae87ed111e37341dd8dd280572414015804b0b7609645ca800b058e1fcc73582b0809700ac00b8063179e012c5e685b70c3e280c0f788e11795012e00b802b00c62f3c5e0842b179616dc00b802b0095018e01580890b6e018c15586e10eae16c43ef80990539018e15583ad0b62018c4238e6b183902262db8465055600ac00b83b10dc200043f985b10eae1cf4163829d083607fc188823304ce03a41178e6d06ce002c73584c317be0b0c07b404b80be0eb43698407011100ae00b802b0b7609645ca800b00be0b1c37287ed0eb2207c238804b0fbe39ac640404b8eb2207c4478e6b18f500ae015804b0b6e0272025c08f0b6e0aac37287590e7e1fcc14e82c7062207f402582010012065c0ee408f8b6e)))) (q (q (ReplayFast.packedGroup 6 0x20c01081ed033a070c0448151048a1f144ae836f0b6a3dfc0b4827d031a0bcc13b82dd08c618641eb85d4838709144ae87c500be3d2c272828d057220e20d2c2630fa502260418021033a017c0448d68833b09144ae805f08c2187477088bf044e22441cb86a31f4a062a0ccc02118ba25044248c7082b336a467b839f1b6d050e0a18bb0811306940448020814b0cec05940218042029422a8c70814b3174010c02108aa0292010c0211b4102966b5802180420ec41ff81fb0b6a056405283ab010639ac30982d1070e36da052c159014a0cda0acc3ab010616d4735815882cb1f2c3fd85f70cde183c749415980d635b41c38d74828f0c640a34125804623ac126812503d60874273402187fe00846b484551b2d0086010821702ca05620b4c2b9042105666b580218042059400c861305a22eda09fc245000e05640ec4021834a00846b6813f1ade10ac0d88ce51e8635d209fc1a50da61df46b68245102e04fc5fb4021974a06940418169048a05646ba821900b623bc7948155045e08b4010818f064a096c0e183f51d360adc1b286bd0a05056623082451e9617cc0ac8f4e82d30264041414d8656201c0a640cf91d605c405c408387fe020a062c1e100421f144ae821f107207aa041ce991282020c0b28c5c81070ffc06781ed010602a60a882451efe1f144ae836f04ee0a2416040838106033c0f68111048a03143e2895d06de09dc0b480a9045235ea054c24512ba0c4402f87c508c2120c6b482af1c2a2eb427788f70f7e08dc0548cec82d3033c02f88e700220674067805f11ce004404181fd02ca120c06782450f8a03140f6811112ba0dbc13b8169056a0c9c11081e5054223dc6724169819e09143e280c503da04444ae836f04ee096c02f88e7002205a4448839703ca08044d24169848a06642308f2902d208840f282a105fa0c1c3a88b69040632a20fecba5028713545db40838106050c5de8d89003205920a1c0cf048a118406287c512ba22fc12d836f02860c44196839703ca08040f887470e8a1d5c40e8ba91c3a2efa0a1c05f02860bb2041c0cf00be0914473801101062574188819b1ad9020e08880cf048a1f140f6895d06de031413b805f11ce00440cc8461117e020a0a1c51f12be02a41f9408392ba0c440cd895d0f8a0dbc35e805f1ad22e946ba8d7316d235bc1b281431952020c0c48ce5058a05cc1cb834b13c618b44da40c5875a389c30a80c48293006448b40cf87fe033c10b814902ca360a0a4c0cf042e05246b540cf819e07f40cecd7102cb09140ba82a103d607940018201098208b2067c165033a033c0a4c2af02e9033e0678d6d048a14c427d81488477008447342399ad2027c5b441fb9282086c0fd41499aea241c0a4421780322eba0b2c3ff02ca085c11c42298452184a11cc61305a236ca114c2d11b7d085e0b282af033a05d67c18311048a05d20cece99128105d60ce820104fd05961ff8d6b00d605d46b48461034a0594714821682cb09140d28d7502ca08666b783c119c905966ba8ce50cfe05920bac06b1ad2091402d822d04b6030479484610432070c1fa8e891d3635bc0ba86a50c1e103c2a785090e95070e6b78d75081e24743c286ef0385086612d82710cfe2fdc20883e50f0a16cc30a8922842f23846b7404d809a258a092c0230249084611081e4840f0eb471342038906195c3eb41a5834a2e920fecbb5003231ba0fdcbad0032319a070c2cf095203820ecc1d91e9d078e7338d6a83b3100c14041c98b6a12d42b38463080210920ddc05d037612920e3c10b0dc106ee28c8284835f016c114419d8d660ab47c1418d82a2095a036c32d00d902e602d852d017105fe1678e0082e3016c1208f2682df0b3c319416980ae0cec05cc231017208b20afc33d09a61a5a0a4c2b519c904ee7d1890b034d04ce6b581511add049612681e682431d1c46840cd859e0332088c23b043a0b02087c0570e4903ce4fd857b05ed033673884a9006502ee4ac8243043a10c205cc23b064a04ea05bc06b05d1029e035831c8083072c020408381aa020a051c0171a05027e1ef80a6802f0f3c00b40998c3a250a048c61d1c4d00ae2538795040d00a65f480291a42005c67e802b1a3a0d8404886db02a2347c0a8821b08be16e41c38d28812300ac68e8091008a347c04880450052086c348845f008a241c3f6805b1a1a0cbc6934091805634740488d2900521a4405d88b90f421024369833508bd024668f802b013e3472015c0291a42005c67e802b0052024404c84110146389469340a387be13bc27e81710fd9026604c8d2708220f7c26282d11c4a1dec319805b19ad02460488d0c813b028c04e40919a3e135469340338f3e1dec2ed83b8805700a46908033005602dc0488d26816f00ac2088d25016e349a015c48d0055024625384c50ef2384468b88ab188101962088091098e1b4c39a855b099a1e34278857f00c902de168862a805700ac02a83ad0052188471340a3885218540d38fa309d21e3c1fe86cb05e902763df82850ae21f62015c0291a4200ac69340999a36111c68c408f93f6049417b402980d63474014804b875e187c025406393f60bdc2148e910d7d00a66938d0d00c6187401980291a3e3ce44e288488053349c0198d0d00c6187402a806b07be185404783f511b2178c1248028811f) (q (ReplayFast.packedGroup 6 0x16c4055400b80161f0a03ec05711cd019e370870d0fe62c3c078402b8ec6002e798802b02d6007c015816b139e2fd400583ab075a01f445880671a9d01f6015821680cf3534026c1971ab1010e0de863a803f00bc0c6400b8056002c0268029003e00bc2e785351151007e0338127009a00a405682ff06060bf400f8049075e010c24b84e30341010e00f8043019600ac1d7816b0b5a18fc7c8807d106620bc0e68830815b049c1d0839100560ebc0b5800d0756007c08b81130af2122c2cb84df09b60e0c1a883051f2206144194067809a00a42e7802b0016019c017853511520c3c18380ac80cf00ac02680290b9e002c03380b1115200ba058c00b003e03241c9804280cf00ac1d7816b194201345fa83ab075a16ac1c88067129a09d40c984c3075e0eac058882c80cf16b47368255036e0cac2b1404d8056013410c821d00ce02b41128264815b0ebc0b583ab025a068406e4067818e0136005804d047a019a055c05519fd00ae1d580bf005602b405580471a1e015419f8535018e062a055c0ab009a031e09381aa8157031c0058ded0f2602aa056c02b018e02fc1d7816b075606ac0938129038a02b40d1857902360ebc1d583ad1a3e363c6cd8da1008e129c0be8cdf107d046e1d781a3075a16ac13a800d00960ccc0be8cdf107e210441b864b006e36a40e38db6815b0ebc00683ab001602b408d8575097906ae063816b001a099426c81ab1d6e045c10f81c5842a0b7a0d5c00b03560e2c056402b80520eb4015889f038900ae1d781e1075600ac5fb8d691aea35b42238d72805700a40f083ab001608841158c11180e00ac609422b87560dec01b8d970453065c6db4221875e06d64d181b4843f003409382ff022d0876186830f04c902fe1d7816b0756130c171821d043e08741d7816b05c632dc1d783ab098602fa10eccbd075e05ac17183ab098608a41108d7d059e087441a4229875e36a2110c4a9106a0b3c6b940bf9966129c05f8834843f0ebc1d582d7106a12bc2558d90843b0ebc65e8da9075612a46cb404d8016007c19d8247009a08ba10cc307060a099210bc3af02d6354210ac00b06ea0ddc055416b8b5605aa108c151043507f612281fd0b0d082e1228de084071b847088f9d05a618c43f941fd84163afc0f241f7841e26fc122827f1cde0d140f241e18042011c01441dd802a113a027c04f03ed070e1b78276838312040038f90837f35342198bf482eb0b640ba41bd89c6124a0d2c52d034906ce1178231049214b20d2c0f30461027602f8063034a089404e41a584de017c1d28249034a257209bc151125e10141258429026d069e1cb82bc81e70bdc1b980f2833300bc6824195804201120c6c02d1a09062e19088c6830b08d46a540dd892e130c7c880b1107901f61618017003e0994021802900fa011c7c88833104e20ac11a80dd18a1060630a861b000e3cb47a4866704960ef20bac2db049d05ae0e08016827723f4107861b034e3a7409d4169888a3542080c021059e00a4143829a809705a4023802100aa012c01483df04e224fc3f6833f062205ac0808047004201540148817049603e2080c0210052015c1978f83020218c46a3416b8042011c014881704960f7c138893f0fda001c24080f9020300840148057120e0402025c0470042012a0b4c663020e0084023802908660084023836082ab1b2466e88d881e703cc50b4147862a0a9c14e4135885204be02e85190949041e0108d1d008e366207ec271067e03f4216809509ae169a07ec12f085a025413888170d02177c30540d18fee0fc2017c02f0396005c6a5402f81a200bc0e5801700df01046a7402f8396005c6ab81cb002e35340e580171aa603440e580170b62072c6aa8d4f18a60aac0378d51005e0f4c650406f9a9e103c38f873303023562017c8b11a9e0ebc30e80d703de2fd402b84ad005e1d643e4829d062208c412d860108d63562017c0d71a9e103c6f4806f0fda00bc1f481071ab101be6f4877b01ae18741d781a302aa03f400f86df00dd03f641486ac81a3072c00b80d11a95038e16987c681a3072c00b8d530396005c6ab81cb002e023423780d100be35445d18c53055616c46aa861d094233840718ca101ae211c1098d5909de051a071c15b0fe5034606881cb002e02346a981cb002e08ac6ab8ba318a635640718ca10392338427f814681a3072c00b80fd1aa6023406840fd8396005c04681cb08de354c07e85e10b6235546a68ba318a6355c6708007055605cc240871112ed03f6046805f075a35346ac8d5708ae12e46508ce11e523a9c75d86ad062213bc79e40d1839611bc6a68d5703ba2fd2046c9451e3610143b8892f0a92023407e80c701a104860de8949074603f208cc5b91da1037e0108360818b129c4bb8313032a097c3cc40978c2a16cc13980df0979022601087ec809b0d240264085895e38ac09a858b0e8a0f24204887880b301641ca850505e901fe16b86e502420afa010c02100a601fa041c42d10b901fe0108245018a06640108083048a1f144ae8169034a07b40448215002201fc17982dd03ca0a840ba407f8042017c0f68083033a070c12280890f8a25740b481bf06de0b7c062846104c20cec0b583b303160c7c74485e50b9610047848493030a3bc42c781b302322a8c168807f012e02141cf8cd08113) (ReplayFast.packedGroup 6 0xb3c004833f102e09c418883470106198c19683710166102409e8d2b0f4e34da041c071002a0084051806b07c600a419f831100ba0b3c004816f053e05fc3bd875304020bac03880150042028c03583e300ba0b3c71485b31a6205ec6a4407180de00541bd8c70807f0b544244015812e029c00a8461187d005606280a3014e0364035801508c20f8c5af803f1c52342a01fc02919a6017407a8319007e353c0418095079a2e7201fc3190052039c28084090dce2e741388dec80770ffc23e4015802a017405180a701b2001467e8ce1162e2c4c01f8ba3048607ac03881e7016a080401d407181b200140048086807f0054062805d0146029c060800502ce05cc36e82a1055e0a9415480bf0dfe07ac0f48d55090208cc100861d03be0524038803f0c7e0d5429d80bd07960a3c24283590ee61eaa062c0971a950306035809708c233fa053c0a70146003401785b101223552051c0d50146344c0608c608147031405180d500ba03d406d89d506f6320a062c0c100ba035405182cf0752031414f87531bbe0bac1fd8d3e8147035404b8c570182028a06ac09700423542062c02906220cfa037c0c1018a01bc06c81cb002e33842798d590c3e0034713802e818b03040358d690396005c6a580d919ca007402e80091ae614bc03f8bf6818335b4155801d00ba072c00b8c7f0fe501be155801d1716017602e806f0042284450089f1145a030406b804709e636aa037c05d012e030406b8d5080bb030402e806f018a045c06b80210212011c06a821b0fda337c48280ef071235aa077c021021216d410d89051da224140238c6909d6368a062c06f018201740108109008e035407780f1018a1fb2084c02908660d82062c02101f203145c884eb1771031606a80d719be086c0208b7108320312078c05d01de0304037802101f2035467288811ad503be060806f004203e402e80d507be05440ca836101de33940998d7501e202dc5fb40f1904a3d8c4b08b6881df030406b806f032a008402e815106c203e406a86d918e205645db40cb97c62f1c5c3808b182501be04b8005001201bc4738cfc80df025c6a5805d005e0544037405d812e0034065810901de03c40e5802f0b6601740988d5881e3001400488e701e203be01081131a1a008408980290196015419f83110182035c07e810901de347a089c0cb0212044c08a837b024e31c436b85c4824f16c41bd8047004203e475c8b05120e126437286dd081a102c24f853b0eb21c9c0a2811b023f2bb4165411b837236da08ac113008e032c08480c101aa035c08a84d5022e31c40ac8142822f025c4a28f0d125e17fc0464115808e368c66f83191c2e3682089c047019604246ba8c5d003a0e746b941098196042406080d502260d7426a8ce4822700841a74109812e030406a8ce081e3025c67e40ef89fa385c69340cb8182035467680971ad2319c6a68021020e34740dc884d11b903166778c69175e3ccc6d140c1800a030401084f51941030600b8ca9192a32841bd8cbc814f072c00b40a182a218dc71c8cb8813f0b5c257880c807f3eb401f40978212005a03ec45b1da101de25380770b2a01f45fa407780223bb2033c7411aad017667e802f0cc604e402e8d4f00ce2fd419f881704e20d1c196837305ed019e458888e80bb33f4017846501fa04dc237804f81d2355a022c2450c2a1b240aa820b07320d2c00181b2800f001c022809700ba01dc0278ae11aae129c5d184650382019c4524045809e01dc02285b7002e3d9c27c8e6b1ae235cc5d283a718b9007e0c0801e809f001c0278d4b012f3d0c00b40779e86001c00b807702d2017203bc017008b352c003c007004201147148076808b00840238045000e029c0608140800f025c0238021008a198c68f8d0d16c2027c08380550b66001c6934097808e00846938021008e198c0138d0d012e041c02a85b3000f0b4425380c50b3612043a98007120618c46924097804201140238d1f03c2189c2da8d251a4e117c01086e51da21d6427782031c3a208c64a405d929a3d0c02e40678032314a02ecd4f19fa061c237804f000e12040608d510a6e328434c861b0762355c2538977098e1e643d08bf505d61d6c1f582c70e0a09a404b81ac809f013c02e80a100d60eac0658e6b1aaa0704077821b03f635446298b67055e0bbc65080d503ba127403340ef80ba028406583ab1cd635540278ba318a6355c00c82af0f2e072465040cb8b6a0172027c05d01422b846a78041019633f41d5804e81970174570821b014201ac06a8d5118a62d9c65080c391c6355a050c0170b7a07f202ecd4d01de045402e85df002e0bec2db820f04f20f742e9405d802e044c065811700ba259c2918a4d01423be41078e6f000a079416083450b5207e40b6857d06ae179407880c30d0d045e47e8016822b29346c740f186521a1c1bc837d03fd03be0778017022a0bec73782c702ea2dbc63383411b2103be1ef80cb822e018408a80170236047c09d80171df2005c001800501e2032c34380ef0bd1047e19183290412079416083451cdd04562178114823707640034117975a044e00b80231df103c677c88fd000619ec33c845281df164c0fc40dd8b6233f2065c5e90bca117471e40c988c20f8a063c6a30ff902fe08f80ef117502c66548d6f1ada35ac79f8d74815b))) (q (q (ReplayFast.packedGroup 6 0x246a78d5316ce103c38481b1002632846ac84ef010d001e0048d4f0092000c00383ff00762fd400c8171017239e45d1845b0072013200cc009000e007c00c8d5907fe04fa00fc009000e006400f8d58803300640048d4f0092000c4588d5700ee338200cc0030012353c02484fb00cd001e003800380063542003cd55000e006467080091a9e13f402480091a9e354c207833918a500660038187003200a4669833f102e0c440048d4f09fa092c5ce86e7187d006600c8e9916cd00660138007000600246a783ff08b633847c88906800f314c00480511aaa000c00c80070b46054a028cba3030e0ffc67e4003800601ac6a640458b661f7c079403b848a205a001c003075e02440018d550b6238a40228cfc8007354c03580510076000c6aa861d0012353c039847d005d01ce02d80091a9e3af41218e7712b20aec09280bb04460c940d78bf508d2096c03e403b8106354c01d8ce0805f103c39a802f0df100ee0048d4f00760f040398d58810701ac028400380d602b46a98e990006187c6ac83ff0012353c207809300ae352c6ab845b06c61e2c6508ce10346014c04182e518a5024e001861f1ab200246a7840f0c46352c6ab878b19c2016c1228111045a070c11740039aa6188c74c824507fe116c0498003045e314c188819b1a95024e0048d4f075e01cc2d78e970b82082a017c49d09de00ba002c005038d021e002814c810700142a54081800a043a03fc005021501f600280d280f300140f74075800a084a039c00511c10176002812280a700141a9402b800a00aa027c00508f500be002847e801300240278d5100d6014c02e8ee10b6600ba038c0050c3a123c31f84df08f5014e029804f00523dd4055405d809e355406e8053809e017c1228053045e0c4402e819d1aaa352c6298ba30fd237d202ec009009e3542004c009009f07dc00b400980ba017c0048d4d11ce0044027405d80ba22c402f86d3005e05446a684071aad0176232802901fa0632028c02f015501260048d4c8073024c0f08061000a116c208800700721eec6a84039911e3382018c0570149008e00b8198801f213468e400b800a002a006c01704a50026002800902a2017c00684ef094a08dc2d0840907ea2fd40178cfd02c22d9c00787c504b610ec00ac3ff1745003e119824300ea2e8a006c15102420eac2da800d001e356473580a8801f00142da8a8f17ea00340b08b6708b62e8c0a88d531aae09f4204843b0da6096c3fd80eb0fc9003667e8151005d00262da80051a9e01ac6a883b1001232840068ba304362d9c22d800f09de13f42d18ce1029a24fc1958073037d003e035807d1aa100360028d4f075601440078023021201046a5400984362d9c6a5806b1aa2030c62940058072001401780090762001406440098072025c004846119f9002601c8015012e3534006821b001211942d18d4f0b6a2084768400d8072025c6ab8039002a025c0048d591a9a16d40028d5300620174255828301021f6c188873b04fa3a0c3f24009812e00e400a8d4d0b6a00c402e89511aae35542d88cfd00f20ffc22d8202800b00e404b801508ca01740028d4d02a200242d1800d0956355a004c039002a025c0028d4d042211a40a881191a9d001602480050012033c02e80150952025c01c8c5300e200c2006c015012e00e4629803100ba0034555807182b601c2004c05d002a12a404b803918a616cc018800d001235640ad8e6b00e31e0c6aa40098cc6025c01c801500ba22c467e8c530062002403880e31aad01c601c8097002a119402e85a31f5101be0038d58809300542328f2b00b900e603780390e8e01c40378021188600c401c805d002a011c3a2876100de31cc1418c70807301bc01c803100ba0b3c010804903e6310c6338071040a16d45278b51178e2a3c10d4071807200846218c6718da084448286e4809301bc018805d059e1d6414d8021009207ca01cc03100ba0b3c010807103ea07cc01c8759053601260e98c428073080412d805d002a12a401882cf000a00243bd8719076e23a41f68103079210240c8809b023a00e40598049169d01c602e8015095200c416787470e8a1dec38c879f0eae0edc47480ff07da3aa4236829b09a2110c2af85330c62047a037c03100ba0b3c00a8071095201bc3a38ddf070901be010807100de015402e801500620b3c25480ed077210244a7406f8062005402e83c3059e12a407683b90886119407a80db00de134407082f902721d9403f87530eb20f447478ddf0f3e1dfc1f681f508da0c6c2af819e80e300c402e82cf00421ce4038407f80620174167845880e301740148d1d06c2084440588e516c101be018805d059e00542548ea911861e643d084091d1e377c3ad810503ea058c0804031802a00c46b484611a1a025c6a580471aea01746b984ab05ae01bc3cf846d1cce13bc6b581330b42043412e8bf680df017400a80971a9611846868d7305ae12ac0238d750e8e1f841fd880d1add00c62308d0d012e352c0238d7500ba00c43a387e11ae60fec04f8d6e8063017400a84a908c2343404b8d4b008e35d43cf803303c5005601880150042028c035805d001201bc0148d0f1a3225cc03f406f806201bc62e4031802a0084051806b00e20f8c014808300620252041c0150042028c06c87ed00e200a403583e300ba) (ReplayFast.packedGroup 6 0x5c0158003001e007c0238465006236d459d8b3706f60192018c02b000600844b5402f802a00ac013801f1ae2187462e801d006200bc6b74017802e2fdc00b802b181e18740018027003e011c00a83df00420ebc6098c111c4e3034207878b0fda016c006401780ae005c006402b8b62007a013c033000611d400a806b075e18740158e271b2e364c1ea8c0700ae009a019c01f00d62112015c00300d6041a007c00f00060054035802b171600cc369877d1ae635a446f8d6e8067000c007802b171600c60018021075e024420f402b801e000c00f86b303a6377c5748e2b1ae5003e00f81d5003a000c010806b0012003c0428c70804b1bc40ae80b2803f000c0108029003e005c02a401f800600840d440158006008400a801f004a00a47ba8054804b00ac01285b31dc2228a015c013003d009600f80250c3a081c0094025804a000c2d88b7718de22146d94025803e004c00181950139007e6b580250c3a000c00f8047002a0ebc6d18e271b4236740bc8c0900ae0032012c01f1112000c00f85b106f6373a00fc0150006008402a8029002f0cfc1388044802b01ac6c78013000600847ba802900d60264422400d801a000c00a80351add003600b8003002a011c00980090042007c0128d691b1e36641558d971e3e0b444428a9f12060f546598b6f093a1d64603802b0e5600345d683d90fd900960018015008e007c0098017004a00c46d18da1078a000a018c003002a005c00f8009004a103c1558047003a3e0c188823104b605dc0d88db6804b000c02384650012007400980211ad635d4058842b081e3a9427d87ed17ee204c7118ba5093a00ac012401f803e35b400980171ad20054004801d114618740178d6a803f000c00a8013003e06d4013c0150012000c00e8017004e0cbc6cb4027802a002400e85b100060cbc017861d1b65009600981a300f60834029859f0b1e04ac21a8030803f000c1bd8da0802f004c0018021015e005c0098009002a007c6b780130082367200fc21b0006007c0208b71110a368200fc003003a011c5fb8d6b1d4a35d200bc0030042004c10d8081004a002400a89450f9a092c12d8311002e0066155829d0ea6377c001890100822dc200bc003008e2da46b78d75040a07c471a836502c9005606f80028027000c0108015002600a200ac01f0006065400a8f7f003200cc02f8017004e183c6b98d6906ca35bc6ba8d6d0cca1f243f085f50bee027c204825b0de232a2013c015002e009c01980390d1a3ca400181ed011a3a9c0c78195002a3dfc00c803300be0eb46b98d691ade35d46b686650fc21fe404f866d195213bc0a740279d4e0c240978394802f000c00480151efe0064019801d03da0234013803b002e178c2f28d7307ea100411983090f7e13bc6b48741174e0524673403b80be000c0ca86a1018e034200bc033002a3dfc00c8d73002e177c7348237081213bc6b48e251ad9005e02f8003032a00cc00b802703da02340c48009002a00643e285e9058a09b42008399072e1af4184849305be1efc78485cb00ba03940eb81cf06ca290a013c003032a00cc00a8f7f003214e43df84091ae600ec3e2825b1ad235bc0138d6c8077000c0ca805f0b2e034406385df0073165c32e8039007618f432185a9037a174201dc00300420c140d340398ba617642d480428067000c00a805f032a008400f861d00ea089c28880590cba123c038863b009e0e5c0d3830509ba0b142ee85d8803f228c00cc009000616c40f6808d00be065400f80191b662edc6db8075044e13bc1498cf68033002400e801880470dec001401f8006002400a8f7f03da0234155801d0006065401080191b2e2edc6d480cd02b232f4794800d1d7612741888033131100664248002802b002400c801f1ae60074001819507be04cc6ba8bf704ba1b943e48014803f0024001801900d600740f6808d003e36a46d288431815007e1558195003e1d4c3ac8ddf05d6008c16888850072303460980cb169e0a0c0e480a080733bfc40e8bb2804720745db401f80d6065414d8903059e2edc65e81c902b1006600480191ad2007400188491b2d006600f8023000600240f6808d00be0654010803905da01d4288825709de08fc00c8391034e01c414883fd0c2e178c3468d73000606546b78d75174a19b43ae835a8073007407b4027894e1c846ba4023801200740018195004e008c01ac37b1b5d009e001837b1821008e01188431b6d008e20b825d0dca3c0c3ac87c90d660b3416481470bf21c04435401f8006065401088450b620fe401a88a303a205e46d94019800607b4179819500d9005e2cc8528802b1bd4204836c80273dfc1f14009802a004c004800318e2135462e40158026000c01081ed011a31b46388c6701f23dfc5e3884318b9004e0098c68801300246354013801231ac62e8c7100060084034804118da004c27d871f101e0b545e48057065d004e0098002801331c46368015001201ac001802118ce317463482d102f2103c228813d178e0f1c24e87ed001a30b200ac003004201a4009c04718e5002662e8003004201a401f8c70800f000c010802b01f1000e00181f7002e000e00380490012353c00184090822103c5fa8f730045000e00380191162000c0048d4f0e6e01ba003c0150032016c11d806108b6001c00c80030092)) (q (ReplayFast.packedGroup 5 0x347c0258d290632003c02a80170102004477580051929003e00080070016000c01080091a3e012c6948319001a13f4014805708660cfc40b8271002e0d1c7648c95004a01fc20487891e49002600480030042002c01480070272065407e80b707c5002e004800b0006011c000800d000e04e40078e4900261f34437824b06220d2c2f483f5002a005c70b84991b4100560098001128a096c3e68311001e086c00c8c690026092c3e680070272000c023886f069617a41fa800b09320032009c00100060dec004800f000e000c0238e490b62002c0068001176e006c045800d0da61b9429881570f421fec3ac84cb0029003e00780128037000c0238db6801f002c001800d000213543728759001d00560068001000e13fc18c8791083a19c429e815e801f000c0238001000e046c638400b8006011c010800b001e0e02005c01b0006011c007800b1771003e0008007001a0c642d884ff003600740ed841d0eb21d5439587f503050006001802112e60034003800300420004014800f005a344468a8433002e3bb468c40018006011c003800d1aea13fc0008d6b1ae61d04009c027002d00060068003008e001c0098bf71aea00040a586e50e8e3c4c5918b27111e126475c82390826081407d803c8027000c0238007001a35d427f80131ad600541c48016802b001c00680131ad61b4c3c68eb90812133c7b98d6e802700340038003008e35d427f8139016e0a6400b400d8012000c0108d21036a35b2003c0070026002400180211a4233c46d48c6b1ada011c02d888510b62dcc794801f0019001e001802108be00dc003802905aa25ba009c0030042004c02b800f0056008c0178d0d1ad6011c6ba800d086609c400a8016805f000c1688057001a1e542d9843304e21df43f18017094e1832011c0030042349c0238057001a0cfc138808e8027000c0f08013004636dc27d80331b41008e00181e1004200a40118017004e086c01880410601008e0018021005203a4011800303c22fdc6ba81971ad5004e00181e1005e004c0138017006613547128ce5081206ea019c009004e005c009800303c235cc6088cf7026a04dc04e828500c6050c25b8b78805f000c0f0802f002e1d046d08229182100be00180210052086c01783890063000c6b58c69110a2dc2017cd7300823682015c0890005009e0a88012802f35a400180211a3a319c2d88d95002e33b402d80471e52003400f8b6f110a365a00fc1a50cbe13b200bcc670006041c0108d1d09e635a200acf57087d003e00480fd00250026007861d075e00547138008802b003c30e8015004e005c00f801d00f1003e0178015004e) (ReplayFast.packedGroup 0 0xc0108007001a000400580290012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26040 : (runProg 6 (evenMask 217) (s26040,get4 s26040 0) p26040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s26040 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3875,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z989,Z5235,Z989,Z989⟩,⟨(R u118 Z1958 118),(R Z7125 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2831⟩,⟨⟨Z290,Z4831,Z290,Z290⟩,⟨(R u32 Z1218 32),Z5547,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z7275 u74 74),Z2136,Z2136⟩,Z3147⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4966,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z6266,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z7493,Z2315,Z2315⟩,Z3384⟩,⟨⟨Z693,Z5066,Z693,Z693⟩,⟨(R u32 Z1630 32),Z6859,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2456 48),(R Z7708 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1030 116),Z5275,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2010,(R Z7168 u123 123),Z2010,Z2010⟩,(R (R Z2942 u89 89) u123 123)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4899,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1307,Z5720,Z1307,Z1307⟩,⟨Z2193,(R (R Z7322 u34 34) u98 98),Z2193,Z2193⟩,(R u118 Z3201 118)⟩,⟨⟨Z588,Z4986,Z588,Z588⟩,⟨(R u85 Z1501 85),(R Z6442 u123 123),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2340,(R (R Z7524 u34 34) u98 98),Z2340,Z2340⟩,Z3437⟩,⟨⟨Z749,Z5095,Z749,Z749⟩,⟨(R u96 Z1652 96),Z6955,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7746 u34 34) u98 98) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3706⟩⟩,⟨⟨⟨Z186,Z4708,Z186,Z186⟩,⟨(R u85 Z1126 85),Z5344,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2030,(R (R Z7204 u74 74) u89 89),Z2030,Z2030⟩,(R Z2997 u114 114)⟩,⟨⟨Z377,Z4925,Z377,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5966,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2238 u123 123),Z7362,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3261⟩,⟨⟨Z634,Z5007,Z634,Z634⟩,⟨(R u32 Z1534 32),(R (R Z6566 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),Z7551,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1813 u67 67),(R Z7038 u74 74),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 Z2661 116),Z7799,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3820⟩⟩,⟨⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R u85 Z1177 85),Z5396,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3101 u123 123)⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R (R Z1409 u89 89) u123 123),Z6098,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2275 112),(R (R Z7413 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨Z660,Z5033,Z660,Z660⟩,⟨(R u32 Z1577 32),(R (R Z6796 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z7608,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨Z926,Z5188,Z926,Z926⟩,⟨Z1873,Z7067,Z1873,Z1873⟩,(R u118 Z2780 118),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z5242,Z1016,Z1016⟩,⟨Z1977,(R (R Z7129 u34 34) u98 98),Z1977,Z1977⟩,(R Z2836 u117 117)⟩,⟨⟨Z295,Z4847,Z295,Z295⟩,⟨(R u96 Z1232 96),Z5570,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R (R Z7290 u74 74) u123 123),Z2159,Z2159⟩,(R Z3156 u117 117)⟩,⟨⟨Z545,Z4970,Z545,Z545⟩,⟨(R u96 Z1452 96),Z6338,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R Z7499 u123 123),Z2328,Z2328⟩,Z3397⟩,⟨⟨(R Z718 u74 74),Z5070,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1639 32),(R Z6901 u74 74),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2469 48),(R Z7715 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3666⟩⟩,⟨⟨⟨Z152,Z4100,Z152,Z152⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5294,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2017,(R Z7173 u74 74),Z2017,Z2017⟩,(R u50 Z2961 50)⟩,⟨⟨Z346,Z4907,Z346,Z346⟩,⟨Z1313,Z5745,Z1313,Z1313⟩,⟨Z2204,(R (R (R Z7343 u34 34) u89 89) u98 98),Z2204,Z2204⟩,Z3222⟩,⟨⟨Z600,Z4992,Z600,Z600⟩,⟨Z1508,(R Z6498 u89 89),Z1508,Z1508⟩,⟨Z2344,(R (R Z7530 u34 34) u98 98),Z2344,Z2344⟩,Z3446⟩,⟨⟨Z767,Z5108,Z767,Z767⟩,⟨(R u96 Z1658 96),(R Z6989 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z7752 u34 34) u98 98) u123 123),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3712⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4739,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5359,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2041 48),(R Z7208 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3009⟩,⟨⟨Z391,Z4929,Z391,Z391⟩,⟨Z1362,(R (R Z5990 u34 34) u98 98),Z1362,Z1362⟩,⟨Z2242,(R Z7375 u123 123),Z2242,Z2242⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5012,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6721 u34 34) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R Z7566 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5146,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,(R Z7044 u74 74),Z1818,Z1818⟩,⟨(R u116 Z2671 116),Z7812,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3824⟩⟩,⟨⟨⟨Z262,Z4774,Z262,Z262⟩,⟨(R u85 Z1186 85),Z5402,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7249 u34 34) u74 74) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3115⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨Z1413,(R Z6180 u74 74),Z1413,Z1413⟩,⟨(R u112 Z2285 112),(R Z7441 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨Z667,Z5042,Z667,Z667⟩,⟨(R u32 Z1581 32),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5198,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7085 u34 34) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1021,Z5261,Z1021,Z1021⟩,⟨Z1990,(R (R (R Z7135 u34 34) u98 98) u123 123),Z1990,Z1990⟩,(R Z2865 u52 52)⟩,⟨⟨Z299,Z4863,Z299,Z299⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2168,Z7307,Z2168,Z2168⟩,(R Z3180 u54 54)⟩,⟨⟨Z557,Z4974,Z557,Z557⟩,⟨Z1466,(R Z6406 u89 89),Z1466,Z1466⟩,⟨Z2332,(R Z7514 u89 89),Z2332,Z2332⟩,Z3420⟩,⟨⟨Z724,Z5077,Z724,Z724⟩,⟨(R u96 Z1644 96),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R (R Z7734 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3675⟩⟩,⟨⟨⟨Z156,Z4344,Z156,Z156⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5306,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z2021,(R Z7180 u74 74),Z2021,Z2021⟩,(R u50 Z2966 50)⟩,⟨⟨(R Z351 u67 67),Z4913,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,Z5772,Z1327,Z1327⟩,⟨Z2212,(R Z7349 u89 89),Z2212,Z2212⟩,Z3235⟩,⟨⟨(R Z613 u74 74),Z4996,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),(R (R Z6538 u34 34) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z7538,Z2348,Z2348⟩,Z3454⟩,⟨⟨Z772,Z5120,Z772,Z772⟩,⟨Z1765,(R (R Z6994 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7765 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3756⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4745,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u118 Z1137 118),Z5374,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2050 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z404,Z4933,Z404,Z404⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R Z7397 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z648,Z5016,Z648,Z648⟩,⟨(R u96 Z1558 96),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z7590 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨Z897,Z5165,Z897,Z897⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7050 u74 74),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7816,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4789,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u85 Z1190 85),Z5413,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2121,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),Z2121,Z2121⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R Z483 u9 9),Z4950,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1420 32),(R Z6198 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2303,(R (R Z7446 u34 34) u98 98),Z2303,Z2303⟩,Z3335⟩,⟨⟨Z671,Z5052,Z671,Z671⟩,⟨(R u96 Z1601 96),(R (R Z6840 u34 34) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7694 u34 34) u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5203,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1922 u117 117),(R Z7093 u123 123),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2797,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1025 116),Z5266,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2002,Z7149,Z2002,Z2002⟩,(R u118 (R u116 Z2879 116) 118)⟩,⟨⟨Z310,Z4881,Z310,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5689,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2187 u74 74) u98 98),Z7312,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z563 u67 67),Z4979,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1485,Z6414,Z1485,Z1485⟩,⟨Z2336,(R (R Z7520 u89 89) u123 123),Z2336,Z2336⟩,Z3428⟩,⟨⟨Z740,Z5086,Z740,Z740⟩,⟨(R u96 Z1648 96),(R Z6930 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R (R Z7740 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3699⟩⟩,⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨(R Z1121 u54 54),Z5330,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2026,(R (R Z7186 u74 74) u123 123),Z2026,Z2026⟩,Z2991⟩,⟨⟨Z359,Z4921,Z359,Z359⟩,⟨Z1348,Z5833,Z1348,Z1348⟩,⟨Z2230,(R (R Z7358 u34 34) u98 98),Z2230,Z2230⟩,Z3253⟩,⟨⟨Z618,Z5001,Z618,Z618⟩,⟨(R u32 Z1530 32),(R (R Z6558 u34 34) u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),Z7545,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465⟩,⟨⟨Z777,Z5132,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7000 u34 34) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z7772,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4757,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1141 118),Z5390,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2065 112),(R Z7224 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u65 Z450 65),Z4938,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z6036 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2261 48),Z7404,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319⟩,⟨⟨Z653,Z5020,Z653,Z653⟩,⟨Z1572,(R Z6768 u89 89),Z1572,Z1572⟩,⟨Z2401,(R (R Z7596 u34 34) u98 98),Z2401,Z2401⟩,Z3560⟩,⟨⟨(R u50 Z902 50),Z5183,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1853,(R (R Z7058 u34 34) u98 98),Z1853,Z1853⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7830 u123 123),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3852⟩⟩,⟨⟨⟨Z276,Z4816,Z276,Z276⟩,⟨Z1201,Z5442,Z1201,Z1201⟩,⟨Z2131,(R Z7268 u74 74),Z2131,Z2131⟩,Z3137⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨(R u32 Z1430 32),Z6242,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,(R (R Z7452 u34 34) u98 98),Z2311,Z2311⟩,Z3351⟩,⟨⟨Z679,Z5060,Z679,Z679⟩,⟨(R u96 Z1605 96),(R (R (R Z6846 u34 34) u98 98) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7701 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3647⟩,⟨⟨Z980,Z5213,Z980,Z980⟩,⟨(R Z1948 u54 54),(R Z7119 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z2810 u51 51) u53 53),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5236,Z990,Z990⟩,⟨Z1959,(R (R Z7126 u89 89) u123 123),Z1959,Z1959⟩,Z2833⟩,⟨⟨Z291,Z4839,Z291,Z291⟩,⟨(R u32 Z1219 32),Z5549,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,(R (R Z7276 u74 74) u123 123),Z2146,Z2146⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4967,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6286 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z7494,Z2318,Z2318⟩,Z3385⟩,⟨⟨Z697,Z5067,Z697,Z697⟩,⟨(R u32 Z1635 32),(R Z6861 u123 123),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2457 48),(R Z7709 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z5280,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2014,(R Z7170 u123 123),Z2014,Z2014⟩,Z2946⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4904,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1309,Z5733,Z1309,Z1309⟩,⟨Z2200,Z7323,Z2200,Z2200⟩,(R u118 Z3202 118)⟩,⟨⟨Z590,Z4988,Z590,Z590⟩,⟨Z1502,(R (R (R Z6493 u34 34) u89 89) u98 98),Z1502,Z1502⟩,⟨Z2341,(R (R Z7527 u34 34) u98 98),Z2341,Z2341⟩,Z3439⟩,⟨⟨Z761,Z5097,Z761,Z761⟩,⟨(R u96 Z1653 96),(R (R Z6961 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3707⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4733,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1127 85),Z5351,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2035 48),(R (R (R Z7205 u34 34) u74 74) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2998 u114 114)⟩,⟨⟨Z378,Z4926,Z378,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z5970,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2239 u123 123),Z7366,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3262 u123 123)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5009,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R Z6594 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7562 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5143,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1814 u67 67),(R Z7039 u74 74),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2662 116),Z7800,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3821⟩⟩,⟨⟨⟨Z258,Z4768,Z258,Z258⟩,⟨(R u85 Z1178 85),Z5397,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2076 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3105⟩,⟨⟨Z474,Z4943,Z474,Z474⟩,⟨(R (R Z1410 u89 89) u123 123),(R (R Z6129 u34 34) u98 98),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u112 Z2279 112),(R Z7421 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨Z663,Z5034,Z663,Z663⟩,⟨(R u32 Z1578 32),Z6802,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z7611,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3595⟩,⟨⟨(R Z930 u81 81),Z5192,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7072 u34 34) u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,Z5248,Z1017,Z1017⟩,⟨Z1978,(R (R Z7130 u34 34) u98 98),Z1978,Z1978⟩,(R Z2837 u117 117)⟩,⟨⟨Z296,Z4854,Z296,Z296⟩,⟨(R u96 Z1235 96),Z5575,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2161 u34 34),Z7294,(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R Z3157 u117 117)⟩,⟨⟨Z548,Z4971,Z548,Z548⟩,⟨(R u96 Z1456 96),Z6350,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,Z7500,Z2329,Z2329⟩,Z3412⟩,⟨⟨(R Z720 u74 74),Z5071,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1640 32),(R Z6902 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2471 48),(R (R Z7716 u89 89) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3668⟩⟩,⟨⟨⟨Z153,Z4164,Z153,Z153⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5303,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2018,(R (R Z7177 u74 74) u89 89),Z2018,Z2018⟩,Z2962⟩,⟨⟨(R Z347 u67 67),Z4908,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1315,Z5746,Z1315,Z1315⟩,⟨Z2205,(R Z7344 u89 89),Z2205,Z2205⟩,Z3226⟩,⟨⟨Z601,Z4993,Z601,Z601⟩,⟨(R u85 Z1512 85),(R (R Z6526 u89 89) u123 123),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2345,Z7531,Z2345,Z2345⟩,Z3447⟩,⟨⟨Z768,Z5113,Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6990 u89 89) u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7753 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4741,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5361,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2044 48),(R Z7211 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3018⟩,⟨⟨Z392,Z4930,Z392,Z392⟩,⟨Z1363,Z5994,Z1363,Z1363⟩,⟨(R u48 Z2243 48),Z7380,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z645,Z5013,Z645,Z645⟩,⟨(R u96 Z1549 96),(R Z6731 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7578 u34 34) u89 89) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3515⟩,⟨⟨Z883,Z5147,Z883,Z883⟩,⟨Z1827,(R Z7045 u74 74),Z1827,Z1827⟩,⟨(R u116 Z2672 116),(R Z7813 u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3825⟩⟩,⟨⟨⟨Z263,Z4775,Z263,Z263⟩,⟨(R u85 Z1187 85),Z5404,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7250 u34 34) u74 74) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3121⟩,⟨⟨Z479,Z4947,Z479,Z479⟩,⟨(R u32 Z1414 32),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2286 112),(R (R Z7442 u89 89) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨Z668,Z5044,Z668,Z668⟩,⟨(R u32 Z1582 32),(R Z6830 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5200,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1899,Z7087,Z1899,Z1899⟩,Z2787,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1022 116),Z5263,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1992,(R (R Z7136 u34 34) u98 98),Z1992,Z1992⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨Z300,Z4864,Z300,Z300⟩,⟨(R u96 Z1245 96),Z5603,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7309 u89 89),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3181⟩,⟨⟨(R Z559 u67 67),Z4976,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1472,(R (R Z6409 u34 34) u98 98),Z1472,Z1472⟩,⟨Z2333,(R Z7515 u89 89),Z2333,Z2333⟩,Z3424⟩,⟨⟨Z735,Z5080,Z735,Z735⟩,⟨(R u96 Z1645 96),(R Z6910 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R (R Z7737 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3677⟩⟩,⟨⟨⟨Z158,Z4444,Z158,Z158⟩,⟨Z1095,Z5308,Z1095,Z1095⟩,⟨Z2022,(R Z7181 u74 74),Z2022,Z2022⟩,Z2984⟩,⟨⟨(R Z352 u67 67),Z4914,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1328,Z5775,Z1328,Z1328⟩,⟨Z2217,(R (R Z7353 u34 34) u98 98),Z2217,Z2217⟩,Z3236⟩,⟨⟨(R Z614 u74 74),Z4997,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),(R (R Z6542 u34 34) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z7539,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩,⟨⟨Z773,Z5122,Z773,Z773⟩,⟨Z1770,(R (R Z6997 u34 34) u98 98),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R Z7766 u34 34) u98 98) u123 123),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4749,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5376,Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z405,Z4934,Z405,Z405⟩,⟨Z1376,(R Z6022 u123 123),Z1376,Z1376⟩,⟨(R u48 Z2254 48),Z7398,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z650,Z5017,Z650,Z650⟩,⟨(R u96 Z1559 96),(R Z6757 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R (R Z7593 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555⟩,⟨⟨(R u50 Z898 50),Z5168,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1850 116),(R (R Z7051 u74 74) u123 123),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7817 u123 123),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4791,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1192,Z5414,Z1192,Z1192⟩,⟨Z2125,(R (R (R Z7256 u34 34) u74 74) u98 98),Z2125,Z2125⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z484 u9 9),Z4951,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1424 32),(R Z6202 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2304,(R (R Z7449 u34 34) u98 98),Z2304,Z2304⟩,Z3337⟩,⟨⟨Z676,Z5055,Z676,Z676⟩,⟨(R u96 Z1602 96),(R (R Z6841 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5204,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1923 u117 117),Z7094,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2807,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z5267,Z1027,Z1027⟩,⟨Z2004,(R Z7150 u123 123),Z2004,Z2004⟩,(R u113 Z2924 113)⟩,⟨⟨Z320,Z4885,Z320,Z320⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5691,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u74 74) u98 98),Z7313,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3190⟩,⟨⟨(R Z564 u67 67),Z4981,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1489,Z6422,Z1489,Z1489⟩,⟨Z2337,(R Z7521 u89 89),Z2337,Z2337⟩,Z3430⟩,⟨⟨Z741,Z5087,Z741,Z741⟩,⟨(R u96 Z1649 96),(R (R Z6936 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3701⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4644,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u85 Z1122 85),Z5333,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2027,(R (R (R Z7192 u34 34) u74 74) u98 98),Z2027,Z2027⟩,(R Z2993 u114 114)⟩,⟨⟨Z360,Z4922,Z360,Z360⟩,⟨Z1351,Z5848,Z1351,Z1351⟩,⟨Z2233,(R (R Z7359 u34 34) u98 98),Z2233,Z2233⟩,(R Z3258 u123 123)⟩,⟨⟨Z621,Z5002,Z621,Z621⟩,⟨(R u32 Z1531 32),(R (R Z6559 u34 34) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),Z7548,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5134,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z7001,Z1796,Z1796⟩,⟨(R u113 Z2614 113),(R Z7774 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4763,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1148,Z5391,Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R (R Z7225 u74 74) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3078 u52 52)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4939,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1403,Z6042,Z1403,Z1403⟩,⟨(R u112 Z2269 112),Z7407,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨Z654,Z5029,Z654,Z654⟩,⟨(R u32 Z1573 32),(R (R Z6769 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z7598,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3561⟩,⟨⟨(R u50 Z903 50),Z5184,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u116 Z1854 116),Z7059,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 Z2774 118),(R Z7849 u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3853⟩⟩,⟨⟨⟨Z282,Z4821,Z282,Z282⟩,⟨(R u32 Z1206 32),Z5459,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2133,(R Z7269 u74 74),Z2133,Z2133⟩,Z3138⟩,⟨⟨Z522,Z4958,Z522,Z522⟩,⟨(R u32 Z1432 32),(R Z6250 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R Z7490 u89 89),Z2312,Z2312⟩,Z3352⟩,⟨⟨Z680,Z5061,Z680,Z680⟩,⟨(R u96 Z1606 96),(R (R Z6847 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R Z7702 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3649⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5217,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7120 u89 89),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R (R Z2813 u51 51) u53 53),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5240,Z992,Z992⟩,⟨(R u118 Z1960 118),(R Z7127 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2834 u117 117)⟩,⟨⟨Z293,Z4840,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5561,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2157 u34 34),(R Z7287 u74 74),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4968,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6294,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,Z7497,Z2326,Z2326⟩,Z3394⟩,⟨⟨Z705,Z5068,Z705,Z705⟩,⟨(R u32 Z1636 32),(R Z6884 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),(R (R Z7710 u89 89) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4092,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u116 Z1035 116),Z5287,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2015,Z7171,Z2015,Z2015⟩,Z2958⟩,⟨⟨Z330,Z4905,Z330,Z330⟩,⟨Z1310,Z5743,Z1310,Z1310⟩,⟨Z2202,Z7325,Z2202,Z2202⟩,Z3207⟩,⟨⟨Z591,Z4990,Z591,Z591⟩,⟨(R u85 Z1506 85),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2342,(R (R Z7528 u34 34) u98 98),Z2342,Z2342⟩,Z3443⟩,⟨⟨Z763,Z5100,Z763,Z763⟩,⟨(R u96 Z1654 96),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7750 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3708⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4734,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5353,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2038 48),(R Z7206 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3005⟩,⟨⟨Z379,Z4927,Z379,Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5978,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2240 u123 123),(R Z7368 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3264⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5010,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z6618,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z7563,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5144,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1815 u67 67),(R (R Z7042 u74 74) u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2663 116),(R Z7801 u123 123),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3822⟩⟩,⟨⟨⟨Z260,Z4769,Z260,Z260⟩,⟨Z1181,Z5399,Z1181,Z1181⟩,⟨Z2083,(R (R (R Z7246 u74 74) u89 89) u123 123),Z2083,Z2083⟩,Z3108⟩,⟨⟨Z475,Z4944,Z475,Z475⟩,⟨(R Z1411 u123 123),(R (R Z6130 u34 34) u98 98),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2280 112),(R (R (R Z7434 u34 34) u89 89) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨Z665,Z5035,Z665,Z665⟩,⟨(R u32 Z1579 32),Z6805,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R Z7616 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3613⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5194,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7082,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z5252,Z1018,Z1018⟩,⟨Z1988,(R (R Z7133 u34 34) u98 98),Z1988,Z1988⟩,(R Z2839 u117 117)⟩,⟨⟨Z297,Z4860,Z297,Z297⟩,⟨(R u96 Z1236 96),Z5582,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u34 34),(R (R Z7297 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3158⟩,⟨⟨Z551,Z4972,Z551,Z551⟩,⟨(R u96 Z1457 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2330,(R (R (R Z7512 u34 34) u89 89) u98 98),Z2330,Z2330⟩,Z3417⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R u32 Z1642 32),(R Z6903 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R (R Z7728 u89 89) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3670⟩⟩,⟨⟨⟨Z154,Z4232,Z154,Z154⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5304,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2019,(R (R (R Z7178 u34 34) u74 74) u98 98),Z2019,Z2019⟩,(R u50 Z2964 50)⟩,⟨⟨(R Z348 u67 67),Z4909,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1316,Z5764,Z1316,Z1316⟩,⟨Z2208,(R Z7345 u89 89),Z2208,Z2208⟩,Z3228⟩,⟨⟨Z611,Z4994,Z611,Z611⟩,⟨(R Z1515 u89 89),(R (R Z6534 u34 34) u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2346,Z7532,Z2346,Z2346⟩,Z3451⟩,⟨⟨Z770,Z5115,Z770,Z770⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6992 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7763 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4743,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z5362,Z1133,Z1133⟩,⟨(R u48 Z2045 48),(R (R Z7213 u74 74) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z401,Z4931,Z401,Z401⟩,⟨Z1371,Z5998,Z1371,Z1371⟩,⟨(R u48 Z2247 48),(R Z7381 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z646,Z5014,Z646,Z646⟩,⟨(R u96 Z1556 96),Z6734,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R Z7588 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3530⟩,⟨⟨Z894,Z5155,Z894,Z894⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z7046 u74 74),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u116 Z2673 116),Z7814,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3826⟩⟩,⟨⟨⟨Z265,Z4778,Z265,Z265⟩,⟨(R u85 Z1188 85),Z5406,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7253 u34 34) u74 74) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R Z480 u9 9),Z4948,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1418 32),(R (R (R Z6195 u34 34) u74 74) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2287 112),(R (R Z7444 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨Z669,Z5045,Z669,Z669⟩,⟨(R u96 Z1599 96),(R Z6831 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7690 u34 34) u89 89) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨Z936,Z5201,Z936,Z936⟩,⟨Z1912,Z7088,Z1912,Z1912⟩,Z2795,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨Z1993,Z7137,Z1993,Z1993⟩,(R u118 (R u116 Z2867 116) 118)⟩,⟨⟨Z308,Z4866,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5658,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u74 74),(R (R Z7310 u34 34) u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z560 u67 67),Z4977,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1473,(R (R Z6410 u34 34) u98 98),Z1473,Z1473⟩,⟨Z2334,(R Z7518 u89 89),Z2334,Z2334⟩,Z3425⟩,⟨⟨Z737,Z5081,Z737,Z737⟩,⟨(R u96 Z1646 96),(R (R Z6915 u74 74) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R (R Z7738 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3680⟩⟩,⟨⟨⟨Z159,Z4492,Z159,Z159⟩,⟨(R Z1116 u21 21),Z5319,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2024,(R Z7184 u74 74),Z2024,Z2024⟩,Z2985⟩,⟨⟨Z353,Z4915,Z353,Z353⟩,⟨Z1330,Z5784,Z1330,Z1330⟩,⟨Z2224,(R (R Z7354 u34 34) u98 98),Z2224,Z2224⟩,Z3251⟩,⟨⟨Z616,Z4999,Z616,Z616⟩,⟨(R u32 Z1522 32),(R (R Z6554 u34 34) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z7542,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3456⟩,⟨⟨Z774,Z5126,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6998 u34 34) u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7767 u34 34) u98 98),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4751,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1139 118),Z5378,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2061 112),(R Z7219 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052⟩,⟨⟨(R u65 Z443 65),Z4935,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1379,Z6026,Z1379,Z1379⟩,⟨(R u48 Z2255 48),(R (R Z7401 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z651,Z5018,Z651,Z651⟩,⟨(R u96 Z1560 96),(R Z6763 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R Z7594 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3557⟩,⟨⟨(R u50 Z899 50),Z5173,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1851,Z7054,Z1851,Z1851⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7827,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3831⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4795,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨Z2128,(R Z7257 u74 74),Z2128,Z2128⟩,Z3132⟩,⟨⟨Z512,Z4952,Z512,Z512⟩,⟨(R u32 Z1425 32),(R (R Z6228 u74 74) u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2305,(R (R Z7450 u34 34) u98 98),Z2305,Z2305⟩,Z3339⟩,⟨⟨Z677,Z5057,Z677,Z677⟩,⟨(R u96 Z1603 96),(R (R Z6844 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7696 u34 34) u89 89) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3644⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5206,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R Z7097 u34 34) u98 98),Z1924,Z1924⟩,(R (R Z2808 u51 51) u53 53),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1028 116),Z5269,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2007,Z7155,Z2007,Z2007⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4887,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5703,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z7316,Z2189,Z2189⟩,Z3191⟩,⟨⟨Z565,Z4983,Z565,Z565⟩,⟨(R Z1490 u21 21),Z6434,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2338,(R (R Z7522 u34 34) u98 98),Z2338,Z2338⟩,Z3433⟩,⟨⟨Z742,Z5089,Z742,Z742⟩,⟨(R u96 Z1650 96),Z6946,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4652,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u85 Z1124 85),Z5338,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2028,(R Z7195 u74 74),Z2028,Z2028⟩,(R Z2994 u114 114)⟩,⟨⟨Z365,Z4923,Z365,Z365⟩,⟨(R (R Z1354 u74 74) u89 89),Z5858,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2236 u123 123),(R (R (R Z7360 u34 34) u98 98) u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3259 u123 123)⟩,⟨⟨Z622,Z5004,Z622,Z622⟩,⟨(R u32 Z1532 32),(R (R Z6560 u34 34) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z7549,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5136,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z7019,Z1797,Z1797⟩,⟨(R u113 Z2617 113),(R Z7792 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5393,Z1167,Z1167⟩,⟨(R u112 Z2070 112),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u116 Z3092 116)⟩,⟨⟨Z471,Z4940,Z471,Z471⟩,⟨(R Z1407 u89 89),Z6050,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2273 112),(R Z7409 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨Z656,Z5030,Z656,Z656⟩,⟨(R u32 Z1575 32),Z6771,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z7601,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨(R Z904 u17 17),Z5185,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1866 u98 98),Z7060,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u118 Z2775 118),Z3854⟩⟩,⟨⟨⟨Z287,Z4822,Z287,Z287⟩,⟨(R u32 Z1210 32),Z5522,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2134,(R (R Z7270 u74 74) u123 123),Z2134,Z2134⟩,Z3141⟩,⟨⟨Z531,Z4959,Z531,Z531⟩,⟨(R u96 Z1440 96),(R (R Z6254 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R (R Z7491 u34 34) u98 98),Z2313,Z2313⟩,Z3372⟩,⟨⟨Z681,Z5062,Z681,Z681⟩,⟨(R u96 Z1607 96),Z6848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R (R Z7703 u89 89) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3651⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5225,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u118 Z1953 118),(R Z7121 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2821,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z5241,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1972 u98 98),(R (R Z7128 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2835 u117 117)⟩,⟨⟨Z294,Z4843,Z294,Z294⟩,⟨(R u96 Z1229 96),Z5564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u34 34),(R (R Z7288 u74 74) u123 123),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z3155 u117 117)⟩,⟨⟨Z542,Z4969,Z542,Z542⟩,⟨(R u96 Z1451 96),(R (R Z6310 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,Z7498,Z2327,Z2327⟩,Z3395⟩,⟨⟨Z706,Z5069,Z706,Z706⟩,⟨(R u32 Z1638 32),(R (R Z6891 u34 34) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2463 48),(R Z7714 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨(R u85 Z1070 85),Z5293,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2016,(R Z7172 u123 123),Z2016,Z2016⟩,Z2959⟩,⟨⟨Z336,Z4906,Z336,Z336⟩,⟨Z1312,Z5744,Z1312,Z1312⟩,⟨Z2203,(R Z7330 u123 123),Z2203,Z2203⟩,Z3211⟩,⟨⟨Z599,Z4991,Z599,Z599⟩,⟨(R u85 Z1507 85),(R (R (R Z6495 u34 34) u89 89) u98 98),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2343,(R (R (R Z7529 u34 34) u98 98) u123 123),Z2343,Z2343⟩,Z3445⟩,⟨⟨Z766,Z5101,Z766,Z766⟩,⟨(R u96 Z1655 96),(R Z6985 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R (R Z7751 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3710⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4737,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1129 85),Z5356,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2039 48),(R Z7207 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3006⟩,⟨⟨Z380,Z4928,Z380,Z380⟩,⟨Z1360,(R Z5986 u89 89),Z1360,Z1360⟩,⟨(R Z2241 u123 123),Z7374,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5011,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6646 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z7564 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5145,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1817 u67 67),(R (R (R Z7043 u34 34) u74 74) u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2664 116),Z7802,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3823⟩⟩,⟨⟨⟨Z261,Z4773,Z261,Z261⟩,⟨(R u85 Z1185 85),Z5401,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2084,(R (R (R Z7248 u34 34) u74 74) u98 98),Z2084,Z2084⟩,Z3109⟩,⟨⟨Z476,Z4945,Z476,Z476⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z6178 u74 74),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u112 Z2281 112),(R Z7437 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨Z666,Z5036,Z666,Z666⟩,⟨(R u32 Z1580 32),(R (R Z6808 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7630 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5197,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7084 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3882,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u116 Z1019 116),Z5259,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1989,(R (R Z7134 u34 34) u98 98),Z1989,Z1989⟩,Z2840⟩,⟨⟨Z298,Z4862,Z298,Z298⟩,⟨(R u96 Z1238 96),Z5592,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R Z7305 u123 123),Z2165,Z2165⟩,(R Z3179 u54 54)⟩,⟨⟨Z554,Z4973,Z554,Z554⟩,⟨(R u96 Z1458 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2331,(R Z7513 u89 89),Z2331,Z2331⟩,Z3418⟩,⟨⟨(R Z723 u74 74),Z5076,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),(R Z6904 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R (R Z7733 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3672⟩⟩,⟨⟨⟨Z155,Z4288,Z155,Z155⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5305,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2020,(R Z7179 u74 74),Z2020,Z2020⟩,Z2965⟩,⟨⟨(R Z349 u67 67),Z4910,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1317,Z5766,Z1317,Z1317⟩,⟨Z2209,(R Z7346 u89 89),Z2209,Z2209⟩,Z3234⟩,⟨⟨(R Z612 u74 74),Z4995,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,(R (R Z6537 u34 34) u98 98),Z1519,Z1519⟩,⟨Z2347,Z7535,Z2347,Z2347⟩,Z3452⟩,⟨⟨Z771,Z5116,Z771,Z771⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6993 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R Z7764 u34 34) u98 98) u123 123),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4744,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1134 118),Z5368,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2047 48),(R Z7214 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z403,Z4932,Z403,Z403⟩,⟨Z1374,Z6002,Z1374,Z1374⟩,⟨(R u48 Z2248 48),(R Z7393 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z647,Z5015,Z647,Z647⟩,⟨(R u96 Z1557 96),(R (R Z6738 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R (R Z7589 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531⟩,⟨⟨(R u50 Z896 50),Z5160,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1843 u52 52),(R Z7049 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7815 u123 123),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3827⟩⟩,⟨⟨⟨Z267,Z4779,Z267,Z267⟩,⟨(R u85 Z1189 85),Z5407,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2110,(R (R (R Z7254 u34 34) u74 74) u98 98),Z2110,Z2110⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z481 u9 9),Z4949,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1419 32),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z7445 u34 34) u98 98),Z2295,Z2295⟩,Z3333⟩,⟨⟨Z670,Z5046,Z670,Z670⟩,⟨(R u96 Z1600 96),(R (R Z6839 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7693 u34 34) u89 89) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨Z941,Z5202,Z941,Z941⟩,⟨(R Z1920 u117 117),Z7091,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2796,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1024 116),Z5265,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1996,(R Z7143 u123 123),Z1996,Z1996⟩,(R u118 (R u116 Z2878 116) 118)⟩,⟨⟨Z309,Z4878,Z309,Z309⟩,⟨Z1255,Z5685,Z1255,Z1255⟩,⟨(R (R Z2186 u74 74) u98 98),Z7311,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z562 u67 67),Z4978,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1476,(R (R Z6411 u34 34) u98 98),Z1476,Z1476⟩,⟨Z2335,(R Z7519 u89 89),Z2335,Z2335⟩,Z3427⟩,⟨⟨Z739,Z5083,Z739,Z739⟩,⟨(R u96 Z1647 96),(R (R Z6922 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7739 u34 34) u98 98) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3697⟩⟩,⟨⟨⟨Z160,Z4496,Z160,Z160⟩,⟨(R (R Z1119 u21 21) u54 54),Z5328,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2025,(R Z7185 u74 74),Z2025,Z2025⟩,Z2988⟩,⟨⟨Z354,Z4916,Z354,Z354⟩,⟨Z1333,Z5819,Z1333,Z1333⟩,⟨Z2226,(R (R Z7355 u34 34) u98 98),Z2226,Z2226⟩,Z3252⟩,⟨⟨(R Z617 u74 74),Z5000,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),(R (R Z6557 u34 34) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R Z7544 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z775,Z5129,Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6999 u34 34) u98 98) u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R (R Z7768 u34 34) u98 98) u123 123),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4756,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u118 Z1140 118),Z5380,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2064 112),(R Z7220 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3075⟩,⟨⟨(R u65 Z447 65),Z4936,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,(R Z6034 u74 74),Z1380,Z1380⟩,⟨(R u48 Z2260 48),Z7403,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3317⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨(R u96 Z1561 96),Z6765,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7595 u34 34) u98 98) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3559⟩,⟨⟨(R u50 Z901 50),Z5174,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1852 116),(R Z7057 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7828 u123 123),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3832⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4812,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1199,Z5436,Z1199,Z1199⟩,⟨Z2130,(R Z7261 u74 74),Z2130,Z2130⟩,Z3134⟩,⟨⟨Z518,Z4953,Z518,Z518⟩,⟨(R u32 Z1426 32),(R Z6230 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2308,(R (R (R Z7451 u34 34) u98 98) u123 123),Z2308,Z2308⟩,Z3341⟩,⟨⟨Z678,Z5058,Z678,Z678⟩,⟨(R u96 Z1604 96),(R (R Z6845 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R Z7697 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3645⟩,⟨⟨Z967,Z5211,Z967,Z967⟩,⟨(R Z1946 u34 34),(R (R (R Z7118 u34 34) u89 89) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R Z2809 u51 51) u53 53),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z5273,Z1029,Z1029⟩,⟨Z2009,(R Z7156 u123 123),Z2009,Z2009⟩,(R u113 Z2936 113)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4892,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2191,(R Z7318 u123 123),Z2191,Z2191⟩,(R u118 Z3192 118)⟩,⟨⟨Z567,Z4985,Z567,Z567⟩,⟨(R u85 Z1500 85),Z6438,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2339,(R (R Z7523 u34 34) u98 98),Z2339,Z2339⟩,Z3434⟩,⟨⟨Z748,Z5091,Z748,Z748⟩,⟨(R u96 Z1651 96),(R (R Z6949 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R (R Z7745 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3704⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4676,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5339,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2029,(R Z7202 u74 74),Z2029,Z2029⟩,(R Z2996 u114 114)⟩,⟨⟨Z366,Z4924,Z366,Z366⟩,⟨(R Z1355 u89 89),Z5958,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2237,(R (R Z7361 u34 34) u98 98),Z2237,Z2237⟩,(R Z3260 u123 123)⟩,⟨⟨Z628,Z5006,Z628,Z628⟩,⟨(R u32 Z1533 32),(R (R (R Z6562 u34 34) u98 98) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z7550 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5139,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,(R Z7034 u123 123),Z1808,Z1808⟩,⟨(R u116 Z2659 116),(R Z7794 u123 123),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4766,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1175 85),Z5395,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3093 116)⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨(R (R Z1408 u89 89) u123 123),(R (R Z6062 u34 34) u98 98),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2274 112),Z7410,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨Z658,Z5031,Z658,Z658⟩,⟨(R u32 Z1576 32),Z6793,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z7603 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨Z920,Z5186,Z920,Z920⟩,⟨Z1871,Z7065,Z1871,Z1871⟩,(R u118 Z2776 118),Z3855⟩⟩,⟨⟨⟨Z289,Z4824,Z289,Z289⟩,⟨(R u32 Z1215 32),Z5543,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,(R Z7274 u74 74),Z2135,Z2135⟩,Z3144⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4960,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z6258,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z7492,Z2314,Z2314⟩,Z3375⟩,⟨⟨Z692,Z5064,Z692,Z692⟩,⟨(R u96 Z1608 96),(R Z6854 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7705 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3652⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5230,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1954,(R Z7124 u89 89),Z1954,Z1954⟩,Z2823,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26040 ok26040)
