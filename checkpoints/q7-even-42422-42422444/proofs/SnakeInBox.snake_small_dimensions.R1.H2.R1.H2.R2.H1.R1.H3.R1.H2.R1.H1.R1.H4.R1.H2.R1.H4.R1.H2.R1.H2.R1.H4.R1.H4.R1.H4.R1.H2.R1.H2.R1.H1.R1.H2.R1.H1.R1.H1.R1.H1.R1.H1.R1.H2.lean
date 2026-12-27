import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26268 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 954876383787122766) (lf 1335435) (lf 1335435)) (node (lf 135252279746726) (lf 1107976775717404694) (lf 135252279746726) (lf 135252279746726)) (lf 6376087639) (lf 3244331)) (node (node (lf 96766755192972) (lf 13557047370) (lf 96766755192972) (lf 96766755192972)) (node (lf 17114325179) (lf 9002920919765170602010) (lf 17114325179) (lf 17114325179)) (lf 68726792233005) (lf 3178857)) (node (node (lf 103914386186381) (lf 1062926485121433612) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679437) (lf 7453367402570055188518) (lf 1679437) (lf 1679437)) (lf 69826975260727) (lf 954870333587488792)) (node (node (lf 26941055082509) (lf 1098959680723664916) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416787) (lf 134154512400466) (lf 16443416787) (lf 16443416787)) (lf 16980549821) (lf 1116987276527599660))) (node (node (node (lf 109962438312073) (lf 1080983770423492698) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622745) (lf 945866977925742614) (lf 12416622745) (lf 12416622745)) (lf 15705063586) (lf 3440961)) (node (node (lf 46732801155093) (lf 9126985736) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663171) (lf 107756703268900) (lf 1663171) (lf 1663171)) (lf 8523751471) (lf 3506545)) (node (node (lf 270361) (lf 115458116829196) (lf 270361) (lf 270361)) (node (lf 13758931085) (lf 14093533226) (lf 13758931085) (lf 13758931085)) (lf 66528440393817) (lf 918841536836894748)) (node (node (lf 3154436111) (lf 91269397528596) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 9224281871739832057924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619) (lf 927840490224205876))) (node (node (node (lf 112709673787531) (lf 8855364991469339918380) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705688218) (lf 8707610884998695272474) (lf 137451705688218) (lf 137451705688218)) (lf 66527500509225) (lf 3162443)) (node (node (lf 13745439023113) (lf 129751499767816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468229559387799623) (lf 891820483057057828) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 132506990739632) (lf 3375485)) (node (node (lf 1384489) (lf 81373390077966) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 1098989367538040874) (lf 5436465229) (lf 5436465229)) (lf 69827377979451) (lf 900827138461597726)) (node (node (lf 7583703081) (lf 129752305074196) (lf 7583703081) (lf 7583703081)) (lf 8120901657) (lf 3293455) (lf 918836589504331834))) (node (node (node (lf 113810124972175) (lf 1098959680723755028) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058221) (lf 115459056353306) (lf 12685058221) (lf 12685058221)) (lf 7315742795) (lf 3391835)) (node (node (lf 6107160603) (lf 9224038646573628030988) (lf 6107160603) (lf 6107160603)) (node (lf 128106595131529) (lf 1126034055449444388) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 918823943845543952)) (node (node (lf 1044936280432255142) (lf 1062927584633110542) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7718264915) (lf 137452107808836) (lf 7718264915) (lf 7718264915)) (lf 1144052860663316666) (lf 927848736896958504)) (node (node (lf 11363464596172608667668) (lf 1044919782924828694) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 138003407855819) (lf 3522847) (lf 1117002669690388552)))) (node (node (node (node (lf 22541666230281) (lf 963886881576763476) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655849) (lf 137447141097494) (lf 3825655849) (lf 3825655849)) (lf 6376054815) (lf 3375413)) (node (node (lf 221205) (lf 16375513121) (lf 221205) (lf 221205)) (node (lf 12819226783) (lf 9002956948562189631514) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845393964) (lf 3244397)) (node (node (lf 12684861581) (lf 7231871351402665394188) (lf 12684861581) (lf 12684861581)) (node (lf 42336231399437) (lf 7453376409769309945894) (lf 42336231399437) (lf 42336231399437)) (lf 113038991888536552793096246) (lf 1134996726496591896)) (node (node (lf 130304812884109) (lf 8707556838504631844884) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319253) (lf 134155988795496) (lf 134704470319253) (lf 134704470319253)) (lf 8523833463) (lf 837765199141748782))) (node (node (node (lf 13624254603) (lf 1144034163059310682) (lf 13624254603) (lf 13624254603)) (node (lf 16711622809) (lf 882790193923653658) (lf 16711622809) (lf 16711622809)) (lf 7047274535) (lf 3547567)) (node (node (lf 117110136348821) (lf 747672307753074696) (lf 117110136348821) (lf 117110136348821)) (node (lf 178125984563269) (lf 129749620178980) (lf 178125984563269) (lf 178125984563269)) (lf 13503584177088205996078) (lf 3211639)) (node (node (lf 160531650773029) (lf 135249326424076) (lf 160531650773029) (lf 160531650773029)) (node (lf 1695823) (lf 16509747242) (lf 1695823) (lf 1695823)) (lf 113643749955258445950812216) (lf 954870333855924252)) (node (node (lf 104465417232550) (lf 9224119715764967358484) (lf 104465417232550) (lf 104465417232550)) (node (lf 16510542034) (lf 9076707920249398837318) (lf 16510542034) (lf 16510542034)) (lf 3482023) (lf 1080962877555081268))) (node (node (node (lf 112711552966797) (lf 9150512897748741242926) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 882790193923702810) (lf 4094124061) (lf 4094124061)) (lf 13282196222757367775272) (lf 3342667)) (node (node (lf 101715094446217) (lf 639588115316588556) (lf 101715094446217) (lf 101715094446217)) (node (lf 117661570228418) (lf 1098986069003108388) (lf 117661570228418) (lf 117661570228418)) (lf 8255365235) (lf 3473789)) (node (node (lf 57727112241189) (lf 84671925010446) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965261) (lf 1098993765584617514) (lf 7583965261) (lf 7583965261)) (lf 69827243696219) (lf 963877533244899358)) (node (node (lf 11879702673) (lf 8707745989688981749780) (lf 11879702673) (lf 11879702673)) (lf 67626072694859) (lf 3457297) (lf 981891933633462330))) (node (node (node (lf 927837190414786698) (lf 10335035418) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091053) (lf 135250265948186) (lf 16980091053) (lf 16980091053)) (lf 876587) (lf 3408225)) (node (node (lf 837756402579759242) (lf 84671790792716) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 127556839309448) (lf 1062940778772643878) (lf 127556839309448) (lf 127556839309448)) (lf 139104933028053) (lf 981891930814890000)) (node (node (lf 32438747504683) (lf 111060204470286) (lf 32438747504683) (lf 32438747504683)) (node (lf 117661972979906) (lf 129755660517446) (lf 117661972979906) (lf 117661972979906)) (lf 68727732084845) (lf 1134999476013858856)) (node (node (lf 134153036562613) (lf 2818867222) (lf 134153036562613) (lf 134153036562613)) (lf 1126020317460381850) (lf 3309861) (lf 927853684363739212)))) (node (node (node (node (lf 1188989886728962057) (lf 1135023665269669972) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639541) (lf 14093533206) (lf 8120639541) (lf 8120639541)) (lf 729121) (lf 3359035)) (node (node (lf 679963) (lf 1098993765584617505) (lf 679963) (lf 679963)) (node (lf 1564857) (lf 9076861018447473901594) (lf 1564857) (lf 1564857)) (lf 1135039063399416012) (lf 3244399)) (node (node (lf 86441664369572614550798350) (lf 891789696731267084) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249124497688531337228) (lf 9224281855247157641254) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 136905775308983) (lf 774708756574732316)) (node (node (lf 129754989961356) (lf 9932406804) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470204565) (lf 135255768875116) (lf 134704470204565) (lf 134704470204565)) (lf 17114808510) (lf 927848737299611694))) (node (node (node (lf 1155085) (lf 1144052856904466556) (lf 1155085) (lf 1155085)) (node (lf 67624193450027) (lf 1098962979258662938) (lf 67624193450027) (lf 67624193450027)) (lf 7986798663) (lf 3293509)) (node (node (lf 116560313417877) (lf 9127149576) (lf 116560313417877) (lf 116560313417877)) (node (lf 112163609419970) (lf 13288128548) (lf 112163609419970) (lf 112163609419970)) (lf 7584194665) (lf 3424633)) (node (node (lf 30239724216359) (lf 9002893890470824935436) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 1062957271447273514) (lf 6375989323) (lf 6375989323)) (lf 136905775456441) (lf 1080953531236483100)) (node (node (lf 1450033) (lf 1062930883167993876) (lf 1450033) (lf 1450033)) (node (lf 5973401673) (lf 9224435001823744327762) (lf 5973401673) (lf 5973401673)) (lf 3293449) (lf 900827140072210486))) (node (node (node (lf 918828892453707914) (lf 9396297740) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107765) (lf 1044919782924959770) (lf 8389107765) (lf 8389107765)) (lf 136904835670185) (lf 3293523)) (node (node (lf 1269787) (lf 5682263784414951669772) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 945866977925742628) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867123) (lf 734170311808974864)) (node (node (lf 89464347826477860678582280) (lf 1044913185855143950) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965201) (lf 1126034055449444394) (lf 7583965201) (lf 7583965201)) (lf 114248139091603013227069530) (lf 1135014319085289502)) (node (node (lf 16174686381) (lf 8560235087493820203028) (lf 16174686381) (lf 16174686381)) (lf 12765696389844703002650) (lf 3490073) (lf 1135014320964337722))) (node (node (node (lf 82208726765350394861289480) (lf 1125984577425514522) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341791) (lf 8707745992987516633114) (lf 4228341791) (lf 4228341791)) (lf 16846266603) (lf 3514795)) (node (node (lf 1286173) (lf 8707556834106585333772) (lf 1286173) (lf 1286173)) (node (lf 1486246156383649867) (lf 111061815083046) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 138555110105300) (lf 756694357796782104)) (node (node (lf 1417261) (lf 134149948997646) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 115462277578826) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227553852) (lf 837764099630121004)) (node (node (lf 65424767508519) (lf 115454224138262) (lf 65424767508519) (lf 65424767508519)) (lf 1794205) (lf 3227943) (lf 963882483530252364)))) (node (node (node (node (lf 110512261243017) (lf 1135024764781297750) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639145) (lf 16509747222) (lf 12416639145) (lf 12416639145)) (lf 942187) (lf 3506491)) (node (node (lf 5704491029) (lf 8559919828922833928200) (lf 5704491029) (lf 5704491029)) (node (lf 1515697) (lf 9224480007033692536858) (lf 1515697) (lf 1515697)) (lf 1135039063399170220) (lf 3342703)) (node (node (lf 12751986842) (lf 1125976880844193804) (lf 12751986842) (lf 12751986842)) (node (lf 15906480331) (lf 9224317884044176670758) (lf 15906480331) (lf 15906480331)) (lf 136356019486902) (lf 837759151358033948)) (node (node (lf 25841409253391) (lf 1062930883167944724) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 137455463252086) (lf 65426781003847) (lf 65426781003847)) (lf 1056889) (lf 1135002774548742190))) (node (node (node (lf 42334217805837) (lf 7600896313666168111132) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 91269800181786) (lf 138001528610971) (lf 138001528610971)) (lf 62129454243913) (lf 3227975)) (node (node (lf 5838725143) (lf 108860778528776) (lf 5838725143) (lf 5838725143)) (node (lf 47834058006599) (lf 15838576676) (lf 47834058006599) (lf 47834058006599)) (lf 132507057856689) (lf 3219847)) (node (node (lf 1324114369164197927) (lf 9003074034455920082956) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 13893189830) (lf 1126008766681628714) (lf 13893189830) (lf 13893189830)) (lf 136905574121656) (lf 1144003926019784732)) (node (node (lf 7583703087) (lf 108861583835156) (lf 7583703087) (lf 7583703087)) (lf 8120901717) (lf 3293453) (lf 963877534855512118))) (node (node (node (lf 1215997190170869775) (lf 9932382228) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12685107381) (lf 1125984577425588250) (lf 12685107381) (lf 12685107381)) (lf 136355079848104) (lf 3539285)) (node (node (lf 3959660571) (lf 81373255860236) (lf 3959660571) (lf 3959660571)) (node (lf 99135164195684672269221896) (lf 1098993765584617508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 64329148440629) (lf 774708755769425936)) (node (node (lf 128105521160359) (lf 7748380186566983991310) (lf 128105521160359) (lf 128105521160359)) (node (lf 6107603027) (lf 127556503011396) (lf 6107603027) (lf 6107603027)) (lf 139105067163867) (lf 900827139132686376)) (node (node (lf 1482805) (lf 84665214124054) (lf 1482805) (lf 1482805)) (lf 14698569883) (lf 3473693) (lf 927851487487967304))) (node (node (node (lf 79724190736521) (lf 134149076582436) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 7748524308352129875994) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3228003)) (node (node (lf 10478020867438799962124) (lf 891789696731217932) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8043708269824413548682) (lf 134151559610406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543) (lf 878304192119652376)) (node (node (lf 24741897609229) (lf 693635708220522516) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 135253487173706) (lf 64327135043605) (lf 64327135043605)) (lf 16980599021) (lf 954857689941966892)) (node (node (lf 135802505322663) (lf 891803990382395414) (lf 135802505322663) (lf 135802505322663)) (lf 2072781) (lf 3424553) (lf 1117004868713644108))))) (node (node (node (node (node (lf 1597579) (lf 963883583041880142) (lf 1597579) (lf 1597579)) (node (lf 135252682399910) (lf 1125991174495322134) (lf 135252682399910) (lf 135252682399910)) (lf 6376087631) (lf 3309867)) (node (node (lf 96766755192968) (lf 14093533217) (lf 96766755192968) (lf 96766755192968)) (node (lf 12819292335) (lf 9224281848650087874586) (lf 12819292335) (lf 12819292335)) (lf 13429788193594314408012) (lf 3211625)) (node (node (lf 10537361549) (lf 1125976880844144652) (lf 10537361549) (lf 10537361549)) (node (lf 44535388921925) (lf 7748515307749944885286) (lf 44535388921925) (lf 44535388921925)) (lf 69826975031351) (lf 981874339165716504)) (node (node (lf 59926403915789) (lf 84672327663636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 135254024044626) (lf 14295916693) (lf 14295916693)) (lf 16980484285) (lf 1135001675037114412))) (node (node (node (lf 900812294652559497) (lf 1117012565295038554) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622837) (lf 1098993765584617494) (lf 16711622837) (lf 16711622837)) (lf 860263) (lf 3473729)) (node (node (lf 46732801187861) (lf 693629112224530440) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 108856349114404) (lf 1728707) (lf 1728707)) (lf 7583948847) (lf 3539313)) (node (node (lf 270353) (lf 127552744914956) (lf 270353) (lf 270353)) (node (lf 130305886822541) (lf 15570108458) (lf 130305886822541) (lf 130305886822541)) (lf 66528440295513) (lf 927831143905607708)) (node (node (lf 97318524477583) (lf 7231871355800711905300) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116164807) (lf 8707809066472044118084) (lf 135804116164807) (lf 135804116164807)) (lf 3318163) (lf 954862087988478004))) (node (node (node (lf 95118293082253) (lf 9371927868729675431980) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548349) (lf 9076545766473557393434) (lf 1548349) (lf 1548349)) (lf 13282196226605860044872) (lf 3195211)) (node (node (lf 84628054252200188107210772) (lf 134149546344456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 909834881834975268) (lf 118211393167559) (lf 118211393167559)) (lf 7986913395) (lf 3391869)) (node (node (lf 26940786663461) (lf 9529638926) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 1107996566926999594) (lf 5436465225) (lf 5436465225)) (lf 68727732068443) (lf 918823944785068062)) (node (node (lf 7583703057) (lf 134150351650836) (lf 7583703057) (lf 7583703057)) (lf 1794139) (lf 3326223) (lf 954865386523361338))) (node (node (node (lf 113811198713999) (lf 270358) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058205) (lf 127553684439066) (lf 12685058205) (lf 12685058205)) (lf 7315742763) (lf 3539291)) (node (node (lf 50031738740763) (lf 9395421196) (lf 50031738740763) (lf 50031738740763)) (node (lf 127556839325892) (lf 11140415526) (lf 127556839325892) (lf 127556839325892)) (lf 13724936103172250681396) (lf 927848735286345744)) (node (node (lf 1044931881915957384) (lf 1125977980355821582) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12470512453668972429395) (lf 111063962566726) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1135045110511911098) (lf 954855490918711336)) (node (node (lf 11363716799950966136852) (lf 1062934181702746134) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 120410684874907) (lf 3178789) (lf 1135017068199903304)))) (node (node (node (node (lf 40134926016521) (lf 981901277938794580) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639543) (lf 13153894422) (lf 8120639543) (lf 8120639543)) (lf 6375989279) (lf 3391797)) (node (node (lf 679957) (lf 16778215457) (lf 679957) (lf 679957)) (node (lf 17114325151) (lf 9076743924857162055706) (lf 17114325151) (lf 17114325151)) (lf 132507057873101) (lf 3309933)) (node (node (lf 1302559) (lf 8707610877302113878028) (lf 1302559) (lf 1302559)) (node (lf 59928551710733) (lf 7748524314949199642662) (lf 59928551710733) (lf 59928551710733)) (lf 113039213249465437307715638) (lf 734173611149213724)) (node (node (lf 103365905588364) (lf 9002704743684521541652) (lf 103365905588364) (lf 103365905588364)) (node (lf 16443416773) (lf 135255500439656) (lf 16443416773) (lf 16443416773)) (lf 8523800671) (lf 900827139535339566))) (node (node (node (lf 10403045515) (lf 1135039058432458864) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 909811792090529818) (lf 1531963) (lf 1531963)) (lf 974951) (lf 3178821)) (node (node (lf 98966516727957) (lf 91268592222216) (lf 98966516727957) (lf 98966516727957)) (node (lf 178126521434181) (lf 134148203560996) (lf 178126521434181) (lf 178126521434181)) (lf 13503521123394619293742) (lf 3252619)) (node (node (lf 160532187643941) (lf 137448349712396) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535523139655) (lf 16778215466) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445145505848) (lf 963859940924637212)) (node (node (lf 96768768655502) (lf 9932455956) (lf 96768768655502) (lf 96768768655502)) (node (lf 16510542022) (lf 9224317903835385970762) (lf 16510542022) (lf 16510542022)) (lf 3514795) (lf 1116991674574110772))) (node (node (node (lf 774704907479523466) (lf 8043708259921224646714) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107771) (lf 891797393312661530) (lf 8389107771) (lf 8389107771)) (lf 136905372803273) (lf 3391821)) (node (node (lf 12349284500) (lf 639588115719241740) (lf 12349284500) (lf 12349284500)) (node (lf 1646665) (lf 909835981346619428) (lf 1646665) (lf 1646665)) (lf 7986896979) (lf 3506557)) (node (node (lf 31338833174537) (lf 78068144439310) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448785) (lf 1126015363751493674) (lf 5436448785) (lf 5436448785)) (lf 69827243696187) (lf 981874339568369694)) (node (node (lf 16174686383) (lf 7748542319452104507412) (lf 16174686383) (lf 16174686383)) (lf 50033349713947) (lf 3490065) (lf 1080966176089964602))) (node (node (node (lf 927837191354310794) (lf 10335821850) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564735) (lf 137449289236506) (lf 1564735) (lf 1564735)) (lf 8255266891) (lf 3440993)) (node (node (lf 981871590655615114) (lf 7231817308207136849932) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1663051) (lf 1107976775717437478) (lf 1663051) (lf 1663051)) (lf 139104933028021) (lf 1116982327450206224)) (node (node (lf 1342130966160048171) (lf 115458251046926) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 119860996235458) (lf 134153707094086) (lf 119860996235458) (lf 119860996235458)) (lf 68727329366077) (lf 783720904101576748)) (node (node (lf 134152768102548) (lf 294934) (lf 134152768102548) (lf 134152768102548)) (lf 1794261) (lf 3326245) (lf 927853686511222860)))) (node (node (node (node (lf 92919001391241) (lf 1135023667417153620) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639529) (lf 15570108438) (lf 8120639529) (lf 8120639529)) (lf 12987084340326780502048) (lf 3391803)) (node (node (lf 1220629) (lf 5682227753418909384712) (lf 1220629) (lf 1220629)) (node (lf 1564849) (lf 9224434971037418749978) (lf 1564849) (lf 1564849)) (lf 1135039063399415980) (lf 3260783)) (node (node (lf 105014032031887) (lf 909804095509184524) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980293) (lf 8560235097389424853030) (lf 13758980293) (lf 13758980293)) (lf 140204310192311) (lf 783715955829489692)) (node (node (lf 1433647) (lf 882786895388770324) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 137454792163436) (lf 1761367) (lf 1761367)) (lf 17114775742) (lf 954858789453594670))) (node (node (node (lf 24740957921293) (lf 7527046280379342618640) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924883483) (lf 1107970178647621658) (lf 67623924883483) (lf 67623924883483)) (lf 7986798631) (lf 3342661)) (node (node (lf 30238650343447) (lf 1098953083654062088) (lf 30238650343447) (lf 30238650343447)) (node (lf 116561655931074) (lf 13556596772) (lf 116561655931074) (lf 116561655931074)) (lf 7584194641) (lf 3449251)) (node (node (lf 56628003282983) (lf 8707754992490189996044) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214671) (lf 1098986069003108394) (lf 5302214671) (lf 5302214671)) (lf 136905641238713) (lf 1116982328255512604)) (node (node (lf 3288719405) (lf 1098959680723828756) (lf 3288719405) (lf 3288719405)) (node (lf 8120901719) (lf 9224471044914414518380) (lf 8120901719) (lf 8120901719)) (lf 3326217) (lf 918834390481076278))) (node (node (node (lf 1171471) (lf 9529729038) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1062934181702877210) (lf 4094009373) (lf 4094009373)) (lf 136355549880520) (lf 3391829)) (node (node (lf 2080612379) (lf 666609713080860684) (lf 2080612379) (lf 2080612379)) (node (lf 40136939708425) (lf 1062960569982205988) (lf 40136939708425) (lf 40136939708425)) (lf 66528306159669) (lf 878285499884830736)) (node (node (lf 97318121824393) (lf 1062927584633061390) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 108864805060676) (lf 1728595) (lf 1728595)) (lf 114248139091603013227069498) (lf 774711505823563816)) (node (node (lf 11879653521) (lf 8707809040083765051412) (lf 11879653521) (lf 11879653521)) (lf 12765696389844702937114) (lf 3375389) (lf 1144016570873266234))) (node (node (node (lf 82209907429036952849072140) (lf 1125984577896005658) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 9002893898167406329882) (lf 8523341883) (lf 8523341883)) (lf 15906726091) (lf 3539297)) (node (node (lf 15944730714125) (lf 9224065668171392303116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1486246157188956235) (lf 115459861659686) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 138555110105268) (lf 774708756306296856)) (node (node (lf 26941055131685) (lf 135249460641806) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 127556905664586) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025498824900668) (lf 900814494413422636)) (node (node (lf 65425170161703) (lf 127550328438806) (lf 65425170161703) (lf 65425170161703)) (lf 1745101) (lf 3260711) (lf 981896879892283468)))) (node (node (node (node (lf 92369178460297) (lf 1135024766928781398) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639129) (lf 16778215446) (lf 12416639129) (lf 12416639129)) (lf 194621209395302) (lf 3350935)) (node (node (lf 5704687637) (lf 78074452492296) (lf 5704687637) (lf 5704687637)) (node (lf 104466222612656) (lf 11140382756) (lf 104466222612656) (lf 104466222612656)) (lf 7584178223) (lf 3408241)) (node (node (lf 12751986830) (lf 107761535320076) (lf 12751986830) (lf 12751986830)) (node (lf 13758980237) (lf 13153894442) (lf 13758980237) (lf 13758980237)) (lf 139654554370230) (lf 900809546141335580)) (node (node (lf 3154468903) (lf 1098959680723779604) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 7748542345840383574084) (lf 47834326425623) (lf 47834326425623)) (lf 1056881) (lf 837768497676632116))) (node (node (node (lf 1206988891270283277) (lf 7600842277067709333544) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 104466222637210) (lf 7231871359099246788634) (lf 104466222637210) (lf 104466222637210)) (lf 62129454243881) (lf 3293511)) (node (node (lf 5838921751) (lf 111059801817096) (lf 5838921751) (lf 5838921751)) (node (lf 1468220762757857351) (lf 16375513124) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16175169768) (lf 3244411)) (node (node (lf 95668787273890) (lf 9224434963340837355532) (lf 95668787273890) (lf 95668787273890)) (node (lf 13893189774) (lf 945866977925742634) (lf 13893189774) (lf 13893189774)) (lf 2056315) (lf 774708756708950046)) (node (node (lf 3288703017) (lf 111060607123476) (lf 3288703017) (lf 3288703017)) (lf 5973385241) (lf 3326221) (lf 981884785264377910))) (node (node (node (lf 1216014783430656015) (lf 9933168660) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685107373) (lf 107762474844186) (lf 12685107373) (lf 12685107373)) (lf 1925227) (lf 3359063)) (node (node (lf 6107144219) (lf 7231790286609372577804) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147973) (lf 1126015363751493668) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867093) (lf 810737552788455440)) (node (node (lf 128104447402121) (lf 9224119712466432475150) (lf 128104447402121) (lf 128104447402121)) (node (lf 7718215763) (lf 129755526299716) (lf 7718215763) (lf 7718215763)) (lf 140204578660539) (lf 918826693899681832)) (node (node (lf 64325255864357) (lf 10334978070) (lf 64325255864357) (lf 64325255864357)) (lf 16846119115) (lf 3490077) (lf 954873083104755784))) (node (node (node (lf 97316511015053) (lf 11140382753) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325111) (lf 8560181047596826542106) (lf 12819325111) (lf 12819325111)) (lf 68727060930637) (lf 3260771)) (node (node (lf 10478020867438799912972) (lf 909804095509135372) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8634004080183119200394) (lf 135251071254566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69827109511223) (lf 900809545872900120)) (node (node (lf 59926403964965) (lf 9932292116) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308436063486623764) (lf 137452510462026) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139105067180221) (lf 963864889196724268)) (node (node (lf 104465954168998) (lf 945847186716147734) (lf 104465954168998) (lf 104465954168998)) (lf 1679517) (lf 3522857) (lf 1135019267223158860))))) (node (node (node (node (node (lf 13020446858) (lf 1135020366734786638) (lf 13020446858) (lf 13020446858)) (node (lf 1515577) (lf 344086) (lf 1515577) (lf 1515577)) (lf 6376087583) (lf 3326251)) (node (node (lf 96766755176584) (lf 14093918290) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819292319) (lf 8560235090792355086362) (lf 12819292319) (lf 12819292319)) (lf 13429788193594314407980) (lf 3309929)) (node (node (lf 10537312397) (lf 747674506776330252) (lf 10537312397) (lf 10537312397)) (node (lf 59928820162635) (lf 8707745999584586399782) (lf 59928820162635) (lf 59928820162635)) (lf 113039213253971786519593046) (lf 981891931351760920)) (node (node (lf 90673421238059478307651596) (lf 7231817312605183361044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704470319301) (lf 137453047332946) (lf 134704470319301) (lf 134704470319301)) (lf 1139548161054703804) (lf 1144008874291871788))) (node (node (node (lf 9597722763) (lf 1117012567442522202) (lf 9597722763) (lf 9597722763)) (node (lf 12416524441) (lf 84665214205978) (lf 12416524441) (lf 12416524441)) (lf 7986815079) (lf 3506497)) (node (node (lf 99516339658901) (lf 84671522357256) (lf 99516339658901) (lf 99516339658901)) (node (lf 1613893) (lf 111055640805412) (lf 1613893) (lf 1613893)) (lf 8523472943) (lf 3178869)) (node (node (lf 1368227) (lf 129751768203276) (lf 1368227) (lf 1368227)) (node (lf 15906480269) (lf 15838576682) (lf 15906480269) (lf 15906480269)) (lf 66528440295481) (lf 927848736091652124)) (node (node (lf 105015105872015) (lf 7748380189865518874644) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254360342726) (lf 9224317900536851087428) (lf 135254360342726) (lf 135254360342726)) (lf 3350935) (lf 954870335466537012))) (node (node (node (lf 112710479126669) (lf 7600869301964008489006) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124085) (lf 9224119719063502241818) (lf 4094124085) (lf 4094124085)) (lf 13282196226605860044840) (lf 3244363)) (node (node (lf 84628054252200188107210760) (lf 135249057988616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113263121064130) (lf 945863679390810148) (lf 113263121064130) (lf 113263121064130)) (lf 8255348851) (lf 3416479)) (node (node (lf 31338833174565) (lf 945833992576483342) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965263) (lf 1126010965704917034) (lf 7583965263) (lf 7583965263)) (lf 68727732068411) (lf 918841536971112478)) (node (node (lf 11879702701) (lf 135249863294996) (lf 11879702701) (lf 11879702701)) (lf 52232909905995) (lf 3408145) (lf 963872585778118714))) (node (node (node (lf 783713206245908618) (lf 1056790) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091061) (lf 129752707727386) (lf 16980091061) (lf 16980091061)) (lf 1007723) (lf 3318163)) (node (node (lf 6107389979) (lf 693631310845132812) (lf 6107389979) (lf 6107389979)) (node (lf 110514207752328) (lf 882796790993469478) (lf 110514207752328) (lf 110514207752328)) (lf 13724918087124272185396) (lf 954852740864573456)) (node (node (lf 1044936279962468488) (lf 107761669537806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953392339) (lf 115462009143366) (lf 120410953392339) (lf 120410953392339)) (lf 1144052309766652090) (lf 981877088682983464)) (node (node (lf 134702591025301) (lf 1098962979258581014) (lf 134702591025301) (lf 134702591025301)) (lf 138003407855771) (lf 3195173) (lf 1135017070347386952)))) (node (node (node (node (lf 40134926082057) (lf 981901280086278228) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639465) (lf 13288128534) (lf 3825639465) (lf 3825639465)) (lf 8523603999) (lf 3424565)) (node (node (lf 221207) (lf 945863679390810145) (lf 221207) (lf 221207)) (node (lf 96718788214909369626001440) (lf 9224317877447106904090) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139104396091565) (lf 3342701)) (node (node (lf 17044242358287) (lf 9395585036) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928551661581) (lf 9076689888258703278118) (lf 59928551661581) (lf 59928551661581)) (lf 140204444672215) (lf 878288799225069596)) (node (node (lf 129754989985965) (lf 9224065672569438814228) (lf 129754989985965) (lf 129754989985965)) (node (lf 14295802005) (lf 137454523727976) (lf 14295802005) (lf 14295802005)) (lf 8523800639) (lf 918829992434565166))) (node (node (node (lf 13624270987) (lf 1135043456478969976) (lf 13624270987) (lf 13624270987)) (node (lf 33539064422427) (lf 945840589646364698) (lf 33539064422427) (lf 33539064422427)) (lf 843847) (lf 3195205)) (node (node (lf 116558702772373) (lf 7748380183268449107976) (lf 116558702772373) (lf 116558702772373)) (node (lf 178126521466949) (lf 137447141097508) (lf 178126521466949) (lf 178126521466949)) (lf 13503584173789402480686) (lf 3277175)) (node (node (lf 160532187676709) (lf 7748515293456293724172) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302214727) (lf 909834881834975274) (lf 5302214727) (lf 5302214727)) (lf 113643749955257345633878072) (lf 963877533110681628)) (node (node (lf 104465417232526) (lf 882786895388819476) (lf 104465417232526) (lf 104465417232526)) (node (lf 135254360342726) (lf 9224434997425697816650) (lf 135254360342726) (lf 135254360342726)) (lf 3547567) (lf 1135006073083625524))) (node (node (node (lf 918820095555379338) (lf 76968230133772) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094074925) (lf 909811792090578970) (lf 4094074925) (lf 4094074925)) (lf 136905372803241) (lf 3440973)) (node (node (lf 12349284488) (lf 78074720927756) (lf 12349284488) (lf 12349284488)) (node (lf 44535120453701) (lf 1062958370958917668) (lf 44535120453701) (lf 44535120453701)) (lf 8255332435) (lf 3539325)) (node (node (lf 57727112224777) (lf 9529753614) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 1099008059235991594) (lf 7583965257) (lf 7583965257)) (lf 69827243499579) (lf 981891931754414110)) (node (node (lf 11879686313) (lf 8707773011286746021908) (lf 11879686313) (lf 11879686313)) (lf 67626072694811) (lf 3408153) (lf 1116994973108994106))) (node (node (node (lf 1187857) (lf 1107970178647597082) (lf 1187857) (lf 1187857)) (node (lf 4228341815) (lf 7453367395972985421850) (lf 4228341815) (lf 4228341815)) (lf 8255266859) (lf 3473761)) (node (node (lf 981886983818403978) (lf 7453178237092054122508) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 50033081294923) (lf 107763280150566) (lf 50033081294923) (lf 50033081294923)) (lf 136905641074869) (lf 1134996725959720976)) (node (node (lf 1342130966965354539) (lf 127552879132686) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 119861130453186) (lf 135253218738246) (lf 119861130453186) (lf 119861130453186)) (lf 14020102025499227619436) (lf 810742501865848876)) (node (node (lf 134153036538004) (lf 107756703219734) (lf 134153036538004) (lf 134153036538004)) (lf 1794253) (lf 3162407) (lf 954875282128011340)))) (node (node (node (node (lf 110511187435657) (lf 981902377450422358) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639513) (lf 15838576662) (lf 8120639513) (lf 8120639513)) (lf 876647) (lf 3440955)) (node (node (lf 1946361877) (lf 76974940848136) (lf 1946361877) (lf 1946361877)) (node (lf 1548473) (lf 9076897047244492931098) (lf 1548473) (lf 1548473)) (lf 1080994218401956012) (lf 3285391)) (node (node (lf 104464276209806) (lf 945832893065019404) (lf 104464276209806) (lf 104464276209806)) (node (lf 130305886871749) (lf 9002956955159259398182) (lf 130305886871749) (lf 130305886871749)) (lf 139654621749462) (lf 810737553593761820)) (node (node (lf 3288719403) (lf 891794094777729044) (lf 3288719403) (lf 3288719403)) (node (lf 65426915254355) (lf 135256305746036) (lf 65426915254355) (lf 65426915254355)) (lf 1056895) (lf 981880387217866798))) (node (node (node (lf 42333143965709) (lf 8855211853688846254096) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091610) (lf 1125984577425539098) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 6912794663) (lf 3162439)) (node (node (lf 47832447000599) (lf 1125974681820938248) (lf 47832447000599) (lf 47832447000599)) (node (lf 116561924366530) (lf 14093533220) (lf 116561924366530) (lf 116561924366530)) (lf 7584194609) (lf 3506553)) (node (node (lf 1324114368627277863) (lf 8707773006888699510796) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 5302181903) (lf 1126007667169984554) (lf 5302181903) (lf 5302181903)) (lf 136905708437688) (lf 1134996726765027356)) (node (node (lf 3288719401) (lf 1125981278890704916) (lf 3288719401) (lf 3288719401)) (lf 5973401625) (lf 3178765) (lf 918841538581725238))) (node (node (node (lf 25840603766799) (lf 9530515470) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 1098962979258712090) (lf 8389107757) (lf 8389107757)) (lf 136355549880488) (lf 3424597)) (node (node (lf 32437673631771) (lf 6124985642184786214924) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259986953) (lf 1126010965704917028) (lf 57729259986953) (lf 57729259986953)) (lf 68727329415253) (lf 734172510832263184)) (node (node (lf 128104984289447) (lf 91268994875406) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033618231379) (lf 111063828348996) (lf 50033618231379) (lf 50033618231379)) (lf 114248139087094465260372026) (lf 810740302842593320)) (node (node (lf 16174686377) (lf 9003074038853966594068) (lf 16174686377) (lf 16174686377)) (lf 14698569931) (lf 3391773) (lf 918844286085726280))) (node (node (node (lf 82209907429036952849072136) (lf 127550328438817) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309023) (lf 9076680874462378754074) (lf 4228309023) (lf 4228309023)) (lf 16846250187) (lf 3162467)) (node (node (lf 85835946946058649289785356) (lf 9395535884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1486246157188972619) (lf 127554489745446) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 136355885252788) (lf 810737553325326360)) (node (node (lf 59926672416811) (lf 137448483930126) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158293) (lf 129755928952906) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245805) (lf 918828892922937388)) (node (node (lf 65424633159703) (lf 91262283989014) (lf 65424633159703) (lf 65424633159703)) (lf 2072789) (lf 3309863) (lf 981896882039767116)))) (node (node (node (node (lf 109961364504713) (lf 1144031966183538774) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622839) (lf 945863679390810134) (lf 16711622839) (lf 16711622839)) (lf 1925315) (lf 3375425)) (node (node (lf 29139004497941) (lf 81372987424776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1614019) (lf 882796790993436708) (lf 1614019) (lf 1614019)) (lf 7584145455) (lf 3457393)) (node (node (lf 270367) (lf 108861046964236) (lf 270367) (lf 270367)) (node (lf 130305886871693) (lf 13288128554) (lf 130305886871693) (lf 130305886871693)) (lf 2039929) (lf 900827138327379996)) (node (node (lf 4228243499) (lf 1125981278890655764) (lf 4228243499) (lf 4228243499)) (node (lf 65426781003799) (lf 8707773037675025088580) (lf 65426781003799) (lf 65426781003799)) (lf 3187075) (lf 900818892459933748))) (node (node (node (lf 1207006484530069517) (lf 7527109346167288709164) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 137451705696443) (lf 7453232287984164061210) (lf 137451705696443) (lf 137451705696443)) (lf 66528037642281) (lf 3342663)) (node (node (lf 47832447049751) (lf 115457848393736) (lf 47832447049751) (lf 47832447049751)) (node (lf 1468229558850879559) (lf 16509747236) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 16175169712) (lf 3277179)) (node (node (lf 100066833784994) (lf 9224470992137856385036) (lf 100066833784994) (lf 100066833784994)) (node (lf 13893157006) (lf 1044946171204288554) (lf 13893157006) (lf 13893157006)) (lf 69827377979507) (lf 837759151492251678)) (node (node (lf 3288702993) (lf 115458653700116) (lf 3288702993) (lf 3288702993)) (lf 8120901705) (lf 3211535) (lf 1135007172595253302))) (node (node (node (lf 1216014783430770703) (lf 882786895388745748) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107357) (lf 108861986488346) (lf 12685107357) (lf 12685107357)) (lf 893035) (lf 3539287)) (node (node (lf 50031738724379) (lf 7453151215494289850380) (lf 50031738724379) (lf 50031738724379)) (node (lf 110514274869385) (lf 1099005860212703268) (lf 110514274869385) (lf 110514274869385)) (lf 68727597867061) (lf 837759150552727568)) (node (node (lf 128105521160329) (lf 9529802766) (lf 128105521160329) (lf 128105521160329)) (node (lf 6107619411) (lf 134153572876356) (lf 6107619411) (lf 6107619411)) (lf 1144052860663447770) (lf 918841537642201128)) (node (node (lf 64325524299813) (lf 882790193923571734) (lf 64325524299813) (lf 64325524299813)) (lf 14698504347) (lf 3522845) (lf 963880284506996808))) (node (node (node (lf 97316510998665) (lf 11141128230) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325103) (lf 8707755000186771390490) (lf 12819325103) (lf 12819325103)) (lf 68727060930605) (lf 3309923)) (node (node (lf 86322065875085) (lf 945832893064970252) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058123378647646346) (lf 137450094542886) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528440148023) (lf 918823944382414872)) (node (node (lf 59927477723179) (lf 882786895388655636) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308436063486509076) (lf 127557442535506) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16980549869) (lf 981879287706239020)) (node (node (lf 1107989974287311014) (lf 1044926379994693654) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 2072733) (lf 3162411) (lf 1135019269370642508))))) (node (node (node (node (node (lf 1122313) (lf 1135020368882270286) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 134148203560982) (lf 3825655861) (lf 3825655861)) (lf 6376054863) (lf 3457325)) (node (node (lf 188437) (lf 15570108449) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 8707809043382299934746) (lf 17114325175) (lf 17114325175)) (lf 13429734148749316948012) (lf 3178861)) (node (node (lf 12684861589) (lf 91268860657676) (lf 12684861589) (lf 12684861589)) (node (lf 59928551710789) (lf 9002893904764476096550) (lf 59928551710789) (lf 59928551710789)) (lf 113039213253971786519593014) (lf 1116982327987077144)) (node (node (lf 130304007577741) (lf 7748326146669990330388) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 129757942218856) (lf 117112149942421) (lf 117112149942421)) (lf 2089087) (lf 810743601377476654))) (node (node (node (lf 10403029131) (lf 1135026963804553306) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 10335059994) (lf 16711622825) (lf 16711622825)) (lf 7047274567) (lf 3522881)) (node (node (lf 117110136316053) (lf 9127100424) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 115454224187428) (lf 46734412161093) (lf 46734412161093)) (lf 13503584177088205996110) (lf 3277173)) (node (node (lf 29140078370853) (lf 134149814779916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062962225558880396) (lf 16375513130) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 113643749955258445950943320) (lf 954852741669879836)) (node (node (lf 855780697969049742) (lf 9002758786880050085908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430126278) (lf 9003074065242245660740) (lf 14430126278) (lf 14430126278)) (lf 3449251) (lf 981883685752750132))) (node (node (node (lf 112711552868493) (lf 7822347324439237607470) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 10335109146) (lf 4094124077) (lf 4094124077)) (lf 13282160193960348811304) (lf 3293515)) (node (node (lf 84628054252200188107194376) (lf 137448081276936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661167575234) (lf 1062957271447273508) (lf 117661167575234) (lf 117661167575234)) (lf 7852679251) (lf 3441021)) (node (node (lf 22542605918217) (lf 693632410356760590) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 1062964968028782634) (lf 5436448841) (lf 5436448841)) (lf 68727731871803) (lf 954870333990141982)) (node (node (lf 11879702697) (lf 137448886583316) (lf 11879702697) (lf 11879702697)) (lf 52232909840411) (lf 3440913) (lf 981886984287633466))) (node (node (node (lf 927828394321764490) (lf 84664811528218) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12684992669) (lf 134150754304026) (lf 12684992669) (lf 12684992669)) (lf 876619) (lf 3375457)) (node (node (lf 120409073901723) (lf 693631311247785996) (lf 120409073901723) (lf 120409073901723)) (node (lf 127556839325832) (lf 945847186716180518) (lf 127556839325832) (lf 127556839325832)) (lf 13724936101522781667380) (lf 981874338628845584)) (node (node (lf 1044936280432255112) (lf 108861181181966) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 981902380739748034) (lf 127556637229126) (lf 981902380739748034) (lf 981902380739748034)) (lf 2072701) (lf 1080956280485314600)) (node (node (lf 103366442524820) (lf 1125984577425457174) (lf 103366442524820) (lf 103366442524820)) (lf 138003407790235) (lf 3227941) (lf 1144024269602144328)))) (node (node (node (node (lf 1188989886728896521) (lf 1117009266760155220) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825639449) (lf 13556596758) (lf 3825639449) (lf 3825639449)) (lf 729169) (lf 3506485)) (node (node (lf 679959) (lf 1098986069003108385) (lf 679959) (lf 679959)) (node (lf 1564861) (lf 9003074042152501477402) (lf 1564861) (lf 1564861)) (lf 132507057627309) (lf 3211631)) (node (node (lf 86441664369572614550798358) (lf 882782497342308364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12249124497688531386380) (lf 7748542329347709157414) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 140204444672183) (lf 756694358065217564)) (node (node (lf 129754184654988) (lf 81366679322644) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443416725) (lf 134156257230956) (lf 16443416725) (lf 16443416725)) (lf 140204511772862) (lf 918841538044854318))) (node (node (node (lf 13624369291) (lf 1144052854756982908) (lf 13624369291) (lf 13624369291)) (node (lf 34638576050203) (lf 1062934181702828058) (lf 34638576050203) (lf 34638576050203)) (lf 843815) (lf 3227973)) (node (node (lf 116560313385109) (lf 8560036922513145774088) (lf 116560313385109) (lf 116560313385109)) (node (lf 954875284611965122) (lf 13153894436) (lf 954875284611965122) (lf 954875284611965122)) (lf 1974385) (lf 3408249)) (node (node (lf 1368103) (lf 8707745985290935238668) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 945863679390810154) (lf 43435743043599) (lf 43435743043599)) (lf 136905775554793) (lf 981874339434151964)) (node (node (lf 104465350049934) (lf 945837291111530516) (lf 104465350049934) (lf 104465350049934)) (node (lf 5973401685) (lf 9003074072938827055186) (lf 5973401685) (lf 5973401685)) (lf 3211529) (lf 837769597188259894))) (node (node (node (lf 918828891648401546) (lf 9395511308) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094074909) (lf 945840589646413850) (lf 4094074909) (lf 4094074909)) (lf 132506789159081) (lf 3457357)) (node (node (lf 101165338624136) (lf 8707502790911056789516) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933166964805) (lf 1098987168514752548) (lf 48933166964805) (lf 48933166964805)) (lf 2007157) (lf 3383707)) (node (node (lf 57728185999369) (lf 882783596853886990) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436416017) (lf 1126029657402867754) (lf 5436416017) (lf 5436416017)) (lf 67627683373115) (lf 1134996726899245086)) (node (node (lf 11879686289) (lf 9002920916466635718676) (lf 11879686289) (lf 11879686289)) (lf 67626072629275) (lf 3424537) (lf 1135009371618508858))) (node (node (node (lf 9346855575561) (lf 1107970179386490906) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341807) (lf 7748515301152875118618) (lf 4228341807) (lf 4228341807)) (lf 7181262891) (lf 3490145)) (node (node (lf 981886983952621706) (lf 7748326142271943819276) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12175328519692063703115) (lf 108862791794726) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 139104664330421) (lf 734172511369134104)) (node (node (lf 1342130966965370923) (lf 129751902421006) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1744981) (lf 137452242026566) (lf 1744981) (lf 1744981)) (lf 14020102025499227619388) (lf 819749701120606252)) (node (node (lf 1499191) (lf 108856349065238) (lf 1499191) (lf 1499191)) (lf 2072795) (lf 3211559) (lf 963882481382768716)))) (node (node (node (node (lf 110512261177481) (lf 981902379597906006) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639157) (lf 16375513110) (lf 12416639157) (lf 12416639157)) (lf 942183) (lf 3473723)) (node (node (lf 3557007381) (lf 7748263089678137262088) (lf 3557007381) (lf 3557007381)) (node (lf 1548465) (lf 9224470999834437779482) (lf 1548465) (lf 1548465)) (lf 1135037413930401964) (lf 3309935)) (node (node (lf 10671571086) (lf 1062926485121482764) (lf 10671571086) (lf 10671571086)) (node (lf 112713566560397) (lf 9076743931454231822374) (lf 112713566560397) (lf 112713566560397)) (lf 139654621749430) (lf 819744752848519196)) (node (node (lf 34637770743847) (lf 945837291111481364) (lf 34637770743847) (lf 34637770743847)) (node (lf 65427317907539) (lf 137455329034356) (lf 65427317907539) (lf 65427317907539)) (lf 1056893) (lf 1080959579020197934))) (node (node (node (lf 42334217707533) (lf 6641602569237720039448) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001394393243) (lf 747682203357724698) (lf 138001394393243) (lf 138001394393243)) (lf 1908841) (lf 3211591)) (node (node (lf 3691241495) (lf 107761266884616) (lf 3691241495) (lf 3691241495)) (node (lf 1630279) (lf 15570108452) (lf 1630279) (lf 1630279)) (lf 111225898279994892218925104) (lf 3187075)) (node (node (lf 1324114369164148775) (lf 8707809035685718540300) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 113813078204559) (lf 1062958370958917674) (lf 113813078204559) (lf 113813078204559)) (lf 136905708339384) (lf 1135014318951071772)) (node (node (lf 3288719377) (lf 107762072190996) (lf 3288719377) (lf 3288719377)) (lf 5973385289) (lf 3244301) (lf 927848737836482614))) (node (node (node (lf 43433863553039) (lf 81366276644884) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 1107970178647670810) (lf 8389107741) (lf 8389107741)) (lf 131957033337000) (lf 3490133)) (node (node (lf 50029859676187) (lf 666609713483513868) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259970569) (lf 1062964968028782628) (lf 57729259970569) (lf 57729259970569)) (lf 68727329415221) (lf 756694357259911184)) (node (node (lf 101716168335497) (lf 7231871352502177021966) (lf 101716168335497) (lf 101716168335497)) (node (lf 63228026200147) (lf 115461874925636) (lf 63228026200147) (lf 63228026200147)) (lf 140204713140459) (lf 837761900606865448)) (node (node (lf 16174686353) (lf 9224434967738883866644) (lf 16174686353) (lf 16174686353)) (lf 16846119123) (lf 3440925) (lf 918844288233209928))) (node (node (node (lf 82209907429036952849055752) (lf 134148203511841) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341871) (lf 9224254827052323602458) (lf 8523341871) (lf 8523341871)) (lf 137454793089226) (lf 3195235)) (node (node (lf 10478020867438799962132) (lf 882782497342259212) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314784459) (lf 129753513033766) (lf 129207314784459) (lf 129207314784459)) (lf 138554908508340) (lf 837759151089598488)) (node (node (lf 33538124898341) (lf 8707745986390446866446) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610181) (lf 134153975529546) (lf 64327403610181) (lf 64327403610181)) (lf 16980599029) (lf 927836092177694764)) (node (node (lf 135802102669479) (lf 11140382742) (lf 135802102669479) (lf 135802102669479)) (lf 1745053) (lf 3326247) (lf 1080976071694614604)))) (node (node (node (node (lf 109962438246537) (lf 1080983768276009050) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416622761) (lf 1098986069003108374) (lf 12416622761) (lf 12416622761)) (lf 1925283) (lf 3408193)) (node (node (lf 46731190542357) (lf 747672307484508168) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 344100) (lf 1630403) (lf 1630403)) (lf 8523751503) (lf 3482023)) (node (node (lf 270365) (lf 111060070252556) (lf 270365) (lf 270365)) (node (lf 15906480325) (lf 13556596778) (lf 15906480325) (lf 15906480325)) (lf 66528440393833) (lf 918823944650850332)) (node (node (lf 3154468879) (lf 747678904822841364) (lf 3154468879) (lf 3154468879)) (node (lf 65426780905495) (lf 9002920942854914785348) (lf 65426780905495) (lf 65426780905495)) (lf 3219847) (lf 918833290969448500))) (node (node (node (lf 1207006484530167821) (lf 9371864818334892130348) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 137451571470490) (lf 7748380193164053757978) (lf 137451571470490) (lf 137451571470490)) (lf 62129453998121) (lf 3457353)) (node (node (lf 1253401) (lf 127552476479496) (lf 1253401) (lf 1253401)) (node (lf 1468229559387750471) (lf 16778215460) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16175136944) (lf 3342715)) (node (node (lf 100067236438178) (lf 666610812995141646) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813011087502) (lf 1062960569982205994) (lf 113813011087502) (lf 113813011087502)) (lf 69827377979483) (lf 878304192522305566)) (node (node (lf 7583703085) (lf 127553281785876) (lf 7583703085) (lf 7583703085)) (lf 5973286937) (lf 3244303) (lf 1135014320695902262))) (node (node (node (lf 96216999387275) (lf 945837291111456788) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980091067) (lf 111061009776666) (lf 16980091067) (lf 16980091067)) (lf 8255283307) (lf 3359067)) (node (node (lf 3959676955) (lf 8707529812508821061644) (lf 3959676955) (lf 3959676955)) (node (lf 128106595147913) (lf 1126029657402867748) (lf 128106595147913) (lf 128106595147913)) (lf 66528305913909) (lf 900809545336029200)) (node (node (lf 828759099802173576) (lf 882783596853936142) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7718232147) (lf 135253084520516) (lf 7718232147) (lf 7718232147)) (lf 1144052860663447738) (lf 927833893154439208)) (node (node (lf 64324987297813) (lf 945840589646282774) (lf 64324987297813) (lf 64324987297813)) (lf 16846119067) (lf 3359007) (lf 981894680869027912))) (node (node (node (lf 792713258540826760) (lf 137447141097505) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819325087) (lf 9224263834251578359834) (lf 12819325087) (lf 12819325087)) (lf 62129722466349) (lf 3342691)) (node (node (lf 10537361557) (lf 1044912086343516172) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478159274122) (lf 7305793449980110340134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826975260759) (lf 954852741401444376)) (node (node (lf 59926403964941) (lf 945837291111366676) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916741) (lf 129756465823826) (lf 14295916741) (lf 14295916741)) (lf 139104664527037) (lf 1080958479508570156)) (node (node (lf 135252682408119) (lf 1098969576328445974) (lf 135252682408119) (lf 135252682408119)) (lf 1135026967093543068) (lf 3195179) (lf 1144026466477916236))))))
set_option maxRecDepth 524288 in
private def p26268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae434145af8d7216ba339c6b70d4919b635b8680883719f420d44138ce6104a335c66d082519a633584128ccf19a420946258cce104a146c6250519188e311828c99df1624232842b09590d3614e8bce821f04740874111823a044203ac12300e907061a681c099db10d409c4c958542325264dc251193501ce091807298db166c6364ceb843e30da158c29d05610bee15082fa86d30a8c1b4436785460d9a63fc46f05e50abe14e82ae858f0a7c16342c5853e0b121b5c2a306d50bfe15082fe8277049409d42f985420be217ec2a105f904f6092813c827f049409f4bf9885e2fe2358c29d18fd18860a8828d0c4217e635985f88c4f0a3420986b10c4d33a60bd85e28c3b0a3411a86110c39339e04789ea99cb18741464ce3851a18a43134ce1804a01e40274cdf829204da5dfc46b08da117c59f46918d222e642668b828d23132c2648b84835f106c5df8690835706ac14981ae99bb0c1c1544cdb99b60db25e5c6370bc9178e2f181288ceb19d420d45a38b460bd41e18bcb06db0a8c1b64cdb87862faa65fc42d197d2f2e1c98bca97bf2f7c17a4cd985a231c663882bc99af31bc1544cd586e20aaa669c10b00b9170e30d85c28b8319942e04cb3886a32ca668c39f0581333e23382f48d5b1a5435646bd8d2a1af2666c2c1199718dc2ff4cc982f605b262fc12d0bc7106c62f85e2998f0b042558cc5998218e2661c4b1095533063558690978b1adc2f181288aab119426485890aa91aee31582ac8aab15545e286ba997f11945e54cbd8d561a442564cbb88d22f0235fc6010581181630285550c361afa33dc67b083532e65fd8136996f16242564cb58c8612b4347c6b90d1d32ce60581388cff19fc20d46778cee106a615c46f185532c60cf816a995f067c0b74cad85a20aa25e4c41b17920af20e0c59b038210fc25b4cab88ce12ac1788ca98c8e1a5a653c4a9087a141a652c2570ae1328e1538347062132862a38a6a8bc3047c12480dd01ed16b608783d10b5a178264fc123006a03ea64ec11f04a600cc07d4c9b8b2e13842b94c9983be26e264bc2a307120daa64ac02905f1324e16d84528d43027c64046718d42172e33885ca80e7070c1a880729923198c6458572991f0a7c16e82b0991b095c2b980f719171b2c2edc6710bb5308661084b6991308cc0b64c85823e3212643c3b9023e085404f8c85818e173407b4c8182423202062c28d018a18842e7c6b30b9d320e310828c8caf048406380770b9e1acc2e345ab8b56195a2e8c6710ba131ae0dc84b698c700b4002466384ae03ea2e4c4dd18d516a62d485c88b5b16b433145df8d9e177a2dacc630ca91676320859d0b6a00fa15ac29d0569320606385cd01f51aa635c86a898cb31941554c7f85c20ac263ec2ad18f731940954c799792106a5f7c41b17de0bc22eac2a918ca04a22e6c5d50d8a173234ec5a90d3918fe34f863e8bf716b42fd4c778052001263ac02f000931ce15f8c71855631be5ea863498db070c1a884b698d709442b94c698d5e1b0e36286c297872f0c0b64c67855a18cc2f5812c98cb17a4318c6650c61318e35986c698c3308c357462b883618ac62fc6b70ce93176013800497cf0c245f34833861205e4037883298b700ac0024c5983be04b262bc44d0a713156146852b0b4e1882164c29f0591310e62180fa98a7009c02746538826194c1be4c5185460e9a627c29d07d60fb415a461f8c3e0a32626c4b1084612aa159c29d0565312e092815e9893176c11a85ab0c31311e14f8004988b009c02546b18b5a19ca2d3c5a70d61310e20985d50d8a19a207acc3101e9194e33486c50ca519be2d5866f08252b5656d83cb15a9182e362860a98830a3430586c50c3d30fe2388496987b114429c4c3b88e2125261cc1cd04c2062a306c6b30c1930de13081e8986b09840e6829a986711c42104c318bb60a342d58624985f09ec11d4c2d819a02aa60ec29d183930ae1788be397c605b22dec5bd0d72190a2f7c41b0bde04d2614c05d0b7e18e2612c2571849309e02e85f10b7f1aac2df46118d9e1842612c597051a03ec30f8c238d8a1752610c28d0d3a1a7c3114c1f8b2e166c2424c1d870e0daa60dc6ab0d753066209865f0d9e199a32dc6cf0cb5305e2fe86878d6e1a1a31dcbe305e51806332863a8b4316843004c15833205ba609cbf50bd916962d286049823181415485a50c65303e23782f517c605ba606cbdf057917de2d285f6981717dc16085a50c79302635c85bc980f18ec33285f497d72fac20d46458d5619122f5c5a50bd5301615083170569300e0bd8c01825a2ffe5fa85fc8ca319943284bfd833605aa5fdc41b0bdf17bc35c867697f3068409c4bf785a20af25fac6b70bc52fce35b85b497e3168c1794bef977e19125f6c02500d12fae33e8be98c8e0bd25f3c2f317cb2f5c1544be38c06191e33286468b47191c20d85a30cf92f861608bdf8c6e190a5eec30717b70bcc5ecc2ad17af19045eac6b70c552f4e012807900d1167e2ff859f0bde04d25e8c1f5026d03ce0c1830b01e600fa5e7c02500092f3618382ac9797106c1608bc98cee18de35c86368c0318040b64bc188362f040b74bc78d5618025e2c5a10cf319e420d4bc388362f063008bbf8d5619e25dec5ff17771ae42f74bb9833611a40b74bb7833604e25dac2c305c5) (q (ReplayFast.packedGroup 6 0x35a63188d549acf0dac1578d6587860c0463f4d6384ce06326afc679083619143188d5b85e635661e18d549aaf0e4c15f4d5586d60dbc15645ad880a16b2686cd3f08360ca43188d0c9a930f941b54d4187060daa699c3871a470f5c1b54d1d8c06344e31886470552342c1784d1187260db2678c3931099339604e80c699bb089c29a4c439606309616d82b0962707d435348ad9626347c4564add86fe0daa4fec38506d121361e1836c829f053c215841b109a18c433c86451a6527ce33c841b0c8a18c4699487780f6012a42bc2cb0589053e0a788571aa9219e20d832f0d7d213642b814f1aad158666e8aae82eb0cb45f7414f90ae053c2b0842b02ea215c0a78d1d0ac310ac16d82c50652309216cc4bd08a5053e42b814f1a3a10ac0bac41b0c023584558414f829e05d421588570cf219141788329058a0b2c68886770cfa12c42418cf3088d053e43b8175056e10ac152829d10ae049418586790cee1584322867d0d520b64048808f13e6310c2cc8523029e219c62e884c90f3147c6214561885619e433b8bc70c8a1a04354816b02da064c115813f03de142c2c384a50942158417a487787260b24194842b0cf21914691487588562b7443b8879029d215e0ba866b82f610ac33a8bf502520504215817b0cf22f1c678816a8ac30f0c2b08567090918fe25884468c2b023c50544fb82aa04ea259c5c10c050c1633c8d130ce907c667d8c7e833b0b84159417d811e28320bac19d060a12cc27d853b0866066c30a80910cee106c33c868f0d52191c5e3868105e60bc40b5816f078605d40bf817d045607842cd849f0a1607cc0f882350c2233940458867109a1b3c42b4615873a10cc6ac841a833b12cc29d830509f60c1c0ce8307073a27b227dc17b096610cc31f44b395360c140bd842b083619e43238bc70d0205ac6ae830715d90e562dd8632860b14ec182866b072a12cc27d819b086619dc20d8bbb0c8e0bc41968d5113dd13ee152819c89670e5468e4483896219dc20d86790d1e191c5e3868109520bcc0b784830b0e0f0c11585670ac1053e33b86790cfa1a3c5e38681029d10462d2816a872b0e540cd8433054a14ec33b841b0cf21a3c3548647178e1a040b7822b033a0bc4179832907860784258849f0a1607d44f9839785b60b120f0c4830952159c2c38560833b066c2198679178e05ac0be817502de106c32880910cea19cc33b868f177611fc24084ab033a12a4176859506c6022c2f78139046a082427d86190c2a18442d5860d19ca078420884e306f90e561c9819b086619dc33c8bbb0d1e2f1c0b5817502fa35141cb8395086627f42cd84b1096621d46a449fd886612a428181388cd710cc0bd863f8cf22f1c5fe4525828e04a2182c9fd15350b661e2833105e9053e21584b105b206740ba817d029d0676215819d0b1a12a216cc4b1085605b40b58485090e09bc0ca824b029f0c14313866b0a4a18fc2218445029e0b62612cc25083527f66ad89fd02f610ac33c8bc702d61a0420d86471aba10ac1808d411abd358619682c09abf106c32886770c6e0d8c17682c115dd27f6215841b13fa0b6c16283291849357617884a3090d27f633a8bf506a613e404789fd1a3e227c16e83a9058d356e1cc8aef073a0e4c6a282c705ba10ac33a8bf513fa347c44f4d499a9204e26acc64713da0c1c1ae82f29aaf0c1c6aac08f13d9354e0cc8d5183ea04e26a7c08f13ed353621981389a97066409c4d4983e607c43134d47811623626a2c2db058d350e63c82be9a830dbc15a4d3f860e2fba69ec2b307e60ac2612c647184a0bc269dcbff02d52f5e5eb82f09a7319e40cc8d37978e05aa69ac1470bdd34ce156835905e534c60cc816a9a5f0b141658cdc9a5b07bc0a0813c9a57147c2724be1865e2f841784d29846e08e414d49e1811e2782693c6af0d8615ba692c3210569348e1ae82f49a430c2c037803c9a3f05ec68c4d1d87320e744f74c438a1207bc09e814108921114165847f18860b1268dc08b132134660a681289a2f05040944d1587260ca41644d13978e2fd467b4d11811e27ca687c5b90c05343616282cb0551342609f813d032605046844d0b85960ca41624d0982d6341e5ff81289a0b15dc2b14d038bd2180c67b4d01860e33fe5f282f099fb18bc340848899f719043248bf519f3169467bc12919eb05ac679c14119e3064c09d4cdf804e331e14e8004994b0a742104c918a3e323633b86a90a1127fe04789fe98d7159c257848298870ca41784c3585e20b2c612c30105611b3e01380fd01d91b1618582f08d730cbc16046b781fa02c2359c391056916b608e85ac8d57047c62140f5823e03d2353c42919bd1a962168cc68d43047c648469f87761a8234ac11f19191a2608f8c248ccb165c65245c98b321722331c59b18d518a608f86628c37087c61a452d8b3214b2295c5990a55149e2cc852681f3047c07c40f7823e03da07dc11f01f501c609180708a5316642944077824601da25bc59b096d031e09080c681870484061456f8b2e15ba2b9c5970ae515b62cb856c8ae3165c2b845dd8c5217722ddc61b0b7516ce30d85b28b7319942dc45b18cca16c2327c69f0c9d181e34f86068cab1acc32a46618d8a1982325c6c50c95184e36286128cbf1b3c32f46838d2a1a9a340c6ab0d1116de35585b68cfb) (ReplayFast.packedGroup 6 0x11942f74e35866e019a719cc13025138c629784f29c5f15a42628d559aaa12225f1cc7f08de2f8a13cc0f7021e177c2e94111881a09e40884e2d84ae15ba715c52f08b138a6137828c9c4f086c09e419185be0b120c7c18f052e06425fbc423066a2fda62dc46718b5389614f82a10671388e14e829f05c5388610a852885f700b419b82fa9c3f18e415e4e1b9c363876199833516c5386e4b3832d12d1018e0e48063010138660e584929c2f12c42434e1586120aa25ebc30917ae0ab2709c523123d384616982a89c1f03040084e0d87c20db2705c15b0275382619982f49c0f0a1408d4e058666380e17a85bd00b9380613f811a9bff073412d829a9bfb0de41554dfb88620afa6fcc42705a2111c15e8df78c021a126fac387040537ce1f082fc9be30c1c1784def84fe039c08c4d718a2235c261ec22718790ed604e83b50185081e13682070c3d37b601c84811bd703e464585708a270a1c289858e9bd3118c0b54d7b862a35ea687c17f060a343c0b54de787c20daa6f2c3230561378e1f683f306d5020e028804d039e020a6f0c3831bbf02c40568221019909060ac81f7027908fe119898283db08fc147824083d707b414a81ea9bbb332c15e4ddb86020ca417d41af885606ba6ecc4ad1baf33046db45558856155263dcc7b0555375619482bc9b5b108c6d686769ba70f940754d2d80f2007233ec5a90bb11426212867d0d52112469685089ba308cc0b74dcf860e07826e6cbbb17f1372e21781349b9310d409a4cd1886233426e3c4c90835371621486789b870f3c1198c0e9b831a1c3204dbf82fe0782268c4d109ba36f633a8bf5025536261848bee835f33bc26481ae8a0b13246c485049b77009c07e80509b73109c15e4d7d85a235f26dbc42f0cf136d634084869b672fec5fc4db1805e0f8c17e4daf82de12cc02e4dad8cfa18fa16cc46105b130361978c0c9b570c046064da9870e0da26d3c68f095514162c485049b4b19cc33a4da3829204d26d0c1df025531660bc8c589b3f00946234d9d8056366e092800483c311bc0f04d9988ce2fc20f0c1e105e1365e21286789b2b11a40b54d938c020af2302c60502dd07fe0ff813c9b23068409a4d8f898e0dc41b14d079a0e05b26c6c6c30ccd19c6636867100e5362e31582aa97d32fa43014d898d5a19ea2b0c4250ac1361e2378bee981b30341784d85853a30ca6c1c47300520c7417d45e382f2178a6c0c2d119ad35fe63782bc99af335c15e4d7d884e2f226bdc47305f5359e0e584bc9ab7006411280ce9aab1a0433c42d98666067c16c4d458596115a16cc679178e191466082d89a5f0e641604c5b865a0bc2621c113034a01aa61ac5bb0c913066048896a958323a40488920953b1b0c30f49ed998219145e38333033e0b6616c816a934f0e4c4a8c36f06d1139e1b784e6929f0f941b6490984b208ea47fc3071ab521e61518c5c90eb0a8c62d45618a3e1122291c30b060e246a253c371134d127e18583071211120e33c841b0c8a180461a444592ca0b4c44d444385ae111a208cc1907a10d9619782f0869b0e6415f406983ae01a2198c08b13410c160bf803c83c31044324414f9af610ac20d86310cf219140f0814f060a0cc41788c7f065a0f0c6aa8ac0866335ec215841b0c0219e432281e1029e0c141838c4315810b66178847f095507861a682d903c204940a78305085619e420d86450c620cc41788329058a0b2c2b04331885619e45e3816b02fe3304151830708fe23dc255833306610d360f08193027e07bc21586790cee1914354836503c2067c16c8125029e0a8c182830b060e23dc198cbcf129d0b660f08125060a10ac33c8bc70c8a0b640b5817f06620bc4241832906660e5c1a64331885619e45e382d902d605fc33b86a90cfa330432282a503c2049415b814f060a11fc255832906620ccc1cb82c505920b2c1c9834d088621e42918875070a348a16cc42b0cee1aa433c864503c2064c09f81ef05b20d961788329094a0b241c9850a85b313e40a781e1085619e43228193027604fc0a0819f0cee19f466082a5056e0c1423c830b05b210dc258863f088a0b2c1de851f058a0ca417a84a70786162c1b5838510e90b66092834d05b635141cb8d6706ca04941b5836d070a0b0c6b8834d02aa0b621a6c951069a23fa0f0c14f060a10ac33c841b0cee2f1c3228681198218c43548d7b13da0bc463f8329078635f40b7822b03c2127c54e836d0726142c0fa89ea953b34bc54e4d7d885619e43228c7f0786106c318819b1aaa2a724f6cd7b085619dc5dd8305060e2a740cd89ed1a9b07d46a64d7b829e35e61bf82029aef169434c466b824a0d320a7c305029e2ad2182c3050cd610ac33c864502f61a045e3816b1aba0c1c0cd8aec98870cb417a83c306da0e4c6b04305860a22b61bf8d22860b10ac33c864502f61a045e3816b1aba0c1c0cd814f115a0c1458148ad885619e40bd8bc702d6066c20d8601029e22b4335842b16160cb466889fa915b10ac33c864502f61a045e3816b1aba0c1c180819b0cea2fd40a783051886323c4564d0d860e34326bac283035935ce2af82870b2535c610e85349ac7358c0264d6f85ea0f0c1b54d6d87020daa2eac2cb0282175261ac32f1869080e15a83ed06d508061018291040130d661a82bc9aab0c1c6aa4d6b8836))) (q (q (ReplayFast.packedGroup 6 0x11627c5c47316493e260fc81a5027d3e1e36185729f0b11cc2104f838a5e13c27c0c3cb16892ce6232846916713dfe2328abe9efb15d42484f7b8b1215427bccf7908e211cc5bd4f79972611d45ba4f778276018c00f4f5d88e63d722c3c2930b2515962c385649eeb05046a24f73885607fa7b8c28b0b2535462348d509edf3a4c27b4f6d83a6058273fc42b08ca39fa7b5c4af09553da60b884949ecf15742b1828104753d1e2ba8f471c913d962ba84f6975711a459f45f98bf2054259dcbab167611ac5a54bab88da11bc5d54f6388ca2d125d6c46708ca2eb27b0c46d08de2eb27afc31905f92a0e233846515053d7618c83dd05f93d6e184817917c52c461e58b1095332a642658f3e9eb3073c7634ebb9d7604a2575c42f08562baa7abc42f0856290a28ac2870a293af60ec8ebc9eab14bc72d8f5388b2075425e4d518cee2eec6a84f518d0e12126a8c19b1aa139fe33d86ad1cbd13d629784f485f70cdc73f82fa9e9f14bc28a4f4d86360f7417c4f4b965213245954f4992ea13144b84f478aba3d1614085929e8713dc27882230a6d3d0623a84209e7f2a2c2648a8c9e7b2af42648abe9e772e0c2618b809e732bf42648afa9e6f29a479ac4c914d52f762308bdc99ef118c67b4f33981201725d8c46517613cc660b84869e5f11746264f2788de3c9c6814f2d82f605aa734c45d085e39a2795c92119eb05e41848d130bd2180c67a49af86f226ba794c30708c2344a793c3071a2519662ee86589e4b053431f4f239a2617a2790c1991b453c7e233833308462faa78ec4670846106a78dcc8b0cc93c661f382fc835f11940d74cf782f633da53dc42314f53c5e2668b6e9e2b108c2178af49e2736d41564f118996053a787c33319553c3603c804c9c6705240cd8e32986b064c194805c850f1464143859081e70c2c0798c3505e53c2e13f81189e130cbc5ef86b89cd312c4734436787860d9a783c65506f53c163248c5a9dd7109c7754dd59baa2f4a766c6011d993c0e0bf8eee9e0305247294eff829238ce7198da29dfb077c5c74ef39de615c2775ceeb0ce93bee1b9837113a933d667a8e529df30b2c7734ef782a217ec3514ef595d2060c4824ef38d82197c1e94ef198520af2777c46302d93bb61b78ed29dd72f546564ee987ce0bfa6bfc2d31afd3af62b38ebc9dcf01b400f4d0382f6340a2c3c58709593b9603c801a9dc701e40254e1188ba11a45924d7f9afe38420b3c13b027e08640b34ee189962d7a76fc2d3057917562ea801a9d773aec2434edd899a25d276dc4c715753b661698dfc9daf0de45d74ec38196006a707c14d1c1e3b0c6d04db59b6a18ba76ac45d08d22d1a769c2d318e139a62558e691b453b460e4829a9c1f0b540a68e0e9d9f0e6c160444785a22fd45ea866d025232b423f84469d9b0e6c15f4ecb86021aea764c0fd01593b1e130818c9d8b07a413180ac9d8716c42f44cd9884e3362760c1eb03d208840564ebf820a02b275ec12d09123aee34085e689c7049c2714eb9864a3ade082805083ff11a433f415585260a640aa81fe9d6b09ec14d4dfb85a637ea757c27b1d5d3ace2c9855e9d63164428b417588ba0c1c0ba4eaf84fa04fa756c45d08353aae08280b09d3b3a744b84ea986d20fac1b64ea78c660ab2752c9431d4702344a44ea1979a16843174e9f8312061c14d42c785960b1a74ec1df12813a6e04589409d33066c6d14e9788ce25a266dc39319b52ee61198bb89d2b0b4c15549459d2a3a044a24e95811e25aa749c3eb07e60bf2177c30705dd0bd623782f49cf30b4473c4e9187ca1b3a6f9cde31be53a3e16f82c69d1b0dbc1b483931a8523fe23088fe9d170e6c6a14e8988c23a1e18386ba9d0b109c1688d8a999305ec6008cc89d0702444a44e81811e250a73fc3ed05fd35762308d5c8a13130c2844cc388ba330a282c4650a0933ee20a8cfa818b04840624c218246308262ac12118a9350e2138d429c07119c7014dad88ba36b2302c46d0c0934fe2308d3e88270d0c2094207848a081a695c4c31a5527b623089ec8c7f108c31f414f88c2053a350c2570d4139ae2188e6a876b083c1da4ded84aa37b26f8c4611be1368e2148da2869b10c41a64d61885a358234ac5970d2939362398e4c82cb0e44159416382ca0a640b14e218782388271ac02d1c6937ce23a8df29cfb05fc6f44d91885e364273dc46f05e139e621a82be98af089c62b4e778516046a73ac229019539ce14f8e71824a1082737c335034232ca736c293053207ea72fc4c91cbd39ae1cf82be9cd333042f84e6785320a5c0f340c5878208540624c2183860d446104e6580520bf2284c51f0a11317e0bc8c5e9a6f11a40cd8d371b6d398e1d1836c9cc335dc2564e5f88561624285431d88e600a418e82fc9cbb0e141b54e5b8a5e114a72cc52f08a92fc61e48bf09c5f117c7174e578666067c0f04c55842a0f0462a4d279a4e14b272ac5f719d92b261f68d049327264c4cd83731591264e1b883751325394e0bc81289ca3220c04788629a870b446a14e4f833e11a425544138762101c2094e4d862a0bf2664c4631991380e19981a11c05392e13081e69c9311c42ba85629c8f0e1c15a4e4586de02c2721c18f0ee93906234841a9c7f108c71ec45d0ce9330e21186791982330a71dc2db08ad38e60c181289c6f) (ReplayFast.packedGroup 6 0x35046b681ea83e70e2c1c681ea80c707cc1fb871107e61dd401a86d9093e0fac3be841f07ea125c0008051024a23b418482ed160a2cc43bb80630ed606644bb80610e7603ac06b8a7091db107c0008e9307ea0fcc24b8b75093f07cc1fa878307e61dd420f849708f61dfc24f8e670979127e1fb81f307ea1e0c1f583f30eea0004028841f1d2607641c7838d070623b448f8125093e0c1c498892d121e131c69b48ed883e0c341858ac3173e2cb466485690456158c5d041f380020fdc1f9805107d60fd420f8e9303e607ac1c6838311da38a40bf818313d138a647a817b121923b620f849700020144476871f167f2494563cac702f22b4e59f830916612b1e563830915a523b60f58093083e125c000805104a623b449280390fe638a456b8ad307960f2478d80f69c5305e459248ed8ff610f601c892483e7107c1fa83f3092e00041fb805107d63a4c1c7838111da07cc12c8d0501da10f471487fb104e1f3c01c80dd11e138a649280390fe61f04630ca2b0a8e309e0bc8b4e887b0004076872f0e6a1c642a389d701122a4a0f9c8ed09da0e3c267841f07ea0fcc24b83f7024a079c102821f0442085c21e87350e661c3c37787170b2e09542b981bb02421b1c3668ce30b4e38840f98af6887b0e3c0f38221043e23b473384ed099e107c1fa83f3092e00041fb805107d6094c613892500721fcc3fc8e290eb610dc21e84c10fed309e3fd87090072025446f48ed871e399c2768c27099e107c1fa83f3092e00041fb80511b66094c7de87fb105a00e423f882b098210dc476825903ce0a44102822104761c2406883c101f2318429648ed87d60fd441383f30ff60e041fb841f00023a4c68280ed0f9e28b406e830711d93ef61f983f507ee36cc129838f1cce0e0427684cf083e125c000805107d63a4c240847d0fe61fe43fb84c1086e38a412c8d0501da1f04515854701ba060c4794e2983ce0a4410282210dfa0f04693853b0a8e08f43e04db38e6a120438f4c2787160ad41fc84f09213178407b877101a209fc48441b9837238a2086cd4d021a309a12ec0eb04ba08f2302c465085e36ca0abc4c90b1208cc0cd860482a7054c0ab829a914f229c7ddc8c303be22727b0c57d09ed3cfe1c282029b930a8c6194a999532133479f4bad9ec22efc5d68461168936be0cc8dae85f711d417d4c0b886a302c6e447d78faa1f5c2104ead885a3ab24f4c9e9011e2a9a7b4ccc1178e0cd40cf84691c9e05ac2578f689e63109435d4bd788322f5a767c4711ce130061d1894e975711745d5484398f23b3a41fc31508e61242179c3c905e515163238c5a8a870c2463f453d980234c224ec36f17b50bde2a1853d10860bdc41f44878c061a2c73e816d0912121c24e85451c813ade3248e7a989b117462646c588c21b1275ac1a1035d38f65fa8da09bf3051c0954dcb862a0ac26dfc125194932462128c909b2f130c6cb4d3b861606646df4cd7833e06ba65bc333033e32da658c46f02d531f62348cb098eb130c69b4be997d205aa634c1991dfd304e19a82c0974b02b40ec836f18f92e6e169843519ad2c66234816c962306646e44b0f833634ec2924b0383360cb40f04ad586122f6a448c4711ae5223e0a981a3027516162c283ef1ad9223615a82e290c3074c042485f8466289a41ec253049220f2330c2a118e90f4e17686670cc20f4a37cc41d07f6125a37bc6f70df2001242ec2831da11cfe0e7818a8d831b0430882348c1f099c0c546078e7a1cfc00245ab98d214b224dc13b03f50936126888d10be0de4448424d849a21741ba888e849b0dc41b98860826f086c0664135829210a41688df9057a31c431a863d0c6e2fd433685f70256112409b8135049a082c1dc84df0136078c30785ab06f6126c1ad8676830b06fc303819b03092b46014831b1d6d29de10b8eb494df066c6e545b19e6205aa05fc5b10c62004415580bf06de02ba536c0ab07ee02ba51fc42b1c7928f66098dc8945b28b451e83cb079a2e8251ecba5079e2e6a516ca7714de0f245364a2b947a28d451683c9145528f656a83cf079a2b424d2c9a5163228fc1e78b0e934b26941e683c9147926965888a448c2f1a7430b49a3945e15a451844a7894e2c0c58383751345129e7dd84a713493eee1bc83731629045e03081169f73075c0404fb786e61de27dac30905e53ece13f823c9f6304141ff4551879211ac2a8421d842e08742794faf83da3eb611e827f01d53eae28683a89f53109c15f4fa7824a2b8a7d2c31705613e8e0d08ae48f2f1e5c3b5847d0f3126be1b889ae9aa310bc6a84f4d804e3d32282c42b0a093d760178f5c9b03109c6c04c218b363082687c4631a1d354e2198d529757119c5d54a8385d62a0a7a0c2a11e811a862cb86a0991311b46444f6188c63d827d0c12510f137462368dd09e3300bc78c4ee9805e3ba27cfc079003d3e7607e80e89f3701741e1822b021603ba739c4711ce53e6612d823a9f2f15d42ae41ff884607fa7cac2df08b13e4e0ec80bf015d3e461d48e8e9f1f0a840928f409eef056c09e4f5585be3d523a6c10d0e990bee01682fa9eeb064416f815b1eed3dae0928c638542318a662cf6b1ee930fe2ba8c3e989b313466282bc98bf11a462f4f75886a18dc5dd82bd1eea372278cc4751e313ba623a8ee8975310ac5d44f8d8a3a)) (q (ReplayFast.packedGroup 6 0x13ac2be800903ce024c0568057083e000417e823d01da28b409289a514560a6c5d6805103b204843888719016a048e07181190e15048605387790f021dc4062c3b90bc2025604a85d6814f029c06e80b5816a060c0bc8a52816b23c40bd88e6812b19542d3809518f604ac1bd8bf506ae19d421984290a4d029e12987c10f9a1f0c01c83b901f6175c2ec85a7012a1d5c0ea81c70f961e2423f8184812b084c0a4852c80af1df4411880b0fe61cbc12983b90072047c07d85d70bb2176c2d386550d3a0df415387df012a08f402b87c6812b1664135829300321d940dd82130519006600c8c4a80af049414d81b100ae084c3b281d3003207540e386e702c6207c3ca834b086e11fc33140578b320494146852904da13e40fe87ba80130004028841f05fa0ad41b582910532081410f8221042e079411e80ed00121df4381880b0fe61cbc04f803911ba237c18388da8013000402881251456269400487110e661c3c37787170e3216640dd8147029209b41238c5503ea0312004c2b5145a0024042800700ae025405387f90dfa20f43e080dd190d029e01c8309061a1bcc04f89cc812b1de401c87ec80af015c05380950dfd029e000809f06e61bdc06e88ee801304944d28a2b0036002436c86e10dca1b4436b82530072051c34f4009856a28b409289a5145601cc02b80a70f861bfc3b180dd0012224a053c09f06e61bc40a3889680e700cc01a877480af237447083cf11a1011e02b804707f20ff42be80b480af098403181eb186e0a641108ebf0315011e130806309e2088c0f380730786011c7d880b2808f09840238ec7064a062a023c04700c60984278822303ce0fec05680730126133c0e08293039e07340538057003e0332053c6ed0c52176c3658e2d0a76151c11e86dc80af018c0e0826109e2088c0f3809300e607cc02381c5039a015c18d81b10526047c1fd83c306d6133c00080a70c5217642ed85a90d9638b429d8547047a1f2c0768351024201da053c0631a4a0f0c1b584cf102220ac2cd835107a620640538bb5058639641d24057839a07140e7811f07860dac267818f08f20c7c350881110561bb43cc87690b360d441e98819014e015c3f1801f08ae002c21f889880af015c5da40a78f3220ac251880480af20ac21b8e590ce20e9402b82c31009011e0f983fb00e60f0c2678261008e11e4192831f063230e439f818b052606c40e280a6808f0fec0f987310e6a165c031872704c213c411181e7015a01cc1e1836b0126133c0c78ec71a4a011c14981c5039a1b5449887130e1e048c1a883d30e5604dc38d82e91cb20ea2174c7130daa049420f8537176a1444286872317da1c5c2ae80570262256a09bc70f0daa1cc409282cb001610fc00f8457115e04dc098871683e707442478ec680e701cc0f983fb07da1cba0f9c26100c613c411181e70126133c0e08001083e0ad4059810511da013405687270e3e11e424881f305d21c6a039c26100c613c411181e70126133c0e08001083e03c40568073104e20441f68c4f0ff602cc476804d08f212440f987e305d30edc1538ca306fa195432641f3802a112c17440b3883e02cc0c7407381e2070413080010d4218a423c85d90bb6063c76385a90d9623b414981cf038a074471683ed0dce1e5440f853b00e608f4029805501da04543a541c184c2107c0188c39031e1cfc0c58479052606c414c8e67038a07440f48093099e15f424883fb07da0c7c18c80a70382207c41387950d2a034411d8ac90942164441441c184c200c461c873f031e11e40c58293036207140e8829903d2133c2be841f09220fec1f6831f0632029c08f80631cce378c27880930002036c34a876910221bb43cc882b06a2166c0e087bd026207cc076823d0aba0f4c7d5881887a710041aa83af1e0e19a20f9cde3024a107c11d8ac9134907060928e6c814f1cbc39a870f0daa1c4c398893106a215b436485a90d3a070433184a30e3610dc39182e90676001c029807480c7107c1f983f503e6029c0188063031e0984059c49103a2062a053c3d307d61ddc1fb83f507e6107c0008e93125a029c24b8491099e0e3c2768e4b04c207441488205043e088410b818b009a02cc39787350dde1ccc38b89310ada1b1c2d38e2109f213f41d4872a8167133c24f8ac3105a02540594ac3899e0254350449f80021c0c38482570ae61b2c2ed80f901a2037411d86f687a70fdc1f98479093e02d6476818e814f07ac053809307d61ddc0f983f707ea0fcc20f80011d2624b424b849104c230dc67581d10522081411182170316013405a80c301661c0c38486290bb61b2c332853b0a8e08f437b40c3904620b431485db0d96199429d8547047a1f32059c11f0002107c2cc83c101661fec4138769018614ec2b1823b01a203ac1e989771009030e4138125000208f407687cf145626941248147190102ce00082570c5232042eb85db0b9e1b2c06186650a7608f4076811902421eec059874a824314ec0928547145626940a38756816b000439787350e3e1bbc38787330e2e165c09083c1126202d4363857104961c6411d80d101d60f4c391897780c20cea1e9c40306820f4a05ac3c10b4e173c06380c3000e003405a871b0e560ba41d4843709f214aa498c53b0a8e08f438c492d87ee0fcc49288ed800201347ac80508eef) (ReplayFast.packedGroup 6 0x3fc08280a5006e08ec0f682810ab900de20f800105fa125c15a8563006e1f1c3b887c107a603145638935079e24ea01bc36b083e125c15a80370f06082c0df4037883e125c00082fd175a0dac15a8057037e00dc5638c610fe5015e125841f00020bf41b581250efa1bcc3bc89a51456151c1dd856f025a1b1c5fa865506f60d5c2178674802b00240238063024a000420f81eb0126005413183fb07e203fc08280a503d2125c1b582fd05220814111821f0476158c02b87830efa1bcc3bc87710f021d4c4d28a2b0a8e0eec12584db0292349a02bc41f0ac6000417e836b056a04940e081bf0416015c01b86c7158e173c3f687f30dfa1d6c4d28a2b0776051c063420b883e000417e87fb104e2b1c0c18a2a837f107c00082fd124a0b940df87fb104e28b4183891e837f12040df41c1856a1f041e981c1158e24e202bc41f00020bf41238057006e2b1c2b881bf8a8e1fca01bc41f00020bf40c1848114561fca00ac1eb0012011c0318001083e02b411081e9052e096400a856307da014424b80370f0620443fd81bf08fe029e25e882a806f011c20f806303d602b411081e904b2002400a856307da0f7c01b8243051e024c05386cb0bb618a407b82130072082c3e042138ee2035408c873a814f107c023800900c607ac056822103d2096400a856307da125c29d8037052e199405382130ee9029e240847d097a1fda00ac037014e018c0f580ad044207a412c8243052e0a3c0048047000200546278d25056a0c7c41380ed0efa1f1c2cb828d0dce00cc02bc92505d20b9200ac037014e018c0f580ad044207a412c8243052e0a3c0048047000200546f183ed104e03b43be880b0f8e0b0c19281190e96035453081fd1346015c1b8856914e10b0e2cb828d0dce00cc49382c301aa04643a542c391d60dc4477428d823e024c0928085002607ec08c87650f761d2c0dd826d0412035414685db01ed005601b8009008e00040288015058638a401c818302fe1fec555856915590f4e3e784810f810ba62b4892685cb240c0bd89188587005420f80470012125c03181eb015a08840f482970eea1e0c109c47b024712f43bf4015883e011c00484970002014401b806303d602b411081e9052e048c3ba8779124a00d436c8085002a1dcc1538b5a8247107c0238009092e0004028806307fe00dc0f580ad044207a412c8243052e0a3c091843d0f81048e0498925006600e437087fb0102021400a859702460344105c0d502321d0a091c41f0fae047c00080f7018a177407483d900c20b143f483a708261fba01bc0a700c607ac056822103d209641218297051e00240238001083e1c4439787350e4e1c641f68c4f0b2e014424b871f1b6600dc06283d907ba048a01bc0d1006d06fe62783d707b6048e5638939125e0dc449b40c5816a28ba01bc71f015a2d6c09b871b167e0bac38f812500321c3c0dd81190e16047413880c5002a07ec36a8717069600dc104830f0c9e188a062c70b024a021417286d51c6a00dc0d388cf00aa1c4a053c06303d602b411081e904b20a3c00480470002107c1e1836b07fe158c07680c51d723d7c18f8a2b145a029c38887270e32048c10540a780c60f0c1b5841f044207a412c80090ac600047af8a2b008e07ac75c8479051e024c0df81e50ee2029c105c09506e2293c0bc88ee83cb03740f9837114c106fe40887c30bc2151c78d40c58002018c0f580ad044207a412c83c301da107c0048563051e011c06281bf03ca1de440887c301ba151c0fe41e5844214d420f81e904b200241e1856300c60dac02381e50f061f3c06e8a6103fa0d542a688190a1a20ba0f2c2210a6a107c0f4825900120f0c2b1806306d6011c0f2877101b607f429f89a30fa6015c28685690f8a0d5454341e587860dac06e835914c106fe00083c301da107c2b187110e6a1c642a3812303f90316000806303d602b411081e904b20f0c0768093001203140df87330e6a136c39341bf80c6002412c81c1083e0f0c2b1836b04860a5c1478047023e03742f085d70bb6169c0f28783105a20442cc83b903fa1534417858f09f229841aa88190a261ef4105826d051a14ac0df8437098220aa0feca93146a05ec52c41e58a8e2a4c51a8a5902f61de426d878083831f3c3e684db0f850316000806303d602b411081e904b20f0c076841f0012158c1ff828f008e031418d81e503e61dc43e785910fa614fc0e041f381ba299a0f2c41f0786158c38887350e32151c0e0cbb315c2060c49e40c580020f0c076841f0ac60dac5158095014e1c4439a87190a8e2ecc0bd8b50814f000406b80dd0232181a04aca8115120f2454b4057951e05ec52a400980c609941fe8ec107de107c00083f905fa018c1b583fd04ca011c0ec84cf09d615f42bb800903ce024c0568057014e0254075827f01d902561498bad0002014415a812503da28ac4d28a2d018a02d404a8719026e038c38d870b00320a1414481218e1e1c5c0988712812b094c06e87c10f9a1f0c01c83b9054e025407d40c58eea1c443bc87810ee20a9c06240a780c6011c13283ef07f20ff426784eb0aee15f400481e7012602b402b800100a2107c17e82b506d6049414d823d01da28ac4d28a2d024204dc0538775054e1de209bc727054e1c7a090c06307de0dac1fc82b50aee011c13283fd099e)))) (q (q (ReplayFast.packedGroup 6 0x5ec11d80d103ce024c26781250002012c0e9807d018a2bdc0a388c0818b1da434a870e814f107c0048047014e03142498b24818b00cc02a841f002a01cc56482590012018c278822307da1574140829b047600dc02381d7188a2432053c033121a3e9c03d8063006e002400a84f10446015420f8073159209641f6855d05020a6c04280470002012c0eb81d300fa029c0a388b0814f1da423e876680f701546f189e9014e00cc02a841f002a01cc56482590012018c278822307da1574140829b006e011c00088f5064a012c03d8ab903ae07244a681990f2d029e0928a9a8067018c01b8009002a13c41118055083e01cc564825903ce0fb42ae8281053608ec0428de3008e0494053817f02f22a6c068809300662ae2053c09309e227a47d380d103062c94019c41f0aba133c24981d7039607547a3850f024200cc34a86ec80e7021402a83ed006e06cc03980a7022e043c0c080d70a8e1cbc06280d504161d2a062c05507da018c053818101ae151c40580370e5e01cc00081b301da02146f18015099e29840628479063e1a541b98a4902f228a2062c0310189035e0c0803700aa0fb404281b300e6029c08b810f006200040768de30f8e1c6406b81fd0632031606280b502fe28920feca2b02f2090a06bc7c70002035c30381bf851604620c0c08500e606fc595410f800203b439c88290fa603742a3810e822f029c01b805507da06cc08b85410a7e1f1a08bc085014e09542cb8073000200dc02a83ed036603b46f1800900c600542788223099e011c2b786cd021e06043e387190066035c36e8607022e05fc0bc8a2b06322b7a08bc001083e2d2c1e5811705fe2d120c0c03109e2049420f8273037e3e9c43f8aad0302060c0728ce300ae1cbc0a2849300661d94373844d1ed906fe0bc8abe814f01cc000803700aa0fb40d980ed010a002439a87cf104e0374053882f0a9a043e52c81791469029e0048063102201541f68827000200dc0d980ed1bc61f3c39a80dd14c20d5440c80151f5613c2039c001006e01541f681b301da378c0048063002a13c4039873510221f3c41380dd14c2029c1aa854d10323eac4174073806e01541f681b300c6043c03987c3101603742a380a6821f000401b805507da06cc07680851bc61c643978547014e06fc192831b1456043c7c08b4a821f05ec5c940a7800200dc02a83ed036603b404281fd064a23ca039c08504aa01541f6800900c60054278822300e6084c05381e7051e08142a385410e9620a413880d50b1e03e4286850f0ba620543dd85df081202f408742058012018c00a84f1044601cc10980a703ce0a3c0428255006e01541f681b30f8e1cf429f840501ae1f4c07c858f0ba613e4286850f0cb61f143d78355017a0ebc1d040a7800200dc02a83ed036603b40428de3002a133c02380930d4211e423e82050f8e1cf406b80a715a228ac0bd8243949a0f2452742058002151c40f874b01aa029c102804a842701cc02a83ed0426151c2a0820b1051084e01b805507da06cc3e3853f0fa6082e1458590822304444864073810a095400a84cf1c5a1b2c2ed8072837f048c48c408580aa0fb46f180370012011c03187830ef206fc04241b3800206ca0dfc04700121e0c01b871104ae01541f6877d00c600542788223099e000420f853b15921574716825905021b2c0f3823b0bb6024c48480ea810b00040428771036709647d740858efa1c44000822b01ba151c07683591519015601b8009008e018c20f82b507fe125c02a80850eea1e0c3888771036600d436c81bf08f61dfc102c1d7097906fe0df8b5b06122c945c98b7504660f7453241bf87b606fc0e0cb5b06122dd20dfc30d06162d520d9c047001202143c180370e22095c02a877100c61de43ba841f092e000402883ff056a005427884cf036614ec71686cb0bb603ec049809f1cea1bca0d9c925121a048c1ee8e12824724ac088c23311d1039e073817b121e0c1c48940e791ee0c1c47d40a7816a2392042c41f008e002424b8001006e01440428925164a05e455c4085806e00040238051014e38a2039c09901f5015e4928c2715bd015620f80470012125c000803700a2018c1ff82b500ae07b41ee807300aa1c7c6d98b3e80ab01cc12c8057047a09f414082930012018c01b83ff03da039c068801509e2088c0f380930002011c02884cf04a603dc2e985df010a048c417874f0f320444029805501021bb2091c4810d2902163ff87430f1a0444029805501021b82039c25900ae08f413d8281052609ac0048063006e0ffc0f680e707b2034400a84f10446079c049841f008e125c26787750f061c443b787850e76095c34a840d08f609e43bf80bd09821dec29783a880af096420f80470012125c031803707fe156c1ef823b052609f402b87850ed61284091405784b20024031803707fe0f7c11d827d052609ac61783db0a760054278822303ce02b420f8047092e000402882b500ae029c563871f0ff61ecc3c6811f04a61994039859703661b343708ce3010a0824009875a814f060c0bf8a9e80af09640048063006e0ffc1ef823b052614ec00a84f10446079c049841f008e125c0008051099e24946d9825301f6176c36580571c5a1fea02bc47f0902029a01bc00900c600542788223099e011c0ec841f04c60fec1f881e70126) (q (ReplayFast.packedGroup 6 0x52408781b30e62166c61080550daa1a740e78623031a15f412641b384d212340e8818c80ab0d2425b403387ea0fe415a800901620fbc1b581b30f4600cc14b829900aa15dc2bc820b013e032c37a420b93923bec4e9405587de00243d383f50f460fe415a80b1083e000417e836b024203b43cd8a2d01ba01520d9c00907ea02c41f782050366097c09041b380120fd4058820507de000407681b2840b15dc2bc81fd9dfa27020d9c3f507f20ad420f800107de0bf41b581b30afa075c4e3823f03e61f0c3e38095130a0dc44c341f3847e1f1c1e783cd1395075e0ef80a316ee2e5c53383cf101506ce02380a3172629940c0c2330f85011e4c489cd13ae0f3c11f87c680670fd41fc82b5001202c420f800107de0bf41b587a30f4e00cc076879b01ba011c516805594c207941b9857d1311011e2bb8579151e29c41bc8988806700241fa87a301620fbc1b583f90002097c09085770af20634028876d02f2237c49c8375126d00560048001083e00cc0238e9307e60fac02a822b002a1eb438a87550f3e1e9c12b811f028605140a38181036607b409080d101d6096c085849700a21db45d68179126a03e417685d91b5e1e842d48071119e018436d41b380121eb42cb8125083e14ec2ae857105021b34671819703521e1a0c0c0090e2a0a4c14b812100c708ec0688062802b015402383eb07e6107c0198015028605140938181092e1e0c38887750b2e094408f81d7050206cc14b8121047614ec06885710d961b342ed8ce301f2065c01a876b03921b620ebc77d0f06107c3c2855d0a7e2e4a0d9c281024a06a40cd876a8303000420f825b01660484018804d0a7615740e782810476034409281810352066c3894181849e03e42ed86cb0cca04940d4819b0f31005620f87690e1e094400a80db04b6048429d855d0ae20a04365823b0bb6034407c412180023eba06dc001083e125c0288924802b00c40bc80150ea5015602383eb0066000420f856301da01543b4870f0eae045c3b2405580020fac076841f0ac60fcc0048055092e014406b81270f061c443b881170ef9035e3b6807382f2249202ac14502860fac004805501ae1eb438a879b04ae01ca06bc05507d6050c0a2800101da107c2b18e9301ae1f1c06d898314be29ac1c183c914c1036e06d871881af0fac1228073800203b420f8563021e035c2cb812100e61cba090c597023e187c3618c230cca08cc07b40d78e6a209c08f80dd0bc221ac618405587e60fac0a1814501ae0004076841f0ac63a4c00480550f5a1cd43e7882703be037452f8a6b03e60f241c08a6080ab00041f580ed001203d408f825700aa1e6c3d3811781ba328202ac597028a050c0ef85730d9a338c0cb810f00aa1e22087c22f046229aa07ac00107d603b420f8e9300121c5438c872f03be151c5bd8a6b172e0f2c1c08b8481af107c2b1800904d60a3c059803101ae03d42cb810f0e2a1c64397825103be151c4458a9d0ae5043e2cb8009023e095c30f86c3184615cc33280f903be08cc3cd40f5800203b400487ad0e6a1f3c413824f023e03744358c3101f1035e00080ed083e158c00480d70f5a1cd43e78827049e037443580f481af00242cb86890e2a1c64397825100e7151c2b886cd1116338a023c0330012011c03988110ec61e8c09384d71a6d029e135868880e701cc02380090162270404289b706e226f41b583d907ae07b44e3823f0f9e13843cd4085863e0ad2039c0470012077c38a80990f45011e0198009008e01cc3aa870f01461d8a039c0090286051403980850f5a028c4084085823e00242cb82570ae61b34671826b032e021427b8125083e2e3c0d480551c3102163c380a30f250156092805480e705140a1800909ee049438a87350e4e049c128859719361c4444486cd19c609ac0cb871300ab07140d44047801202c427b89c280670024019804703be1eb438a807301120152039c09300121e8c26d809f0f5639d437a405580121eb40928001083e0fcc1f587a7010a01cc1f583f300121c54000825b016600c402a80eb00c63eca042c1250002107c02884970eda01ee0bc890a80c700243cf87ad04ae14ec11b8ded0cca1db436580b30bb600c407c404780120494000841f008e018c1f983eb15f228e457b84f301da03ac24b849104b609fc0e8829b0a6612fa039c5630f3603b42a38a4480c7002409284f715f1011e023803280ab07b40928001083e0fcc1f5855d050208ec12d8051092e242a023c09300120494000841f15f213dc27983811d260fac5798af107961cbc3d3809d1cea1c0a019c033006f002409289a1016204944d0838301222bca019c125000200cc01b804700c602cc12d805507d603b451c40558012049402a4063801204941f9805581622682023c009024a107c02381790eda1e0c2708af70ef20fcc24b40478012049420f890b11aa125c1f980b0806f00240928a3913421adc1c18d4f15e500ce09289a100120494058838f070627fc58a401584b602ca004c125083e018c0238009002a133c2788223006e01541f6808500e62b242ae82590502079c11d829b01260344019807b014e05ec06b8493064a12e40ea80c5120e052449140d780f60214053817b00662494023803700aa107c00a807315920964004806309e2088c1f6855d05020a6c03d80a7010a) (ReplayFast.packedGroup 6 0x312c04a83ed0f3e013405080170dea1e7404f82a71391031e004801901861e8c0588055006613dc00987ad002a1db40bc80c71bc6033c5d7893913aa0dcc6928ba6819f1e8c26d87ab187a0acc105837906ea2e8a063c001056a0144497893906f2237a061c01300aa00cc004801907e60fac04a80630eda05e406d40958f4e1eb4000841f0f36158c07680dd0a8e2a4a009c01900aa00cc20f801307e60fac24b809500c7107c12d81210aba0a0403140958012006402a8033083e004c1f587a700021eb43cd80378ac603b408b401380aa00cc00480190f5a0054092841f09ee02143d18013039a030c0c58095051e0a540b0803709221e7c62b844f0f561e740d484db054e1e1c0cd8b06806f00246f183ed063200da061c0090f4613dc3d6841f00620c9424880a118ae030a009c00900321e8c02a803309ee1eb400a841f09261db40098c5702f2030e37a87ab013e136c3504095839a011a009c009003200540588d5b0f3a089406780130db60d3c00387a300aa00cc27b87ad04ae107c249876d18ae05e40b987ab00ee136c7c385c4808f096c0c540378f4e000420f879b0ac603b40f28a2c8033015401980150012000420f8019006e124424983f307da0c9418c81cd031613dc12d80950ac603b40eb4037801200dc055805500660054000841f030a07f474983f307d60e2c01a8051039a063412d8d0501da025c02340378032015401980150012000420f8037018e13dc1c7838b1d260fcc24880a11392273406188de818f00dc00c8055006600540048001083e02540c281fd1d260fcc1c680a10069030e0bc83091c850286112800100a201340e68013189502560048001083e124424983f31bc60fb41928319039a062c058825b0ac603b44e3823f03e61f3c3e187c709c2025201bc015044a024c0654035924a05e40e08e428033015401980150012049400081d5018600dc1128019189605843f18013086e1134376882d09e60d3c1de803503be028c40883f30ff60134050403584221bb412780350a5a1abc61180fb193e327401887fb0f06123c0c740358b321bb41278001083e137c4088e9307e60fac3fd804d104e00d446c891f0d560e0c1e28920806f015401980c3002a075412781250e12083c04e8137189605840038437089a20b41e08c85018e32042e881790d6a14ac29684c31a6e00da09bc055018600cc384809d001202ac00a8227105a13cc0fe89c3013a049420f84df09a6268440883f3092e05c469b40c3802a075402a80330012049420f8137086e05842608291052a089c11284f3015606f44e184dd09c2203c1f983eb092e06cc06141bd883e077c04e80a30dfe0fcc1f58497093e06ce01880b2826f00540ea805500660024092813702c2089c11284f30156058e4df81df171104de2cb801503aa015412780330012113422784f3026e1f840b181b30d8e1b2436585cf0c9e176c0de87f907e60614407848f01461e040bc80fa837b176c127811f068e19bc0de830f01f2328c1e3880f07d6208a0dec031006a1bac430800700261c1c1078ce48367000420f8c9b0cca203c29d8e9307e60fac15887f91046151c3e6812104b6125c0e080da82c701541278033002a050420783b7077e203c38383eb07e6089441187f91896001c00986eb006a058c332853b0a8e1f3406d81a784b604820b1c0350d921b2c2d4864f0bb601dc18780f9037a11bc06e8d06826f000426e810f077a0f041dc86fb0fb608941f98c4b0faa004c02686df014300d44934055802a002438a805503661cd40508437089a113c399871b077a043a050c01500aa06cc05083f300121c5439a813703aa0494000841f02c2058c2608291044e089424b873309e602ac05984dd009a01e40d38e9d0e26066457c40a18e6a07540048715024a13dc3938c5719361ccc36382110772173c087843702c2058c11280070dde028406341b3802a015409b80090e2a00041f783f507f206cc05880510e2208140bc812101da048c38c413783aa002438a8125052a058421b844d089e1ccc38d83bd021e1cd41fa85830b0204da087c2110b9213742d5405580121c5400a841f00aa1cd4087849109260fcc1f68325039a13dc393872f0316138412d85630e32151c5cb410f80121c5402a873504a21cc400a81250002107c0c28e9307e60fac38f810f0e5e0d241478297052a312c0b086b1086e084c34d86c30ae2151c38c81c104b6036a109c1250cc606a4389418589ee04de05881fc821f002438a80550e6a09443988015021e02ac058822507d61cbc09b81210e32151c5c941378e6a0494000841f0a76158c2ae8571050204dc364410f8e62002438a80550e6a094400a81250002107c0fe84cf09ee13cc2b983eb044e1b2408785630aba0a0409bcdff0536014438881c702f21c4c0c2890a821f0fac20f80011d26048407680f5008d01560048715002a000420f83ef07ea0fe41b582fd0e5e02c439382b5040a01540fe8581024203b4516804706e62dfa02ac3f507f20ad400480b107de1cbc20f800105fa0dac38a81410b0615f424a812102e20734076818b145a013409b812900da1c6c2f280170b5e003c453401580120494000841f002a0fbc1fa83f906d60bf405882b500661c54393870f0e3e1cbc1028127041a1c44134812101da1c644d282450286))) (q (q (ReplayFast.packedGroup 6 0x420f807707de011c17e818f163e05ec3b6407780121e7c00c801308f21eb423d84810f521db40e8818f031a099c12d8715006e0fac62784f70f4602c404c89bb136e270c03b83d50ad202561b88b848033004c23c80090032028c061879f012a0c2c3b6890d0902011c3d640c38012378c1fc83fb07e62c8427b87a301622c9c1ba89aa814700640098479001205ec3b6809506020fb41fc83fb006e08ac12d8eef031a180c2fe81c50c8e1a1c6ae8786812b11e40c780090f3e011c18387ad08f61ea40e8818d04ce096c01b83eb189e13dc3d180b1136e2d741ba856916ae0f5c5b040378f361c543d68001083e00dc3d34019802611e404a8019014624340bd8e430a460ad41c5838d124e029e0ef88d8814711e40c1830b1c85006604a801308f20004023801901460fdc028804d039e063412d8097014d02861e780a0814f107c1f5856307ee03d439a404780020ff4028804d04d2011a051c095056a004c004801909ee077c5ae83070fda0dcc0518b810e3e0fc41b540958012378c1fc83f3003213dc0ef808b170102163bc80a30e2100d600c81df002611e4004803507e6378c27b8b81164e2ddc0bd831306362d740c78fb6806b00640ef801308f20024000841f006a02140268051039e063412d809509ee0e047b783eb16e22c7c2b180ed16f6297c1e680a184661f1a04ac1df0002107c5938b771d26301403b82fd16ba2e5c1ea83dd1702299c1b98180810b002420f83f707e213dc7328b76806b00640ef801308f20024000841f006a13dc1c58f6f163e2d5448f817b061a390a01ac01308f2000420f8b2716ee249c0bd8e931c860ad41868b5c8033004c0048001083e006427b80350162041408383fb07e202cc15a82fd010a148c5aa830d123d02163fd87ed0eea13840bd8b26806b002400c84f7002611e44d589c302f600d42b484e1138e1de40c78d25136e01dc4dd8085060e0fb43f640778002107c18d83db05f900d600484f7138611e44088783031e34944db8371137a378c1b587fb07aa0c1c4dd4019802611e4000841f06de3a4c1f983eb00322efc03b89ab137602544db837f006a26f42b483c9104d02560bd8307179a1fec3f9862f0a8e168203bc53b07d60fdc1f9841f00023a4c009838f071a0e0c03b85690ff6209c04a8b1f16e205ec1e6878314be069c0764095860e0f245ab407796ba2ddc5c0830707921fca00cc41f00023a4c00c807716ee0e3c4dd4077806a0fac1b78013083e1184042838f164e2d7403b8b96810b118420f89ab138e26dc03bc17b00ed00d61c5838d138500661f583f3083e0004749836f0026049426781dd03b600640bd8463006a26844dd89c70ac608ac0b686030bfa2f1c3188bf50a4a229c5e689b706fe1ac44de89bf098e371201ac0130032118c0bd83eb07ee0fcc20f80011d260dbc1c68383006a2e145b88b5700ef158c1158ea0806b05ec09284c7006a34dc5784055809a011e0e7818c806b131c0bd8125006a34dc576403588c605ec1838091179a3c4c38f862f0b36047c07b8bc70bb605b40dc8cb08033107c0008e9306de004c7d389ab163e0e341c1846116362c8418384c7085e1aea009c0090002107c0098fa7002e006474983f307ea0fdc1f5803501260e3c1c68383015601545928b1f16362c84248849703a201dc1e583c9148e2cac07680eb1a52011c11280c9009a020c4588061028e1d7c176875a80ef107c24b849103a2076c7d3872f104e1fcc26e83091046243462b822903121d9414d8143014d01560498b4116662d2403b8b5107921fcc184805480ef107c5a68497092207440498fa70ac6157412d80470502028414d823b0192034445981470189015639786a1104d00d600c8013002e26ac0ef8b270702022c59040198026005c00c8b2500662c9c0ef89aa806700247b040198026002420f80b1020a041c1fd83fd0166125c59240178012000420f8017003202c4082810707f60fc41fe80b30f3e0ad417e849715a6245a00cc009002e1e8c00c8b2709ee15f42bb83f90b0226c42c282b5168e0dcc59840198012005c3d1801904062c6c1bc89aa8033002400b87a3003202145a38375136100664d78b2f06ea26b200bc0090002107c1f983f507ee0fac3cf8715002a018c3b6849700a200e448b40158f4e1c543d68001083e1e6c2b180ed01ba151c52c40138012000420f801307ee0fec1f883fd09ee0ad41b582fd002a124424b81d10c1e00c408280430206005c3d187a700322e040198373139e0f2c4c54033973e0f2c539401980260fec00483f707e20ff427b841f002a125c24881d10c1e00c408280430206005c3cf86db06960ad4092836b0f46129c3d684db0f56315c3aa8143028e052403b85c50c96328c188879d06e20de422589d0802f107c00082fd06d60ad400b81df137a26dc4dd898307960dc44054017883e000417e836b16ee299c5c083cb104e202c3f986e704a215cc1a586c90c9e0c441b989c2802b004c1fd841f00020fc417e83f7056a00241fe84f7002a07f40828034802b004c1fd841f00020fc417e83f706d60ad400483fd09ee1e8c3d38015002e082c77d8ed6802f004c0048105031e035a00acba3174e2e741ba83cb139203fc53840138012000400a80550066006400980c301621e8c06381cd031e0634692829504b6) (ReplayFast.packedGroup 6 0x320a1c1c1d5097d0d66114853682bf14bc72d845903aa057a1aac4cd0ce90d3e2388f96869710c46e3434185a239aa190c0fd01550c6e186818319fa0ab218cc02d1be50c462618da51a550c3e20b8c7285ff3ab421683350d7d0bf60fa8cb885d30cb45ef8d60837306e473c42e587c60422161c3950559028623580a0857f37dc6dc4285860e395a13dc27b050a03a20c2c46103090ac6213833518990a5e0128876851b023c045897884f30244044808d12fd09c62338cb504d101060ad804084d3119c704426788ce3812131c3a31d51081e12282070c2608d212fc25914ed027604e824f076a173407b4255833a0fcc64742538a5e13d41fa84f281030a7c210405f805237ca020c13b053a0b84358801f1b36017c020808084a3130c0a7424d861a05fc2444243865e0af20f9c2db03e508fe1ea836a846f10b463e83351bb9084e0bc8cb08423066c6ca420f8666119c18482f083a7074c03f420b86120cb46c042058b3e3052101c30919fd07ce1c682b283d30c3435d41e585c600820edc3e1183902be76280ae83af0db41b483c306de2f72076c0eb1c0203b20e4c02701fa1b3c6cf8e0101d506f60de841a83830cbc2d141bd8c0218c415f81b98726254415541b386d20f0c24e41a7852e0a640f44185860e30320c0c32d060e36020b0c45d176104e61808f18826f180431882bd1bb60aa2092c19f178104861c38d48823f0c046dd411185a20444656411787123522088cc6f1f510426749836a820f3bdc63640fb851e0a5c0d640818392020207cc4cd14d503d620c841717c1039e1c4836881af075406b40dd876e0a9c32940db89d214e206bc44f097d033e05a88e5144a05fc51740cb84520332063c02519c2099c02640c5881202f413c40c3818a030c59b81831221031656688f902fe2a8a061c17b02f224ca059c959033e2b9a058c1a10336258a051c4cd17e1028626683c917d502162338183061612c475d40778122297a031cc4f1c99015e196819b181d015621884cb18f20d32023c139177a32c201cc89d011622f201bc8b705a222e2019c2d505ae2d4a00bc299052206a200ac9f914020e644fd401382f60782004cc65025900060098a9f0066107c00483f507e6005c00a849700262ae400b8015083e00040048e9307e6004c0bf877506162aca019c00100120fcc1fb8017002a00da00bc00907d6004c00b80330072028454f40398012107c0008e9300c500ce00483eb083e0fd42b18013157d005e00483eb00020fdc0768013144d005620f800100123a4c1fb83f507e60fac00a805504b6048423c80b30a761574018804d050208ec06880eb002e25dc01987230e6a1c7c176840304a23bca019c01700120fd41f98015049e03e42ec85db0c9e1b2c33287fb100a0bb41a0830e802f00241fb83f507d60054413872f04a237aa004c0130012000420f801707f20fbc1fe82b505fa0dac0588033010a202c01c877904d2015c2bc8047031d015e00080768073005c1fc8013056a00241fe80b107de0dac01980850fda1c9c0008171007200de02880368067005c1f7836b083e00041fc82fd056a0ff40098577006616040238121031e03b4515872f0fe61df43e3803901ce044402b4017801213dc0098017157500660488a26802f004c00b8009003202c404fcd1b1569005e00b801500260dac1ec83d703da028c3e784e10f85006600983fb056a2abc1f8836b07f60ad400484f70026030c00c80850fda202c1848037083e00041f883fb05fa004c0848103013d00de00988f4803300dc1f8836b083e0fec009801901fe041c059849715ae024451740c3883e00041f883fb05fa018e0098ab2806f0fc420f800107f60bf40098ab307e20dac1fd82b5001213dc00a8013060e1fec3f987ed09c2021456c80ff079628c200bc013153d005600980090002107c0618037002e00541fd83f107ee1e7c15a82fd15420c1c5524015818600dc0048013002a13dc3d180b11556263c1ba80c5154e080c5504015818600dc00483eb00c60052062c0c3006e004c004836f06f213dc55540c380260024000841f07f20fbc1fa83fd056a0bf43d3836b0f4602c404285770b0201de515812101d900de00980090002107c03b84f70f4600dc1fd83f1056a0bf43d3836b010a03fc083809f9ece28aa01bc00900ee1e8c27b8013016200dc061809f189e0f5c042409f80ee002405887150f4613dc3d6801306d60ffc042831f0642063c3b680c5013e1bd40098009019608a43d584db157503164cc817f11a5030e00480b10f4613dc3d6801303da030c1b583ff0242021414a831f018a2674570837515b5031600480b10e2a1e8c00980cb0dea027c4cd85691331030e0098c4f07b2021201bc00900ee02c43d184f700261e6c01b8c4f010a0f5c1ec80a390be2afa042c993158a2b641bc8996806f002401b407780120fac1fb803700c700241fb871507e60fac3d6841f00ee11e4031849680ef00241fb871507e61e7c009800100aa1db402884810072240202ac001031e096c02a4035991603da00cc0091d55004e00984790012000420f801900ee00d41fc83ef07ea0ff402382fd0162063c58f89bb02f6021203bc019002611e4004807707f20fec1f980c309ee1e8c058817b0eda063c18d832116aa26ec1bc8b7680ef006400984790012)) (q (ReplayFast.packedGroup 6 0x6ce1d181b31cc516862168ead066a364a2cfce4f095e30ea2cdce7705151666463845f1181165604789e68b1f02345084577861a15da2c3c30d0b01160e0c1817b122916066da82a88af3022c4e04577982239f22b9ca11011a29822b8c8bd0adb023c450455d93ee097e0468a38840f097c46582071295156e5ab809114b5155e0bc85eb19f1031e03c80c68aa305e418485410425151e27a8ebd1f05150630185fd0b7218c45fa803d0552002c094453f885e119c6ec42ef860e2f941774509829232e2225c46f05d219fc33b81ef016e170c284813f0596112a29cc4c908d619fa29bc149085206642f7453388d217ba296c8e3011a23a2295c3931c1914a6262846d0ce9149e2118cba8a3711845e6830719f9144e23186768a1f0e4c1ac44fd866a33341ca44f9805e37ca27bc9fd1cba13b61c983c31e1113ae1698cd489d333cc10944e186123c8c72944df886a3b7a26ec63311fd135e14f8c50897f13247b944b7804e3e72259c2a118ed1276199819f181d12560bf83b689270cb4668449181d20fc4077448f88ea32921e6c4b300b508961128e2687970f2c5c283cf16e10f2e1e583cd16f5114e26384cd172d112e61a82c4888f05047cf440d82f60ef2205c3330779101e0d08cc283cf079c0cf8fa2850f14bc1438f4e87f7068478743e782462432159c38705650b7616e8d3c87bf053409543b788c616c2174c4c3192109c623382e881470ccc138403788d6028a019c033006d0ec62138446806b095c01a43af88ca12521d2c4631e590936231824c85df1184177439d899a15421cac469195d0e0e2318d0286fb10b46264359899239fa132c52f09e2099427a4347831e07346b141dd88f607fa0dac17b0bd2180c094812d02da37a410681b503ba09bc30e4345860e05ec5e6862f0c662f1c34085eb02da37a42448129025a09bc0da824b0ade083454e4293885a304a145c3a70a3509fe0468a1484fb02344fb42799ea6114a135c08d1285097e24e817902f6233a103c179030625820f3c9570336257a0e8c46717d106fe5b58c991561062e04489c4823b0f9c07640a7924e029c47a40dd82f60c1c58140d5829205e420740c5979604a2052c26d040d00d601a8e2c802b00540528b0d07362c5a052c39d073e2c2a034c39d09ad01261a284b68047008c046828d14c1008e13c89da801b11c425c8f6500d209842ba84f1053e0a74024800d05c602940118393018a0a4c7cc40c584460a6c12f82810a3614da052c4710ac60fb4248806b83a212fa011c0491e1615d47b284f100d2008c1118e4a804700342ba8f6509e201a402482a3053e0984267823b185e0a0401183fb015a079c28d83588047024c151829f074e0352006c5751eca13c4111806905460a7c1308479099e14ec7c1806b091e0744226844b0536062c062828104fe097c757827d1c96024c00683a501a90036049800d0e8e1d443a28741076e0a9c1be400d801a1e2c3ac87e70f62140c09880bd14010036204811d012600344098831072a1ff2006c3b10812047404980310d4203743c787210eba1ed40528043001a04c405e8023113d03762cb83470cce1b0c2b640d58e921fc440d88090fba207408e840d01a903167b2806904c201ac0e8857509e2088c0c58031053609ac225848f1f060a8c14f847108f2133c29d85630abe35cc71283a51ee2392c1f88093075e03143a487f110362024401811d081603562cb80dc818b0ebc1d880c50e1a04740df40c58d421f443df875104920354062406b8aea11c41c1849080933d9403482610aea13c4111847107be12440358407051601247c18592880f0984024861a851715d42788f65044601a4130847107be1244035829f053a0b8c0248e9f07f61cfc203404980060a4c140828b0316012407444079c9602b400f80ca87bf11c42ba81d11a520f7c2b141bf8e6e1cb438e87250b2e15b420383431b1901ae1f6834e80d301ac238857500d2157c6f7834e80d301ac26d800308e215d424984f11eca088c71281bf1cee137469481cb00d1137661f84711591079e1f6834f0a1a0e92035cf650aea13c41118c3f09b6079c1f68003069e39247128259050201ac768806683cf30fc238857503ce0e0e7c183ed1e8d079e1c18575187e11c424984db053e0a7417184dd03cd0e0e23885750706124a26ec01f064a3ee20f3cc3f0aea13c406583ed09b615d42788f650446392412c81e70df202b21bec37d0b6a15b226dc4710971135e1cf8b648983161c25f44b980021082253c335197d12867c18c6b1cb5127e22e8e1683f307e40fb829a821b0684086449d919205fc4a9449589923dea246c315071912062ab8ca488ff117423289d6871b0e3415a447d833e0ac223dc5a518f9113e2198bd0887f0b4431f443d8332167c698441f81fa3112209c3e3005e0dac1fb80ec881f29bc5de821088030e3418982b487ff0b6c69e43fd866a10b42398dcb062a0b2c7b48e1e87bb15d424943db8a9212b21e9c54d09590f1e49083c5811e238a1e0c08911d10efe46c808711c50ef60cf8c7d1aee3cba078cbf317aa00fc15680f11c890eee0c18d20876b05ec658437586ea260450f837314450dd61ba897f06f228721bac37506e225f21d7c71d0d421f92006c00b001a1b4a1d4c08d14c50e562ca80dd868e037213bc59504ee) (ReplayFast.packedGroup 6 0x312008c0110366123c52f8a4714ba015c535448f84c62982155c35b055506ce31181b28003000424745958002331a0e4c0010391152600086608a8f00046cf451b8002318a284c0011e8113960008bce8917000443c444f800221d2210c00119bd10460008ca48807000462e437782f60aca1a1c46106e2131c74342fd865a066c09a8efe85c305ec74c8bbd17f906ce0d98a60836b0c1c0da86310c8e2f341548df118fe0ddc1a18403082106ce0008dc9144e06cc5328a5f14b60c1c523817b160629720d9c01105c2296c0d98a5e85c300046e48a6485670c1c230854706de146c633856703b238c2146c001054610841c48c970ab23e0a067c4350d1e3312008ca3914d20bf40678a5f144e00441468a83056610cc2658677177627840a4844f13b50ace52f84330b2a0acc45286d905c10a3652f8595051a10cc1c885a905690ace2d486b08023289c17e80cf00220acc52f8a830dbe1422170c6df086629ac23586da8567298417e80cf144e1734008c54914c2297c00882b305c22292159ca6b08d610cc79a867b0d0614e42f582b3091606741b78a671306077c6d084e502823e32008c433000e051c24582b3070e0b2c53585390b6617ac0088f93025515265308001070a32940ce845b114a3cd42a4448b94d62294219814714ce14e42f58da113050abe0008ca505b6122c1bf82ae8a0738ec66e8c9285fb29a42818a2714be177426582fd06c6033a2eec503144e033c52f85dd06c6140417e45dd8a06289c067829d14be136c5328f3f150a05242ee450394d2033c51386230a0629822eeca4f033629bc5de83b48a07297c2ee85030a02000452f8dc908ce0e140ce8a650dce05ec58788a48dcf0e1452586e586d61b561b4863b87860e4c13845038002372423384330cee18dc281814f149614fe24989d88a0710cc23386770c6e29f45298d61065a066c31d85030a7d17760008df51b9209542ee84c31a460e144c5808713c9177623384330bba053c36a86db11451b1e36389fc86c700046c2405588d610c41cc834b0ca201541b182a7006d152621981470bde066c52340cf819e29a202bc43508d6066c196854d00ae152c2a784ad19520bd202bc32d033610d4235805702de1524730454d833611ac5e08beb0a9a14fa370c46b08c22a4a284c6d90a12298a36ec6770c6e124c4ef435780020d5a05fc1d9017d033e06786dd14711b7e26184c9152d1b7652f86dd14ba291c535819b065a06ba36ec6d900023cd414f842108b610cc33b8bbb176e291a36cc1f513b5142621985088d930c246af463b886629f419686c9033633b465985f109fe32f22eec5dd14a5037636b8d4c819f033c51c862314b6297c513863b148e297406e8a648c7700046e48a60819f188c5348a5b019e0d145138a3914be298c5308a6513b607d436b86a685fb10cc5318a6513b6052423082fc86af25245e788e8819f297c06783570c76290c53a86d9152906d623081b48db300041b884c7053e10bc7448c33152118ee1ab80cf14be296c1a2863b06e2299a31dc467099610ac33a8bd5179a29921abca69019e297c1ab8a5a8bbb35444f14357868a29941ab85018986299a1abc467085628fc20d8bd50c8e23fc530434580020a7c61940cf80020a7c29d8a5f099e108426d845b019e1404436886f1466295c5218a75152205ec1a283071a6e2ff41ab863a8a03132c523814f14c9033e000829f0842116c26d8a5f0db2033c53a8a29147629c4524817b03362ff44ee85dd0bfd033e0c883291eae297c36e80cf1466290c548817b0336373a067c191065214045328df10c8619245dd85a5147200040cd8bf917fa0ed40678d9f128d140636f814f1be21404321868f095a066c51c46df948207d44f146dd8d56293a36dc14719711b6652d829f09b6299451c8a2714c2291c452814714de1b5e2fb84dc8dab28dc0fa89d887170b6c09d8e3b1ace0e2c18f82ae8da710b47668eac8a2f19fc6c585eb06de13d609581d909e9120609d813d032607bc0d78d1506b111662158141027604f40c981ef194d057e000852f02be11641488219043e145c71884810b211b4619a81a118151b3614a8c2c81030004040462b8c563b621f7cf4307de0daa365c001027a10840a0845b1b7913f621684fc8d933dcc0cd8e548d8f0e8c2e6c3850b99112626984488d87000462346b580020a847c246af8276359c72c42b183420ac2355c3d71ad91a7e21382d103091a761998d3e89670004259469b834238da34ac3c31e3d06ce230830703651a262318d388ce30e4c4fe400580020012334c32f181d199e50c808f1705199604589c48cc70cb46c4425d84ba03ba32dc08f1429196618489248cab291c329c08d1409193e534808d143101ce0bd80728c9b0e6c502464b94be18a60468a0e8c47023c4ed461d8112271a30dca6b011a286a309ccef1a2a397a307c3a517fe347a303c473092d104e01783e308260be22f0c02900c5177e58e8a5d04662dba2eecbbb1a99176e18985d986fe0ad22ebc5d7126e05e456b45d782fe160c47e45d3805a0f546f182f888270cdc20945d1992e0fbc27845cf97ea38e22e6cf4307de39722e4c37f1a4910f60bd843c8b8b0b6c13c45b5800237222bec3810afa13c22d8c2cb1bc916ae32c80f68b530c0401b45a7870a003226ec64909b9))))) (q (q (q (ReplayFast.packedGroup 6 0x132c6eb443d88ce0d0414282db1c7605940a08579172210bc21e45799e2215e2142c6fd17222d7c0bd82848dfb3c4432d4341825e2bac5928b2909961bf41a081411c762c6a395cb69163a3c445b643458e3a14241a2472397b239ea1a2c723068a0cfc70d8471097204bc0d5895d03361e42391c471025e1c8c15b832f067e12e40d081ab0f210d3e7248f45069d1c8e238812f0e4606640d584b901020cfc70d87908b3f05c41808cc10b3d1c9e2578e4e8e4711c40408b1c8e43300c1da471f86661e4238ec5090e06004438d83e5129e0e4c58f89690a76066438e8b63086a1c7c5ba85ad0bfe18dc70e82c08e3f2d8c4b4843708f2386c13982c08e3b16d47318b75141e2de438cc7191aa51c6e28486178e2e2dc2139c6390b7e2f1c660833508d20e5463e8e4f00b612b4139817718da185c11a4719977a16b238bc08f141d1c5604589ba8e270e4c4a88e9487af0b4c196846707ad1c0e381826a89bf301c26f471188de05ba384c64704d1118623087088e1f364436885f50726191c1b6870d878609a2385c4c316b91c2618381d797c20e4c0eb470786123a9a381c5090c52194c19980e48dff052437ec1a108ce17ba37dc639178e31f237cc4cb098e2e52072c19901ca302402e80df01c2303a072c46f0bfe190c0728c148def037c06988388deb2dcc7908b1e8de70cd40d080ce8cdf06642fa86030cdd039607282f48ddb06842338d348dd7130c373c4611a191b9604689ea881f2da445c817b081d1b86231867e8dbf022c047897a8dbb0a8400246cb811e281235ec1470a6710bc299469d833611a42178bc08d13066c6a6413785a604da33dc147147a1492337cda3074a2e1a32fc2a109c9101e19a84068c7f02244a0463b811a282a108c435066a3334108462582f61a222eec08d11411746048858e8b670dbc1b545ad83320e922d4c42902921636231843c8b17117433f4533833614ca293c19b0a4d15fe2318ce88afb2df4490896b0a3a2c82207c147081d154e044808d12f514fe5bf88bd028e10f2290c08d141914760bc8c6887230e44006450b86123cc2283c4670bb9140623785a2894b0cb425244fb93fa18ec72e44f3992e18ec07344d1861205e4581427584ea16b2252cbd706de1b9224cc1791a6d120626186c8889b0b4c1eb444985aa3c9207cc0f914c10ad61c88165056a0b2c6d540118c4629842d9801087df021c4c143e7885a39021efc50114d10f4e3248fb48347068c27d434188561a72164c15b1c160b7c6b38456826b155c25f40118c4629840088a5a821f13141e94011821e004409a8a5f15060d041648a6305a2105c19683d798e218fc15e42c99506298c7468e8482eb10b40ba41358022043c164813514ce14bc2d483890ba10b2652f8341150629ac164894907a70cbc2168cdb094d0b2602982a3085a0cb46c483568023043c52d801105920d041bb8a6314be29941838d81065a297a1bbc2a31d9d0d061318a5c8593289c52f82a309b614ec5328a4706ee21ac43481b514cd043e530810f14d105a6235867f0b4a19dc347819f072a3c7c19983d2821f296c087834107ae3cd40b48a5f1506106c30082c914c50f5e0088341021e289c52f83e707020fba1a0c34114d10f460a685e90d0a11241ef43b387ae35021a0c5b5021e004452f8a2714b61b9c532830714c6276c52e839f02210b2652e834113b505a62188a7a821f297c37582c9021e2a2c54c8a8d08d629e421886dc821f296c16486eb144e00445348a5f1506043c535816914ba10c429c85eb0b4a33dc53243678bd6169467b41698992292c218834b0cee180434783d0821f297c1b384791506113426484370856162425f86770cf617ac35486bd0902064c09f813b03de05041ac8507025604a41d98169021e154a240c1af065a2972226ca4b0696180429f43d188620cb46778edf0326382c4514367950629fc21889e7073e124c31b8271010e19dc1e1898d192e1b7a164ca61059229a2181c15b1f290b2652d86eb0592297c79a86e108561bb420d42c9944e00443758a5f06ce0f4454186df085619fc2f58a470cf61af433b86a914d6299c181858909020e4c28381410592134409483290aa605a40d743e787a2126418143d195061b7c215867f148e155c33b868f053e07bc09f819317820f9c272844c86071b7c541842b06b219dc20d867f191a2a5c438887314b21aa42d285210a16344c2c6858b060619bc31286190cbe0f445f584a5178232c40bb823486cf297c0aa8f35150610ac33b868f148e0d9c226c42b14d632dc4a443678836344c180844d03de13cc164832917d60e041b344f38726323428e857c89330e4c754444d853e04f409f86cb1a1205640d281d902e20a6c2bf84f3089a1262375c6eb144e298452d8a5f0b6a00445238a6514ba0c1c378c32d1cf61bbe32383828ddb3ca453246eb944e296c0088e7314be1b9e5238f2714c91b660f783588dab10b42d1c32d0b4500460088a388d070e1c36a8c1c8c7f18e41b786451add00463118a611af20042170c46705c10afe19682bf0c7d19862d28eee8ca31acc1c883f91f05177619688428b9b131c16c415f84aa0b6c0af45b39bea16a64c1848f810e276a008c62300210ae61e4841b0c62194466a8beb0572363a0d9ca67026b131453540c582920b441968db9026a) (q (ReplayFast.packedGroup 6 0xbf608f816316fa14245b88b2105fa12022bcc4e5121d120600984e109021596284853f889e149a240c481023e004c5908b6501aa0c42240c4e1023e058c009850916fa2d9c5b9853f137e151c4918b2308de02340088c010242045c5c58b59171210cc240453f810e1382293c08d002113860b18a1309c20a8c0098a0501aa145e27288e2837318c40dc44e1823e284226fc4e51239134e04489be86bb078c42d88591881047e047801306ba0f7408f435d9416137c26980c506b90aae31682ab0ced137e0b18a1289a71424507435d80261424048835d00210ace0be8b6482c7004c159844f02c512ae0438a0a887b26e40438a0c881f057c50742b38566058c00983dd80561652170c46f09c10ace19182b3002614241ee840f117a2c845b8814705c1103e45e814716e22c842378b650a8e138449043dd8ada051c1ee840f05c21b2a207c0130d9611bc047843d095614942f4840f0a8e3ca432c8d12887b11c421e44c186021c8a255c17b00e6151c5b4443d810228321eec5090e2d0ace15983238c2a2d5a159c34f0e36004c0b1802b068a001436180d10a7604bc1918b65110a220c21e892100f20fec20f832502e22dfc0da8b8114220e9c15983dd170510f6009816300561b0c2688b6487bb08041cf81f50f710c8e38d834f08de0d140b18013011e0f7421a832306020c2447183fb805603f478643dd82c6004c1aec02b0d8628321a7c6cb16410d1636f8343937a021c50843418cee2fac31b835d05810c8e4f9835b06c22f6a188c54712410bbe38a8a21010e272a142c171083d058e0b1850900220a140e4cdf50aa5058e0b185090c7600420b1c2850392142400881630ca60234151801309ca134447142e9923e31645bb42e1865a137c53742d980f2175469641c98a1200440b181c9050a16d4355863b1d520e8c0468a17142a286421786ea850b047c28482758b1e00420e4c5090a4200420b7c92103360c240bc81e082c71424325411f8a12036e0488010819f139448f40a581fa009c1f28dd31c021b3a009c0cf12ba142400980a5019e25a44b782e112d9033e00980a50a121c0c00880db02c6047c0b78c690b5201cc5bf80cf07ca2da450a81c9010e2702139c9ab010e281208fc429029205bc0cc846f18d219bc2d485ef02e201cc323808b06c2270408f8c7e82df2c940d083331cd1058e5ba85a9163d036e00980a50a121c0c0088b7304e62df46a48b2306de2e1c0cc866f0e4218c45e68b59070a0e1c0b140a580261424381801101b625b4740896b1a920dbc4a783e512ba3a5c1c981491c66066c0b980a50746259c70d8c0a814b0e4c214885510a614ec4b9834f12e2130c1748311014a149a06ec471187e0f7418084af1955036e06e80130a121c0c0088275050a10a40a48471025e06ac23381a11b463bfc2f785f50bda17c40b8864717ea2f1c660812b05b20c8c0b7822b06820bbc26c8da109a61c342b180db180215f436789bc81b7386c19f883b108e212411380da868339246b28c3e86472c84600870f16390b660d08da30be233045e385ed17ea10a423381490bde11c416c851d02de08ac16d82ef098636845c189291d222712177cb8107ca0ccc2b242db88e215d41ee84c10abd0b665908b2907ca130c1a78b26850b2df45918199129e0e4c1f28333050a30045b38a131cde358405b8c28850b2e2c1a78b8909863544509427581ba09cc214814908ce06842f78da305b617d2139c01304ab023c50940dd80261424381801112d22dcc37a8b1f01ba17d428e8b710c02247c1f2894f072609545b18e791f5216c45aa4255941e07240afc087137503765b981490dea2c7c2fa85ed18d214743188bf502e2247c045812b137607646dd86b706020c8c1b782ad16a9033e19784350a762dfc592894f033211bc1c986b91e1232cc31c85bf00ba02dc13a4013868a1c7428487030022037415b8e1b002502ee74d896a802702ec4ae896f033605ec009867b06020c1c44d86b112c902ee21a84370a760684067815f04aa16b40bd85ff008e074431b8c090d72017405d827484ab14ec5bf894f072609cc35c415f88ce10d45928b21129e1c3c1c9814717c222c418083070d622c6a067c1a108ce10d406786430cee0d8413440dd868a1c7406e896712ba25bc0cd817b076a180c2fe8bf50a4a226c12a8f2912c9037638e8467068a142438180110342057c06e828518022dfc590842f0a7e0954177428596d2386c58e8013081e0c0418386b116a503760d08467050a037416c88ad04aa10bc29f42d985b216b40bd85fd0b4a2fd429282ef117a137445b42ef8b5a180c14f819108060ca47948d3b12350b665bf8b91142a354404384c31382045c5c740dd96422c9459488ad16360374502428596d22c745b687191419057e284828505b2057c25782ef164a10bc1fd8301060e309458d415f82be0bbe217865b0b5a189430182db86c21c220afcb25085e057c59384c706861bb458d82551161057e5928333085e119c0978e5b1cb2057c165814116360bbc1b0851685b306845b48e1b163a05ec21782d906c20742142c1a108ce1cac16d8341095e12ac1428255087a2e445ca842f0b9910f621984cb1e2234d4460434185b60d04281828485b710f425784ab050a0b6c0b285790cc912ae0d08467025e2bac59483330956) (ReplayFast.packedGroup 6 0x98c03f891f16f62de458f84650269057e284807f141e01fc1d9815e879f122c008807f0c51055e1e78156821b130c6a840b7977617dc33b84c3171e13745ae407f80fe02dc009894d00fe02dc009810d13d60bac6008526821b01fc05b801307b627ac00982eb157a2abc1998087021a2644090801087b701fc05b83db09c3004c4f543db80fe02dc0098abd0b6a2a7c55c86d71aa50d660fa8358855f140c15784e086b3132430240b784c602dc4b98975129a11ac03f84330a7217dc4a18155899210cc0fa83590db61a9c1c9889b1d1e25b205bc0b700fe119c217851f0d260ccc0d0815517320f6c2e185f70cf505560d084c91a9a17542fa8155192d02de13180b700fe094421784670cfe17dc2be897312da253458989428afb10bc3498a130dfe27aa05bc07f0afa0e8c74780b7129a226c4ae8f490d7902de2be83a31d1e01fc05b89eb1436285c450842f098a1bb205bce63078601fc1348e030c8602dc6e6457d80fe15f4128807f085e119c34a897312ea25340fa83590db60e4c747889a8d2b01fc349c42f0cfe170c2fb8333034219ee5fc80b700b915f64a1851f943628641998eb4884b2e342628b8888172c9c2628b2a87bf2aec2628abe87b70ccc324869907b609a2133c19f0c1d045e0bd840a81ff067c13340a58afa291203fc07f014a03fc08b848f076612aa13fc64f09860f7c0f7c08d142d05a613f8a64822f0a7c13181ef022e18ec1398169098610941d783630d8e10845c78971077e05fc20544259a920dbc2128bd70a3e021c19989428a3f0ccc4a0444b9322021c4f5416984e611bc1f2816915ba0eba21cc9c1010e28520b4c26302d218ea212c48b077d045e6a4836f053e098c0908403022e109421c851f098625cc22589288a3f25c4493844b86662f5a212c11702420a7c13181ef1d520e4c28f8a0b12ca2d7c5ae8b1b084a112a28fc29f0806098c0f7867b165224a4237851e8cf70a7c20184250dce1964233850a8cb339cc49241ef942625b4043808d137e298c0908d4908062d641b78b2312460c24199872281ff029403f80ff03dd12ae2a9898281ff03fc25546239416023452d45cd811a29a22b0c08d14d512ae13182eb002202341358a1b143211ac26483cf0b990b1e50b8087138503fe233826301fe18ec21285d5099205a41d786c70cea19dc33686a90956021c1638a168957132421286c70cee1aa433a866d058e270a1d7c4ab136d05a6212850506123e841df40ff81fe098c0b48251192e0f0c1d78b5f09922d821d7c29f0806119c2b084c9157a0ebc4944561853e100c2338abf12560ebe7da86490aae3d2a0b4c46704c60ebc4b28b5f16c2109433a86770cda1aa4163816916b90ebe14f840308ce098c1d789290a3f0c242118504875f109414f840304c6141433a86790cee0c2460d892b0a3e249c1c48f43192e159c1e183ae8a3f1aa433682c681ff0b7407f450b8612141633a8bd517de342c15441698d2a325a052c169014a2bec600855c814b01fc57a816906fa27dc0468a391a92045c09080a506de2b8c57c8aed120e11bc261850a82d301fc0b483a31cc60f0c1be8af501ce255457e8af9098a3c7a0b4c07f15ea05a44aa44599bea0df20b4cafd1e722bec212816915c510ee6898309120d10e63858b5e877739cc4b743278d922332163cd971982147c26485890a0a11641c982c70ac10b26237846b1655094612884c509862e62128cb9509922e5a0dacb93098a2e3a0aac3c30e11003e21c843b001d01fe21b81ef036a0554128807f13d509464568a0a80ff055403f8f271409055603f82630b6a0b2417588ad010e0234008832702aa2af44c88a9f04a2045c55d432796362d7c4db8251022e2d720aacf2709ba26ac4ae88b10b7602941dd890c80ff098c2da82c9115a188c50a82eb010e02340088b2502aa2d6c46089c1014a01fc19346238b6a2ae21dac17b0bd2180c0948cf3076906d621b81ef0b6a22b413e853b05d60d4c0088ae315360df4576887b15ee21f40da811715f1015626580548a9b10bc2a641078386041a283c42d0a0d10c62188d2e8c0f11cc7af448f8112123a2e2c0910c4514d618a8606890f117c24344e18a06171425e82990a6907be27081ef15c517362e68a188bdb021c4d541ef92ba2cac7548263066607bc09f8193035e2ca20f7c39303de0d6459445cd88560ccc5f545b193ea021c4cf457d811a280a2aac3cf0466155207fc0ff1bc115461ec8d6c89c313844a689eb157e098c55e8333033e33bc34b86930b821ab402e80b70172397a270c2eb09c200441358333033e02346e18a1a89c3098c23785b10aa23e84270892317162e344b68179085632dc6bb8c7c8aa30a8c2a8857d12da07cc325457d8666067c2be81af14322e2c0f985ec8afb286c5c681f30b99154632c84030aa225945af857d16c11546237855112ea233409a89728cdf155c7b945518666067c2a8892b035e24a232cc89b118e15f4462464b9286021c4a0463b943217b604389c48bab286c2e6c087138d16c657d895515fa15f61998cd689c305547bb8d751c1512061708d1d09d10cee19d8396864f0bac193818f124a20cc4b7437d93ee021c4d042fd85a20df208fcbe51cf5004e08f84e10aca004a0b1c44f0021047e0b1811f16fa004c59080d51242009417e859516ad))) (q (q (ReplayFast.packedGroup 6 0x2acc54d8ab51562091c28d894c848f2adc1518247155e0b4415884b908e62ae216fc32919290b6e1f18adc84ff021c4f8426986fe3012123cab70a12091c55c825f862a1762123c1a1066a12c420386a50ce20f7a0eec6e5144d06ee4d38d8a8217042c02c419184fe0ed20b7c2690666067c7cd839482a712bc6a241338b7a016a06ac1790aae0e0c18686330d1a16e4244803f055a0dcc01a40c780fe011c30b40b785f206ea03fc2dd016e004403f829f0806031c0a980d502660f14673819106520c2473d864117e60b7c0bc82e1007a0504773413383220ca4557891b002605e45b083c90336074206ac46f018e0a7c201816f03ba0c2406a8ab7085200dc55f813309b62ae41b0835b17b904ce18489f281ab0c24237801301aa2e3401b8d1d02650776237829f080623d449180131256133429b82db119905be5ac8aaf123610a4780801317ea0d545b0415380fe02dc00886cb018d049604589c6818f0a7c201804716ae2ad44908b2101aa2df40c8832902dd01fe16e80b700220b6c03f40a1861211bc240407f82a60a7c05b8011080601fc0508aed12aa2a6c09a89068143031c17c8615014204940ee894d1dba3c9c1dd41dd99ce04d618483ce824b11bc67a835908462ada050c29f11ea23341f783331e4e02844928ecf1255031e0dd8125026a07741ac84cb04be031a0eec12508de23d4466892912460ccc79384cb0142091c0ee8d870cf2167c495413588de011c557891b026a0b221f7c4231245091e233850b1249054e365807f808e2bcc5ab80b7008e298414f807f0806248203fc047156a0c241f7896b048e2df421184670a0a2c8403f815287df0c240238ab516420f3e0bc8e568267084c09982e08767100c0084359861211bc20d8d870c620ca442b8e14860705e40ee416d82f205b217cce8f1eee144418142db80561b0a164c67f0bc6169427442af9552004c5a7427f8c8e1b12131c4b10929097e023829f09b61a42063c5f5157901fe023888f1e4e3e245bf807f1e560c94063424785be056c7cf8f7482a7011c0a98690846306646e841bb808e3e420a9c047156a011c0098af3008e39cc5bf8f271641052e37c8f3a826b3b845ab41258856108c5c540b78122163c023c263008d01fe0fc8153027901260448010808f012403f8b29008e19bc5bc8a1906b22bec05b88c5011a29a42a882510d7a2af205bc19b173206441948dc314d215342a8825080ff01241d9863a809302dc50280470cde283c1ac89f70866218c4328437033601fc50d82af09921624505812511421b9c0cd846f0a9a36dc34e8d370a66330412382310376052c2548ce30d460122092c135032101fe03f829f0b6a285427286ab11c6285c0bf8c74816f09fc12f81f5033635342f885f319821ab4309825f04fe0d6405b861b0aa2049213fc04704be07d41ac80b7165609fc458866f163e0b247a584330db62a7a13fc50f1d1d097e02382af06b22bb42158ae30cde2bc405b81571e720a7c0468a390836100c21d40b78cde097c13f80b70d560f6c6a840b788de10cc45685b505b6154405b868885b70ecc1f7427f876617b212fc3b306f9055e237846d16f5011e03f844f008d043657c89071342316454d404784be0d6402385db021a1b1c16d825104fe35444ed8a0f02ae286a13fc25104fd0b6e57d8a3915e2155457e410d86b2157400989eb06b2011c12f855d0d8e04345348df503150436009810d1575097e50280471bea17b2023c35900fe011c4fb8a05089e28644ed82db142e130c34e823304bd0b6e4ed82f9141e28642aa825f89c2286a023c07f089e011a092c2511aa1011e12f83cf008e049213fca690afa2e62092c64f033635342fb808d04fe07fc5314047879e097c1ac8f1505f2011c2e6819b1a9a17dc0928b730a3e07fa092c19b1a9a17dc046853914d5011e0cd864f05f207d46a685f10bee2f1c3118125008e1c440b8822b05b6023426e8a6484bf0d6412f45d387863ed217cc07f005a0cdc1ea838105f20fe47a143598cf60d6403f85d3002119ee227807e86b319bc1ac808d140a283c50c855514350d661ac866f011a194c5078a0b1ce6285479389ea8cdf01fc2e9c3370ba5181623385028beb3c9c5c845c389862c9a2bec2330d390fbe04683ee844b0894066456188ba07a228fc4c916f5140e2348f62824b023452f407f824a176c03f44138aa60042157cf3f055d0f6e2618b76874708cc1ca43599a66154a040c47301010ba61f1802f0211057e201891e82ab0ba44dd4135865206ba092c12500fe057c09a8975129a25544a1815512e6398c1f18ea282ab10bc23284c917f6055209ac12500fe057c1ed841306b2282c2178465074604d42648a190a060f8c7314135826a276a1d1c51f098a132450c83a306d2285c1c485528a3f10bc2328679178e2ee4329435986b202342a4850384c629a2209c3db15da27dc232808d14720f8c7318afb1e7210ac09a43db95fa2d8450d81a1011a29ac209830107c6398c5cc8d4d1ad217d209ac3e308260c046b5412580fe057c09a8abf129a3dfc1318549157a2a7c264842b10be049209ac2630a9212cc1ed8a1b140a119450c813511c50f6e2b08465079e023479b8a690cde23a21e7c08d148d01fe1e7815f00fe2bc45bd896904c62de41ac8a0e879f0f3c0af807f1566) (ReplayFast.packedGroup 6 0xf6e1eb8f3d1e96033c175860500560a8c1ed84e500820cb421584c9125207e45af442b925607e45b043db80560f5c12880cf076f0edc1ed84c9118a0e545af43db918e0e545b043d7819e00ac02383d7163a2dbc5b680470aaa113c52e43d7819e00ac1758605008e04f42d143d188ce1b521dbc047075627f20eec2a30971033e06781dd0b6a00aa1cfc44f005507760158f6b15662c7c5bd8b79097e16940c3891f02f232242278a5e830f0a8c27240cf8056033c7b584cf008e0f5c2238b7907b62c7c5ba845d0cf22f1c01582a302f6139448f816b19e6178a09ec42b085a2db2067c0cf16ee00ac0238b6b00560c641288047030e10b45cb8b8f172a2c9c2bf8141142e04f41cf86d8830f006456740cf830e0f4421d8b7516f2130424b8b55163e1064015804716c60a8c0ee8b7305a205ec2588587019d07760bd802b0546077445d84e51c16056c48f8193061a054e2bb8153076d07760238b6309b200441c180890c0207744dd44d985a6253c6a4830f87260dbc18744c1830e0f445ba802b0546011c5b1842d163e118c37084e50aae247a24bc02b1bea0e144dd8d490091111e2168ba88877061c1e8802b008e0f5e00c8aca87a30c6401542fb8a3e2de20d1c02d06fd061e7b5802b054611dc25c413f808e0064558411f9e4e2dc2015c02b023e0bec14f813f142202346ce8010818303040c78836827f00ac08f82fb053e367406d412b82f6122208fc43b1ed600ac158813f16422d945b8849708ce10b4196836316ae07e449081870a6613045c0811f0602068c6708b7d117a00cc1eb83d0823f0cb462d8723023e190426c82cb05a62fd40958447117913060068c3f06de1302299c32d085a39046c3860106023b7c67088bc83f3155c1848eb6830f05c40c3818903f23422294c5570e0d144e24f8dc118b5124e2ab851282b30c2c2a2413f88760ac47b5802b0a522c845b28b7108ce0cb4249814b001a15d41b7853316ae2f5c3918921060230fc0b881890a6a05646848c2f027d14d6006836f065a33645be4533805611c46df449396e210b42338b83083618042498a108a5310ec1588f6b092f2c845b28b7116fe0cb40c889210cd60fec5ab448d865a1b120d1cf8908e2068c120829b1d3e15ec24b443b82fa10ec240c467043a0f3a21dcf6b0e2d0fee3778df0843b0d7c1b08270834b05d45af413f88e222442af813f034a164a0acc57508e2068c10e813f027a06940ac8d291d6508762ba821d1a522242035c53500d620fa192c08f09190b662348b1a84eb05ec33086e0805700ac16c851b04e90b6601585c4844b11a45e141f181422482015c02b0d8607c41a2802b0b2a120459d8225111e2c845b28b7116ae2ad421d807907f6107c180817105b2032419286b706de0ab4391863106520e0c6218e9f16fd10ee5ab89210876144e1848f04844b07c42408b3b068a00ac2ca8b6516e222f45ab8ab505a60894288cb57124210ec3198e14890300ac36e44338d6a2dfa0f8c02b0d860d14015859509020014150843300f2107c0b883fb06020a84673808f03e10c961928ec683e318145028a1b141e0f240f844338c2a339c1e9c08f1436238c507843309d20f241e944e9940a155c4714481868a1204112c22509d112060be8019090210b4282867f078b1b2c2ab83c48a1f023c2468a048a1710b4331450588ca11a459544e981fa1b3c75784ca844b0fac1128ec889b70fb402644cb847a0964366448d9142238c5098423091912a60ef8c5e893b01e47614495885a369c33b448d829a178a240c4cd0897023c50d443b9242155c590443388ca11a45044429970a13145c0440782b61aba1fecb7d1dd62d5a1f7c08713790f7e4ca808713dd0f5e3008ede87330e6425343cf865a0eee2168340841f0cf46bd41dd81ce0e4c6fd401980322a7a077c2d3037900660ee80ef065a0bac234842d05620a8c00c894d033e2abc4f5808d0022100c47a8309041e2f8432180b91e650ed607080df09390776158844f03b90e5621683d681df2acc158839503ba10b401783e3129a0cd40cf836d072613f4160822b0c7203bc2df8cd2872b00b4158837f8546001202ac3c900a90dce0178d9a86b311cc25c413982720aa21aac2d30b410d3663c8ede8033006415886830895006600c8ab2862f2f1c322816e84ff009c0b7401980320a7413f8a9f06fe366a17cc3d5183909fe00c8a9f1572112c13f88f5062e3e9460286b305960e1c55a8edb0da627aa13fc42d02fe0be413f8edb1bea2ad213fc4690cfe169463e827e85f30594165823704ff3dac4a6409f8a5215a47a8401995360d5400c83151e7e1acc04f401980322a7c1aa819b157209fc359865102ca37d418b8abd05962ad447a834d199639f213fc99106e60be413f435595360d64246835486ff00b41fe894c86ab2a7c28483df06aa2ae21acca9f0a120f7c4c8835515720d641b9c089144d0d6618a8473132236c413f43558a122afc0cd842d08d2144c31b867f0b4a2ee473e8a2711ea3e9416582bd06523d3200cc2b705d6006217cc3e31cb909fe045827e848f0cd472740199566091c00c42b199ce2ad2123c5091efd06ee16881bb1a85006655982b10032091a158ca9b0a12091c5588ab7157e13341588aaf1d1627aa158c509157e1334017851b129a018c2038ab8848f)) (q (ReplayFast.packedGroup 6 0x17844604117866a067c1e68c7c81ab02341168a0e81a70b4c19a80a118e218dc1b786771bce141205bc4c50c35028621683351dbd020609b8eac80df0b540a68dac801f01bc0078ab080df011c158800f801e02040af800f163a24740bc80b70102259c0698b6300de04d405040d3801e02041518d9b005e047a05bc00f087902861e18c1d16a5020600782b280df2d8c70e819f03a101660c68ec70d9900ee14c81a71859003e0fe8047053e00ec007836300760204007c03b061e011c050800f07a607c45b8400f80760c3c050800f008e01645ab81f30685016602c8157011e022c50584cd03e60e5c4dd88d906520f240bc82c919f60bd202cc12516c100ee007830f008e028405b80d5117a12cc023819f0a0a24841ff817900de05ac5ab85ff0c06150460485b9061a016401d8b7f01a63d7453040d5861e003c05b80d5096615b404788e30b8a0e0c1868f5d142903561ff8614801f011c14f800f09660d8c00784b301030a7c16e400f861e045c23680470142003c1528081018e0f4c5be8b710a220b5c45e4081861e045c007804701022df44908255086502061878117099a11b40408923078a07fa040c4cd07b5003e23680470102031c06a8b7d16e2248445e814d02f201bc7298d07001e17a42a7870881ab023c471846d099a0c4c04780c700de284c007c179029a34642f185e50bce16bc5e3800f02d6064c09d816703a607540e688348103011c1928b7d16ae02040cf8b7f0c1e035445e432588da13341928b590606246a192c0d506490c4e063856c85bb02441d941178142045a092c1f30249045e023844b170903561898c8e814302841c28ab0814302841b38967022e2d4c06a8b6302fa2d9409a891d02bf3e8408f40d5814203545b284f9023f148452e41178142259c1b38f8f022e2da42da82b2822f2d8c0bd817d16ca37d470e819f03a21c841e18e5d037d03560be80a183fa028473984cf008e0d9c08b8f8f01aa2dfc08f8b5681ab11a414f853b08762dd45aa809100ee03540af42678966248212ac30d0729045e1ff804706ce0b747398117117a2dfc1338b7c822f0d9c16e80a11ce6000419d865b022e095219dcb75117605ec0cf8c7d0c1e17f45b98bf51a2e0e2a050c1fd07aa0bac1b38047053e10ac19d8b57014224841b1ca110806149a19dc2eb008e0d8c19d8b7c86c7011c1b1811716fd10ae1ea8367085610ee14f808f0b8a282c2018f2701421962215c3d505d60cec1ea82eb018e0d9c237808f0b8a285c21084c70a1d0f5602383d516e228440468a61005e1b0a1edc30304a90f567c78716873f2d6c0bd8c7c81bb11c4199819f01ba05c463e8e570bfe0c0434787271ef90e560cf8262870b011c158438382f2150463e4367963a0c3e023834e83fb011c4a241f996e62dd45aa88bb0962053422141a58b8a15ca0c8c46f03f1053e015814f063207f40c8802b0aca053a0c8c02b061e053c00c82a30a2e0cb40188191034a0d8c50a430f8056053c18c823f8a7e283a105c91f08e624920a7c14f0056082c15184e51219082e11f820b029e00ac139846716562c6c279850b098a2c9a11fc14f00560a8c0b1c1630009082e0a7802b03c337d4139418b9ed6247a0b1c02d163d053e00c8163029e00ac151820b09ca07840c5844f0a5907e6294855706de19242e9836a831711bc216832d09e607e40c58b5c841700ac15184e5041508be04383af072a2272116ca0b072a2282105c3bf08de0cb40fc83ae83c311bc196842a834b11bc505849311c5058e0a7802b0d0600ac0a780190cd6058c0cac42d09f6021c2ea89c30317131428041639436238c2168df512f6056427d8a16829f058c314801900560654046814f0546285450583830c62062c1b7823e832b00b42ca416380563dac0b1418b855a0c3428b4159898a12a20a7c02d01e504261b6830f06d503ce23983d50211033e0ac802b008e2db458e8ab10416033c0a784c316d603cc0c5804716a60d9c26e40f3819e00ac0238159163a11bc558820b05d619ac48e83851cba169c6fa8d4907862da44dc80f30021053e067802b008e056458e8b6d0416053c0c5c5b516d1056601582a309ca062c48680cf02b22ca42e18f3f16360c2454f841905d6113c0088c5b0c920234274418b8056062c0ac820b019e0bac00c844f0022106415184e5034a06540f085b51249078620c81a5054613940ca832d0b6a07e45ad41958a4605ec003812f065a316c61581e10c8208bc1168193032a2fd43438e0b025204b424f8c1f041a221c31041a5889e3cfc32784c31bea0b1a0c5c18b116200ac06781a5072a2c6a0c5c0cf0056082c00c818b073e16d41eb439f80560a8c06784e5087622541ca891a83170064067815904160bac01583db09860e7c008868303150f6e33583db087613ec2da8b8e88770c2c37843db89f6249a0acc0cf0056056417581fd889e194c00841a5819e00ac341827282b3033c105815903fa053c0d241fd80560a8c0ac80cf041613940fe43d791820e545ad41fd88de16d4492850b16b505660158047027a033c237820b003219ac0fe814f0836056449441fd89f616d44928c5f0d0607f2105c02b008e0f5c1058b6f09922db2105c3d7019e094401582a307b6139479f843b09922e2c5af820b125110ee5c6892b04162d821dbc3b704a1) (ReplayFast.packedGroup 6 0x22c00080770016003c020842d010210842418b73163e0c0c48f40778002010400780a100ee2eac15b842d1c36070405a407780820adc70d8077016b2dcc5ba840d163d02862a4808b834a022c0e4801081170004020800f056e00bc2168e110cf22f1c259808b016a31f4523408b8ca601cc63e408188ce11a458f4077865e10b4233867906822dfc4f68b2080d701dc5b840639d3a04b2017cdcb062a01ac1fa888c801b160c2eb8b46801700bc0314001801a0bac007800111360adc70d842d08ce002c040844d12c90206069800b001a0004007808109f63d241e840818242192a006c00112d2034c0078001113610b400583e305b611144b281370c5a18dc6ab836c80172514000c00f001a0cbc0058001011602040508467085a1132050c5b5012b047c5b08467085a2d7426281c08103003c069800100160034045832f01020b4c2338203085a119c169832f1dbe31c41a6863906b616fc5e386451242009c0b78b2081030cbc040408b88ce120445e88a1045e13cc2da88c3021e231a006c0d3001a002c000800f056e022c04a82d30066387421680a118e218e4300836f198235242818b7b08360da458f8393033e13f42a584ac812b00cc5aa408b81a622ec019c02f02cd0036005800101a6003c2b8808b06460b4c019800d0d6a08b40d3400d885a0032019c0330576069a019c42d0065022e007841508b60b64169808b001a140c1508e70801b0adc006819506de31c2045c2d3082a00cc20a833508ca31c404a8b9680670b4c15b81951dbe18d45ea813902ad002e00780d3000200cc233808b00160f5c07a815f023f13cc1d740f5916e1a7c1838175117e03d41c9894f050e0eda005c08b08ce047c1eb815f00162c6a08fc8b711862304183817501ea13141c9894f118d022e233832f024a047c0458b7e823f0cbc0af808181162d5a019c001001e034c15b80810066047c0b081cd082e05945aa8e1d05f60b4c0ea8c710d0a0dbc0f881f882cb0f8c1b68393182618d431c8bd5178e04dc0b241cd8592058645d88c107c610b419a836d11620e4c0bd86fb0581047e08f81e109f213645aa40338102000400781fd006607340e9833502c108b65b884cd16f5058616984171dbe18dc0b0841708320aaa0e9cb61099a2d5a0e6c335045a00ce15b88c1039a09cc75685a1085a0cd4300803303a622fa0fec11f03fa003a0f0c11f056e0654116411f9f1e22ea040c00101a6003c08f8081058e078416442d796ee13145bd42c9866a08b6216822c858f230c45d88c1118e0f8c2628d1105fd020604082bb88a610a2040c2bb01022d5c1aa8b7e81030cd415d8081085a106c42186011dbe282a040c41508b62eb4017846516c202045c942bb917a1664139842d066a210c450411f823e13e445d8b5516ea0b4c26c85a0823f0adc0ca811f02c210b411684c7171e002c593422d9c22106c33c8601178e3b7c0b2c39f1635047e45b88c3117a22ec4608371098e3c64216845d1d9500060078001023e13ec0078001065e047c233822d085a284415a83ee824b22f4045c21d0565000608f8f3f00021ad430b4039856e0e440924001823e003c00082b7011600e40b2865105cd09ce45e84cd118d00e601c86df02c32dfc0058b2081170adc09e8691011605941658161066a2f220b0c161011e285422f8a1a8117022c19a82b7027a1a4420d8601068610c4332408b82c2022c23f41cd8d2222f4463839911890006000800e832b0ca47748e1c800314ec6df80011ef222ec0058b1e824b0bbc19e8ee8823f047c6fa800f023e04940e68273081617542628195142d09ce092800f07a2047a132c5d5098a0b1a0e6c125023e034c00785b5129e0e4c09083d1082e1ae431c827313da10e2092c0d3023e003c15b8125039a07fc5bb8b7b098a2c7c15b8e1d094e0f9c0cf85c100ba02e450741cd81a6047c0078265024a07340f0c1b50016102a0e6c12503c2104423b83e3039a0db2132c0d305b622ea092c4f911762c7c2da800b16e9047e08f812504ca2e142358429001e10b42414125853a3b3c09242b388ce0eea092c265117a2dfc0928b2084cb003c08f822d843a119c19783ba823f034c00782b7023e07fc30b420f82f2247a0ffc02f041d047e08f800f03fe08b40058b7f172606d4132422d845a2c82132c4a707362852116c11f08a6003c595864d094d07fe46188bd1182131c17f839b1141047e007811f03fb07f40058f8f16e907f67c78b1e823f230c45e88bb1182131c06a88b10b4a047c63e41f381ce13b464b41f18a5e13c4132858483ab0b4c30086310e260aea06ec42d01b904ae231812a83a714bc16083930a2907361c9842d066a1afc1f341a7885a31e4050416788e60b9209bc3e30b663a5206ac42d0b15034e007865501a62524452801100161ad453240d384d6034c32a800f0ba202340e488a1011210b419a813b0726039c1b48eed136d034e13580d3001e04dc06a85d082bf0cbc1698d0082af2ddc5b884eb16a904de0698655001e1744044813b07260da41b68387078626ec1da80fe824b002c00740d384d6003c32a85d1024a177409b82a102760e4c7068359085a2d6c0da80d28277067c19a842d09fa0b0406f8c28826f003c32a800b0bb904962e882f90aa5002e0bd8c7d046e045c2fe800b1789047e0bc817b112a)))) (q (q (q (ReplayFast.packedGroup 6 0x13dc20741d381c2022c32540e181c2072419141d1843a08b20e6c057170907260458344834710d433b8cb90c6e2eec0a08ced1f3e064c1658dd4814f19fc2f580a702f214947dd812c814f22540538df881c3068c0e48013155e004c04580e0839307240e5cb5516a6015c5b041c9889e022c20941ad938223644dc89bf061a0b44258845d0b01069e23582f280ff2d9403f88bc81c7022424581b2817b011c21e405b88de19e43228677181200bc433832f06ca016c02e830100da038c05e8c5313b506560128ee282eb015c495416f810e281a0b3c4a507a1059649584cd124105864958057123d057e1f1810882b72cd42628b3282af24ac466823111d101de2058199065e01dc07281b280ef053c1e1807703a201b4142415388e607720a8c46f061216747da414f81fa009c7d686ce829b0664102414b8c62191c09a413d86de04ee6a48a4682730c2c2894137808e2c7209ac3091ab2150a099c549018d022e04581258026025208bc0130561022e0458116823f2dfc2668b92822f100423b8410820f2ee452e40b588d602d207fc4670a1503ee217869a81eb11c47be40e180320f7a06fc08f07dd03760a78000819f033c000407f85d601fa015c02b000103560bf8486816b133415c4095827e0ac2045c31f071901de09982f4807339f460b824c805f0cbc5f5400f85aa053415f400d865e0d02000c00f00020062005c42d020e19e2000c00b000200344b2803912d200bc4ae40738c7e2522017c191011500364a28001812a003c000800d005e01cc2a483771f4211e415b86051c3603540ad8f771c160a0c0d681cb08aa115c165807703ba396409e80b481ab18147d082a308f210b425c80b505a22dcc4918191164502d615e8c710c7a0dbc1b4836b07260f0c784820b0aae2c7a04ac00f0016003401780730a920ddc04a8b5480e700bc0068001001e0adc03980d51c360cfc00885b503da02d40ad8f771c160a0c0c981ad0396115c165842d1de2038406f86f707e2212a05ac081011a0adc70d842d016a2c8c5b98b8d033e370a05ac2d118e20dbc1b4836b07260f0c05a40d58d6a003205cc4d314c501ce0058622805f003423c800f0016000400382b7025e01cc06a8e1b067e00bc20b80ff01ea2dc405c8b21004e100c0cf879101f60374083863917ee0af45be82cb02b63ddc120885d003d041e2df831681bb1a4406e814a805f003c15b80d51c36002c000802f020e2dc42168467083635f43008b7d057a056c70582cb0326115c2578494820f0adc70d808f0566283a017c00f056e386c0178b5681ff2d5410e8b5681ab1524039c0d3001a11e4007800b0002001c09784b30ab602e40488a4700e623a205ccb2100e6248203bcd711d5101ce0bc80b8801b002c000800f001a01dc5ad8b2500e62dd409a89251f42004409d83b50726213407f4073964a001c09784b300e602e62168c7d022e08dc2ff85fd05a21a3c5fa8247025a04a4106810680ef04945d5800b001a0d4c0008007001e0adc0978e1b023e04dc05c800d00ee3e8409280d480ef003c000800d001604945d582b71c36047c09b8353000e04bc05c8076826f2c7c183842d03ad047e58d817b023d0496005800d001e00042598353000e04bc708812500ee04dc05cc17b082e0cd40cf840d18fa08dc2ff85fd059e18dc604868f17ea0b0402e8247095a04b409480b9081212d427f820d074205442fd865c826f12cc4868335061a36045918f8f0816101c7a54077826e05ec03b4137921a10b417f89a703d1049658d817b066a047e2068237022e2d64165806d02b6007a06ac00f002202345d5842d0382283a03bc47b01a900360058001001e01dc006811f16ae2dfc5908b71065e0fea08fc00f0002002c03b800d01eb105c20c808f06c20d7c05acf09141d003605a8b5716fe2c840bd84b312420c34006815b1c16064c0a940b5899a023c7c78a1a80ef002c000800f016a01dc5ab8b7f16422dc40bd832f1a7e33ec6f84077816a2eac0478076816b02d45ab8b7f1daa2c842598921061a0ff40ad8e0b032615dc77c8d0e816b0a841b985c480ef0f3c507402f85662d52005c29d001600bc03b80b512d63cfc7678f48816b3b3c76e40778002002c740896b00ee25bc020896d001e0adc25d8e1b067e12c47528fa1040e063c4204077801600e62a48ea4805f002c000804100ee25ac01c800f056e00bc4b4896d084e386c2338f1d0c8e09ac0088fa11e7e23344ae8c5f05e23a741808e4680ef002c7404039801600e44b5896f001e0004020896d084e0adc75680d508ba12c471f86470b4a1a1c03b89691c361b14045c8cd1f423a9203bc549129225740bd82751912121411589750ace11d41f085628073002c00780390a9225a4283894280733a0c005c00f00ee022c05a8d79001600e414e811f082e106415b8e1b01e904866a3892080730a7408f80390459047e76782ba821f249c262892a81eb0ad41a240b5811601dc000800f056e152470d8d79053a100c2a48041001a087405a408b811603d400885d11bea028207ac29d06b1022e07a808b001e004404680a10d06283a07ac08b01a7174400840b7836602dc0f7408b801e01dc0458f3f01420e1c0ed83690366102c1c9813a8143123c255408b801e000402084b30b8a00365be8b7f1642003419a83bc80ef) (ReplayFast.packedGroup 6 0x23c4a1804b0b8900f621a8679178e2e144b5823100962982017c4350169008e267851b0017008c005806b001600bc01880130122039405f8010801700bc013800b00962512005c02f004e0bbc00580ba805f10d402e8093007a34e4017820e807b25a401e88cc80bb10d433a8bf5083616e41778121005e0382011c0130046017404884e480bb01740b8806300f2107c1a24063886a19d45fa841b0c8e004c1a28dbb01720c0445e88bb034e231a02ec4350cea2fd433c8bc70a4a04a40b58131034615c2011c05300c6008c049805d02f22b0202ec05d0021018e21a806302f20f1a031c0d10cea2fd433c8c1b178e106c2dc8129025a05ac5e181450286065c12280630126078c72886090c161834308861f04ee08d42cb8885073a2202031c2ef0242025c1ae405b886a029c00c805700b601dc031807300da0282039c41b0c020f8c1b5836d06de0e4c35d8073058101de28d805b886a029c00c80570026016c04d80d903822dec03b840e81b30f444b4409b886a026c69c81c1041d026e193896880b70a8c053801900ae13940298013089e0044044805b00bb10d433c8bc700262f0c6448123007a2dea02dc17902c1015e00c801300ae017406c865f0136016c0bd86b5023d016e0098d3118d2016a06cc019002601740e6822c80bb015c259805c80e70c0416f405d80ba003421a80d900220234039826b03e6283a039c08900e602fc4dd40d98546100c02b405d830e015e00680190026029c02e816502f2015c04d851d1a62016e2ff86f300b5026e76e896a80af146c02b405d814e0064006805700ba325c1f1851b0a5a05e464b83e301ce0e4c06c808d013503660bc82111291026e108894280bb026c00c8013138e13244e280a7001a01740bc8057095600cc1f1815f13820dac165830d035a0dbc72d84af1e25026e0068551091d017646c85510781015e267805d00ae024c0738c9707260f0c071809b02f20364108896881c7017402b8c970786024c267809b047e03660bc835317ce05447ad8ad5059e092406c80b78b560dea02bc05700b9026e009816080bb004c11684d102c9016e5be84cd1719015e02d80131376015c4e3405b877e016c2f486310c8e021c09a8a0e80b705e40098f01025a076402d8309012e026c161405b85f6094c5b9400d8032003402d80b70052017428d806d128a012c0d2406d805210d40368ea50c4a03cc0b4405d803210d402d800d01c601740bd80b708720cf46c140e38cbe02de28d8062816b0f1c0bc8d391289018e24c84350cee233429b86f31245017633a8bf51a72018a02dc00d0032004c15d805b00ba197c05b806d80520f8c07e80ec80bb004c15d80e3138e13144e1405b8032004c00682a1014e043c0bc805b0a363d24698853d0bfa0764078830d06b206d202dc0190026017402d81b280bb187426280891385016e00c8013021e05e415d8251001a029c1f1815f05d20dac1b682cb05a211cc1b78425036a063c2ea8279061a0c6c28682f6801b029c00c801300da016c02e800d16f601dc4b4802506fe185a03bc4350cf22f1c1188a5f004e012a006c05b014e0064036805d006210d40098077016a024427280e5001a02fc53040e598320d5a048c3e903da004404883cb170a08cc3e440b5886a004c33a8bf5083602e4072802701fa012c085896b12ea02d44b8410b886a19d45fa8679178e068c0ca8171025204c465840e5917a231c05a88c280ef006400980e5002202fc03b40e5814e006402d806d00ba004c013804b00ef01dc02b897480ef0a8c053801900b601b4272805d886a19e45e3801300ba2dec48f81791a7232244b48a5f089e185a02ec093002600bc01e817480b7029c00c843500da19d45fa841b0c6204bc0f5805d00b626ec5bb8da11bfa18ac0ef8141059622ec7cf8e1b067e06ac0cd884480b70d14053806d0032017421a8677177619e45e381870c96066469c8c151a9605c402d405d886a19d45fa815500ee00be21a8677177619e45e3841b0b8218040cc8d39065e00bc1218c151a962c44109817702e6017420282cf059a09b41048851109e189a03bc4350cea2fd420d85b900ee038604b803c80ef004c0ba406d814e006400982d700da02dc00982bb09a2043c01380fd089e03b47a483c3033201dc334828f0456046c25b40bf865e0392036c01900260992025c0fd086a19e45e3841b0b82066469c8c1502e208ac02584b700da042a05cc14705a602fc6fc403d886a19d45fa8679178e106c2dc81790bc63624184803d007e05b4292812d02860cac03a80d9049e19f407b409782f20c2401f80970259029e0708095014e25945a980b903961ad45ad41cb886a16342d681490bfe1bcc5ac40b9814e025400981ca814f029c045843c814f022c0538f3f0689029e0ea80e1012a10d40e881d30c4a075c0ff808b03aa025421a81d103a618940eb85e1062a14dc05c86b1014d075e045843883ab02540e981d10116004c0ea8f3f05de0cbc21a805706822e120eac0e103a6074404a8435024e0664045812f03d606ac19f8e1b1089049e0cc8d39024e17ba0e8c1d3011607441a2825f012a3cfc00981b50b5a16a42ff86f30849074604581d5068907360e881cc83ab10d40e9808b01c207540cc8095002604bc0f582d7065e015c0d5833f138e2e5c0ef884483ab)) (q (ReplayFast.packedGroup 6 0x3f40138059074e01cc026807107d601840c6829b0c0e053c20182230a320054009807b89160ac201dc6b7071e000c07e803b0312016401380fd009a0c8400180cb0d6e122c015806d0a8e0fac1d380eb0c0e053c03084030a32045c00acaf1002a205c3f882ed100501661f98dde807700ec02c4079978e2c64571407781fa377a039c11b0006377a038c0fd004e01340e78dba8013009c004406d81fa009c13d81fb0436085c190403d80062552005c03d001501ae01e848280d300f40e04067807a027a032c03d0379018e01e86f280bb00f45f34055807a155a029c03d1f69014601e834a808b00f42504043807a3c4a017c03d1e1100b601e8d54804b00f46844023807a19fa010c03d0ce9007e01e8678803b00f4242401b807a122200bcef502f601ea008c03d01dd000e00184e48013000c0024007823603a2001ce25004a0a8c0158007053e0a84001895503560074198805c80070a8c015800300f22f4c0338289004606a2003c025054600ac00189f7002201e400b80070652019c14481a9038a107c08c40079c4a009400482a3005627dc008801700f2014c06480030062001c03386e3051206a40fd81b1038e007c3db80710ec210dc10485f90b8d005e14f82a10059004614f82a112aa06ac00e808f00b9002601282a300560a7c1508017003601f403c8955001200840a08011003b0cd41998b088023025400881ab053e0a8419f805d0fb200bc18082a71002007419080da803b024c00180310152014461b8ec7099e13bc23c801c805f1fac0228ba5015500460d5829f05420cfc4aa829d1602079c38f4009853e006c03c8025054600ac4aa8095053a0b2c0048011008a0fcc056401d8e4a1a84403400982e2010c05580ad03b20dbc0044011804a36ec008401b802e007400d80d7005e000c02a83f70099015600d801d002e035c1f9802e80230a8c01582a104fa0042017c01b003a024c01282a300560a7414f80071d9202bc171845109e20fe41518003054200c401780f507d226943fa8821104a1c1440686e90692070c10a83b90cad005e151802b002e018c034805480c70a44001807900c60194190811880d3088c536405580aa008410f8a6c80ab0b2c02a815d1c45015601282a30056255404a8299053a0a7c00181e508aa12f40348291052a08ec1508011004a0a8c0158ebf05220a8c20e82a107d60fd42b189a500a901a61908ec903b20dbc75c81710013002457f823715c901564aa89f7022a1d3200fc29d053e01f4171801e804b0094148805500d20494036806b042e086c10c8e070042135c0398e2305460a7415083e907d60344190810304a60dd439487a5101202743804073824a0a8c00182a100ed01ae14f806b054601ca036c02500aa01ac092829100da3ac203bc25d01a501b6012821b042e0a8403b832100d901de15180de80d70a7414f8227045214c40f2406985460a7c034806b00e70e9c28c4069844e08a47724055854600ac14f83ad040201cc03480730546284414f817d09c20152039ca19011e0a8c5c140258546009433382a3004a01cc0158201053e0eb4034807702fa015614e82a1141e282c02a8a1a80ef0a8c508406985460a7c0fa80690f7101ce1518116804b02540398025054600ac14f8003002601dc03c8065022607ec2c8828a80ef01cc151802b000601dc0fd810304f501de009807305460a7c001859b00ee01fc14d807d04ba000c08184da80ff000c08080e901d6096c1f6805080ef0a8c14f859b00e6000c2488281051501ce150806d8546034a012c2a300560a7c01282a3005606aa035c21b04323b92031c221043e3b9202ec2a3053e0a8419f80b30f21016e01e8676809f109c0274057807a12c40bf830d1e25013e01e81ba80970c64000403d88ce00f42828509002611a4552403d810200f40158001063200f4015804701ba2ce201ec46915c500de1c4828d03e100be1a3804e804b197c017802d00460092017c02d004a07140828296804b01e401281a905120ce4033402d86722f4a011c299038e1272006c1830271002e217800d007a1af40178023096600b4006803d0cfe1694009800b02ae04cc44a402d8016008c01686c2805f003401e84988047003401e867f0bd600bc0058023011e0c4c6fc81271285008e0068023007a00bc009800b0d7a031c46388bb006e0c242a38894807b00bc266800d0026112a017c00d0016011c017803d16e21264133403d801a00bc0058047056e1af403f402f801a008c009800b008e0aec348802f12d600f45b886b516fe16342d4814716fa3d5445e403d8016011c0068023005e25ac0cc8013170a0adc03f8147029a152c2a780a2805f004c023802f066e1ad41628b7f03360b2c5088577011a24847a680f8805f011c15b8b7100fe051c17083108047002c02383230016011c0e4400d870a002e006800b02f90036217800b16ca00f4150800d00262dbc011867f0b4a00bc48e810707c60c745b4862509be259a01ec00b02fa002c5b1802f085e002c48e800d0026008c20d867f0b82191c2d2803d12ce305413f85de807b002c5b282a309bd00be00684990047002c0118ab100263c5c5b24023801600340098b6f098a2dac0058a0d087a023464b83d914b90036558800b814e0064009800d099e015c02d800b004600bc0148345007a) (ReplayFast.packedGroup 6 0x244149852b15e100b60ed804d15e1003e26284a700e60e4c6d4899e801b052400784c501f60034045895e801f04944b1807d00760cd4734400d898a03ec04e4003899e0044151800316622b940a4801302b600845fa8e390af1000e0088003001e00b4574800d0a362bc2016c1490116004c016803b136a02145a2808905b62962016c011098a01cc01085cf1361003e48281490116004c46b80731231000e001802d00421314007808b002626d45048e0f1169003e0088ae91152003c04d402d899e2fd4336802d098a00cc0a4808b002636844da403380222ba422488a8805b00440168ae900de22a2016c013014d001e019802d1426021c4df8007075100ce0198923005b00e40168033007e010c00589068087010c482403f807200cc486803905a200b4019847d0302062c4664039807200fc06e800b0aa21572021c095003100fe01680dd00320254571403985a2109c01682a3007213944b8818509662d0419a803e807300b400c818101ba010c01c8af08087109c009814907620164010403f833e0bf201cc05f00f21314027402d802203740168af68067037400d801115ee006c016c01100162c9200dc42d004605fc00d830d006638bc0168039055a010c31785b7178e1a04182803f1cfa3c0c12681b706a2095c13782350c32172c63e8075094635fa01cc17f061a13541bc8039049a1a2c34685b90b4a00fc7818249008900b6011817f061a006c71780330dc208942b0802d0b7616941bc856b007e39f4022c0f704de312201ac00b1471008e00d84cf006600d41e1842d00460c346cc8bdd027a102a011c0350066008a01ac0350066291a01ac36b061a0dbc156862f0c8a123400d830d06de0ab42678631163e13e42058eac803700d459383810035008e52383e3163d006e01a830d0066006c1b5836907860e4c02e802302220122011c30d00360aa401a86310c5e1914032836b078601740198a4706d600446a4805b07c607c40288b42803700d418680630ace008c034801b03062aaa011c06305a20b2c01a836b00460bac00881dd0ab211da011c30d00460da41b580330092011402383aa80470dac1e1803300220a8c34586810c8e014c024802303e2156425c402380460daa031c2d1006a00cc031868b0d02191c034836b0786014c0248f830047008c216801e80d31a2c3238065806601a2031c03500660194323806300d329541b583c307c6014c5a0406385a20b2c1868033008e0dac1b483c300a6018c02440238046295c52f84c907c22962011cd4907c6008a032c2d1006a00cc756836b06d20e4c032806902763d2a034c3c31f0609c4024406586d20e4c1b583c314aa0f8c1388b4080c701141d5405b87ca027a024cb3d07c6294201ac30d006605fc01a803f0b721a2c12686031cfa3c0c137824b01aa1b042b7403580920c340198353006a0934345868d0c6216941548f03059e0924031403580b6026401a405b84ae0c3402d82a9059e018e04c80b680b70c3431880d4809305fc1868033055a18bc31885b7178e1a0401f8e7d1e06093413780d504ae1b04716403b80220aba019c08d01ba01c2017c66b0001008e5a284c916850046008800900020a8c2728011008e2c74558803b16a6025c35a8b62802304fc01d85b508f2008c21a800b163600cc591802f0816016c031895d03ba00447c588b1002a000c07f890c805f008c0058033164616d4595802f059601244ae81a1066a06bc59482871c560e4c0a086d08093008c005803b163600bc16988b10546000c486816702c500be011800b00662c8c01d8b1b086a16d40328f4b02120a1c35a83c30726005402e802f065a24344ae808f007b000c45840338046002c01d8b1b018a054c58f4023885a00ec06e804915da01ac01185a50b6a2bf4051803d15e200cc51c83a3191225540bc80a0807b037405180ff00d200f4483406b81ba16d402c86b501022bc2024c0dd15c500ee0528459001600ec21a808b04be3cfc2da840b002a26ac035895d07ba0122053c08b086a002c59589ab11622c9c0a38072814b011c06e8df50879028e455801100110286001890680b3102c005805915f9027e1f18b44813b01cc49f409b95e20c6457e4077811601da04bc0470012064448e4009808e002458e4037806e10f204ac14905a20ec421f863503721a12049c04712cd0246197863d0c921ae46788cce80e71314039408f828e3b7c769863506de2fd427a4083920e001c013408189e60df203fc06915e101f609280b080f7002c086404d870e0da4026836a80f3280c0528087000e26a203bcf3f136501b60368ae480e738f4010407193ee002c502406d9e7e2be2030ca11008e283202cc4c515f101361c983c3005d00ee6fa80bc804f268406e89b88013002c5774007804e001c6dd83ed00121b3c12c814e8013001c6dd83ed0011009e0038dbb07e61ada004c0090d9e08e401380fd023603aa004c0fd000e36ec0018058800f001c14780090d9e08e40a7401580162c7a004c3eb001201da003c0fd004e0054003825b047a047407e8027002a122c0158171000e08ac12d823d024a01341808af100760f0c076404d802a03f40138009010500ee5f18ae2802b03f400a8003096e132c115848b005600ec0ec817100f6004c09680790bcd0056245802b00da000c01d82610a8e))) (q (q (ReplayFast.packedGroup 4 0x12007c2a50002002c0038011164a10d41838461065a25745cd803c801303740004007800200445928b1b00462432000c0070012000c09b8017008e0004120800f16a5005e0238011006d00060238b6b05462ac400084e50022011c5b4891d012e01541868b630d1a04ac025856916dd003e1a980610022011c79f80411bea00bc06688b903d606fc4dc80c30181001e06780088007011c0018b1d0022000c0238b69000600240238003000e2d9c0238f3f16d612c4211801115620004067802f01863e2448e806716de009418c81f716c60c2c04282630282064c24d40078006011c151800f000e00c426f8000800f000c00b8093000e00440238b6916a6247412a8b66802f001c0018011008e2da45a9891d16ce05fc1868057093e0dbc345868d06d6052c2d28b631e060c641f185de801f000c0044007826e000e06e8003000e1164576400d803210b40088955033e00342628afd001e017c7068017072631f46658292801f25540088af1012216941d28af6801b067c2168011003e2f1c63e83a5002e2c14134807e8007002c00c8b23085a001c06e800300da2c6c79f816f00ed000e0088003001a2b944aa8ae90962003c0168afd098a15a401085a10d0e19cc22084e3003900b601685b0801f003c57e802d133e36842f285eb0c6e) (ReplayFast.packedGroup 2 0x19cc2734007800a000400c8009008e2b8c576842d1e7e2be40068007120e003c04d81591bea009a007c0010012001c483800515da3cfc571801115ee12343208df517ea01ea003c00500121724576400580020014004801115ee006c571804700e2023401a80870105001615282a30016001c00780150052)) (q (ReplayFast.packedGroup 1 0xc000802a800b00041a740039a9e2bcc000c0030002004400c8005000e10d40058013164a2c6c5958f3f01162c9c20580a7135615a4010819d03be) (ReplayFast.packedGroup 0 0x400580048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26268 : (runProg 6 (evenMask 217) (s26268,get4 s26268 0) p26268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h85 h89 h110 h111 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26268 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4624,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z7330 u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2402 48),Z3521⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6503 u25 25) u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1602 96),Z7465,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2754,Z3793⟩,⟨⟨Z705,(R Z6954 u82 82),Z705,Z705⟩,⟨Z1924,Z7589,Z1924,Z1924⟩,Z3012,Z4096⟩,⟨⟨Z1107,(R Z7185 u75 75),Z1107,Z1107⟩,⟨(R u110 Z2168 110),(R (R Z7715 u25 25) u89 89),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u110 Z3203 110),Z4358⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4696,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),(R Z7370 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z3616⟩,⟨⟨Z475,(R (R (R Z6768 u25 25) u75 75) u89 89),Z475,Z475⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7502 u82 82) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u55 Z2796 55),Z3831⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6985 u25 25) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u110 Z1968 110),(R (R (R Z7636 u25 25) u85 85) u89 89),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3055,Z4156⟩,⟨⟨(R u55 Z1167 55),(R (R Z7216 u25 25) u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2212,Z7747,Z2212,Z2212⟩,Z3322,Z4438⟩⟩,⟨⟨⟨Z277,Z5484,Z277,Z277⟩,⟨(R (R Z1518 u85 85) u89 89),Z7418,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2648,Z3661⟩,⟨⟨Z567,(R (R Z6834 u25 25) u89 89),Z567,Z567⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7522 u82 82),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R (R Z2892 u104 104) u128 128),Z3873⟩,⟨⟨Z989,(R (R Z7042 u25 25) u89 89),Z989,Z989⟩,⟨(R u48 Z2032 48),(R Z7664 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3109,Z4216⟩,⟨⟨(R u32 Z1219 32),(R (R Z7243 u25 25) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2261 48),Z3388,Z4518⟩⟩,⟨⟨⟨Z335,Z6221,Z335,Z335⟩,⟨(R u96 Z1556 96),(R (R Z7437 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2687 49),Z3735⟩,⟨⟨(R u9 Z631 9),Z6916,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1860,(R Z7565 u82 82),Z1860,Z1860⟩,Z2965,Z4014⟩,⟨⟨(R Z1037 u82 82),(R Z7113 u85 85),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u9 Z2102 9),(R (R Z7696 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3154 u121 121),Z4284⟩,⟨⟨(R Z1328 u25 25),(R Z7301 u75 75),(R Z1328 u25 25),(R Z1328 u25 25)⟩,Z2338,Z3467,Z4578⟩⟩⟩,⟨⟨⟨⟨Z158,Z4652,Z158,Z158⟩,⟨(R u32 Z1418 32),(R (R Z7342 u75 75) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2408 48),Z3563⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z6521 u25 25) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1606 96),Z7471,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2759 u50 50),Z3813⟩,⟨⟨(R u110 Z717 110),Z6961,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1931,Z7597,Z1931,Z1931⟩,Z3023,Z4114⟩,⟨⟨Z1141,Z7197,Z1141,Z1141⟩,⟨Z2172,(R (R Z7720 u25 25) u89 89),Z2172,Z2172⟩,(R u55 Z3222 55),Z4378⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1458 96),(R Z7401 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u49 Z2579 49),Z3620⟩,⟨⟨Z504,(R Z6806 u85 85),Z504,Z504⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7507 u82 82) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u55 Z2809 55),Z3852⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6990 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1977,(R (R (R Z7641 u25 25) u85 85) u89 89),Z1977,Z1977⟩,Z3075,Z4164⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7226,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z7774,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,Z3335,Z4454⟩⟩,⟨⟨⟨Z293,Z5563,Z293,Z293⟩,⟨(R u32 Z1522 32),(R Z7424 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2652 u50 50),Z3670⟩,⟨⟨Z605,(R Z6887 u82 82),Z605,Z605⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7528 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u49 Z2904 49),Z3877⟩,⟨⟨Z993,(R (R Z7071 u25 25) u89 89),Z993,Z993⟩,⟨(R u48 Z2044 48),(R Z7670 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3117,Z4232⟩,⟨⟨(R u96 Z1235 96),Z7252,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2312,Z3395,Z4536⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6305 u25 25) u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z7442 u25 25) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u55 (R u49 Z2694 49) 55),Z3759⟩,⟨⟨(R Z665 u73 73),(R (R Z6935 u25 25) u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7573 u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2984,Z4032⟩,⟨⟨Z1044,(R (R Z7120 u25 25) u89 89),Z1044,Z1044⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7700 u25 25) u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3163,Z4306⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7308 u75 75) u82 82) u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R Z2347 u111 111),Z3495,Z4590⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4666,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),(R (R (R Z7346 u25 25) u75 75) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2467 48),Z3589⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6641,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1644 96),Z7481,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2781 u114 114),Z3821⟩,⟨⟨Z748,(R Z6973 u85 85),Z748,Z748⟩,⟨(R Z1950 u46 46),Z7611,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3035,Z4130⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z7204 u25 25) u82 82) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2182,(R (R Z7725 u25 25) u89 89),Z2182,Z2182⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4392⟩⟩,⟨⟨⟨Z247,Z4732,Z247,Z247⟩,⟨Z1481,(R Z7408 u82 82),Z1481,Z1481⟩,(R u49 Z2589 49),Z3639⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R Z7513 u25 25) u82 82) u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u55 Z2841 55),Z3860⟩,⟨⟨Z941,Z6998,Z941,Z941⟩,⟨(R u55 Z1991 55),(R Z7647 u85 85),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3087,Z4174⟩,⟨⟨Z1201,(R Z7233 u85 85),Z1201,Z1201⟩,⟨(R u48 Z2247 48),Z7826,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3357,Z4476⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6059 u25 25) u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1532 32),(R Z7428 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2674,Z3704⟩,⟨⟨Z618,Z6902,Z618,Z618⟩,⟨Z1821,(R Z7539 u82 82),Z1821,Z1821⟩,Z2947,Z3974⟩,⟨⟨Z1014,(R Z7089 u82 82),Z1014,Z1014⟩,⟨(R u48 Z2050 48),(R Z7686 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3126,Z4248⟩,⟨⟨(R u96 Z1242 96),Z7272,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2318 u46 46),Z3437,Z4548⟩⟩,⟨⟨⟨Z374,Z6345,Z374,Z374⟩,⟨(R u32 Z1575 32),Z7448,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2712 113),Z3763⟩,⟨⟨Z671,Z6941,Z671,Z671⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7580 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z2993 u114 114) u121 121),Z4058⟩,⟨⟨Z1095,(R (R Z7125 u25 25) u89 89),Z1095,Z1095⟩,⟨Z2144,(R (R Z7705 u25 25) u89 89),Z2144,Z2144⟩,(R Z3182 u46 46),Z4326⟩,⟨⟨Z1369,(R (R Z7313 u75 75) u82 82),Z1369,Z1369⟩,(R u112 (R u110 Z2378 110) 112),Z3501,Z4600⟩⟩⟩,⟨⟨⟨⟨Z187,Z4686,Z187,Z187⟩,⟨(R u96 Z1444 96),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2499 49),Z3595⟩,⟨⟨(R u9 Z466 9),Z6725,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1652 96),Z7488,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2786 u114 114),Z3825⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R Z6981 u85 85),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨(R u110 Z1958 110),Z7617,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R (R Z3049 u115 115) u121 121),Z4146⟩,⟨⟨Z1160,(R Z7210 u82 82),Z1160,Z1160⟩,⟨Z2203,(R (R Z7732 u25 25) u89 89),Z2203,Z2203⟩,(R u48 (R u32 Z3283 32) 48),Z4414⟩⟩,⟨⟨⟨Z267,Z5140,Z267,Z267⟩,⟨Z1508,(R (R Z7412 u25 25) u89 89),Z1508,Z1508⟩,Z2634,Z3645⟩,⟨⟨(R u9 Z525 9),(R (R Z6830 u25 25) u89 89),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1770,(R (R (R Z7517 u25 25) u82 82) u89 89),Z1770,Z1770⟩,Z2879,Z3868⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7028,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7659 u85 85),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R (R Z3104 u108 108) u128 128),Z4186⟩,⟨⟨(R u32 Z1210 32),(R (R Z7239 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2254 48),Z3378,Z4492⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6189 u25 25) u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1546 96),(R Z7433 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2678 u114 114) u115 115),Z3715⟩,⟨⟨(R u9 Z624 9),(R (R Z6906 u25 25) u89 89),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1840,(R Z7549 u82 82),Z1840,Z1840⟩,Z2956,Z3990⟩,⟨⟨Z1024,Z7100,Z1024,Z1024⟩,⟨(R u9 Z2090 9),(R (R Z7691 u25 25) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3139,Z4276⟩,⟨⟨Z1307,(R (R Z7295 u75 75) u85 85),Z1307,Z1307⟩,(R u110 Z2328 110),Z3455,Z4560⟩⟩,⟨⟨⟨Z380,(R Z6391 u82 82),Z380,Z380⟩,⟨(R u32 Z1582 32),Z7454,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2734,Z3769⟩,⟨⟨(R Z695 u46 46),(R Z6950 u82 82),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1919,(R (R Z7585 u25 25) u89 89),Z1919,Z1919⟩,Z2999,Z4080⟩,⟨⟨Z1101,(R Z7173 u75 75),Z1101,Z1101⟩,⟨Z2156,(R (R Z7710 u25 25) u89 89),Z2156,Z2156⟩,(R u110 Z3192 110),Z4342⟩,⟨⟨Z1404,(R Z7323 u75 75),Z1404,Z1404⟩,(R u112 (R u110 Z2388 110) 112),Z3510,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z7331 u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u48 Z2403 48),Z3524⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z6505 u25 25) u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1603 96),Z7467,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2755 u50 50),Z3794⟩,⟨⟨(R u110 Z706 110),(R Z6958 u82 82),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1925,Z7590,Z1925,Z1925⟩,Z3018,Z4102⟩,⟨⟨Z1114,(R (R Z7191 u25 25) u89 89),Z1114,Z1114⟩,⟨(R u110 Z2169 110),(R (R Z7716 u25 25) u89 89),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u110 Z3204 110),Z4362⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4698,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1452 96),(R Z7380 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u55 (R u49 Z2576 49) 55),Z3617⟩,⟨⟨Z478,(R Z6781 u85 85),Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7503 u82 82) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u55 Z2797 55),Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6986 u25 25) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1969,(R (R (R Z7637 u25 25) u85 85) u89 89),Z1969,Z1969⟩,Z3060,Z4158⟩,⟨⟨Z1180,Z7217,Z1180,Z1180⟩,⟨Z2229,Z7749,Z2229,Z2229⟩,Z3326,Z4442⟩⟩,⟨⟨⟨Z287,Z5502,Z287,Z287⟩,⟨Z1519,Z7421,Z1519,Z1519⟩,(R Z2649 u50 50),Z3663⟩,⟨⟨Z588,(R (R Z6836 u25 25) u89 89),Z588,Z588⟩,⟨Z1796,(R Z7523 u82 82),Z1796,Z1796⟩,(R u49 Z2895 49),Z3874⟩,⟨⟨Z990,(R (R (R Z7057 u25 25) u75 75) u89 89),Z990,Z990⟩,⟨(R u48 Z2035 48),(R Z7665 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3111,Z4218⟩,⟨⟨(R u32 Z1221 32),(R (R Z7245 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2295,Z3390,Z4526⟩⟩,⟨⟨⟨Z336,(R (R (R Z6249 u25 25) u75 75) u89 89),Z336,Z336⟩,⟨(R u96 Z1557 96),(R (R Z7438 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2688 49),Z3741⟩,⟨⟨Z634,(R (R (R Z6921 u25 25) u75 75) u89 89),Z634,Z634⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7567 u25 25) u85 85) u89 89),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2968 u50 50),Z4020⟩,⟨⟨(R Z1038 u82 82),(R Z7117 u85 85),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2104 u33 33),(R (R Z7697 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3156 u121 121),Z4286⟩,⟨⟨(R Z1330 u25 25),(R Z7302 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2339,Z3488,Z4582⟩⟩⟩,⟨⟨⟨⟨Z160,Z4654,Z160,Z160⟩,⟨(R u32 Z1420 32),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2410 48),Z3564⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z6529 u25 25) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1608 96),Z7472,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2763,Z3816⟩,⟨⟨Z724,Z6966,Z724,Z724⟩,⟨Z1934,Z7598,Z1934,Z1934⟩,Z3025,Z4122⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7199,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u110 Z2179 110),(R (R Z7721 u25 25) u89 89),(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R u55 Z3228 55),Z4384⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4714,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1466,(R Z7403 u82 82),Z1466,Z1466⟩,(R u55 (R u49 Z2586 49) 55),Z3632⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6807 u25 25) u89 89),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7509 u82 82) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u55 Z2810 55),Z3854⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6991 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1978,(R (R (R Z7642 u25 25) u85 85) u89 89),Z1978,Z1978⟩,Z3077,Z4166⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z7227 u25 25) u85 85) u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),Z7802,(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,Z3337,Z4458⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5727,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1523 32),(R Z7425 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2671,Z3672⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z6889 u85 85),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1818,(R Z7531 u82 82),Z1818,Z1818⟩,(R u49 Z2907 49),Z3878⟩,⟨⟨Z997,(R (R Z7083 u82 82) u85 85),Z997,Z997⟩,⟨(R u48 Z2045 48),(R Z7672 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3118,Z4234⟩,⟨⟨(R u96 Z1236 96),Z7265,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2313,Z3397,Z4538⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6307 u25 25) u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1572,(R (R Z7443 u25 25) u89 89),Z1572,Z1572⟩,(R u49 Z2698 49),Z3760⟩,⟨⟨(R Z666 u73 73),Z6936,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1871,(R Z7576 u85 85),Z1871,Z1871⟩,Z2985,Z4038⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7121 u25 25) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7702 u25 25) u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3176,Z4314⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u112 (R u110 Z2375 110) 112),Z3496,Z4592⟩⟩⟩,⟨⟨⟨⟨Z184,Z4668,Z184,Z184⟩,⟨(R u32 Z1431 32),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 (R Z2471 u46 46) 48),Z3591⟩,⟨⟨Z459,Z6716,Z459,Z459⟩,⟨(R u96 Z1645 96),Z7482,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2782 u114 114),Z3822⟩,⟨⟨Z764,(R Z6974 u85 85),Z764,Z764⟩,⟨(R u110 Z1955 110),Z7612,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3044,Z4134⟩,⟨⟨Z1148,(R Z7205 u82 82),Z1148,Z1148⟩,⟨Z2189,(R (R Z7726 u25 25) u89 89),Z2189,Z2189⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4394⟩⟩,⟨⟨⟨Z261,Z4804,Z261,Z261⟩,⟨Z1486,(R Z7409 u82 82),Z1486,Z1486⟩,(R u49 Z2590 49),Z3641⟩,⟨⟨Z518,(R Z6826 u85 85),Z518,Z518⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z7514 u25 25) u82 82) u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u55 Z2843 55),Z3861⟩,⟨⟨Z943,Z7004,Z943,Z943⟩,⟨(R u55 Z1993 55),(R Z7649 u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3093,Z4178⟩,⟨⟨(R u32 Z1203 32),(R Z7235 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2248 48),Z7847,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3359,Z4478⟩⟩,⟨⟨⟨Z300,(R (R Z6125 u25 25) u89 89),Z300,Z300⟩,⟨(R u32 Z1533 32),(R Z7429 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2675 u114 114) u115 115),Z3708⟩,⟨⟨(R u9 Z619 9),(R Z6903 u82 82),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1822,(R Z7541 u82 82),Z1822,Z1822⟩,Z2950,Z3976⟩,⟨⟨Z1021,(R Z7090 u82 82),Z1021,Z1021⟩,⟨Z2083,(R (R Z7688 u25 25) u89 89),Z2083,Z2083⟩,Z3127,Z4254⟩,⟨⟨(R u96 Z1244 96),Z7273,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2319 u46 46),Z3451,Z4550⟩⟩,⟨⟨⟨Z377,Z6347,Z377,Z377⟩,⟨(R u32 Z1576 32),Z7450,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2713 113),Z3764⟩,⟨⟨Z676,Z6945,Z676,Z676⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7581 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z2994 u114 114) u121 121),Z4062⟩,⟨⟨Z1096,(R (R Z7126 u25 25) u89 89),Z1096,Z1096⟩,⟨Z2145,(R (R Z7706 u25 25) u89 89),Z2145,Z2145⟩,(R Z3184 u46 46),Z4330⟩,⟨⟨Z1378,(R (R Z7314 u75 75) u82 82),Z1378,Z1378⟩,(R u112 (R u110 Z2385 110) 112),Z3503,Z4602⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4688,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3613⟩,⟨⟨(R u9 Z469 9),(R (R Z6737 u25 25) u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7490 u25 25) u82 82) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u55 Z2791 55),Z3827⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R (R Z6982 u25 25) u89 89),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨(R u110 Z1959 110),(R (R (R Z7633 u25 25) u85 85) u89 89),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R Z3051 u115 115) u121 121),Z4150⟩,⟨⟨(R u55 Z1161 55),(R Z7212 u82 82),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2204,Z7741,Z2204,Z2204⟩,(R u48 (R u32 Z3284 32) 48),Z4426⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5332,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7413,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2635,Z3649⟩,⟨⟨(R u9 Z528 9),(R (R Z6831 u25 25) u89 89),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7519 u25 25) u82 82) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R (R Z2887 u104 104) u119 119) u128 128),Z3869⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7030,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7660 u85 85),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3105,Z4194⟩,⟨⟨(R u32 Z1212 32),(R (R Z7240 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2255 48),Z3380,Z4494⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6191 u25 25) u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1547 96),(R (R Z7434 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2681,Z3716⟩,⟨⟨(R u9 Z625 9),Z6907,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1847,(R Z7551 u82 82),Z1847,Z1847⟩,Z2958,Z3998⟩,⟨⟨Z1025,Z7106,Z1025,Z1025⟩,⟨(R u9 Z2093 9),(R (R Z7692 u25 25) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3147,Z4278⟩,⟨⟨Z1322,(R (R (R Z7296 u25 25) u75 75) u89 89),Z1322,Z1322⟩,(R u110 Z2329 110),Z3456,Z4562⟩⟩,⟨⟨⟨Z382,(R (R Z6405 u25 25) u89 89),Z382,Z382⟩,⟨(R u96 Z1599 96),Z7455,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2748,Z3771⟩,⟨⟨(R Z697 u46 46),(R Z6951 u82 82),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1920,(R (R Z7586 u25 25) u89 89),Z1920,Z1920⟩,Z3006,Z4082⟩,⟨⟨Z1102,(R (R (R Z7177 u25 25) u75 75) u89 89),Z1102,Z1102⟩,⟨(R Z2159 u46 46),(R (R Z7711 u25 25) u89 89),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3193,Z4346⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7325 u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 (R u110 Z2389 110) 112),Z3515,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4642,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1413,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z1413,Z1413⟩,(R u48 Z2405 48),Z3525⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6507 u25 25) u89 89),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1604 96),Z7468,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2756 u50 50),Z3799⟩,⟨⟨(R u110 Z715 110),(R Z6959 u85 85),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1927,Z7592,Z1927,Z1927⟩,Z3020,Z4104⟩,⟨⟨Z1119,Z7192,Z1119,Z1119⟩,⟨Z2170,(R (R Z7717 u25 25) u89 89),Z2170,Z2170⟩,(R Z3206 u128 128),Z4366⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4700,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1456 96),(R (R Z7399 u82 82) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 Z2577 49),Z3618⟩,⟨⟨Z497,(R (R Z6782 u25 25) u89 89),Z497,Z497⟩,⟨Z1712,(R (R Z7504 u82 82) u85 85),Z1712,Z1712⟩,(R u55 Z2807 55),Z3842⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6987 u25 25) u89 89),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u110 Z1970 110),(R (R (R Z7638 u25 25) u85 85) u89 89),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3061,Z4160⟩,⟨⟨Z1191,Z7220,Z1191,Z1191⟩,⟨(R (R Z2236 u108 108) u111 111),Z7753,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3328,Z4444⟩⟩,⟨⟨⟨Z288,Z5513,Z288,Z288⟩,⟨(R u32 Z1520 32),Z7422,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2650 u50 50),Z3665⟩,⟨⟨Z590,(R (R Z6837 u25 25) u89 89),Z590,Z590⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7524 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u49 Z2898 49),Z3875⟩,⟨⟨Z991,(R Z7061 u75 75),Z991,Z991⟩,⟨(R u48 Z2038 48),(R Z7666 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3112,Z4220⟩,⟨⟨(R u96 Z1229 96),(R (R Z7246 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2306,Z3393,Z4530⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R (R Z6251 u25 25) u75 75) u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7439 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u55 (R u49 Z2692 49) 55),Z3756⟩,⟨⟨(R u9 Z637 9),(R Z6932 u82 82),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7568 u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z2970 u50 50),Z4022⟩,⟨⟨(R Z1039 u82 82),(R (R Z7118 u25 25) u89 89),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2110,(R (R Z7698 u25 25) u89 89),Z2110,Z2110⟩,(R Z3157 u121 121),Z4294⟩,⟨⟨Z1349,(R Z7304 u75 75),Z1349,Z1349⟩,Z2340,Z3489,Z4584⟩⟩⟩,⟨⟨⟨⟨Z161,Z4656,Z161,Z161⟩,⟨(R u32 Z1424 32),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2411 48),Z3566⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z6541,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1642 32),Z7473,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2775,Z3817⟩,⟨⟨Z735,(R (R (R Z6971 u25 25) u85 85) u89 89),Z735,Z735⟩,⟨Z1943,Z7603,Z1943,Z1943⟩,Z3031,Z4124⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7201,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u110 Z2180 110),(R (R Z7722 u25 25) u89 89),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u55 Z3229 55),Z4386⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1474,(R Z7404 u82 82),Z1474,Z1474⟩,(R u55 (R u49 Z2587 49) 55),Z3633⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6811,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7511 u82 82) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u55 Z2813 55),Z3855⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6994,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u55 Z1989 55),(R Z7644 u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3078,Z4168⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7228 u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2241 u75 75) u111 111),Z7811,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3339,Z4462⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6045 u82 82),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1530 32),(R Z7426 u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2672,Z3674⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R Z6890 u25 25) u89 89),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1819,(R Z7534 u82 82),Z1819,Z1819⟩,(R u49 Z2910 49),Z3879⟩,⟨⟨Z1005,(R (R (R Z7084 u25 25) u82 82) u89 89),Z1005,Z1005⟩,⟨(R u48 Z2047 48),(R Z7679 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3121,Z4236⟩,⟨⟨(R u96 Z1238 96),Z7267,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2314,Z3433,Z4542⟩⟩,⟨⟨⟨Z353,Z6341,Z353,Z353⟩,⟨(R u32 Z1573 32),Z7445,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2699 49),Z3761⟩,⟨⟨(R Z669 u73 73),Z6938,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1873,(R (R Z7578 u25 25) u89 89),Z1873,Z1873⟩,Z2988,Z4042⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7122 u25 25) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7703 u25 25) u89 89),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3179 u46 46),Z4318⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7310 u75 75) u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u112 (R u110 Z2376 110) 112),Z3498,Z4594⟩⟩⟩,⟨⟨⟨⟨Z185,Z4674,Z185,Z185⟩,⟨(R u32 Z1432 32),(R (R (R Z7348 u25 25) u75 75) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u49 Z2495 49),Z3593⟩,⟨⟨(R u9 Z460 9),(R (R Z6720 u25 25) u89 89),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1648 96),Z7486,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2783 u114 114),Z3823⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z6975 u85 85),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1956,Z7615,Z1956,Z1956⟩,(R (R Z3046 u115 115) u121 121),Z4138⟩,⟨⟨(R u55 Z1152 55),(R Z7206 u82 82),(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2192,(R (R Z7730 u25 25) u89 89),Z2192,Z2192⟩,(R u48 (R u32 Z3274 32) 48),Z4402⟩⟩,⟨⟨⟨Z262,Z4809,Z262,Z262⟩,⟨(R Z1489 u25 25),(R Z7410 u82 82),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u49 Z2591 49),Z3642⟩,⟨⟨Z522,(R Z6828 u85 85),Z522,Z522⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R (R Z7515 u25 25) u82 82) u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u55 Z2844 55),Z3863⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z7011,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R u55 Z1996 55),(R Z7651 u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z3101 u108 108) u128 128),Z4182⟩,⟨⟨(R u32 Z1206 32),(R Z7237 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2249 48),Z3372,Z4480⟩⟩,⟨⟨⟨Z308,(R (R Z6127 u25 25) u89 89),Z308,Z308⟩,⟨(R u32 Z1534 32),(R Z7431 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2676 u114 114) u115 115),Z3710⟩,⟨⟨Z621,Z6904,Z621,Z621⟩,⟨Z1828,(R Z7545 u82 82),Z1828,Z1828⟩,Z2952,Z3978⟩,⟨⟨Z1022,(R (R Z7096 u25 25) u89 89),Z1022,Z1022⟩,⟨Z2084,(R (R Z7689 u25 25) u89 89),Z2084,Z2084⟩,Z3131,Z4262⟩,⟨⟨(R u96 Z1245 96),Z7284,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u110 Z2326 110),Z3452,Z4554⟩⟩,⟨⟨⟨Z378,(R Z6377 u82 82),Z378,Z378⟩,⟨(R u32 Z1578 32),Z7451,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2724 113),Z3765⟩,⟨⟨Z692,(R (R (R Z6948 u25 25) u82 82) u89 89),Z692,Z692⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7582 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R (R Z2996 u114 114) u121 121),Z4070⟩,⟨⟨Z1099,(R (R Z7127 u25 25) u89 89),Z1099,Z1099⟩,⟨Z2146,(R (R Z7707 u25 25) u89 89),Z2146,Z2146⟩,Z3189,Z4334⟩,⟨⟨Z1380,(R (R Z7320 u75 75) u85 85),Z1380,Z1380⟩,(R u112 (R u110 Z2386 110) 112),Z3505,Z4604⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4692,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R Z7355 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2516 113),Z3614⟩,⟨⟨Z471,(R (R Z6753 u25 25) u89 89),Z471,Z471⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7491 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u55 Z2794 55),Z3829⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6983 u25 25) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1960,(R (R (R Z7634 u25 25) u85 85) u89 89),Z1960,Z1960⟩,Z3052,Z4152⟩,⟨⟨(R u55 Z1163 55),(R Z7214 u82 82),(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2205,Z7743,Z2205,Z2205⟩,Z3318,Z4430⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5455,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7415,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2646,Z3651⟩,⟨⟨Z531,(R (R Z6832 u25 25) u89 89),Z531,Z531⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R (R Z7520 u25 25) u82 82) u89 89),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z3870⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7035,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7661 u85 85),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3106,Z4210⟩,⟨⟨(R u32 Z1215 32),(R (R Z7241 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2259 48),Z3384,Z4506⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6193,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1548 96),(R (R Z7435 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u55 (R u49 Z2682 49) 55),Z3724⟩,⟨⟨Z628,Z6909,Z628,Z628⟩,⟨Z1848,(R Z7554 u82 82),Z1848,Z1848⟩,Z2959,Z4006⟩,⟨⟨Z1035,(R (R (R Z7107 u25 25) u85 85) u89 89),Z1035,Z1035⟩,⟨(R u9 Z2096 9),(R (R Z7694 u25 25) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R Z3152 u121 121),Z4280⟩,⟨⟨Z1325,(R Z7297 u75 75),Z1325,Z1325⟩,(R u110 Z2330 110),Z3458,Z4568⟩⟩,⟨⟨⟨Z391,(R (R Z6407 u25 25) u89 89),Z391,Z391⟩,⟨(R u96 Z1600 96),Z7456,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2749,Z3773⟩,⟨⟨Z702,(R Z6952 u82 82),Z702,Z702⟩,⟨Z1922,(R (R Z7587 u25 25) u89 89),Z1922,Z1922⟩,Z3009,Z4086⟩,⟨⟨Z1104,(R Z7178 u75 75),Z1104,Z1104⟩,⟨(R Z2162 u46 46),(R (R Z7712 u25 25) u89 89),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u110 Z3201 110),Z4350⟩,⟨⟨(R Z1408 u89 89),(R Z7326 u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 (R u110 Z2390 110) 112),Z3517,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R u32 Z1414 32),(R (R Z7340 u75 75) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2406 48),Z3531⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z6509 u25 25) u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1605 96),Z7469,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2757 u50 50),Z3810⟩,⟨⟨(R u110 Z716 110),(R (R Z6960 u25 25) u89 89),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1930,Z7594,Z1930,Z1930⟩,Z3021,Z4110⟩,⟨⟨Z1137,Z7195,Z1137,Z1137⟩,⟨Z2171,(R (R Z7718 u25 25) u89 89),Z2171,Z2171⟩,Z3211,Z4370⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4702,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1457 96),(R (R (R Z7400 u25 25) u82 82) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2578 49),Z3619⟩,⟨⟨Z501,(R (R (R Z6795 u25 25) u82 82) u89 89),Z501,Z501⟩,⟨Z1723,(R (R Z7505 u82 82) u85 85),Z1723,Z1723⟩,(R u55 Z2808 55),Z3847⟩,⟨⟨Z894,(R (R Z6989 u25 25) u89 89),Z894,Z894⟩,⟨(R Z1973 u104 104),(R (R (R Z7640 u25 25) u85 85) u89 89),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3073,Z4162⟩,⟨⟨(R Z1195 u85 85),Z7224,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),Z7760,(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,Z3333,Z4450⟩⟩,⟨⟨⟨Z289,Z5559,Z289,Z289⟩,⟨(R u32 Z1521 32),(R (R (R Z7423 u25 25) u85 85) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2651 u50 50),Z3668⟩,⟨⟨Z591,(R (R Z6838 u25 25) u89 89),Z591,Z591⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7526 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u49 Z2901 49),Z3876⟩,⟨⟨Z992,(R Z7068 u82 82),Z992,Z992⟩,⟨(R u48 Z2041 48),(R Z7668 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3115,Z4228⟩,⟨⟨(R u96 Z1232 96),(R (R Z7247 u25 25) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2310,Z3394,Z4534⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6293 u82 82),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z7441 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u55 (R u49 Z2693 49) 55),Z3758⟩,⟨⟨Z660,(R Z6934 u85 85),Z660,Z660⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7571 u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2971 u50 50),Z4030⟩,⟨⟨(R Z1041 u82 82),(R (R Z7119 u25 25) u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z2130 u121 121),(R (R Z7699 u25 25) u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3158,Z4298⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7306 u75 75),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2341,Z3491,Z4588⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4662,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2465 48),Z3569⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6557,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1643 96),Z7480,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2776,Z3820⟩,⟨⟨Z747,(R Z6972 u85 85),Z747,Z747⟩,⟨(R Z1948 u46 46),Z7605,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3032,Z4126⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7203 u82 82) u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u110 Z2181 110),(R (R Z7724 u25 25) u89 89),(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R (R Z3259 u119 119) u128 128),Z4388⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4730,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1480,(R Z7406 u82 82),Z1480,Z1480⟩,(R u55 (R u49 Z2588 49) 55),Z3635⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6812,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1759 u114 114),(R (R (R Z7512 u25 25) u82 82) u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2840,Z3859⟩,⟨⟨Z936,Z6996,Z936,Z936⟩,⟨Z1990,(R Z7645 u85 85),Z1990,Z1990⟩,Z3080,Z4170⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7231 u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2243 48),Z7824,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3352,Z4470⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z6057 u25 25) u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1531 32),(R Z7427 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2673,Z3675⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6896,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1820,(R Z7536 u82 82),Z1820,Z1820⟩,Z2946,Z3881⟩,⟨⟨Z1009,(R Z7085 u82 82),Z1009,Z1009⟩,⟨(R u48 Z2048 48),(R Z7681 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3124,Z4246⟩,⟨⟨(R u96 Z1241 96),Z7269,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2315,Z3434,Z4546⟩⟩,⟨⟨⟨Z354,Z6343,Z354,Z354⟩,⟨(R u32 Z1574 32),Z7446,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2700 49),Z3762⟩,⟨⟨(R Z670 u73 73),Z6939,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1892 u33 33),(R (R Z7579 u25 25) u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2991,Z4050⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7123 u25 25) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2136,(R (R Z7704 u25 25) u89 89),Z2136,Z2136⟩,(R Z3181 u46 46),Z4322⟩,⟨⟨Z1360,(R (R Z7311 u75 75) u82 82),Z1360,Z1360⟩,(R u112 (R u110 Z2377 110) 112),Z3500,Z4598⟩⟩⟩,⟨⟨⟨⟨Z186,Z4676,Z186,Z186⟩,⟨(R u96 Z1440 96),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2496 49),Z3594⟩,⟨⟨(R u9 Z465 9),Z6724,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1649 96),Z7487,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2785 u114 114),Z3824⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R Z6977 u85 85),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨Z1957,Z7616,Z1957,Z1957⟩,(R (R Z3047 u115 115) u121 121),Z4142⟩,⟨⟨Z1159,(R Z7208 u82 82),Z1159,Z1159⟩,⟨Z2201,(R (R Z7731 u25 25) u89 89),Z2201,Z2201⟩,(R u48 (R u32 Z3280 32) 48),Z4406⟩⟩,⟨⟨⟨Z263,Z4953,Z263,Z263⟩,⟨Z1502,(R Z7411 u85 85),Z1502,Z1502⟩,Z2628,Z3644⟩,⟨⟨(R u9 Z524 9),(R (R Z6829 u25 25) u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1765,(R (R (R Z7516 u25 25) u82 82) u89 89),Z1765,Z1765⟩,Z2866,Z3866⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7017,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z2016,(R Z7655 u85 85),Z2016,Z2016⟩,(R (R Z3103 u108 108) u128 128),Z4184⟩,⟨⟨(R u32 Z1209 32),(R (R Z7238 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2253 48),Z3375,Z4484⟩⟩,⟨⟨⟨Z310,(R Z6177 u82 82),Z310,Z310⟩,⟨(R u32 Z1535 32),(R Z7432 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2677 u114 114) u115 115),Z3713⟩,⟨⟨Z622,(R Z6905 u85 85),Z622,Z622⟩,⟨Z1834,(R Z7547 u82 82),Z1834,Z1834⟩,Z2953,Z3986⟩,⟨⟨Z1023,Z7097,Z1023,Z1023⟩,⟨Z2089,(R (R Z7690 u25 25) u89 89),Z2089,Z2089⟩,Z3133,Z4270⟩,⟨⟨(R u96 Z1247 96),Z7286,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u110 Z2327 110),Z3454,Z4556⟩⟩,⟨⟨⟨Z379,(R Z6389 u82 82),Z379,Z379⟩,⟨(R u32 Z1581 32),Z7452,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2731 u85 85) u119 119),Z3767⟩,⟨⟨(R Z694 u46 46),(R Z6949 u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1905,(R (R Z7583 u25 25) u89 89),Z1905,Z1905⟩,(R (R Z2997 u114 114) u121 121),Z4078⟩,⟨⟨Z1100,Z7132,Z1100,Z1100⟩,⟨Z2150,(R (R Z7709 u25 25) u89 89),Z2150,Z2150⟩,(R u110 Z3190 110),Z4338⟩,⟨⟨Z1395,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1395,Z1395⟩,(R u112 (R u110 Z2387 110) 112),Z3506,Z4606⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4694,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z7359 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2517 113),Z3615⟩,⟨⟨Z472,(R Z6766 u75 75),Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u55 Z2795 55),Z3830⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6984 u25 25) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u110 Z1967 110),(R (R (R Z7635 u25 25) u85 85) u89 89),(R u110 Z1967 110),(R u110 Z1967 110)⟩,Z3054,Z4154⟩,⟨⟨(R u55 Z1164 55),(R Z7215 u85 85),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2209,Z7745,Z2209,Z2209⟩,Z3320,Z4434⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5480,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7416,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2647,Z3656⟩,⟨⟨Z565,(R (R Z6833 u25 25) u89 89),Z565,Z565⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R (R Z7521 u25 25) u82 82) u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z3872⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7041 u85 85),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7662 u85 85),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3108,Z4212⟩,⟨⟨(R u32 Z1216 32),(R (R Z7242 u25 25) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2260 48),Z3385,Z4508⟩⟩,⟨⟨⟨Z329,Z6205,Z329,Z329⟩,⟨(R u96 Z1549 96),(R (R Z7436 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2686 49),Z3733⟩,⟨⟨(R u9 Z630 9),Z6912,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1854,(R Z7560 u82 82),Z1854,Z1854⟩,Z2962,Z4010⟩,⟨⟨(R Z1036 u82 82),(R Z7108 u85 85),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u9 Z2099 9),(R (R Z7695 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,(R Z3153 u121 121),Z4282⟩,⟨⟨Z1327,(R Z7300 u75 75),Z1327,Z1327⟩,(R u110 Z2331 110),Z3460,Z4570⟩⟩,⟨⟨⟨(R Z400 u80 80),(R Z6489 u85 85),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1601 96),Z7460,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2750,Z3774⟩,⟨⟨(R u110 Z704 110),(R Z6953 u82 82),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1923,Z7588,Z1923,Z1923⟩,Z3011,Z4094⟩,⟨⟨Z1105,(R Z7181 u75 75),Z1105,Z1105⟩,⟨(R u110 Z2167 110),(R (R Z7713 u25 25) u89 89),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3202,Z4354⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z7329 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u110 Z2399 110),Z3519,Z4618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26268 ok26268)
