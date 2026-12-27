import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s24755 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 7379517376979811090472) (lf 319503) (lf 319503)) (node (lf 16711622839) (lf 108856349065249) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 1107994367903711252) (lf 138003542139091) (lf 138003542139091)) (lf 69827243728991)) (node (node (lf 50031738724379) (lf 9297996778346138517550) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 1157555959406379078) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 9224480007033692536858) (lf 1826977) (lf 1826977)) (lf 3457353)) (node (node (lf 57727112241189) (lf 9372026965513663807564) (lf 57727112241189) (lf 57727112241189)) (node (lf 128656686547147) (lf 137447141048332) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203907735727) (lf 1107976775717650470) (lf 140203907735727) (lf 140203907735727)) (lf 8043555114444149587984)) (node (node (lf 16174686377) (lf 909815644944941070) (lf 16174686377) (lf 16174686377)) (node (lf 133055538446547) (lf 8781397854696597929998) (lf 133055538446547) (lf 133055538446547)) (node (lf 69826975031351) (lf 1126030756914511940) (lf 69826975031351) (lf 69826975031351)) (lf 8855419025868775440412))) (node (node (node (lf 42333143965709) (lf 9372026945722454507560) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840795) (lf 141304022384676) (lf 3959840795) (lf 3959840795)) (node (lf 8389369947) (lf 945840589646364698) (lf 8389369947) (lf 8389369947)) (lf 9445881521099197104318)) (node (node (lf 51129237069845) (lf 8855419039062914973748) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 1157559258746617938) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1071954575231434788) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 401453) (lf 9298239996915272777818) (lf 401453) (lf 401453)) (node (lf 120960239378634) (lf 1125997771565187084) (lf 120960239378634) (lf 120960239378634)) (node (lf 111225898279995991730552880) (lf 9076897053841562697766) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8855211858086892765208)) (node (node (lf 1482805) (lf 108856349040660) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9224263827654508593166) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9224480031222948347974) (lf 2039929) (lf 2039929)) (lf 8855220868584682405918))) (node (node (node (lf 95668115996815) (lf 7527109346167288709164) (lf 95668115996815) (lf 95668115996815)) (node (lf 1126004372998078618) (lf 1071947979437228070) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353181) (lf 801725400631099418) (lf 16980353181) (lf 16980353181)) (lf 3424519)) (node (node (lf 10551960982613844549646) (lf 8043708259921224646714) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5839069255) (lf 693632409685573644) (lf 5839069255) (lf 5839069255)) (node (lf 132506789159081) (lf 1098987168514752548) (lf 132506789159081) (lf 132506789159081)) (lf 3473789)) (node (node (lf 3288719399) (lf 2416189452) (lf 3288719399) (lf 3288719399)) (node (lf 131406606491847) (lf 1071972167417741324) (lf 131406606491847) (lf 131406606491847)) (node (lf 9224480056519836713138) (lf 9224263847445717893170) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 9150296715071022415900)) (node (node (lf 1499191) (lf 1157522971104264218) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1107970178647539732) (lf 5973401685) (lf 5973401685)) (lf 69827377979451) (lf 7527109338470707314718))) (node (node (node (lf 46182978256917) (lf 8855364991469339918380) (lf 46182978256917) (lf 46182978256917)) (node (lf 16980091037) (lf 1125997774183022642) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 9224263834251578359834) (lf 17114587351) (lf 17114587351)) (lf 3424553)) (node (node (lf 2953117733) (lf 9298077857433082495048) (lf 2953117733) (lf 2953117733)) (node (lf 128107132035271) (lf 84666958954508) (lf 128107132035271) (lf 128107132035271)) (node (lf 8322416684) (lf 1108016358136594468) (lf 8322416684) (lf 8322416684)) (lf 8043483056850111528976)) (node (node (lf 1071961176731410598) (lf 141302814277644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432137) (lf 747675606019506190) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205941) (lf 9224480020227832070194) (lf 136905641205941) (lf 136905641205941)) (lf 8043591149838238384156)) (node (node (lf 135802505322663) (lf 1157559254988521498) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 909818389160312852) (lf 14564270233) (lf 14564270233)) (lf 9298289549712696230074) (lf 9298086841542593069086)))) (node (node (node (node (lf 1253521) (lf 9297996775047603634216) (lf 1253521) (lf 1253521)) (node (lf 12416524441) (lf 141300800765988) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 1126010965704917012) (lf 138003676356819) (lf 138003676356819)) (lf 69826975227999)) (node (node (lf 49481915809819) (lf 9298077843139431333934) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325151) (lf 1157562556476244038) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 909818389160312868) (lf 1777873) (lf 1777873)) (lf 3375445)) (node (node (lf 128104984289447) (lf 9150666037728258162766) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 909818389160312844) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773255855) (lf 8560181054193896308774) (lf 140203773255855) (lf 140203773255855)) (lf 8043618164838932889616)) (node (node (lf 3624304691) (lf 1157552657113350158) (lf 3624304691) (lf 3624304691)) (node (lf 64327135158341) (lf 801718803561332750) (lf 64327135158341) (lf 64327135158341)) (node (lf 69277219209270) (lf 8560199086184591867974) (lf 69277219209270) (lf 69277219209270)) (lf 9298239962830412316700))) (node (node (node (lf 41784394776589) (lf 7600842279266732589100) (lf 41784394776589) (lf 41784394776589)) (node (lf 94905178124558541550665754) (lf 91264028819489) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 1107970178647621658) (lf 6241820701) (lf 6241820701)) (lf 1056893)) (node (node (lf 85837127663781805736230924) (lf 8043618185729653817398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 1157559260223012968) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 108856349327396) (lf 66527500509225) (lf 66527500509225)) (lf 3506545)) (node (node (lf 4094009357) (lf 9372081028500401651824) (lf 4094009357) (lf 4094009357)) (node (lf 61028197556295) (lf 127550328700940) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464106941382832) (lf 945853783786160178) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6346391615862070296604)) (node (node (lf 29140480991253) (lf 115459526115348) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822162) (lf 8560235084195285319694) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440295513) (lf 8781695125257353756746) (lf 66528440295513) (lf 66528440295513)) (lf 6862999530218191224862))) (node (node (node (lf 113261375897743) (lf 8855274919476792344620) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107771) (lf 1157562554328760358) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 891797393312874522) (lf 6376087583) (lf 6376087583)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 8043744288718243676218) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 78069889089548) (lf 117661570236615) (lf 117661570236615)) (node (lf 1080992018976014504) (lf 1044946171204288548) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3383707)) (node (node (lf 3154436111) (lf 91270269943820) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125297806) (lf 1108013059601661964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 9002920932959310135346) (lf 66528305913909) (lf 66528305913909)) (lf 6420241642551826022428)) (node (node (lf 65424633258023) (lf 891801247240732698) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 4563697684) (lf 8120901717) (lf 8120901717)) (lf 69277555056698) (lf 8043618172535514284062))) (node (node (node (lf 14362591384) (lf 9150548925446248644652) (lf 14362591384) (lf 14362591384)) (node (lf 8523341883) (lf 141300800766020) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 9076707896060143026202) (lf 17114587295) (lf 17114587295)) (lf 3506487)) (node (node (lf 30239724216359) (lf 8855419050058031251528) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 1044919782924828684) (lf 15638077641) (lf 15638077641)) (node (lf 69826572574799) (lf 7453286337776762372134) (lf 69826572574799) (lf 69826572574799)) (lf 7526983229984559317008)) (node (node (lf 1071961176664227982) (lf 88520215658510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 909805195020763150) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 1071965570347876420) (lf 139104664330421) (lf 139104664330421)) (lf 7822257242551085383708)) (node (node (lf 3825655861) (lf 1157562553523453978) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978123) (lf 97861098684436) (lf 67626206978123) (lf 67626206978123)) (lf 68727732084797) (lf 9150566932148176764958)))) (node (node (node (node (lf 1646745) (lf 8855355982071061905448) (lf 1646745) (lf 1646745)) (node (lf 4094124083) (lf 130849265975329) (lf 4094124083) (lf 4094124083)) (node (lf 138003407855771) (lf 1099009158747635732) (lf 138003407855771) (lf 138003407855771)) (lf 115457138711704186097745982)) (node (node (lf 102265185861787) (lf 9150539919346505515054) (lf 102265185861787) (lf 102265185861787)) (node (lf 466993) (lf 1157552661139882058) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 1098969576328445988) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 1044936280432255142) (lf 9372081009808703979598) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241755211) (lf 1125991174495322124) (lf 6241755211) (lf 6241755211)) (node (lf 1144046262788145326) (lf 8560199068592405823526) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043483061248158040088)) (node (node (lf 133602945179827) (lf 1107974028549603342) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 945833992576860174) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775308983) (lf 8781596043866528170054) (lf 136905775308983) (lf 136905775308983)) (lf 7527046288075924013086))) (node (node (node (lf 3154255887) (lf 9297942734051098345516) (lf 3154255887) (lf 3154255887)) (node (lf 138001528610995) (lf 1157533967026012198) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 7305658335394219212826) (lf 14832853205) (lf 14832853205)) (lf 2105597)) (node (node (lf 990895282853224602) (lf 9150512902146787754038) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 46734412161093) (lf 1157559260625666158) (lf 46734412161093) (lf 46734412161093)) (node (lf 65977744687144) (lf 130849266237476) (lf 65977744687144) (lf 65977744687144)) (lf 3424633)) (node (node (lf 3020201997) (lf 17247535137) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 909835981346619404) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 1107983372787417138) (lf 16443662547) (lf 16443662547)) (lf 6862900449926877265948)) (node (node (lf 134702591025331) (lf 137449758998548) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976631495) (lf 84664811470868) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 8781695129655400267858) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8855247890182446678046))) (node (node (node (lf 10035389090458612408334) (lf 7896107278036934131756) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107757) (lf 909824992068845618) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 1098962979258925082) (lf 6375989279) (lf 6375989279)) (lf 3522841)) (node (node (lf 270361) (lf 9298140900131284402234) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 84664140333068) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1126010965704917028) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 61026049777679) (lf 17247535116) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 747675606019375118) (lf 5436465169) (lf 5436465169)) (node (lf 65978550091828) (lf 8781596032871411892274) (lf 65978550091828) (lf 65978550091828)) (lf 8855211860285916020764)) (node (node (lf 12416639155) (lf 1157536165243994138) (lf 12416639155) (lf 12416639155)) (node (lf 8120901657) (lf 127550328438804) (lf 8120901657) (lf 8120901657)) (lf 140204578791643) (lf 9371783745845017919518))) (node (node (node (lf 1253401) (lf 9150666019036560490540) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 141303619682372) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 9076743924857162055706) (lf 761945) (lf 761945)) (lf 3375425)) (node (node (lf 29689901285415) (lf 8855365009061525962828) (lf 29689901285415) (lf 29689901285415)) (node (lf 49483258363979) (lf 97859890610188) (lf 49483258363979) (lf 49483258363979)) (node (lf 69276749652046) (lf 9002812839971183280166) (lf 69276749652046) (lf 69276749652046)) (lf 9297870661063897497616)) (node (node (lf 3288702993) (lf 141296773922830) (lf 3288702993) (lf 3288702993)) (node (lf 6040502355) (lf 1098956382188896270) (lf 6040502355) (lf 6040502355)) (node (lf 9298276040563618382004) (lf 1126010965704917060) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9150422815860589019164)) (node (node (lf 3825639465) (lf 97859890610209) (lf 3825639465) (lf 3825639465)) (node (lf 52232909840411) (lf 1071954575231434772) (lf 52232909840411) (lf 52232909840411)) (lf 8389566525) (lf 9298239963929923944478)))) (node (node (node (node (lf 13490266257) (lf 8855419032465845207080) (lf 13490266257) (lf 13490266257)) (node (lf 4228341811) (lf 134151224066084) (lf 4228341811) (lf 4228341811)) (node (lf 9224371956933029675162) (lf 801725399423025178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578824383)) (node (node (lf 119859250970779) (lf 9298276001523035996206) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564849) (lf 1157562556744679498) (lf 1564849) (lf 1564849)) (node (lf 1990891) (lf 891810587452260388) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 475180) (lf 9150666042126304673878) (lf 475180) (lf 475180)) (node (lf 6241755205) (lf 945853783786012684) (lf 6241755205) (lf 6241755205)) (node (lf 7584211025) (lf 8781596026274342125606) (lf 7584211025) (lf 7584211025)) (lf 9150296712871999160344)) (node (node (lf 1089973376620331187) (lf 88521021014036) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 102762974726248130400518164) (lf 1107963581578117134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371822262) (lf 9076870049835984470086) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371720695450234617886))) (node (node (node (lf 5301854223) (lf 9150395803058917769260) (lf 5301854223) (lf 5301854223)) (node (lf 1126004373065261234) (lf 945847192018108454) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353237) (lf 8781397861293667696666) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 52228882915343) (lf 9372062982216054931510) (lf 52228882915343) (lf 52228882915343)) (node (lf 5637767237) (lf 1157560360539963508) (lf 5637767237) (lf 5637767237)) (node (lf 136904835899561) (lf 909835981346619428) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 12617908397) (lf 141303753916449) (lf 12617908397) (lf 12617908397)) (node (lf 122609439695047) (lf 1126008766681628684) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577880243) (lf 8560181060790966075442) (lf 16577880243) (lf 16577880243)) (lf 7822131141761518780444)) (node (node (lf 1098981675520925874) (lf 141297579229210) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134471) (lf 891797393312530452) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302006923448) (lf 9224480053213180903534) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043600158137004769310))) (node (node (node (lf 46731190542357) (lf 8855355984270085161004) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 1157552659529269298) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 7748524308352129875994) (lf 14967070927) (lf 14967070927)) (lf 3522845)) (node (node (lf 1319065) (lf 9298276008120105762874) (lf 1319065) (lf 1319065)) (node (lf 57729796874309) (lf 111055640625164) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389533741) (lf 1108000964973576228) (lf 8389533741) (lf 8389533741)) (lf 6346382602065745772560)) (node (node (lf 105015105872015) (lf 141300532297740) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 6125012664882062114830) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 9224416969833048768562) (lf 139104933028069) (lf 139104933028069)) (lf 7527055294175667142684)) (node (node (lf 12282388647) (lf 1044923634571608090) (lf 12282388647) (lf 12282388647)) (node (lf 14564384921) (lf 137447141048340) (lf 14564384921) (lf 14564384921)) (lf 9372081034555501134042) (lf 8855355976573503766558))) (node (node (node (lf 1777817) (lf 6863008546213539004462) (lf 1777817) (lf 1777817)) (node (lf 12819325103) (lf 1157536168196784198) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 9224416956638909235226) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 12215189671) (lf 8855419052257054507084) (lf 12215189671) (lf 12215189671)) (node (lf 120410416455883) (lf 115454224138252) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735787) (lf 945847186716393510) (lf 140203907735787) (lf 140203907735787)) (lf 6862963493724590800912)) (node (node (lf 11879702697) (lf 88520216051726) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 747675608032788494) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 1071984262045827140) (lf 2023543) (lf 2023543)) (lf 8043708243428550230044)) (node (node (lf 8120639529) (lf 4563697697) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 909835981346619412) (lf 67626072694811) (lf 67626072694811)) (lf 1153060609606779068) (lf 8855211866882985787432))))) (node (node (node (node (node (lf 581647) (lf 8855256902879259574312) (lf 581647) (lf 581647)) (node (lf 12416622761) (lf 108862456250404) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 1126008766681628692) (lf 121510733439131) (lf 121510733439131)) (lf 69827243728959)) (node (node (lf 50031738740763) (lf 9371783754641110941742) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 1157559257941311558) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 801731996492808228) (lf 1810649) (lf 1810649)) (lf 3359055)) (node (node (lf 57727649128485) (lf 9298276018015710412876) (lf 57727649128485) (lf 57727649128485)) (node (lf 128657491853515) (lf 801731996492808204) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507191861423) (lf 1125991174495567910) (lf 132507191861423) (lf 132507191861423)) (lf 8855211853688846254096)) (node (node (lf 1466419) (lf 1157536164438687758) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9002758783581515202574) (lf 1744981) (lf 1744981)) (node (lf 69277286588502) (lf 1126034055449444420) (lf 69277286588502) (lf 69277286588502)) (lf 9150566931048665137180))) (node (node (node (lf 42334217707533) (lf 9298275998224501112872) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873651) (lf 801731996492808225) (lf 8254873651) (lf 8254873651)) (node (lf 6241869853) (lf 1044919782924910618) (lf 6241869853) (lf 6241869853)) (lf 9445881518900173848766)) (node (node (lf 33537051025421) (lf 9298239976024551850036) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 1157560358258262098) (lf 1548449) (lf 1548449)) (node (lf 66528037642313) (lf 1098976173398310948) (lf 66528037642313) (lf 66528037642313)) (lf 3408241)) (node (node (lf 4094009381) (lf 9298276025712291807322) (lf 4094009381) (lf 4094009381)) (node (lf 14765654221) (lf 108856349327372) (lf 14765654221) (lf 14765654221)) (node (lf 132507192074449) (lf 9224471006431507546150) (lf 132507192074449) (lf 132507192074449)) (lf 8043618169236979400728)) (node (node (lf 31339638579237) (lf 108862456250388) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 7748542316153569624078) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 8560235117180634153034) (lf 66528440393833) (lf 66528440393833)) (lf 9150368773764572102686))) (node (node (node (lf 113260302041231) (lf 7600896322462261133356) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124085) (lf 1157555957258895398) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 7305712378589747757082) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 10671579279) (lf 9298086856935755857978) (lf 10671579279) (lf 10671579279)) (node (lf 5839118407) (lf 78067741605900) (lf 5839118407) (lf 5839118407)) (node (lf 136904835670185) (lf 1107994367903711268) (lf 136904835670185) (lf 136904835670185)) (lf 3506557)) (node (node (lf 3288719375) (lf 10804822028) (lf 3288719375) (lf 3288719375)) (node (lf 131405532684431) (lf 1126015363751493644) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 7748542335944778924082) (lf 2007157) (lf 2007157)) (lf 9297870667660967264284)) (node (node (lf 65424767508531) (lf 88521021358106) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973401673) (lf 1125984577425457172) (lf 5973401673) (lf 5973401673)) (lf 68727731871803) (lf 7600896314765679738910))) (node (node (node (lf 14429905049) (lf 9298086849239174463532) (lf 14429905049) (lf 14429905049)) (node (lf 4228341815) (lf 1157562555134066738) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 7748542322750639390746) (lf 14967038111) (lf 14967038111)) (lf 3522857)) (node (node (lf 3489988645) (lf 8855365006862502707272) (lf 3489988645) (lf 3489988645)) (node (lf 128107668906183) (lf 891797393312530444) (lf 128107668906183) (lf 128107668906183)) (node (lf 7516815404) (lf 1126030756914511908) (lf 7516815404) (lf 7516815404)) (lf 6346391609265000529936)) (node (node (lf 1071953480082833550) (lf 141303216979980) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 801718802353258510) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 909835981346619460) (lf 136905641074869) (lf 136905641074869)) (lf 6863008536317934354460)) (node (node (lf 16577454263) (lf 1107974029354909722) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 945847186716147732) (lf 16711884953) (lf 16711884953)) (lf 9372076526007534436538) (lf 8043735266125826129950)))) (node (node (node (node (lf 1384593) (lf 9371783751342576058408) (lf 1384593) (lf 1384593)) (node (lf 16711622825) (lf 115459526115364) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 1071972167417741332) (lf 122610245066907) (lf 122610245066907)) (lf 69826975227967)) (node (node (lf 102815008792731) (lf 8855364992568851546158) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 945866983227408458) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 945847186716147748) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 12416524455) (lf 9298239990318203011150) (lf 12416524455) (lf 12416524455)) (node (lf 5436448843) (lf 945847186716147724) (lf 5436448843) (lf 5436448843)) (node (lf 1144046262788374734) (lf 8781541983078813581350) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 7600977371862391160848)) (node (node (lf 3892740147) (lf 1157555955648282638) (lf 3892740147) (lf 3892740147)) (node (lf 46734814781461) (lf 7453286324582622838798) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538391) (lf 8781560015069509140550) (lf 136905775538391) (lf 136905775538391)) (lf 6862945487022662680606))) (node (node (node (lf 41784394874893) (lf 7822203208151649861676) (lf 41784394874893) (lf 41784394874893)) (node (lf 138001394393267) (lf 91270270189606) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 1125984577425539098) (lf 8389369933) (lf 8389369933)) (lf 1056889)) (node (node (lf 121508719730843) (lf 9297996782744185028662) (lf 121508719730843) (lf 121508719730843)) (node (lf 1450145) (lf 1157560359734657128) (lf 1450145) (lf 1450145)) (node (lf 65978214719560) (lf 111055641018404) (lf 65978214719560) (lf 65978214719560)) (lf 3539313)) (node (node (lf 499757) (lf 88520216551438) (lf 499757) (lf 499757)) (node (lf 43435743043599) (lf 130849266237452) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011328954544) (lf 1044932977064706098) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 6420178592157042720796)) (node (node (lf 64324987412517) (lf 141302814277652) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856315822150) (lf 9076743918260092289038) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440295481) (lf 9076897073632771997770) (lf 66528440295481) (lf 66528440295481)) (lf 7600869293167915466782))) (node (node (node (lf 1187857) (lf 9150422824656682041388) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 97867339956274) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 909811792090791962) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 1318945) (lf 8855401027962940342330) (lf 1318945) (lf 1318945)) (node (lf 13826064583) (lf 945833992576417804) (lf 13826064583) (lf 13826064583)) (node (lf 1117020815994978472) (lf 1071967769371164708) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408255)) (node (node (lf 7449468967) (lf 91268122460172) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125265038) (lf 1126027458379579404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 9076707909254282559538) (lf 68727329169461) (lf 68727329169461)) (lf 6862963500321660567580)) (node (node (lf 65425170161703) (lf 891797397272313882) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385241) (lf 108856349065236) (lf 5973385241) (lf 5973385241)) (lf 68177976049722) (lf 8855274911780210950174))) (node (node (node (lf 14362787992) (lf 9298122878036193493036) (lf 14362787992) (lf 14362787992)) (node (lf 4228309039) (lf 141301337702468) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 8560235090792355086362) (lf 778329) (lf 778329)) (lf 3359035)) (node (node (lf 3154452519) (lf 9298239987019668127816) (lf 3154452519) (lf 3154452519)) (node (lf 1044953874766045382) (lf 1071941381091704844) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69826572574767) (lf 7748434242956652068902) (lf 69826572574767) (lf 69826572574767)) (lf 8043492064049366286352)) (node (node (lf 3288719401) (lf 725164211931660302) (lf 3288719401) (lf 3288719401)) (node (lf 49483795300435) (lf 945833992576598030) (lf 49483795300435) (lf 49483795300435)) (node (lf 134705544077493) (lf 1107994367903711300) (lf 134705544077493) (lf 134705544077493)) (lf 7896044218846057807900)) (node (node (lf 3825655849) (lf 91262015537185) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978075) (lf 891810587452260372) (lf 67626206978075) (lf 67626206978075)) (lf 8389615709) (lf 9298140884738121613342)))) (node (node (node (node (lf 1646761) (lf 9298077839840896450600) (lf 1646761) (lf 1646761)) (node (lf 4094124059) (lf 130850541649956) (lf 4094124059) (lf 4094124059)) (node (lf 138003407790235) (lf 1108016358136594452) (lf 138003407790235) (lf 138003407790235)) (lf 115457138711701987074490430)) (node (node (lf 119857371906203) (lf 9371900848231422787630) (lf 119857371906203) (lf 119857371906203)) (node (lf 96718788214909369626001440) (lf 1157555959674814538) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 1107976775717404708) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539291)) (node (node (lf 3959808045) (lf 9298239993616737894484) (lf 3959808045) (lf 3959808045)) (node (lf 5167996941) (lf 97861098684428) (lf 5167996941) (lf 5167996941)) (node (lf 1144045712696787118) (lf 9002920926362240368678) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6862900447727854010392)) (node (node (lf 133603213615283) (lf 1157560353694859278) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 1044913185855406094) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 9076743949046417866822) (lf 140204310421719) (lf 140204310421719)) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 9371729710346070769708) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610971) (lf 909818394999078950) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853197) (lf 7453232287984164061210) (lf 14832853197) (lf 14832853197)) (lf 2105593)) (node (node (lf 120958896832669) (lf 8855419040162426601526) (lf 120958896832669) (lf 120958896832669)) (node (lf 46184589230149) (lf 1157560360137310318) (lf 46184589230149) (lf 46184589230149)) (node (lf 132506789388489) (lf 134148203773988) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 12617908397) (lf 141300800765985) (lf 12617908397) (lf 12617908397)) (node (lf 61028197523471) (lf 1044943972181000204) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 1125997771565334578) (lf 16443662515) (lf 16443662515)) (lf 7379409283991684235292)) (node (node (lf 134702859460787) (lf 84664811528218) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804653068499) (lf 747682203089190932) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 9003083080138081812562) (lf 136905775554793) (lf 136905775554793)) (lf 9150395795362336374814))) (node (node (node (lf 10035389090458612408332) (lf 8855337969871575646252) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8389107741) (lf 1157536166854606898) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1107970178647883802) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 270353) (lf 9371927876426256826426) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 2416082956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 1044950569250865188) (lf 16846250187) (lf 16846250187)) (lf 3539327)) (node (node (lf 91277957943850287122137102) (lf 108856349040652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 909805195020632078) (lf 5436448841) (lf 5436448841)) (node (lf 68177573347380) (lf 9224317890641246437426) (lf 68177573347380) (lf 68177573347380)) (lf 9297933718055750565916)) (node (node (lf 12416639143) (lf 945840589646340122) (lf 12416639143) (lf 12416639143)) (node (lf 14564384981) (lf 130849265975316) (lf 14564384981) (lf 14564384981)) (lf 140204578791611) (lf 8043681222930297585694))) (node (node (node (lf 1261056277933719577) (lf 9298239971626505338924) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341871) (lf 141303753916484) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 9224317877447106904090) (lf 1056857) (lf 1056857)) (lf 3408193)) (node (node (lf 100617059377319) (lf 9298086866831360507980) (lf 100617059377319) (lf 100617059377319)) (node (lf 5235114059) (lf 4563697676) (lf 5235114059) (lf 5235114059)) (node (lf 69276749652014) (lf 9076599816266155704358) (lf 69276749652014) (lf 69276749652014)) (lf 9371657637358869921808)) (node (node (lf 3288670225) (lf 747686058359308302) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 1107963581577854990) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150688575524852891828) (lf 1044950569250865220) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9297996768450533867548)) (node (node (lf 3825639449) (lf 97867339808804) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 1125997771565187092) (lf 67626341195803) (lf 67626341195803)) (lf 114852675792889672658288700) (lf 9298275992726942973982)))) (node (node (node (node (lf 13490266265) (lf 9298140890235679752232) (lf 13490266265) (lf 13490266265)) (node (lf 4228341787) (lf 141303619682340) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029609626) (lf 84666959036442) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099734106334)) (node (node (lf 1286173) (lf 9372062977818008420398) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 1157552661676752978) (lf 1564833) (lf 1564833)) (node (lf 16242262244) (lf 909824986230177828) (lf 16242262244) (lf 16242262244)) (lf 3473761)) (node (node (lf 475182) (lf 9298239994716249522262) (lf 475182) (lf 475182)) (node (lf 5167947789) (lf 1044932977064558604) (lf 5167947789) (lf 5167947789)) (node (lf 7584210993) (lf 9002956955159259398182) (lf 7584210993) (lf 7584210993)) (lf 9297870665461944008728)) (node (node (lf 133053122248883) (lf 91270269943828) (lf 133053122248883) (lf 133053122248883)) (node (lf 1098999269854716114) (lf 1125977980356034574) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 9224444002425929318470) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6641611579735509680158))) (node (node (node (lf 5301985295) (lf 6863008545114027376684) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029082) (lf 1157540564095877158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 9002758790178584969242) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 52231030431771) (lf 8043681238323460374586) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 1157562559563251828) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 945864778902454308) (lf 128108474212521) (lf 128108474212521)) (lf 3391869)) (node (node (lf 1540269) (lf 137449759055994) (lf 1540269) (lf 1540269)) (node (lf 131405532717255) (lf 945866977925742604) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 8781541989675883348018) (lf 16846315731) (lf 16846315731)) (lf 7895918118056491204636)) (node (node (lf 134152768102578) (lf 747682203089248282) (lf 134152768102578) (lf 134152768102578)) (node (lf 16577650899) (lf 909811792090447892) (lf 16577650899) (lf 16577650899)) (lf 9445854496202495295672) (lf 8855256897381701435422))) (node (node (node (lf 46732801155093) (lf 9150503889449974857772) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 1157555958064201778) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 8560181047596826542106) (lf 17114587355) (lf 17114587355)) (lf 3359007)) (node (node (lf 1319057) (lf 9372062984415078187066) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485877828) (lf 137447140917260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7583932461) (lf 1126015363751493668) (lf 7583932461) (lf 7583932461)) (lf 6420169578360718196752)) (node (node (lf 131404458746023) (lf 141300800765964) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 7748326143371455447054) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 9003083062545895768114) (lf 139104933028053) (lf 139104933028053)) (lf 7600842270470639566876)) (node (node (lf 135801968418983) (lf 1157552657918656538) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368585) (lf 801731996492808212) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134010) (lf 9298077834343338311710))) (node (node (node (lf 1269787) (lf 9150404811357684154414) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 945864784204152902) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 9076870025646728658970) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 12215238823) (lf 9298140910026889052236) (lf 12215238823) (lf 12215238823)) (node (lf 129206509478091) (lf 127550328438796) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 1044926379994939430) (lf 132507192090831) (lf 132507192090831)) (lf 7527046280379342618640)) (node (node (lf 11879702673) (lf 141296774184974) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 7305658328797149446158) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 1108013059601662020) (lf 69827109511255) (lf 69827109511255)) (lf 8043735265026314502172)) (node (node (lf 8120639513) (lf 10805084196) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 945864778902454292) (lf 67626072629275) (lf 67626072629275)) (lf 1153060609204125884) (lf 7379481348182792060968))))) (node (node (node (node (node (lf 581671) (lf 9150404808059149271080) (lf 581671) (lf 581671)) (node (lf 12416622745) (lf 108860308766756) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 945866977925742612) (lf 138003542139083) (lf 138003542139083)) (lf 69827243663455)) (node (node (lf 31887850700827) (lf 8855337970971087274030) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819226783) (lf 1157560357452955718) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 91264028819492) (lf 2105565) (lf 2105565)) (lf 3457359)) (node (node (lf 10920940896786848227366) (lf 9372081008709192351820) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128657491869899) (lf 91264028819468) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203773485263) (lf 7453376409769309945894) (lf 140203773485263) (lf 140203773485263)) (lf 9297933711458680799248)) (node (node (lf 32439284441139) (lf 945844441963970574) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 9076545759876487626766) (lf 48933972369477) (lf 48933972369477)) (node (lf 69277286588470) (lf 1126035154961088580) (lf 69277286588470) (lf 69277286588470)) (lf 9298140883638609985564))) (node (node (node (lf 42334217805837) (lf 9372062974519473537064) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924949019) (lf 801732001794506790) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 1071941381091786778) (lf 6241820749) (lf 6241820749)) (lf 2105473)) (node (node (lf 85837127663781805736280084) (lf 9298276004821570879540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 1157562557281550418) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 1107983372787269668) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 3020201997) (lf 9372063002007264231514) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 111055641018380) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804336) (lf 891810587452407858) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 9298275989428408090648)) (node (node (lf 33538661834789) (lf 108860308766740) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907539) (lf 8560199055398266290190) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393817) (lf 8781596046065551425610) (lf 66528440393817) (lf 66528440393817)) (lf 9297942726354516951070))) (node (node (node (lf 113261375783055) (lf 7896044227642150830124) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124077) (lf 1157560355305472038) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 7453286331179692605466) (lf 6376087631) (lf 6376087631)) (lf 3440913)) (node (node (lf 12819095695) (lf 8043735281518988918842) (lf 12819095695) (lf 12819095695)) (node (lf 47284235075655) (lf 747675606019325964) (lf 47284235075655) (lf 47284235075655)) (node (lf 1117024664621449416) (lf 1126008766681628708) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539325)) (node (node (lf 7449485359) (lf 17247272972) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 1071984262045827084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 8560199075189475590194) (lf 68727597867093) (lf 68727597867093)) (lf 9371657643955939688476)) (node (node (lf 65424767508519) (lf 141297579491354) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 91262015537172) (lf 8120901719) (lf 8120901719)) (lf 69827243499579) (lf 7822257243650597011486))) (node (node (node (lf 14429905055) (lf 9371873825534146887724) (lf 14429905055) (lf 14429905055)) (node (lf 4228341807) (lf 108856349327393) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 8560199061995336056858) (lf 17114587343) (lf 17114587343)) (lf 3359023)) (node (node (lf 3490021413) (lf 8855401035659521736776) (lf 3490021413) (lf 3490021413)) (node (lf 14564270279) (lf 909811792090447884) (lf 14564270279) (lf 14564270279)) (node (lf 8322121772) (lf 801731997700866086) (lf 8322121772) (lf 8322121772)) (lf 6641539514444890226704)) (node (node (lf 1071961176731410574) (lf 141303753916428) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948553) (lf 78069889269774) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461525) (lf 945864778902454340) (lf 139104664461525) (lf 139104664461525)) (lf 7527109337371195686940)) (node (node (lf 16577388711) (lf 1157560354500165658) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 1098969576328445972) (lf 1794139) (lf 1794139)) (lf 2072701) (lf 8043744273325080887326)))) (node (node (node (node (lf 1646737) (lf 7896107275837910876200) (lf 1646737) (lf 1646737)) (node (lf 16711622809) (lf 141301337702436) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 1126015363751493652) (lf 138003407855819) (lf 138003407855819)) (lf 115457138711704186634747966)) (node (node (lf 120409073885339) (lf 9150512897748741242926) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 1157540566511796298) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 1044926379994693668) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 128105521160359) (lf 9298276019115222040654) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996997) (lf 1044926379994693644) (lf 5167996997) (lf 5167996997)) (node (lf 1144046262788374702) (lf 9002902911963730853926) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 5829873772398985314328)) (node (node (lf 3892756531) (lf 1098966829294845966) (lf 3892756531) (lf 3892756531)) (node (lf 64327135158293) (lf 891790796243107854) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 9002920943954426413126) (lf 140204444672215) (lf 140204444672215)) (lf 8043537107742221467678))) (node (node (node (lf 1171471) (lf 8855220876281263800364) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 141298384797734) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 6567788572444494970906) (lf 6241755165) (lf 6241755165)) (lf 1056881)) (node (node (lf 103364831715482) (lf 8855337975369133785142) (lf 103364831715482) (lf 103364831715482)) (node (lf 2105521) (lf 1126027460996972648) (lf 2105521) (lf 2105521)) (node (lf 65978214719528) (lf 115454224400420) (lf 65978214719528) (lf 65978214719528)) (lf 3375481)) (node (node (lf 368653) (lf 10805583892) (lf 368653) (lf 368653)) (node (lf 61029271330891) (lf 135247849619468) (lf 61029271330891) (lf 61029271330891)) (node (lf 16577896691) (lf 1071954575231582258) (lf 16577896691) (lf 16577896691)) (lf 6641539521041959993372)) (node (node (lf 64324987412501) (lf 130852689133588) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 9224317870850037137422) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 9224471026222716846154) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7822230222052832739358))) (node (node (node (lf 10035389081661512728588) (lf 9297996777246626889772) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389107765) (lf 141299190104114) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 945840589646626842) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 270367) (lf 8855419042361449857082) (lf 270367) (lf 270367)) (node (lf 14362935495) (lf 1044913185854963724) (lf 14362935495) (lf 14362935495)) (node (lf 1117024664621220008) (lf 1098989367538040868) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3441023)) (node (node (lf 7449600047) (lf 97867339808780) (lf 7449600047) (lf 7449600047)) (node (lf 5436465229) (lf 1108016358136594444) (lf 5436465229) (lf 5436465229)) (node (lf 68177774944340) (lf 9224281861844227407922) (lf 68177774944340) (lf 68177774944340)) (lf 7527046286976412385308)) (node (node (lf 11437512784544570728498) (lf 1157533966220705818) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8120901705) (lf 111055640756244) (lf 8120901705) (lf 8120901705)) (lf 69277487677498) (lf 9150422816960100646942))) (node (node (node (lf 117659959279768) (lf 8855419034664868462636) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228309023) (lf 141302814277700) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 8781596019677272358938) (lf 778321) (lf 778321)) (lf 3391803)) (node (node (lf 3691323431) (lf 9372026963314640552008) (lf 3691323431) (lf 3691323431)) (node (lf 1663051) (lf 1098962979258581004) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 8560090982201348735014) (lf 62129856700463) (lf 62129856700463)) (lf 8855148803294062952464)) (node (node (lf 3288719377) (lf 88520215789582) (lf 3288719377) (lf 3288719377)) (node (lf 5772050515) (lf 1044913185855143950) (lf 5772050515) (lf 5772050515)) (node (lf 9298276040563618513108) (lf 945866977925742660) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043618171436002656284)) (node (node (lf 3825655833) (lf 91268122460196) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 909824986230177812) (lf 52232909905995) (lf 52232909905995)) (lf 8389615677) (lf 9371927861033094037534)))) (node (node (node (node (lf 11342651537) (lf 8855401018067335692328) (lf 11342651537) (lf 11342651537)) (node (lf 8254890043) (lf 141303216980004) (lf 8254890043) (lf 8254890043)) (node (lf 9224371956933029675210) (lf 1126030756914511892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140204578889967)) (node (node (lf 981886983952629915) (lf 9150666020136072118318) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 1157559258209747018) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 1125991174495322148) (lf 1925349) (lf 1925349)) (lf 3375457)) (node (node (lf 3892690988) (lf 9372026969911710318676) (lf 3892690988) (lf 3892690988)) (node (lf 5436448837) (lf 891810587452260364) (lf 5436448837) (lf 5436448837)) (node (lf 1974385) (lf 9224281855247157641254) (lf 1974385) (lf 1974385)) (lf 8043492068447412797464)) (node (node (lf 133603213631667) (lf 1125988427059118094) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 1071934784022282254) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 9224317901636362715206) (lf 140204310192311) (lf 140204310192311)) (lf 9150359766565317345310))) (node (node (node (lf 43432789811215) (lf 6862999537914772619308) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001260109979) (lf 1157536166049300518) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853149) (lf 7748380193164053757978) (lf 14832853149) (lf 14832853149)) (lf 2105585)) (node (node (lf 1302559) (lf 9150666024534118629430) (lf 1302559) (lf 1302559)) (node (lf 5100863557) (lf 1126030759531855982) (lf 5100863557) (lf 5100863557)) (node (lf 132506789388457) (lf 135247849619492) (lf 132506789388457) (lf 132506789388457)) (lf 3473785)) (node (node (lf 12617908397) (lf 141302814277665) (lf 12617908397) (lf 12617908397)) (node (lf 100949364644900102929432590) (lf 1071965570347876364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846348531) (lf 7453376416366379712562) (lf 16846348531) (lf 16846348531)) (lf 7526983236581629083676)) (node (node (lf 103366442524850) (lf 88521021095962) (lf 103366442524850) (lf 103366442524850)) (node (lf 14967038163) (lf 801725399422943252) (lf 14967038163) (lf 14967038163)) (node (lf 136905775456441) (lf 9076870056433054236754) (lf 136905775456441) (lf 136905775456441)) (lf 9297969747952281223198))) (node (node (node (lf 11879456911) (lf 7600977387255553949740) (lf 11879456911) (lf 11879456911)) (node (lf 12685107381) (lf 945853789087875122) (lf 12685107381) (lf 12685107381)) (node (lf 4649007398023202455582) (lf 1125984577425801242) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3473693)) (node (node (lf 1319071) (lf 9150666026733141884986) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 91262015406092) (lf 57729259987013) (lf 57729259987013)) (node (lf 137454927306954) (lf 1071972167417741348) (lf 137454927306954) (lf 137454927306954)) (lf 6346364587667236257808)) (node (node (lf 97318524477583) (lf 108862456250380) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 1125977980355641358) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576213) (lf 8781695112063214223410) (lf 139104664576213) (lf 139104664576213)) (lf 6715398554930970476572)) (node (node (lf 135802102669479) (lf 945840592800858138) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 134148203511828) (lf 14564384969) (lf 14564384969)) (lf 140204578660539) (lf 7600977379558972555294))) (node (node (node (lf 10330573028833030774804) (lf 9372026947921477763116) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341855) (lf 141304022384708) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 9003056027753991962650) (lf 729121) (lf 729121)) (lf 3440961)) (node (node (lf 100067236446375) (lf 8855401037858544992332) (lf 100067236446375) (lf 100067236446375)) (node (lf 6040420427) (lf 108856349065228) (lf 6040420427) (lf 6040420427)) (node (lf 61580100878382) (lf 891803990382641190) (lf 61580100878382) (lf 61580100878382)) (lf 6420241635954756255760)) (node (node (lf 7583703081) (lf 1157516373229092878) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 1125977980355772430) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298262528114529304756) (lf 1108000964973576260) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9371783744745506291740)) (node (node (lf 8120639541) (lf 97865192325156) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 111055641018388) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245757) (lf 9372080983420424912926)))) (node (node (node (node (lf 109962438312080) (lf 9371927866530652176424) (lf 109962438312080) (lf 109962438312080)) (node (lf 8254906427) (lf 141303753916452) (lf 8254906427) (lf 8254906427)) (node (lf 6241869909) (lf 891797393312612378) (lf 6241869909) (lf 6241869909)) (lf 9445881521099734106302)) (node (node (lf 15944730714125) (lf 8043618184630142189620) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 1071972167417741345) (lf 2105535) (lf 2105535)) (node (lf 16443580645) (lf 945853783786012708) (lf 16443580645) (lf 16443580645)) (lf 3490145)) (node (node (lf 1417261) (lf 9298276023513268551766) (lf 1417261) (lf 1417261)) (node (lf 120960239378634) (lf 1071954575231434764) (lf 120960239378634) (lf 120960239378634)) (node (lf 7584161873) (lf 9224317884044176670758) (lf 7584161873) (lf 7584161873)) (lf 6420241640352802766872)) (node (node (lf 133053390684339) (lf 141298384551956) (lf 133053390684339) (lf 133053390684339)) (node (lf 120960776315090) (lf 8560181040999756775438) (lf 120960776315090) (lf 120960776315090)) (node (lf 1144050661371592886) (lf 9076897071433748742214) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862972508620426952734))) (node (node (node (lf 43433863667727) (lf 8855256905078282829868) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 1157552658723962918) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353229) (lf 9076545766473557393434) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 10551816850933027127310) (lf 9371846811632964010042) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 47834058006599) (lf 1126035157578367094) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 1044943972181000228) (lf 136905372803273) (lf 136905372803273)) (lf 3416479)) (node (node (lf 12617908397) (lf 10804690956) (lf 12617908397) (lf 12617908397)) (node (lf 113813078204559) (lf 1044946171204288524) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 9002902918560800620594) (lf 16846315699) (lf 16846315699)) (lf 8043492070646436053020)) (node (node (lf 134153036538034) (lf 747686059164614682) (lf 134153036538034) (lf 134153036538034)) (node (lf 16577650887) (lf 945840589646282772) (lf 16577650887) (lf 16577650887)) (lf 2056315) (lf 9297978755151535980574))) (node (node (node (lf 46732801187861) (lf 9298077842039919706156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1157559256599134258) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 9002902905366661087258) (lf 14967070879) (lf 14967070879)) (lf 3490079)) (node (node (lf 29140078370853) (lf 8855355999663247949896) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039095364) (lf 84664811470860) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8389238829) (lf 1071984262045827108) (lf 8389238829) (lf 8389238829)) (lf 6862891436130552741904)) (node (node (lf 131403384938639) (lf 115459526115340) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 8559982882616152113166) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 9076870038840868192306) (lf 139104933028021) (lf 139104933028021)) (lf 8043564128240474112028)) (node (node (lf 16577388723) (lf 1071945232335880218) (lf 16577388723) (lf 16577388723)) (node (lf 16711885013) (lf 91264028819476) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501002938) (lf 8043708244528061857822))) (node (node (node (lf 32437673631771) (lf 9371765740242601426990) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 1157540566243360838) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 9076897047244492931098) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 1384489) (lf 9150666036628746534988) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 130849265975308) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 1071947978161815590) (lf 132507192090799) (lf 132507192090799)) (lf 7600833256674315042832)) (node (node (lf 16174686383) (lf 891801246435426318) (lf 16174686383) (lf 16174686383)) (node (lf 133055269994707) (lf 7453232281387094294542) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827109511223) (lf 1126027458379579460) (lf 69827109511223) (lf 69827109511223)) (lf 8043744272225569259548)) (node (node (lf 12416639157) (lf 8657600548) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357895706) (lf 1071965570347876372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2089087) (lf 8855220874082240544808))))) (node (node (node (node (node (lf 144040721170446) (lf 8043618178033072422952) (lf 144040721170446) (lf 144040721170446)) (node (lf 16711622837) (lf 141300532297764) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 1107996566926999572) (lf 122610245066955) (lf 122610245066955)) (lf 69827243663423)) (node (node (lf 49481915793435) (lf 9150485876150976970798) (lf 49481915793435) (lf 49481915793435)) (node (lf 17114325167) (lf 1126008769299300422) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 891803990382395428) (lf 1810593) (lf 1810593)) (lf 3539279)) (node (node (lf 11879653543) (lf 8855419053356566134862) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 891803990382395404) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 7748524314949199642662) (lf 140203773485231) (lf 140203773485231)) (lf 7527055287578597376016)) (node (node (lf 31889461510195) (lf 1157540562485264398) (lf 31889461510195) (lf 31889461510195)) (node (lf 51132995625029) (lf 9224119712466432475150) (lf 51132995625029) (lf 51132995625029)) (node (lf 65978684325942) (lf 7748542346939895201862) (lf 65978684325942) (lf 65978684325942)) (lf 9371927859933582409756))) (node (node (node (lf 24191134990349) (lf 7527055302971760164908) (lf 24191134990349) (lf 24191134990349)) (node (lf 8254873627) (lf 1157522971909570598) (lf 8254873627) (lf 8254873627)) (node (lf 8389369941) (lf 1098962979258662938) (lf 8389369941) (lf 8389369941)) (lf 1056895)) (node (node (lf 85837127663781805736280076) (lf 9372062981116543303732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 1157555961688080488) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 1125997771565187108) (lf 62129453998121) (lf 62129453998121)) (lf 3482023)) (node (node (lf 368677) (lf 9298276037806919712880) (lf 368677) (lf 368677)) (node (lf 44535523139599) (lf 115454224400396) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731607728) (lf 909824986230325298) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 6198817663272125448220)) (node (node (lf 33538661834773) (lf 111061479538708) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003847) (lf 9002920913168100835342) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 9224317903835385970762) (lf 66528440393785) (lf 66528440393785)) (lf 9371729702649489375262))) (node (node (node (lf 927837191354318991) (lf 8043618180232095678508) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124061) (lf 1125991177113255974) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 8560090975604278968346) (lf 8523604059) (lf 8523604059)) (lf 3457297)) (node (node (lf 14966579343) (lf 8855392020763685584954) (lf 14966579343) (lf 14966579343)) (node (lf 118211393167559) (lf 801718802353078284) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621449384) (lf 945866977925742628) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359103)) (node (node (lf 4228243495) (lf 91262015512588) (lf 4228243495) (lf 4228243495)) (node (lf 8191291231262545068174) (lf 1099005860212703244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 8781560004074392862770) (lf 68727597867061) (lf 68727597867061)) (lf 8043537106642709839900)) (node (node (lf 65425170161715) (lf 891797393312587802) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401625) (lf 97859890610196) (lf 5973401625) (lf 5973401625)) (lf 69277555056730) (lf 7896044219945569435678))) (node (node (node (lf 12215107736) (lf 8855401020266358947884) (lf 12215107736) (lf 12215107736)) (node (lf 4228341791) (lf 111061479538756) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 9002920919765170602010) (lf 14966972575) (lf 14966972575)) (lf 3359031)) (node (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 945840589646282764) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 7305712385186817523750) (lf 1957999) (lf 1957999)) (lf 6862900443329807499280)) (node (node (lf 8781505959783715618958) (lf 141304022384652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 891790796242845710) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1044943972181000260) (lf 139104664461493) (lf 139104664461493)) (lf 7600896313666168111132)) (node (node (lf 9076653869361651925158) (lf 1125988427864424474) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 1125991174495322132) (lf 51133398278219) (lf 51133398278219)) (lf 8389615733) (lf 8855419026968287068190)))) (node (node (node (node (lf 1384601) (lf 9371846801737359360040) (lf 1384601) (lf 1384601)) (node (lf 1531963) (lf 141302814277668) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1099005860212703252) (lf 120410684874907) (lf 120410684874907)) (lf 115457138711704186634616894)) (node (node (lf 120409073901723) (lf 9298086850338686091310) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056831) (lf 1044946175029739594) (lf 1056831) (lf 1056831)) (node (lf 2105553) (lf 1071947978161569828) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 15637749927) (lf 9372062995410194464846) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1098969576328445964) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913600174) (lf 7748542329347709157414) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6862891440528599253016)) (node (node (lf 102816619602099) (lf 1157559254183215118) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 909805195021025294) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672183) (lf 9224281872839343685702) (lf 140204444672183) (lf 140204444672183)) (lf 6862963501421172195358))) (node (node (node (lf 2080514063) (lf 9150368781461153497132) (lf 2080514063) (lf 2080514063)) (node (lf 105015911276699) (lf 891803996489564198) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 747682205102555162) (lf 8389369885) (lf 8389369885)) (lf 2105599)) (node (node (lf 120957017759898) (lf 9150485880549023481910) (lf 120957017759898) (lf 120957017759898)) (node (lf 9445588753034933305504) (lf 1157562558757945448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 61579698176040) (lf 127550328700964) (lf 61579698176040) (lf 61579698176040)) (lf 3408249)) (node (node (lf 4094009381) (lf 88521021857818) (lf 4094009381) (lf 4094009381)) (node (lf 52232104534031) (lf 137447141310476) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846332147) (lf 1098976173398458418) (lf 16846332147) (lf 16846332147)) (lf 6715326497336932417564)) (node (node (lf 64324987297813) (lf 141303216979988) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384967) (lf 8781695092272004923406) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445145505848) (lf 9224480033421971603530) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043591150937750011934))) (node (node (node (lf 82209907429036952849072140) (lf 7527172396562072010796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 1157533967831318578) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1044919782925172762) (lf 8523604047) (lf 8523604047)) (lf 3490073)) (node (node (lf 270365) (lf 9150566947541339553850) (lf 270365) (lf 270365)) (node (lf 14362984647) (lf 1098956382188716044) (lf 14362984647) (lf 14362984647)) (node (lf 16846282987) (lf 1107996566926999588) (lf 16846282987) (lf 16846282987)) (lf 3473791)) (node (node (lf 7449468943) (lf 10805084172) (lf 7449468943) (lf 7449468943)) (node (lf 5436465225) (lf 78067741655054) (lf 5436465225) (lf 5436465225)) (node (lf 68177774944308) (lf 8560235103986494619698) (lf 68177774944308) (lf 68177774944308)) (lf 8043555121041219354652)) (node (node (lf 11437512784544570728486) (lf 909815645750247450) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973286937) (lf 115454224138260) (lf 5973286937) (lf 5973286937)) (lf 140204713140459) (lf 9297996769550045495326))) (node (node (node (lf 14362787998) (lf 9298140892434703007788) (lf 14362787998) (lf 14362787998)) (node (lf 8523341879) (lf 141303216980036) (lf 8523341879) (lf 8523341879)) (node (lf 778273) (lf 9002956948562189631514) (lf 778273) (lf 778273)) (lf 3522875)) (node (node (lf 3691372583) (lf 9372062992111659581512) (lf 3691372583) (lf 3691372583)) (node (lf 50033081294923) (lf 91262015537164) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438094895) (lf 8781451911086266007590) (lf 69826438094895) (lf 69826438094895)) (lf 9150296708473952649232)) (node (node (lf 7583703087) (lf 78073982910478) (lf 7583703087) (lf 7583703087)) (node (lf 6040485971) (lf 1071934784022020110) (lf 6040485971) (lf 6040485971)) (node (lf 9298276040563618513076) (lf 1044946171204288580) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8855274910680699322396)) (node (node (lf 8120639543) (lf 141298384551972) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905947) (lf 1044932977064558612) (lf 52232909905947) (lf 52232909905947)) (lf 8389566557) (lf 9150666011339979096094)))) (node (node (node (node (lf 13490135185) (lf 9150548923247225389096) (lf 13490135185) (lf 13490135185)) (node (lf 67624059232283) (lf 134148203511841) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191345281055680184474) (lf 747682203089272858) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 140204578824415)) (node (node (lf 119859250954395) (lf 9298239972726016966702) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564857) (lf 1157560357721391178) (lf 1564857) (lf 1564857)) (node (lf 1990885) (lf 97861098684452) (lf 1990885) (lf 1990885)) (lf 3408225)) (node (node (lf 376876) (lf 8855419057754612645974) (lf 376876) (lf 376876)) (node (lf 44535388872717) (lf 909824986230177804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 8560235097389424853030) (lf 7584211049) (lf 7584211049)) (lf 8855148807692109463576)) (node (node (lf 102266796671155) (lf 1157562552718147598) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400632852) (lf 1098956382189158414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822294) (lf 8781695123058330501190) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9297933719155262193694))) (node (node (node (lf 43433863553039) (lf 8855247897879028072492) (lf 43433863553039) (lf 43433863553039)) (node (lf 855787295844221082) (lf 945847186716147745) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832804045) (lf 8560036932408750424090) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 34636696870927) (lf 9298276005921082507318) (lf 34636696870927) (lf 34636696870927)) (node (lf 5637734469) (lf 1157562559160598638) (lf 5637734469) (lf 5637734469)) (node (lf 136904835899593) (lf 137447141310500) (lf 136904835899593) (lf 136904835899593)) (lf 3506553)) (node (node (lf 1441965) (lf 141303216980001) (lf 1441965) (lf 1441965)) (node (lf 131405666967751) (lf 1107994367903711244) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 7748524321546269409330) (lf 16577880275) (lf 16577880275)) (lf 7600770212876601507868)) (node (node (lf 1098981675520925874) (lf 84671052677146) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804116164807) (lf 84666958954516) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 9224444009022999085138) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6863008537417445982238))) (node (node (node (lf 29139004497941) (lf 8043699245025388494892) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 1157540564901183538) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 7453376403172240179226) (lf 14967070935) (lf 14967070935)) (lf 3490077)) (node (node (lf 1319069) (lf 9298239979323086733370) (lf 1319069) (lf 1319069)) (node (lf 57729796874311) (lf 97859890479116) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389533773) (lf 1098993765584617508) (lf 8389533773) (lf 8389533773)) (lf 5829873768000938803216)) (node (node (lf 131403519221927) (lf 108860308766732) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 693632410356760590) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 9003056040948131495986) (lf 139104664576181) (lf 139104664576181)) (lf 6862972507520915324956)) (node (node (lf 12819292339) (lf 1157540563290570778) (lf 12819292339) (lf 12819292339)) (node (lf 16711885015) (lf 135247849357332) (lf 16711885015) (lf 16711885015)) (lf 138005018534075) (lf 8043699237328807100446))) (node (node (node (lf 1515673) (lf 9372080991117006307372) (lf 1515673) (lf 1515673)) (node (lf 12819325111) (lf 909835987185123398) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 9076843004048964386842) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473729)) (node (node (lf 11678318759) (lf 9298122895628379537484) (lf 11678318759) (lf 11678318759)) (node (lf 6040436811) (lf 111055640756236) (lf 6040436811) (lf 6040436811)) (node (lf 69276682272814) (lf 909818389160558630) (lf 69276682272814) (lf 69276682272814)) (lf 6641602564839673528336)) (node (node (lf 7583703057) (lf 1157522970298957838) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 6567788565847425204238) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040562678857908) (lf 1126015363751493700) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043699236229295472668)) (node (node (lf 3825541145) (lf 141299189956644) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 137447141310484) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609606975676) (lf 6862963506918730334248)))) (node (node (node (node (lf 24740957921293) (lf 9298239969427482083368) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624193450011) (lf 137449758998564) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 909811792090529818) (lf 6241869901) (lf 6241869901)) (lf 9445881521099733975230)) (node (node (lf 33537051025429) (lf 9150548929844295155764) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 1157555960211685458) (lf 1548473) (lf 1548473)) (node (lf 16376463589) (lf 1044932977064558628) (lf 16376463589) (lf 16376463589)) (lf 3514795)) (node (node (lf 3288703013) (lf 9150666044325327929434) (lf 3288703013) (lf 3288703013)) (node (lf 120960239378634) (lf 1107983372787269644) (lf 120960239378634) (lf 120960239378634)) (node (lf 7584161841) (lf 9003083055948826001446) (lf 7584161841) (lf 7584161841)) (lf 6862963498122637312024)) (node (node (lf 133053390700723) (lf 97867339808788) (lf 133053390700723) (lf 133053390700723)) (node (lf 134155184308437) (lf 8781541969884674048014) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050111280234678) (lf 9224471024023693590598) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043564129339985739806))) (node (node (node (lf 113811198828687) (lf 7379535393577343860780) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126003273486450842) (lf 1071947978161569825) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832738461) (lf 9224119719063502241818) (lf 14832738461) (lf 14832738461)) (lf 3358983)) (node (node (lf 10551960982613844549658) (lf 8043699252721969889338) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5302198343) (lf 1157562559697469558) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803241) (lf 1071965570347876388) (lf 136905372803241) (lf 136905372803241)) (lf 3441021)) (node (node (lf 1433647) (lf 88521021014028) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 1107996566926999564) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 9076689894855773044786) (lf 16309182643) (lf 16309182643)) (lf 8855148809891132719132)) (node (node (lf 134153036562613) (lf 801729254693158938) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061571270) (lf 1044919782924828692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827377979483) (lf 7379535385880762466334))) (node (node (node (lf 28589181566997) (lf 9371864818334892130348) (lf 28589181566997) (lf 28589181566997)) (node (lf 16980091061) (lf 1157560356110778418) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 9076689881661633511450) (lf 14967038159) (lf 14967038159)) (lf 3522847)) (node (node (lf 28590255439909) (lf 9150503904843137646664) (lf 28590255439909) (lf 28590255439909)) (node (lf 12101532535098593321030) (lf 747682203089190924) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8322416716) (lf 1099009158747635748) (lf 8322416716) (lf 8322416716)) (lf 7600761199080276983824)) (node (node (lf 855780697969049742) (lf 141301337702412) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 9076491716680959082510) (lf 16174948559) (lf 16174948559)) (node (lf 136905641205973) (lf 9224443991430813040690) (lf 136905641205973) (lf 136905641205973)) (lf 6862999529118679597084)) (node (node (lf 12819292327) (lf 1098966830100152346) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 891803990382395412) (lf 14564368537) (lf 14564368537)) (lf 9372081034554964132026) (lf 9150512888952648220702))) (node (node (node (lf 50029859676187) (lf 8043618181331607306286) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 1157552660871446598) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 9224470999834437779482) (lf 2105567) (lf 2105567)) (lf 3375433)) (node (node (lf 31338833174565) (lf 9298239989218691383372) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593524939) (lf 134148203511820) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735759) (lf 1098969576328691750) (lf 140203907735759) (lf 140203907735759)) (lf 7822194185559232315408)) (node (node (lf 16174686381) (lf 1157533965415399438) (lf 16174686381) (lf 16174686381)) (node (lf 133055538430163) (lf 7748380186566983991310) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440148023) (lf 1099009158747635780) (lf 66528440148023) (lf 66528440148023)) (lf 8855401011470265925660)) (node (node (lf 12416639145) (lf 17247535140) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 1098987168514752532) (lf 121510733439179) (lf 121510733439179)) (lf 69827243729007) (lf 9150368779262130241576))))))
set_option maxRecDepth 524288 in
private def p24755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ee16a82b48e17211c2e0886e8e0f13bc27688748dd31c1c385803d0dd139e60008a349cef00d401b879e91f70fec17a48f191f623e426c885690ab217c31a863111e213a442a84d911e501d6067805903ee01d22aac5550aca126a73ac45b0c4539ce1b084330925148631685209ce318c4103855d0b6d02ce06b80b29cdf14e41c0464788ee191c0604e6d8c560f2423b4e6b819e091c04080a49cd306ac0d78bea9ccf14d42ed4e65931e26242d189929bb714dc6ed4de79bce0c0a731c6a90c931a7c3244e6182ee0d640274e5f8032131a6f1c5311bc539762968e5b893a126a4f4c127141d276e3408de71c9d27061dc806891a714b472083830ad9195e34f86568f0f234c3c3877501061d12469ce5b0fa201fc46949ab92c2276c04e89aa91b714c46e3465f91b6089c1108a628c7b18f432f48db93d2088c4e0480b90ea18cc31788db094a202a72dc08100fa1fb272cc2270231395651e8aab0392296243ac6350c5e0ab415482a5053a04f443a8e55024e250a72ac62f0c6a0a94156813d1ca9395e186894e9cab04b443a4e538a6215b2326c6b30c99394633a82929c9f21dc42f4e4d86861442725c0d100ea014c724c64d0d661912723c14f1485199e36486668ca7194c0534e4583f616b403a86b70c9f1a7c3274a319c8a28c416a8dc19b8228f2518ca3102962a02722ca6f029628b2476c6350c5e0574286482194fe2a441948aa6901f07942cc46bf8c6a18bc35f84a310411afe31a862f101e23b2323c65b0d2918e631c86468cb71b2432d468d8d7e1a32721c1c10b113906319862f0a5a165c71fc3a106d938f6319862f077a165a71bc2c1056d21de31a86310c5e38dc43b89289c770fd41b848218952208271cca73061a2a5a407c4a5101d21de26d88769c6f18d431784d709ba21d2482c6350c66043c263464b8c7a192a42fc68110bd240620989da90bf18bc31a89010c62241426c885e8d4b18e43524681855a0a9409a45778d4e1a022b8c577092e15c2331c63d0cc538d61fd8a8c9c67034403a46bb8d7a1aea357c3970d161aba35fc6b30d7d194631e86509c6329641118aae9c5f2aec1118a5c9c5b14f411a819e9c57125c0cf4e29846a0242713c0c3012538961dc82ce9c4706bc072425184a20924122875284a31d2c12887729c4311dc3078e190d29254606b825704ee0aba295c63506ca14aa4a7c94f12a20aba70fc6350a5519ce33982929c3b145c27a4e1b9c360a4a358c4d509351a7631e86a08c6f18dc358465388ee194c35e8696872b107422183c106d211dc1ca86970d171af4345463b8c761a7423b4e1b8ce2386636486c69c2f336c1fb8cd09c2b27fc4fd82ae9c2714f40cf4e11898616ea4a1c94512860aba50fca1f14420aba4cec25b036d266e4cd899d055d383e1108ce49c1b14f424d4e0b8c2a167a704c6c90cd5381e267849a8c27189c30940a98c5210bc14980a90ce6381635e86529c0718b429082930d4a1a9c33b4e018c5218b4270468f8d921a3a6ffc6c90d05244631a86310c5e2444275890a9bef18c46e788889bcf123c24283229baf14dc6eb4ddf8292046a45cc32505ed21ee31a863311710546002887b02a2133c318862f0a7a17641f280e70c6a0ab414e850b0a1a0c940af833f06860bdc53c48b1877201ba43dc151099e18d4317850b053a054426786310c5e0a9443d815111620cfc19d8de69ba70b545394dcb8a5e15b2458c29d02a2133c318862f090a11fc15288b1082d22d631a8633094e12a445a48b9894e12a448c48b18a7637d2449c4cf112318d4317850a90f708dc2ef41518c6218bc152829d1ba605442ef85d90a7a08da0a8cdd30c6218bc0a884971b96176a0a8c151090a377c1f28dd301ce18cc317848b055a0aa414e8161093614bc29a853d0736297c0f38a5714b62974526814b071221ec449857d112121f61c4836e90f3027404345d787420dc20b3c51d095505466ef848508fe105c6fb852f0a6a175c43e89d7154205440028a7c82a32a8c0e48a9f01ce060c14e82a903ce0ab4458833d02ce261c0a8822110f122c655181c901ce060c14e82a903ce0b2c45885a305ce2a6a458c6350c6618bc45c88b509d222c243ec87d13c22ae46fcc2211bc921f66fc80e703060a7415481e710f937f60a5811690fb0f9443e48b787120ae243ec6330c62062445b836e90f718cc317814b10fa21ec6fdc57b06e137e60e489e50442072455c8de1143937de0c18dd30c6218bc152829d1beb08dc2ed4df38202038a6f8cab9071229ca6efcdd30c6218bc29d840d1bbe176a6f7c00514f137b65598329150922de2a4854b116d37ae18982f49bd302740304de7800200144bf4de5839206326f1c6330c620aa415281b50add37860d5818a9bab0ca417b4dcf8c6a18c46ea8dce9bbf083c6e18a9307ca0bd41868a6e9ba718c4317849909a6372c2ee8dd307ca039c14e82ad02c20bd41868ddf029629ba6efcdd5022d377618682f49bb718cc31783b70b2d3766110818c9baf18cc31783bb0b2d375631a863109b6137444b4dd39526052c6e8c117024e28226e7c83109ae20b26e5c20f1b95373604e802a9b97370c08c8dc9824e28526e3c3b90701371626d84dd1241370e0a5811a9b83052c5534dbf953e052c51d4dbd86aa05d425385209b77123c24582c705d5) (q (ReplayFast.packedGroup 6 0x2be06b80ae815b035c05645298c6a14a2293c6350a4d149631a85248c4718b46de45fb8c6217ea2ddc6330b75188631786228b7318cc2dc45b78c6616da064c0d50191187e31786208c3b18bc30f461b8c5e18722fcc62f0c3517de31885f88aff18c42fb4399820a0a4c33a81a38d6619820a1c5e50bc100ee093818d042208641108189034606ac0d4803b031206840c68221043208441078c391a3e14bc0a1836d0b12161c1b883830bfa16841f28573092a178a0a1ca41147e0e941d1839907ca0f9c7558b8102860a4c338867b09ca19f436285f287330dbc17a8399084a050c338403b841e04fc09384cf0d0a0e841d283a7074615fc01d83e507ce3b5c2fe85850c5619940a186710d4f138c179869d8a2a0c94287467186160c34514866b852611dc34e867a8ccb133c5c1852f0bc21794272830d16f100ee17b803b073115fe016839907ca3aac7648c3082cf32346458c8302ce045c0968aee82cf323c4f589ed13ea071c0e1857f024204ac14986710cf61b2433e86c70cca1a840a9816706da0dc420e83ed0c22160c736832706160bca2bfc1c3038e323c4f589ed0232083c1088221182e19ac5b08143052619c433d86c90cfa1b1c35086c502ce0db41b8841d07da18442c185a31cda17cc18584e482cf27ac4f683a1074a0e9c1d1857f190e0b3c166832505a20bdc0b383e708ed19ae33586a693eb04fc0c6820f02261a144f8c3a1074e321c1678689864a1a0e179831315dd19ae1d083a71d92321a0a3c1470cd6351475e8c9a8cd707243448ed50392332c6638cc91bca083c110800500021a0c5b4866b06e11a263448149027e07246658cc716d2379410781130cd61a162c483710bfa0f9476b466b87420e9c7648cb8828f1a140a38d4f1d7a32720a3c1470cd619fe09381168cd7327c65089f113ea045c08d8121025619fc0e581c5052619c433d86c90cfa19ac350822907ee0dc41b782f5074a0e8c212830b08ed19fe08d820f022e0014000867f07ee1a0a0a3c689028d328e07480e08d13049c34441478292051c0a0813f193e32845b18edb06e20fdc60c8ca30382030c4568e8d00ce0f6422f8343077d328e65084cf13ea27c42c485870b56168c76f852f19453b867468c189dbf17f41f283ed0bc6184410786c702321b240958edd8ce20a4a76dc3a1074e3b2464c4ed581e2045c06e81889d8b0a4c33e867a8d4f3b741b846859d823b143428de5044230843538117025a2be2766c0c300851a9e107814916d63b740a48b6b027e3b6a342c1c91d82379410782211d9a0014000867f07ca1a0c5b78eab18491a0e1f284cf1daa16242c385fd0b46178c2978c271d562dc233fc12d06e20dbc17a82f7074a0e8c1858311061a136c19a86850d061a9c364869b0cfe0b7425589411cd93b366f28221041e07247608117027e05247668b6f184a3b6c76ec3e51d553b6e17b8ed9864a3a32766c117029204fc2678ecd07ca3b5c2fe8589074e3b5276bc4cf0bbe179427085150a193b561f283a106d23b4c5b382cd05a20adc5b24ed39d923b467558c1c9d9f3a3460e4ecd82920dc417a82f7074a0e9c1d1834d061a0c9419a86830d9219fc09f80eb05ba12bc765c5150a1d3b167608ec519b93b261a182ce9d8b3b046f2822118463b1408b8ec7825a2bea762c13f02922db40028cbd1d870d0c7464ec1824e3afe08b868981d603821ccc2f506e20bdc1cc834d074a0e9c19a8dff0d110e6617a837106de0c4418683a307313af60808e89824e038214cc18d1d120dc20b4c3f505ed058e0b1829902d13aee36486649cbf397c2624eb9800625da757c6330c5e16640e08eae91df07044774eb78006260a75ac3f705ed3ace1f282f69d63002c0204eaf831a3ab674283709ccf18c43178e669d4718cc3178ea29d57030c04c4ea98c6218bc20985350bb13a9e0d580de9d4b0ab415481109d4714e4400c1dd0b311afe40086be9d43123c24582ea901b003c03348019002203274fc40f06093a6e318862f081a1762400c58110013a5e20981509c8f16040c64885902e2aca3fdc6330ff521ee20985d88fff2a2443d8abe8ffb3a6c74b8a808ff71ff444287ff09461fea40ac1491c8d2036319881510193a7609381189d370cc41998a789d33000c53f487b874e2a9240bca81074e2a7a40ac633102a21ec40b4e9786562a4a71ac0090081239e0d480e4901b205447384a5101924964928e3513ad24961fc83f513a12076319862f10ea2494252881c9d2b18d43188875124217044664e9387ca0dc2743c5e70b95247e2ff85cc921f135c42f490987f60bda477c20f031923a61fc8370903318d431988e9123e12a440c47fd8c6a18cc3fe48e590061672446c90f111a13ac48448b5824a046240ac635102922be09f811a910f0c9409f8510904b18d431986311d0d205640a887b11c91afe319862f10ea1afc41284a711dd221625284a7110d1ff644a87fd09522212456c0c300dd2016275811a900707040c648018c6a18cc40088b5115a129445748018c6a18cc401880509462002748c5bf05ed2096319862f0d7e2092747c5ff09ed3a360618048902f128c40b4e8b841e046a744c5810b993a1e493881f095223aa742c5c513b53a0e113811a938b0c344e24829905a13a44144e818292045a73fc1130b82223a73ecdef1469) (ReplayFast.packedGroup 6 0x16f40a384cf0a7a3c3475e82d90d3e126c24f8add0a7a38b44fa82350382159c2c485fd0bb50b661d083a715ea14f426782cf09360c9424f82f705e60f941fb830d183627d411a85670bc107a627382ed06ce15e42de8147099e3a0416c869f03d23c3e0028c5a9d03139c17683670af216f40a38e81059e0b2c1d082d10d3e1b246578c4f024e1af44fa4e81864a0d0c179830d172732bc7408b929e1b04b4189814382863c261f282f49d03049c7404ee5824e03920a1c11909ca083c0a14ec7861a2bfe179832514330b2c50bc2d10d91284e0ec819a8aa3168c2a84a1181b203540344619864e18624dbc12d1de126ce061804092530c3445b46a7861a1a161fb82f4864f08b419346198a5e133c2f185e10c3217d415742d9874e359c16c8f0887db06b40c4432784660aba16cc3131665086610c82d91e0e1a147838327197e046408b820f027e0e9c07d81c107d90c9e78383270d0b04b457e43279e0e046408b820f027e099407d80f7038203f419383ed8b12161c2fe85a10b46337c29783ed092a1a140ec8ca08d0b0db40c48383034215ca1f6c52f0bc632c41a0c3e51bb90c9e5088a1307420e8c1d282cd059e0b4419281d9096212bc17b8ca10b56147c28e83e7042219aa16ccf0719b908667638f07099e0d0410c8327024204ac237813f02ba046c34281c104c603e407e86a70b5616a407c80fd025604841b8862b07da0f9c494830d136612bc16a82d9140219aa4d9c4a3056924a665489f916ca19ac19582d705891a9e2c184ad0bfa145426d869b9446142a342c20f0b12161c13485a306e20fb434d446f81f603dc0e085890bfa144c286832f86be24a2193c3410d09086676383410d3e3c1c26786a7024204ac50c813f02ba046c107821916ae26cc4db846f0b4616a42d58c270a5e306c18682f305ea0cbc19383e507ce178c33585fd04c61622237c587038203e407e84b1095a0b4426d8a2305950866095812d02421a7c2de821908de07047168af088df16242c3862704d216ac1148e090cda3b74365846f0c210866107812b025a04841b6821906e20fb41f38a1707122bca50bc37107ca133c34d81c1038603e407e8a170bc614bc57f4a178bfa14242c182cb0c5616a416884af0a3a136c33582b513f11a6e2de85890b0e1a6c31386110b5614bc3698a171d89286607d80f7038216242fe85130a1a0cdc494c1811c3d1a9e08c8117041e04fc77243419e0e0e9c1a086a7122b04b457a4877861a0e2c15c46a7899e045c09f8ca9061a1a9a1a0c3a507460e8478384cf059a0b3c1688325066e0d0417b82f307ce0da4186830b1e1a047426d84dd095612bc2d1857b01fa21dc07b85090a06245449483db0872155450c84929e1b046408b8e01041e04fc13280fb01ee36f40e080fd0bfa161425785ab0a3e3c340ec8c969e1b08444fc866a9dcb36f407d8e438bfa390a763cf071dca32f41d38ec70d0b046408b820f027e1a140e080fa9dcb3c1c7638119022e083c09f8dbd01f617f40e0858907423b92785c30d1e130ae41b482f481bf07040c280f501fa037a783c1271d153c1607e80e09e071a7c780c2f70742384277fc0e5041e1a8277ec15d01ed3bee16882b49df30d0c165469d822e0bcc271813f0d393bde0d481889deb0704779c0fb1de304fc08b4eef83823bb608d813f01f53bae1688ee9864a0b2a765c11709c604fc7654ee787160db2772ca4106260c345944ee38356062276fc1d901f53b6e29e81d9033d3b5618682f29d5307647164e8b81c2045c07e8e75827e03da736c63b0da139ae16882ca83d314f40f44e618bca145426f4e459d1a3aac09f8e8a9c230c941674cef861a0ae24f8c12d062613920b3c5a30a9a135c255403b80760d9c2de8c8f02ce27c460b83f70d3e0bdc1d083a7064a0b3c64349f18a7a133c11a8e2d038227c434d4a41859e288e19282f293eb14f411a819c933b0c4c17946c9861a0ad20f4c2351c5a070434d403b807616f4093899d0382045c08c8e0104d61b2434f89f51376039413581e9148126ee5118e2d1375290612182291c123b7408180e093eb33b47168c368d93083c1d383a3074a29041d086c8933b049c01d8117023204fc107899d0d0a27d46774dbd899e3b5c6a7c51318730f9445c499d824e046410783a7133a290667389f58a7a1aca4cec3a507460e8409381170232099470086c981ca083c2de81a104861b24488c53d03391b2651182cf064a0bdc17983f707ce0c2c114866f08ed1af60d080e48d670394350c1a103391a7e1fb83708d3716241b885fd07ca178a01dc03b024e04640c280e48077049c2de803b022d1a663158e448153033c0544075879601d233ec6331c2116c631585b08b5f18ac2d740a7819e029a052c0cf0149183e313860e8c23189c308460d8c4e1832026c0d3009916b631585ac80a7034c029404f81a6013a039c0d100e517ce31485f28cdf19f433746598cfa196232ec69f0cb9190635986408d231acc348466d8d7a19b2003c6c9000d11de35084768d2f1a6c23b46958d3211da33cc69708ed19de34a8476852719e4149463f8cee0a4a003c63f000d19063208006817f033405f40bd819a02f2028c0d300a1030606680c08d8f134c754467b8c5e39d233ac0d31cc119c62118e6a8ccb080c4ce46618e0e2442058c0d70161))) (q (ReplayFast.packedGroup 6 0x33f451484cf0232045c0a1820f027e099418583a302423b5c2f083a10bfa17942c1858909c207bc0e0816f033e380c1088ce48747049c08c820f0a76104461782198d66383a0f4ccf9000a35920b3c16703d20e8c10c40ff824e0c4c015802913e2038417984e3019e094c1a8810101fe380a1d1c53b099e3c3475e8b28872b2b841108b1286f304fc76b85fd02420e84077858883d307a410c43118802102424941e982ce14ec2678f0d1609059e01d8d731d7a33e20a3c3790076051c0b38ec119f9059e1dc8127022e0b9c16583430621051e10c837902ce0e5416583d5099e22440938119022e083c09f850f0a26145429583650bfa185c1558493028e14ec20081e90bc1051e01d82ed0b7a15e42c481c11c26051c67c439586860ee40938395022d0de616682e7059e0c9417b83e5074604841bc43a3864a0bdc1f28127022e04841a1839580760c420b3c3a114ca059a188ccf902922e420b3c3a102ce290210cccfd1d7a35e20b3c3a1059e0b3419282f707ca0b4418581271c020e8401d82191c460c440908db1153a059a188c54305a2133c1a183110a76127c24d4311824e388c185811700760c440a48ebd17510c4668b8a3702cf0e540b34219864a0bdc1f281270232083c08b803b04320c441c083798076346475e8db0862314ec2978db284330c9417b83e5099e0d0c1888149172e14bc2f0821917210c4667f852f0bc233e410cc55506f1048629d838080770c4401d83a31daa0ca41928ee7024228645e5403b86220e8c34f8121007608641b683890c3230945c68c268c3328fc18882f507ca00ec10c83a31daa0c940908aff06da0e245958e451406000c5b78b7112da25c430c4a039406281c65f8cc10c33071430c4b8d899e04aa188c12100760e8c51f831115e52cae08681d301f128fe09083a5861a0c4c57943a382420e841d383a3074a29046548ed51bfe0c94198813f16ce0bd474683f718390e961d183a7024200ec10c83a5197e133c65482b919520e240958cc0874b3b2c1d1c3a507460e9c1d08121061a27f44fc8ca9059a28fc16e82e7195d28fe01d8121074e0c3465483a1059a0b9c10c494186520bca188c12d06210ace08b8119027e083c07d81c10b1217f427784eb05660bda336c0fd0395177e0ae84af821e03da188c2f5022e046427283e5027e083c2f280fb1c861772159c3e50bba07a62f284e08397145c25741c582ae042608480f6825714bc72d41219e0e00ee336803b062216f40f482b3029628fc34f82f505e6045c08d83e5024204b4095820f0bbe18b427485890392072c0e282291c12250476e4a3f87422904740466d807607a418882b30cda0c344fc89fd07420e9c1d183a519520b745328cae856732c476a8325000a32fc1598ee717a50ace18682f507420da416482d105650c4601d8127022e0464107831105ea13941f285e50bba17f45c6803b06220bcc0938325022e052c0f483a1074e3c2c1678d688623049c01d8117029607a4189830d165500ee0f4803b191e32141868310807707a4093803b022e0b641aac30d06262c1201dc127007628fc67e84a1061a3a7408b826501ca038415a84e3048607c40b583551c053b2e1d08a409d03052c17983291bff0bcc17a811b06620f941fb820f1da22d9a4ddc51709e60bd408d84df0bfa0f9410785e50bb9177e26f84f30bca17f42eec5df09321772336c14b022e136c4dd84f48b57001465f442b829e045a16ec517085616ac090812b05b90c4617982f5064a0cc41f283f71d022d8216ec31105b916ae0a6860b09e510ae28b8119022e13842718265028a10ac12482dd861619ac34b85ab0aee0b7425544b386520b1216cc2f309da138a0a1c127028507a60f482d91bfe12cc336869f0236083c0008ecb000a32a45b3830d1e123b42765ce2d1d870b9c1654dff896619b41d383a10236083c0008ecb19522d9c18682f507ca0fdc7684ca38cba0a4a259c0050cda328c0968ec3029204fc34f84b319522d9c60e8ed91da912ce2678e2d0596143c6ff84b31c193b0e0a483a1074e3b2c57a4ca3800a19b42678ca3022e04fc0a48ec319522d9c76a869f064a3b3a761c149027e133c34f869d061a2d947618c1a99470e841d183a519460004765c2cf1c5b0c941a18ed516c937fe28985fd0b1207247708b629b7b00045b34ca3940228142738119022e1a74107814906220c2c5b386771bfe0cd417b83e507ee3b4a336c1270232045c107866d027e36f42fe8b8d99461622336c4cf024e1a741858311022e052408c820f1c02139c1d083a707460e94785866d14cb0b9c166466d971a299433b8dff066a0bdc1f283f71d56312216cc2d90cda38b46438c85061a3b54001832516c20bd434f83e51d03391460b4e2d899e049c34f8119041e38b41f3ced505ee33d461783e500060f9a716c3251d9626ee17783708cdb0b64336868993761a2416549bb85a21b24642466d824e1a7c08c81171c02083c09f8dbd0bfa16242c181ef038209942de80e501c2090c0c2816b045226ec33646a38992131410583d70b6d19b633686728d07188c2f986bb0d450f9e7558b7885b30e9c1d183a505b23c2c67a42d987420b3c1928683024e0bdc1798f0b0232045c70080e501c20f9c1858a29048609940b581f10cd507a6273803b03d2139c17683670af2) (q (ReplayFast.packedGroup 6 0x2fa046c24f103a21d42df86350c7a022c04687e704ea02fa31ec24f0bce207443a85bf0b8216f431a86330c623a5471c857b11960ddc40d856d118e0ac4538418f8d6e1b4443a85bd090a11fc2bc85ad051607bc0fa861309ce063c20a85370d61063e31a82a9054a3a5445988a1031e06d2127c81d10ea16f431a86330c621894242847f124e0f344ac841512423a14223892511ae01ec26f84e106a6107c1278789011618f43f8424f819e093c01286528c7b033413a80bf0c7a11da4acc81d05a2137c1bc84a112c20c4c4ac481d903a128c26c84d70c66123c24282ad054a04d418e885a903b207425186330c62123c2428f2309b63c9e18e89029e4b18d431782f305ea0c9474288af0a213c8e28b84e5061a29bc767cecf110f18d43178117110e0bda40ec4a3094e18cc318848f090a0c74791890309b62072791c63309b2135c340885a9e43088c08d4f1f9d661762411c2d10c6618c441284a70946208a40ec0e11411206e242847f06e61052405c5a315292026404880b1d0a2072404c6350c6618c440d8e850b7e235c46c84a51011206e3188e951246129440d85c1100d248e3198631124617044674f1d855a0a7407c81609e370cfc00189869e332a9c16a8a809ccf18d431782ad053a05840af833f0a151b1e152829d1cce1b1c11b4f178b46160a74dc53b1d353c5624282a5081e02cc0494f13891612141cf837c9e2318d4317833b0a1500360068042931f263c0018a829e1b0c1c15a4f0b81ee291251dc0fd020203dc51d4f0387120daa770c30f05e53b5e35d86789da71a9432a4ed187060ada44acd7914a5223644a86350c6618bc446489789d2225a767ce8502313b2e2d185849493292455f81c914c5278652e822113c13a2e1de82ce9d030ef4166401980320b2a722c2e70989390e55185ff154938b655785ff1555386e1118de49c230ef42ce4e0f80ca011a4bfc331065225fa4bac14f029625d2414c6350c5e20a2704c005146938060928e8a9bff0f9410785dc9137168c54248958e0e18d4319862f112a13a444d4961952229e416a8a6890672a2453a82d5155d20a66d988291065256615682a9054a0a744b0895905aa253a6d9c7070c6a18bc43084eb10c936c609280e09af3088c0c647fb93de283c50a814b0ff535ce2848620840308042dc429181a61a5c34a86390c9a01441488e329acb10c420d4d19987200fc1804d1782fa149a0b1c16302ca05e407c4c39850a03225d4c51709c525ee4bc897b09252e5e29d841106fd13c62fe84f0965304fc08989fe953b11941a24a4185a20b3251fc5f30d7619ca51bc517095615ec2784a298662053c16ec2dd022d286640180f8940704b408c49ff900603ea4fec1e91da9257e4af895d055d27ee2d184b093f314bc2b485e092e3072407846b3825a045a341c38917c916a60d0818882ff05fc29344ef80ce0f641df43e7846a3aaa1d2c32b05e50d0670d8610865b0e84164430b87ee3c0a10cc3a1059d0846096802881ff0db416883a1059900ee07f8211007614ec10c830b05e60bd419483e5068232a2185c21907490b7617984db09e9084616e803b01fe0844277811685bb0c2c09f80fb038203fc19680ff061604fc07b80fd0076086418689fd13f627fc4fc83e7061a0aec28b81cb095a0b441e682cb05ba0c9430484f089df136c0f484f4865b0bcc19284ef059e0e842c4430b80760c2c17a83e514310c2e07f803b04320c3464289fb13fe052c08b84db09ea0c94196830b07cf0b84657430b861a27e44fe82bb061500ee10c80ff00760f9c65d84b5865211be76a8cac87cf086401d82b286170b2c16e82d10b5212aa159cec71959086607f846f1e0e0acc29d8127022e0b64186814b0232083c67a832904320f9a159c127022e0b64186831302962c1415983a106160b3a237c0ff024e045c16c830d029600ec7458cf881ff1acc07f86830a761024658434186fe0b8e1c18cee85c30ee471282cd06ba0b8a07fc2e101fe1a0c29d86b30c2e0d0425a83e508de0dfa25ac53b099e126c17a82f7061a0c94654800316ca057407b84b50a1d0d061a0846f870633bc57943418a76133c1bf837d07ca0e8417a846f061a0574654831180062d92170c6830d6625c41708341070633bc18843418a760dfc1a08a0292e303fc341853b099e126c24f8a290aca25c42f08121041e0e8408d813f08dd28a629d83b906f90c4617089fb13fe0ee4171c2cd02420b8c1884a1987720482501c9fb13fe14ec1bf837d075a0c424b8c3e506e6384417b4337840216da170c33705c20b2a359cf0701fd1a0e07f803b1e0e335430b8af88a570b5436443958382062207fc68301fe050e18682f507ca14ec1ca40ff8a56050c07f869d800a32a2344c20f1bc91a0e295814301fe00ec30cc0051975185e267812d06261a72295c0ff0076322c29d8c8508130c341d1c2f507ca0e561bf83830571051e0018b6082873b1c0a180ff028d0c2e61c8120828f051c1858cb086f30ee4166430b9c4a0004716421185e607a61928e24828f00ec65641438d1203fe2de812701fe0c3417a84e509c60ad415c80e501c21074126854b0d0503fe01d814703d2050c07f80051ad103fe0938119022e09940a080ff041e14ec1bc84110d660e520b3c0571c65050e01d814702ce07a429d84a1024e) (ReplayFast.packedGroup 6 0x1fee24b84950d8e1fde319862f10011c7e24b84950c6218bc43d4699829e046a2b5c40f06050f0e24a83c3091e1214191830087870f0c24a87fb0ad60dcc6f3456b854a0a7424a8e9b0472125c31a8631055a0dfc20782f90cbe04d43bf88491082135c42643c3892e0e04207847f053a221c1e1833d059a032400880688787125c1be856b093a150c1c0862f0c66165c17c840f092a3a6c31a82ad05520a9414e8ea1047a04d40ce865f078604440f3877f1076212441f87f7094e39521e1cea1054a0ab409a84850162125431a847f0786346403780f30efe1fdc3a58849107e129c4d543c3854a0ab409a863301ee003c3bf8e4f106a1d2c422871f109620fc0678057078615ec34c4887892e3c4a3fdc88d03420ee424a8e9b092e18d4317848f09160a9414e8887093a15ac175837f081e08f471581d91cce3a9428687fb0efe0392446c4951d36125c152829d033a066c11e80651e29221e15482a5037d213e1948707106719fc503481d85da03a42508543093d093e2f8866a81d3093c074848f090a0c7424584a105d62074419883d8c6218bc31e83e50232083c74285dd0bd920ce31a86311065207615682a5103a04d4427483389b61374475481d8c6a18c446e84d911c1206e1d3836c90130ca4503466d89b63a52127c0e914f219b454b824f064a202440d8a930c6a18bc2888005146a000c0ae8982903703a431986310a2e072c43a84ab01fa15f42d18005152a28d42b780f9034206240ec8a52901318d431784990a162a4c28b84ab10ea168c2ff8a950a5e2a62336c24f064a29e407486350c5e121423f82a5053a206c24c85350a7214dc2858a9904721054549866d1011206e319862f0b3200140f28a34849f03a42508635091e122c23f824f068a2a4c28b82eb11c51ac609f814b103513565498a9909aa17fc2f3849b152e14b454a424f94f23adc1278a99000a28d40ae80fb0382076444a424f899e23b470440e98c6a18bc247847f011603a412784cf0a1a142c09f8325068e23b43c48e7c849f022c046848f08fe0d1412780e909422584446813f0c6a18cc3188517124e26ec26e8116849f022c2508f1914dd03a6358808b85a2022c074824e90170b341d083bd0b0e2afa074c2d101d218d431784cf0a1a0b341d08891064a04fc40587890e422a32074c0e9103a0b4416583251daa29ba074c08d05a203a2416c12710e103a628b8ee901d23874256813f01fa03dc0a5870314892076168808d15263ba428b8e1d095a04fc0a580fd103703dc51a480b8a76381c04682d1101603a401d8a9281d3145c77482cd1c3a12b41d0813f01fa161c07b80e9007628d2405c53b1c0e376c40585171565202e29d8ddb011a0b44256849b01fa133c5598ee91c3a04fc0a58f0a8ff320544c547898c6218bc08d8dff05ed1c86318862f023637fc1b840d38c6a18bc26780d30a151c0e29a8e3c849f2a6416583250bda0bca046c4a3011a128415682a9022212a431a82a5026a1dfc3fc40d38c6a18bc156829d0686133c0af850c81a30ab415482a5053a049c50f408d849e128c04680d101ee0a94156813510ea111c1e686350c621894242800b01661dfc3818873105a1c843a880d306ae05b4210827303f6094c33540d1894612a415282ad026a093c43a808d088e0f3404586350c621894247848506421dfc43987f90e42216421080f301a20d4c31d883d0da209bc2be860e849f093c00780f88eff049c0968944849f0b4412780630599093e358862f0c6202341f2824f0a6a176426786330b32177410784a103ca28c408d46b18942022c419424f81161284419808d07ca128c43a86310c5e1774107824f0a5e14f41ba8dd30b4615f4329c18d14b90dd644d8a82849f18c404683e50c5e1764267824f094200ec4b042d7891e1214190424f891e11fc1a284a310ea023422383cd011618d4318862512722a5c5428ab31bda0b5c485842109ea18ec13986d10c1d0236251808b055a0aa4152829d011a137c27085ed025a395c25082d10c6a18c4490896114d20ac448982cd07420dcc1278a8c811b0dd426e863d011a29a231ec30d022e0bdc443870714dd17b654c830d14e90dd617a848f090a0c740458a9909460b4425086350c6618c447c896114d20b341d0824f151a14ec6ed83730ada202c54b424f8c6618c41b58f030706372c54a408b8c6a18cc318848f090a11fc2de881d10ea093c2df85e7011617b418e88f9082a0dd417a8e5315290dd631a848f090a0c7423f88f9082a21d4319862f07060dd440d859711ea15ec15c8a728bdb18d4319848f090a0c8447e408b849e207431a863309ba022c34088708117093c40e88750b7e16f4242847f054a0a74045807b083608f474a418f8bfe2ac2045c81d049e21d4045844f031e21d47488a68831f0c34046c31b12b5022e127818f0bda0f341a985eb0c4a19e40458e05011917b6498830d1265063e4e289d0811b12142de847f05a2207443a824f0b7e17ac2f6808d082a179c25086330c62063c1868961152a14c42b6881b0599063e242847f082a21d431a86330c6218bc5348a71062614c42b680a71036165c3bf857b1c71023631a8781014e0c6c1898a688117093c2f583cd0c4a0d4c33b865b0c76179c40e88750b7e16f431a848508fe063c04684151d2a022c71c87e70c06)))) (q (q (ReplayFast.packedGroup 6 0x18d4319812f1522133477d8a68825f12ec25489db05b613ac28b851b02061c1c1e184970c6618c43178625091e11fc16f860b11e62224409890306920b1c01f81f90b2e23dc3ed857b078a112c0668275143a16bc35686b91c323b14307812f0ff50b7e25483c30c6618c424784851e4e18d431984cd09520f0c318848f090a0b7c18e88e085bf12ec16d8517126a276c28c81030e0e0aec31283cd05be15dc40a8aaf05e218141f4869685b712a4081870705760f0c24b86350c6618c431789271216207c0fc849f0af2165c16384cd11d620941e68a910b5e1ad42bb82db0c1623fa16dc353061a0b6a24fc48f078618c431a84a90206242c319892713b61c1c242849f093a0c7447f8e390af6246c3588dbb061a2094536449f8c6a18c430588ff0c6218cc31a892713b60f0c24f8e39099a15ec163891a8c170f0c16b44a98e0e18d431984a90c16127a254c4a90206204426b82f2895312a44088103101112a643a849d1022123c1e18485063a040c38384bb0c6a18cc40c8e2d09520f0c2ff85bf1c720bc240cc875093a123c1e18485063a18d423f8ddb082a20645368aaf061a16fc47c4819890a0f0c23f8ddb082a125c31786330b2e21d4247831d0c6a20642df84a994ea17b425448198c6a241c163881890232044358c49d09760f0c54881030d623872408c3c3141229a431a8633102120263178631092e125478f410389760f0c31a8631091e121418e810310be202427488fe8207040c419c2ad05520a9414e882f861a0c4c4a748098976123c1e18485063a20bc1928707055a0aa4152829d05960b4440482b51c29202624783c3090a0c7431a82ad054a04d409388588c170b9c26643198c6e1a52081c4bb064a1c1c1e186350c6224cc504880913b613a4227881f05960b44534810305ce2a4218ac3c31da229a2081c6350c62123c1e18485063a23fc18a83190c66249c0fc84a10206127c76885430c6218cc31a892713b6189448985710792068431d84770d6e16b430580e5025e3b12404c4bb0786123c242831d101220be274890e90130f0c5048a690c6a18cc4048811952a127c26682d1056a1374072854b056d20261e18a69091e121418e83250c6a18cc24e8a9110121374254c81111fa12a415a4809878629a450487070c6618c407281a10ae20e0c73582b68e0f0f0c25d8497092a18c4317882f0bb6083c41987071012049c08a480990122822419c2a5055a04d41e1848f08fe0d1431a8631090a20cc431890b09b60c744794833854a0ab409a83c3091e11fc1a284bb090a20ec15282ad026a0f0c247847f068a12ec31a848510c2135c419482f854a0ab409a83c3091e11fc1a284bb0c6218bc14e882f14122a6409388291e3a0584425886310ca07642e082391085212e1e1882f1412049c54c82a5055a04d425d8635091e122c41f85e7152a1274175882112c2145c429483f8c6a18c441f482f8976213c417483f93b613a4439482f854a0ab409a83c3091e11fc1a284bb090a20bc6d9866110771374419c31d10a920be16e84ba90470e2415b41e983d20bda40ac62f0c62125c24a85d907ca13a417844f5841e3a7225dc3c3152629bc186848f090a0c7425d8aa70c6a18cc3188a15093e33bc15a8383104615c40d080e501c6136425488fc897729bc31a8633099a0b441e186c915250f0e34083c28963129c07043c389ea12541e18f11107612c45378ee7135d12c627a849507863c446e4849507863c4427a83a1092e18bc3198597156612c42bd89da896312541e18f11055a0a741d084f50c660b3c19e816513160b34168882f102a03dc07e84bb09622a9a1e1c4f5092a18d431783c31502143409f8832878720ec27a8497092a18d4319862f107e14341e185971d461b1c1d08a5b1d5e2ada1e1c4f5092a18d4317883f0a1a0f0c425883b091611fc1df88851b92219c26b8851093a29bc45b8ab090a318cc434863510ce2a9c75084a310a120fe41d8497092a399c4228ef1107e0e9c41a483f90963bc426c863508fe122c1e18497092a399c42283bf09ba23d443a86310c5e20fc285833f05f2176448b80030b7e265a425c4f50786125431a862f0efe21ac425850c90d718c4152829d10d63a8c3638a5b04722adc111884c90d718c4245847f077e2214435484b8efe3bc2422c6330c5e203a41fc4f51b9120ee1e1849509ea2a7c7888a7d0c5e18d478d850a89eb1dfc27a4835824e287238fc9db0c6a18c444b888e89eb276c1e18835092a1c7c54d851709c60c1c5068301064a13d4070813f14751c7e1e1871f106a0ab415482a5053a12745358aa10bce139418d895e906b20d441d871f107e16fc272483f892e18bc31985d70b2d20ee24b862f0c6620d42cb83a1092a0c1c7498302906b1c7c41a89db0bfe29cc18d8964906b1fec400c5ff13b51ffe0d083830ae11fee5d48aab09ca12742f38ab88e3f18bc3188497092a1c7c2ec83c306060c1c06887fb093a2ea455747fb94ea2a9445b8aba8e3f1c7c3fd83c3092e1254318862f090a11fc20c85db1d2e083c08d8119027e049c76f89ee8ff70f0c24b84950c6218bc242847f054a0a7438f8df508311c7e3fd83e507861c7c5528abf06e20dbc1d087ff059a0b3c168832514ea28dc1c48aaf093a2aea3fdc3e50786125c319862f0b2e0e843fd83711549) (q (ReplayFast.packedGroup 6 0x18cc3178e870446197c52f85970b320e840b7851709d613a452c81030c6a18cc26282d1098e03f404682a5044607041d08631055a03c41628a27149e03cc16381351cfe20a20b7c08d01163a542078a571e0629320a8c08d020618cc318862f02a2165c0b7856f0342200452f82d78446062a0f4c2fb0935054608186330c6205440b7856f034202340f482231002297a0f4c08d123e062c52f416f811a2ae4717891e82a318cc317859903820544717865282a318cc3178599054a0a7411c84e7020618c4242847f055a15b41c1884502c2375c032815102de106432f887e82df121415280b3012105466eb84e71c8236fa074c08b09a23722069c08b05f60bf40f440d181161344788408d81a22abc53a808d15120b5415a831b12cd034631986350206131c07e8a2101a20382046c08d078a2aba046c08d0932034c07481511576168c3fb8abe82a3040c31986310ade288406886bc81d3034c045808d09a22adc28b88750932040c319863114c603a455f85a30afa2aec2d4856e81a7022c04684d1156e145c06940e9811a126471e408d855a0aa4152829d01d2298c0468ddb154a05bc55d815114c606240e083c282a306ac50f408d81d2298c0458f11156e145c43a8abf011a05442bd857d06a60b5c55243538206378a16bc6330c620db43ff818882a303a40458f11156e145c156829d09560b44165880b067a0704524816501f5023655f82a5053a03a411c808b1e222adc28b81030c6a18cc55d85a311aa126c32f85411d3e0c9404640e981163c4455b85170206126c299853915762afc2d180d389560b441658ee9011b0cf470e814f132d022e2478485063a034c0a885ed01a60544045808d01d1022e069808b02a2034c16880e9856a29d2046c0d302a2040c31a863305a202342628aae81a70b5c15682a5027a1e2426a812d01d2276c069863506a600ec5598a23112503a638180e889ab1e244ed80d30c6a1dfc1a9803b12c613544b247899066034a3bbc38d06dd1d3622982751c411c1e13a86108117054407481030c6a18cc26288df01162aba358c7770fae01f445f469b8822024a336c8410e9a01f43c843cd879a1d3231ec7290f2602043c745cb89ae1d422bbc0a70cea18e432a45118a2e2a7a1e2c1030c6a18cc72241e98c6a18c40f4885710de135c43641e9823a18d43188dc5078905be08186330c62234a0a8c15101a618d4318848f090a0ab4152831d106604e442f85bf10ba23fc17984e91e4a37220a8c0d30b7a03a4242847f02a207a420a415181a60bd406981510c7a083c3364151823213742e540e981d21a6c07380d30c6a18bc247847f055a0a741a3815f0a2215da074c2a5055a04d408180e901a618d42478485005a1ac40a88707063a20cc3bf88270df6217c42c816f09d60d642908e6300a1054635882a5055a04d408180e90c6a18bc4f48151064a144441041518d36040c0748151155e039c06987891d9e37023c4cdcf05e51ac60a8869b01ce040c07480d3055a0a740b086b1020618d431984c7000a03f47448a068d6327a47678aae82a3034c31a862f02a2224c267850d027e0c943c441518d621a6c0a880e7091e11fc156829d068a05847464707820618d43198e5e8d631a6c069848f08fe0d1c44985778d62039c156829d02be18d431885710aed1ac6069897f0ffa262a34dc69b0d62040c07480d3064a0bcc069830d14d91ac608180e90d3628f4358810301d2034c76a8a6c8d63040c0748a7f01a618d43178821065614440ae89888d37182c06981030c6a18cc26282d10d9228b2305c103120915de44782f309ae222a2b8c9750ff1146e26384a981fa3a22069c0d3095203dc07e8e891411135608184bb8a6a381a24fc1271de5034e25d82ad053a058473e849f097604fc1a180d3059e2a641d08e2502363ab454644bb946a37bc24f84bb146a13540a58a9289ab18d43178e4c897728d46f784bb1526146c38f849f146a040c2b88a910a2e21d426a8e8d02a115c6761851b89762a4c08186350c66123c23f83450a3239145484519864a387225dc49f146a18d43178511068637ba1e1c6330c5e3842097c8d100fa1e12081c3c3025e040c31784950c6a1434254c13f1ba1127e73c898287d322bc28643cd80fe1e421e2c6350c6223c2097c8330c5e125431a869b020704bc009810283f30764033412f878607e40978a0883f30f0c247848503f2127418e83c5054a0ab409a86330c622ac450a8a6f061a049c42e83cd10b50f161f4830d054a0ab409a848f0786121418e877f07890fa615282ad026a123c1e18485063a0aa414e8e15024e0f1415482a5055a0a7470a8127078620f21e6c54505710f1642f863506a7216416fc4e905e507e616f8a1503f229ba16fc3530a2e0b7a1a9ca0f03f229b216fc2ad0552123c1e18485063a1a04152829d105e0b7a0fcc1f90c6618c417185710342040c18ac0fd01c50b7e31a877f10b10b6e31986311206136442d41f9825e286c507881d05960c9415682a9054a0a741798313128504be0938f0502070f0c31a86330976040c4ed82db0a2e13ac09784cd05ba2a42097c2db0976276c275810305ba0b4416d812f09b612ec254851702061c1c1e184970c6618c45048a91093a29a454a8315056e03941c48549151a2434163837c825f12ec16d85170786) (ReplayFast.packedGroup 6 0x2fe03182ae811b08fc14a8240811706f414f81ba80c718cc31a810300c602fc29780d31436049c04580df1551022e03180bf0a5e04540698ab10116134c5d4830706060344046808b00c6134c36380bf0a5e04540698ab10a2e21d452e8ab907ca104c1b889e11c8d034e08a86350c660ab415281350282034c2d1811d142a145c3bf8870823b04740a080d30b460aa40468063017e14bc15281b7055a04d43198127035620e208ec14101a6168c15282ad026a045404686350c66296c4fb85171059034e04681030c6a18cc06989f70a36296206fcf05098d034e0458063020618d431986310c5e037c26380fd01a604740c6820f0442177420989b8823b18cc31a8103098e03f40698141039224144f740df8116018c269808d0d8e0454507811d13d2378406981c11caa03f478e80de82830aa40468063017e14bc15281b7055a04d404584d30d8e045408186350c662acc52f8835143a3a9c0d580fd106e131c28b8aaa823b022c031808d0c6218bc52c818d041e088448085dc822b018c449808b067e023408e811512ed0476046808b00c6134c78881150006293a08ac08b00c618c431784d30c6a143409f808d01a21b1c08d820f0bba104c78882210e4227941d389cc81a3018c04584d31d36023431a86310c5e295c068850d027e046c10782210bba104c4eb40d18116018c2698e9b01a229f423f848b011a1b1c1df80bf0a5e2a8455181151536168c31a863305520a7454f8511095a12ac48c80fd05a20af435f8e1d1cea079a068c08b00c6134c74d80bf0a5e2a8404686c71546045454d85a301a22a7c28884ab05a20b2c774833d1c3a053c4c341158c6618d408184c701fa022c03184d31d3602fc2978aa1011a295c50680d3824e3a9a05fc08d0116018c26986310c5e0a9414e85d90bb6104c11b408d8116018c26981031c19018e04580d3093218d431780630a1a399c30580bf011a088c04580d30932018c448833f1e22045475c8a4e822b034c24c808b00c63c442998891067e263c06984990116018c78885390a66023405f8e85041e18d4317850d027e224431986310bce276c08a814106ea249c491811709b60be408e82da8283034c24c808b00c63c4429f808d0bce11fc2458539077e14cc448833f0c6618c40018e651326261c1d3891c822b034c04580630932224419f8f111d32262205fc0d3093218d431783e900c7276c1a980d300c614e4296808d017e179c52e85bf0b8218cc31783710742239205fc08b01a6018c29c8115017e12640a08e310a2e137c270830706020c940898e1c828318cc0818635098e004c2624115811a02fc3038605054a0a7406980630a7208e431a8631055a235c27584e91102230c0b0816501ce00b401f87cf03ca18c431988d90af222ac0f781cf0182197433440bf854a0a7406980630a7208e42968353011a18cc3188ab114b6179c11188d90c6618bc0c681c10b3a062c1d0854906d9018e1a9808d01a612640458115156602fc0318533031e179c6fd83e506060c1c6e484e480c7045455980bf0afa018c046818d078502fe031811501a618cc31882a5053a02fc55885330472064c46c40bf822a0d4c04685e70a9a0e245374063811a045455986010c060d4c069820f1d0a170410a82270446296c299818f1bf6018c0cb81a10a9d018e559835306ce034c04586330c620ab414e8191114a018c48e881703b20b3c0b0833d0ae22262031c9370c6618c431282ad053a019403181d90fe61c940b08a43017e07cc44c81411945064e08a835301a602342df85e705f614cc5584115811a034c2ff8193157214cc1e18223022a04fc0a589ff1489045604685ff106a02342ff80d303262ae429983c3044604520c9c08d0bfe18d431885e703261a0441a8872832702340c9820f01a60d4c1b385430a8217fc2f381030c6a18cc31882ad054a13ac24784c701fa0b140cb81c101e229140798135106a20c2162c543011a179c0d08df10aa5064e069835306ce150c2a0808d0bce18d431883c503260b1446b43c586a602342f383c5090a0b1627582c4890b18d43198631124e228c2a48912878b150c1b3848b090a0e6a1a9c0d3011a276c1a985310a6e0f140c7c18f15710f164ed80d306a614dc046853f0786088c2f383c4891f145c71643c38786296a1e2c2a5053a034c1a9853f0472276c29b808d0c620ab409a884d024e20d42ff8a1486a7276c04680d30c6a18c415682a5053a2a7c1a9852d0a722a8411c8a570bce088c46b84eb0a22220454d860b02c10f0e2ff8a5e86a7390c54f42fd825e1faa17dcab30532296a0b7c13101c9054603f877281d3220444185bf10fd034e046808b020618cc31880d3093613440a885e7156215bc0d080e902dd0546069810309360ab4152813501d20544318885d011613444b1831b14dd05be0728a1482a30c1c27240d38206126c04680d302a216fc4ed4151811a034c74284e701160ab414e815105fa05840b782fb1bee047408a42fd82a202340698e850c6618bc40782c5811a276c2ff88350229054604689db0bfe034c74286350c620a9414e813f029613ac46b82391dbe1fdc52240d382a21fdc069416f8cc21c7a069c08d0206126c4ed85ff055a0a9409a883501a636cc0b785c1022905be318883f10c50546046815113b617fc152829d0472))) (q (ReplayFast.packedGroup 6 0x1cf413380db0dc20bf4026848d054e032c24882ab01d217743c383a91c3e16e42dd8aad0f0215e42a1851702ee183436586d30d763b142f981f3084e1d842b1877a8753035c1d4878109b218bc3a743a981b60364147c63f097a0072074c5e5091a1204153829b01d2188430e85b7099e14bc2f040e981aa0364147404d8902035414d80d90b7a013430e80e9051f163c2c6806c839b1a5434883a881d3013424382a30b7a17dc06a80d701d2073404180810b861d0a0e6c5bd09020a6c30e85790c3e036c06b84bf039a0fac147807f0dba0d641a8876f09fe1d9a1f5c21707a207ec24382a30b7a17dc0a8862907e60fac06d80cb01ae124415582910c76128435b8e1f0b5a17a4335844d00fe1b740bb876e889b036c06a86e702ee1f2a0e6c487054616f42fb8151042e120414d861f0c3a15e422681cc897f035406b87cd00fe1dc20a8c0d501ae0542226c0db01ae0a3c03f82710dba1d5c1ac85010edd0a3e06d80d50dce0d641a887cb09fe1f0a10bc0d501ae0364387807f0e250736145828f07e60fac06583d10c761adc0e640e98b7a120414d804d0c3a15e424382a30bee036c06a80cb09220aac06c80e91c3e184c10b87c90e12234439188cf119a18a412981fb07a205dc226864b0ca23b1405b821f8cea0274719421781b603540658217043e0bf403e87e90fd61bac25f87e68c27036c06580d701b21db43c287830dc21c443c08217043e12fe31481fb07a205dc762844d8d7207362f385ac81d316f4240829b009a18742bc861f090e0a8c2fb80d501ae12840748225042e087c25f81cd0f0601f43f441cd85fa15e406d80cb01ae18ac0fd83d10b5e1ab435a86b90cce1a947628613052218c403e8451089a1b843bc877d039a05b428485950ea918c627380db01aa1bac26a816d0fce14043cf461389ce036c06a85eb00fa1bac26a83510fce13fc3ee45eb89ce036c06b86e109aa0d443c084ff0ef112fe24382a30b7a17dc06a80d7063217ac3c2431980fa10bc3f542fd81aa035c06c871500fa1c42148c62b03f60f4418c85ae81d3139c06d80d50196035c06c87c90e1223443b68723119e18a421781fb07a216bc35a86b70d4a135446684ff118211441a8863a809b121c15185bd0bee036c06a80cb01ae124415580d90f0e189c17e86310f921c24468876d0e46114c21786330c2605c40bb817302da1c2c466880701d205fc70f84bf0982140c46788bb11820f441ab80350d2e0a4431c809d0099184e06b876d090e0a8c2de85f711a210bc12980d50f92114c13a80d90e46036c38486270196124415586531d8a1b4c35c86130af219744668e1f0942197c46784bd11760d5c1e7866a8cbf121c15185bd0bee234406c872307a2179c2d8465d81963b1435580d90e46036c384848d054e0d6426a866b09420f442dc88ce8ca703543e4845304ea036439180db0e12189c24682a7019607dc0f681fb03e6201c45488cf113a18fc46683590ca616e423485790b22231430988c9078239b2329c4a10986148445d86a9079e18ea31fc491055612fc70f4633890e0a8c2de85f701aa035c3c382fd0c621db446882530f92114c13a80db0e12189c24882ab09ce149c46684eb02ee0d6407480d90e46036c38480d50f92032c155829b02c205940168633115203cc40381f70c6b014431c863e8c6707b465180c085fb035406b85c50b820bf2318c0d501ae16fc0a8c1510f9d18be15182ab026918964e78313127d182e1ed80d08c0f38fc16746058c062f541c58cb28c070e241c68bc887930f242a285ac8c0318745c6862088d3081c2b185ba86bb07941ba435b859a0d7416742ad86060d6c18241fd88d21872090c19d03fa067a08ac35b0a76045429d8121055a0dfa2f6c38b06dd174e26883048b530e84034459d81b60354021457b8af629ea175c48d01b6124406c82eb003915f606d80d5067a010a2bdc40f139115c60d4818a8aaf035406c89c08a9f16cc2b745418bce1392294c48d09021244243897b0716261228dce330c9a3942289c2530be51446299819a8a1b174c30f44df800a2552101c20303fa03e226dc0c31d56024421ac435016504ee0cd8255033d04de09b82a1027513560bb83590a4112b60fd83d100e6392402844ab806609c406043b583f616b213dc53f095a067c13d80c9076a12aa256c53f0502019406484ab88ba0e02249c3f906dd0f6e1ed83d30599123e19e8300855f05f415783650595122e268833f060112160ef80fa857b0af41b8447f850e0c9a23ac5dd0bc614bc2fd443385960b3c06fc45701bd0fa618782b487c73b5c2f943d587ea0dba1e2c43f01650f0e21d80b286cb0d94294437582ba03ea1a9c3bd00d50cbe232861e864f11946b942098412019a17dc2d5056d037e1ea80de85f30e4c15b42e1858e165a0fcc0d501b207e216dc23901210b1629f837c855f0d7c281817d0a510ab61e982a988be0342152c50d0a260cbc07b429d881a0c0a120c591066d08fe238847308ea17041348a3e842b0eec29b837c83eb082c33e41ef83ea151c2d641cf88c20a0c2ca861c837b13f429341bb9c3e149c0c9c5f70323133c0c7c12b0bf505061f185ba823b155c12f849b099e17da08ac433086e0dfa086c10d03aa03e2031c06305c1040e031832681bf018c73940d380c62542068c0630925) (q (ReplayFast.packedGroup 6 0x140c43f40b989220aac29380db0e1203543e480cb037a13fc43f88c102da11441a8866a8147114c38340a18546121c0c9409f81b201f43918075119e0f440fd80e901ae1db406d870901aa1f24065817706b202e4050809f0146392a05cc0d90e46036c38480d50f9202dc25640a181720d640bb866b052602843278e32817305dc05d80b905261924327821e80eb03a403e80d90e46035c3b680db0e1203543e4804d091a0a9c06582a3090e092c03a81f703da07cc40388a9113a18fc10d88cd0f0e0d64229813d0bf616dc0fa812f0af222ec21783cf0e9904f606c872301ae1db406a87c90196150c2b1855d118a04bc21483cb07c503a603e80d50f92013406b82a30922121c155862d0c4e18a449d88cd0f0e04bc2e7818f1c3d01d603e828b049603a406c872301ae1db406d870901aa1f24026848d054e032c151848705560a4c339864f02e21aec45d8245100e01d446281670bf616ec09784bd119a136409e8846848b01f4145824b01d20134122428b81aa1f2406b827504da1e1c10d88a88497035c03e876d01aa1f2415184870496094c44e858f025d091606c872301ae1db406d870901aa1f2424680cb052619cc32786bb02e222ec0fa8167118a0f2c2f541718c9e19241e7833482cf150c2ad812f085e17ca074c0db0e1205cc0bb88070c7e233203ec04d01b6035406580d705fa03a403e82470dd6059c235847308e20f2c1e383cf07a21f8c3f287d30fd205c40bf8787048a0a2c762817302ee1e341d487e68517123406a81f703e61e343d7856303e9091624682a701aa1b4c362860f0af216dc2a1855b0bd105fe2468481054e0a6c2c685b90c0216da0b8c0d501ae098c13487b904361e1a0b3c0d501d201f406d86eb048e0bf402682a70196035c15181670f1a05cc0fb81710f0e0a2c3f3862d06b205fc13187b904361fa425282451c96014c02b86450f5e18dc2d88543037d091606a80d705460aac00f83ea82ff07dc0b9829302fe1924122428b81b6035437580cb09220aac29384ff037a1f74023879f06a239dc132892b0c6905c617e81f701b6035403e86eb02e6091c06584910556189c134817f1d8a0a4c04e86d30c92014c23683590c221f9c273852682cf0354074807d01b61bac17e804d0196035c151848702e2059c14581ed03f607cc3dc87e90f5e18fc3f3835904361e1c28085790b221f94225860f0da218ec18c858f8aba17ea280c0d501ae01f410d878701b61bac1ac8247091a0a9c0658e710b720cdc18c87eb0bba12842a18abd0be61b0436186a50c76182426a421b891a1204153829b0b1e16e4300833682cf086c0b3444f89020a9c14d861d03ce14f42f041bd89220aac280852682cf03a403e817101b60354375804d0196035c1518491090e0aac0b3816d02ee1e7c3f381bd0a4e0ea427385030a021f4c3ee878708ea0d5c22785f70c220c6473645e98be61faa0b3c0e900fa03540b387af05fa036c37580cb02e2091c728864d0526192419a87d307521f9c15184870bd217ec2b485eb0fc5059e06580e900fa05c41238e510c9a059c17e45eb80b238ca2f4c0e900fa035406b82a305561fac28dc4d907d704d431e43a989220aac2608e1e866b0d5c193ce33048b0274029417181aa18b431587e70c7e1fa2074c2fd01b6035406580d70546121c39e86e104ce03a43c285fb02e215742ad87610ef6090c0f9805b079624b40bf87470c7e1e040bb851a82ff05cc28d4171890e0a8c06b80e90f0a17dc2fd852f01aa1cf413382fd09220aac3c181fb07a205c470f878102fe173c12282430ec2159c24d424581ae036c370835902ee0f440fd862b0a86032c7628edd05261ae432d8649076a091406b80db0dc2035439e80b900a1091614d857901ae036c37080d50e7a12ac3ae8117064e04b43bc80350ce905fe06b80db0dc20aac24880e90f0a0bf43c181fb07a205c470f878102ee18ac24382a30bf6150c06a873d04ce0134065878708a6084c76286d30d72184428b85b082e3035c3c1862b090e0a8c2fb85fb0a86035439e826701b61b840658491055612845c685b10a4e1ae43c081771d8a091409a874e82a7120414d85cf1cba1802074c0d501ae1cf413380db0dc20bf424885e5049203a43c181fb07a20ea42ee83eb0942054c0b8816d02ee1d3c3ae87810a0205fa0a9c5e50bba0f440fd862901ae036c37080d50e7a1204065829b1d8a3b7435c86870d563aec2d785790c42139c2f58e030f0213fc28087790eba114401a8335000a054a1f5c0d70556124470f878101aa135c35883c98922121c19143a98c52035c06d86e101aa1cf4026848101961244155829b075218743c384530792128470f878102ee145c1a043c981aa035c39e84530c52036c37080cb07921e040bb83591d8a19ac35c85ef0b610f2606a80d70e7a114c31480db0dc2032c24882ab0a4e139c30886cd0da21b4c31b8ec50b6205b42f7875d0c76140c1a88778875318a406b80db0dc2013406a80cb092215e41d484a10b5e1ab435c8e191d8a05c40b681770e9e1d743c0817f0a02139c3068786875315e4026862901ae036c370848d01aa032c24884870556387c55687810a2e05dc25284d91d8a1d1c3a786d30d7218342d683c903de1e1c2a1877b0ec219941cd8539033e165473740e9849218a42f280d501ae) (ReplayFast.packedGroup 6 0x159c08e4053809e01d4041808101aa035c2238787088a1cdc284872b04ca141427380d90e1a110c39d817f0e8207ec06d86d7003a1cfc1ac8177009a032c70184a30e660b1c05b81cf150e03ec0028a46803b01d402780810106035406b84910556149c00e8447088a1e1c27f8736803b01d40278083010201f402980d501ae124415585271c3e02843a18249084218a406d80d9009a032c31d86c30be601fc05187410c7e0072051c54301aa035c24684870a8a0e7c39c407f8a86035406b84910556149c70f80a10e860a9c15180a30e82151c0df872c80fb035406c80d70e1a0f3c1e8873301461d02029c04f01aa01d4041808101ae124415585271c3e02843a182490c52139c06d86d701b21c3402680cb08da0d441ab87370e6601fc28180a30f0e1cac3a0826902da07ec1a0404f80ea013406d80d50196035c1518491090e0aac10b807d0e621b9c0548053097e07ec027846d06b20d443e587c30a4e01fc28181bb09ce1e1c3ce815104e605b41298340809f01d410b8053097e0f440fd80a901aa035c03e87310846036c373804d01961244155804f0f0e111c31d84770da202ec29384e70c220a3409e40bb80ea085c02984bf07a2032c06a80d700fa1cc421180a9009e1e1c2238166809f02a403a821700a612fc1e880d501ae01f43988423019602ec23b864b01b61b9c0b887c302e606f43ce816d006e03a4027417381aa01f40548075042e014c25f83d101ae1cc421180cb0176059e23b81fb01b6059c3734171815201d410b8053097e0f4406a80d700fa1cc421180cb017611dc0fd80db0dce01fc0b3c44d027b19443258326817701d402984bf01aa035c03e87310846085c15184870556110c1f883ef088a1f1c3e1807f0f9602ec09e850502ce02dc2fb851b02a102de30a80b682cf0354163833b0f7e128c54740b7891a12041518487077e14ec2f080b706fd04f61e880d501ae1cc424082a3090e0a6c310861f0af2164c09784d30bc2126c2fd85670a8615943d483b50f8a015c357412f890212441a283b7151502ee03e80d500ea11143e1807f089a110c3e3821700a612fc1e881fb01b61b9c06b873109020a8c24884870536128405d86210c3e15e42c985af0d6e05c43df82c7153a134c72e85fb0bc102ee03e80d50f9601d406b80a102a21364317863c80ff124415584ff0a4d014e05480d500fa01d406b80bb00a601fc22184470f8e05fc3c340a981aa01f402680d70546124424382ab0c5a189c314893b0f961e1c3e78e1f02a617ea029c0d500fa035c3988075042e123415383cb078e0f3c3e287c70f7e05fc3c380a3089a03a402985b90b7611a42c8855b0f521edc0a8824d00ae07cc13780a880a7028c22680d50f9602ec06d86e705560a6c25084c30f1607dc02986450c92068c35481050a42039c27384eb02c21e72074c0d501b61b9c06b8731013f12442438021013d028e24882ab014502ee06a80db0dce1244155835906ae1f2c3df80a3897a387a03fc07501aa035c03e87310846036c373821701961244155863b08ee1b0c325865100fe1f2c70f863f097a1e2c3df817303ee0cd203fc07501aa035c03e87310846085c02682a30922121c03f85430bf6054426b809f86461f0203fc0d501ae1cc415184870a261f3c2fd855b0aba1f143d481f30bd501f603a821701b6035406580d70546121c03f84490dba027c3c3862700fa1dbc1ac80bb0bee17ec23a854309a6028c25f855b0aba1da43af841d0796016c33c89a70d160fdc1cb40a3890e0a8c05d85f7013e11d426980d700ea01fc24880e901ae01d403f807d0ede112406a809f0f0e189c06d86dd06b2085c1e8804d019618ec3688805014503a620f831d0ec902ee06b807500fe01f43b7815109b218bc3a540b98546121c267847480fb035406b809f0f0e189c03e80db00ea01fc2248217009a124415580d90a4e387c27384a1014218440a886cd0da21b4c210863701720a3c25f40b981b6035c36e80cb03f60f442d8863b0be20d44762876702da140c3ab409f80fa036c06b807500fe1b74224804d091a0a9c06a80cb09220aac04f876f0a4e387c0de84ff09f202843ab8767008e02e40a8816d00660d444ca86290c2a2e344c885b7131a12fc2d285a7049d027e03a80d501b2027c07480bb097d03a606d80d700fe1b743ab83590c5a112410b80cb07a203a433b865b095503a606b82a3090e10843b9813d0bed027e03e807500fe120406b829b013e188430f857901d212fc09784210ee604f62e780b8825f01d410b83d103f6036c06b807f0dba0d640bb862d00fa112406582a3090e0aac335863b0d6e16b42a185fb026a0942074c0d501b202ee10d817f00d9027e06d80d700fe1b741ac862d0892085c06585070a121d9c01a80b9013e12fc0bf876b078e191a04fc3d1013d02e606b82a3090e108420e87730ed202de2aa85fa813f036c06b86dd06b205dc31680cb08ee192c028407d81b6035c03a807f0dba085c06a828d04ea02dc138826d0f0e1d5c3b181bd04361dbc25f8359095901d606a80d700fa1f2404f88cd00ea09d41388787037a21fa03ac0d700fa1db406a87c909220aac04f88cd0a4e387c050812f04a610bc27380d90e4601d446783d103f603a406d8709009a032c05c878708a6184436886d30c763b141a8816d1182))))) (q (q (q (ReplayFast.packedGroup 6 0x11d4269807500fa1f4203ac0d501ae025400e804f00b602e4151848708ea134c02680db05560a6c1238075084601f4379808302ca00b42bb801f00fd020e06a82a305561e9c089807f826a1e6203ec9dd139e270c18682de80eb27744e780d50fda13ac27482dc80b7035406b8095003a279c02d804f09b20a8c15580750b8604d43c9407581aa016c02784d905460aac09a878e80b7035406b8095003a279c24382a30bee013c026892f0fd61f3c21185c5048e1fd402d821d01aa036c378817701960a4c32b80a7003e0084272405b81b2035438d81ed03f61ef410d87f280a704fc06d80d5064a014a027c01d01aa035c04a80db0546124424382ab009e17dc4f3805b0a4e01d43f587cf0de217143fa81bd09fe020c02987a480eb0aac24880d5090e0a8c02785f7003a035c04a89e700b6387c29384810536179c4ef807d0f9216fc03a87d080fb120406a829b0b8617043f680758c3a13e472e405b8f961f9c2e187f0809f01d4027804d003a035406b80950546121c06c807f00b6020c38b87f100fa17ea041c0d509220aac70f84ff01421f8202dc4cf0c2a035406b8095091a0a9c15185e50bc214f429785b713be016c27f87df0a8e06e43d5407f80ea013c00e80d501ae025427889dc80eb013c00e80d501ae0254151848708ea134c4e7862505e5013e026801d01aa035c04a82a30922121c155804f00fe02e423a852709a601d43f3407f864a036c06a8491055601fc2938e1f037a011c4b580830de200dc3d240838546121c0c8407f864a036c06a86ed00fe1e84029c04700a501fe24382a301aa1fc42fd80d90e2e17f409f84f313ba01f603e87b100ae2662027c01d01aa035c04a84810922121c155829b0bca177402785270c421f9c29a85e109a601d64e782ef06421f62027c5e50bba0c9400e80d501ae025424682a701b6185426789e30bc214f429789bf0b6e013c4b58047037a05744de844f03921eea027c0d501ae025400e89df054e0354151804f00b606f43d1854703721e6a02dc2a701aa0a8c3f7854703721ec2027c2a701b6035415180370dde151c0dc86e4809b007406a80d7012a036c24882ab0e621cf436b804d0e7e149c70f80a10e86170c4f385dd037a13fc02d404d81aa035c39e8731012a00742408491090e0a6c026804f0e86170c26b89e70e6a177431085350bc2134c1904073827e0102027c0d501ae025400e804d13ba145c4ec82a3090e17dc2fd81530e8a11d427584e909a60b744e7404d81ae035400e8095009a013c3a1405b8e56011c39b8053806e25aa027c487054617dc26785fb01ae035406c870d00fa1554396873900b62662026c51501aa035c39e8731012a007424682a70bca170c26c89e70e52177430a84cf0bc2278c24b853d0a5e16dc4ef87410a8e168c39689d90cca131a00ec48d054e036c06a80cb01ae0a8c24380d9009a01d4027808301021c3436b801d0e7e18b40bb835900a601fc27380730f0e02e413485f70c221d0c36586cf1c32108412486bb0d4a19dc2f9852107a2150c25085bb0e8101ce03f84e700a6035c03a804f0106036c06a80810dae007439f83590c5a032c1518487014601cc26a86a90c76108420e87430e7217dc2fd85cf0aa901ce03a804f01060204051807f00a6035c06d80d50dae007439f835902ee18b406c870d009a123415380cb0546121c15584a100e615e430a85f70e86108412484d90cf21a5431d863d0d7618dc2f985430b761d040fd84a503de0a4c393872d04c6199439781db022101ce25080a301ae036c06a86d706b218b406c870d091a0a9c2dc874103f6035c06a80d90e1a032c248848700e6193434a841f06461cd2054c97d000a25ca03fc05301ae01d4027808301b6035404086d7003a1cfc1ac81770c5a0364386804d091a0a9c1518491090e01fc2fd87430842092405487870bba09a455a84d709d2145c39a8737155a02dc1e383cf07a21cec39987410b6e12dc2c581e9063902de06a80d901ae1c3424680cb0cee19ac70c81ed03f6183c39787410af20cda054c0d700ea013c04180d50102121c15185fb0e86007439f848109220a6c310861f0a6a178426984d706421cd2051c0d701aa036438683c707a21cec0bf874080ff014c06b8075009e020c06d80d501021b5c00e873f06b205dc31680d90e1a0134065854300fe1d0c21082490be61b0c31d83cb078e0f4439c873b0e82158c0bf872d0f0e07cc11f407f80a6035c03a804f0106036c06a80810dae007439f835902ee18b406c870d01960a8c24385f70a5e01fc2ae85690ace1d0439c849b03f60f4420e85cf0c761e1c1348213052501fe24382a30bee014c06b8075009e020c06d80d501021b5c00e873f02ee18b406c870d009a032c24882ab05361cb412181f300fe1e1c23a826909a60a4c76286490da61844275872b02ca00b433a832102721cd4011863c80ff035c06a872d090e0a8c2fb852f01b61b5c1ac80d90e1a1204065829b0c42173c2bc849b0aaa156439c8741083a016c14885171359014e03a804f0106035c06a808101b21c3424082a3090e0a6c221844707e20fbc222873b0f0e1cdc02986210c3e16542c9812f0e5e134c24d85e10bf615942b387390e5a066402d8185133d014e06b8075009e020404180d50546121c029824904861d0c39685fb00fb) (q (ReplayFast.packedGroup 6 0x456269811489f7127427d44dd893a13720e7c537039d14261f2820f01310bfe19182fe8a0f0b9c265450189a604aa27fcc9500022dd227dc52d0a9d13e61d38ee685630ca41b684b305620bca279c0051905108e26984228603134c18044f183c2056407d44e980062dd226ec52d0b6615b226cc38b0925135e1fc8d8e898b00045b143af88c217e2123c3af048d130e1878afa897f0c3c17a44bd844615c21d5c68f075504f60d4813c896f0fd47808e3a84770fd443e41418536121c151823b028112c603d806c895b088c11f44ab80022e2a252c4610c3d086619e821911d1128e0938dfc893f089c48f448f867a0b3a197c32f0b2d0cb6168832c88e714b4239447b8712124a23bc38b0c0d11d619e82cb059e0b441d0837107ca3c3417f44738b6615ca170c4fb0a0a14b402d85b305c111c62d9859688db00045b4446b80022e8a234c3431d8510f621e832288cf322c229c00116d501b6036809508a63a2c2338c3881bf134406f41ad835a3302229ce8b00da00fc04a444f877a3b22226c00119d1112e0a78e8283f7125c1de859a83a7074c0fd444987120642223c221031a03bc08d406d83ca0ef474080f9003601b221bc2cf064a3b52219c2570159072e77581ca885f0c3c15c442388260c0a210c31b025a2ea20bec17d14c90066764834302ba0dd477e80191c1d09c61108dc2823b15f408e40ff871603fc138441f863604c45d4432f8b360a0c197411d891e0cf408e441982020bba1fec12707e33bd477b43ef864a01221f5cc23093a309a1e8c2bf05690f3e0018b688797001464443c7800a30ca1dacccd093a33221d6c00316d50ea60028c8a873708842b84399863604c401543958c2a178a1a8c1011b6109a6092831b04d10d060f28ef286770884501433786360ae219ac38b064f38dc1b64321800a323218ec003169d041631181050cc61aaa18cc31b1cf50c160878a18836f0e4c0db430188260c1217ec005191d0bc61838e7a85df06a407142e5827e025216fc003000a2de2163c2210232046c59482bd800a3212154c1271cb10a7662a82211a6507fe07d81ff01ed0a461108118851f079424f428d8342038a0bfc38902fd09a613482b482730e2c09c85ec8517079407c4275824e239a139c38b05f509c61c582b684df06bc772426d87260ae2134c4b109c5099e1e9839c84cb11646b2417d9d86043c07b80f9017605f2131c3b914c9081e10385ba84a70fdc34f82c305ed06e60dc8b6084a307840ad80fa849f0884126c1270497200c779424984423a7210bc277042d091624b8244848f0b941664245875a0f6c1be4241844208fe777818c845308846f0421f861a250210dc305055a0aa2104c1d3041203e210bc27901f5083623c847b073d07f630a85d883f7042c07c41f586fa07d41c041f7821e03e20bec2c702fa0b1c266835f0a06149a0fac431073d05f60be84cc83e7125c24a826101a6176a0bfc1ab02fd07be0d580a683db08840c540a7814e038a0f4c2630731073e0ed819a837b12dc2cd41bb844e370a0dcc00516cd06de0d7817e834710c421b8302832338fc0c8411d88660c1208ac40d023a04541824199886203420c9c3251d15064652082b6831f0b9c740417f8572154c26e80e482e70fd418682f1057a0ad20b8c3f51bb9059e1118e9c82a706ac772415183560b5a0a0c419003904f6112818a81bf0cec16582cf0602037c182413985720f941838302826b10bc289412f8a7e0e0208ec4d30539044629a8e0a80fb09f403e40e9851207f2065c20d028102ee1eb8240817314fc0cf40b78a7e0672053c0fd072a03e2051c203033502860968ac2813f09540df409583ca03ea041c53903ba066a03fcb9d175e0ca45d2407d8baa01d622d861e80e714dc1dd838080af0cfc2e9404d8bfe1622017c22302310076017801d01aa035c04a80db0546124424382ab127e04e4096804d0642189437d404d81aa035c04a801d005e0aac1518139127e04b406d86f90e0201cc2de86d9048e108c026844904ce036436a82a705da134c1fe86930cde196411480a50306015c02c86f70dfe27e40dc407381b60a8c24385f713ce170c382402f81aa035c04a801d00fe035406b8095003a01340178073022d00be017896a80e7036c06a807280b712742d984c4809f0fd417a404d803a035406b8095009a013c02d807500fa020c050807f091a185415385b913b2036c06a82a3055604d43718795094624fc01082b51385020e24382a30bf6277428b815313b101fe09389b480fb013403e807500b6013c00e8481053601fc31085350bc2134c041809f09ae03541518491090e0aac19081390f21027e06a82a3055604e43cb4083848e036c06a82ab05361364089812d0fd61bc43d284230aee00b40b2407f809a01f412380750bfa016c02780d501ae025400e892f091a0a9c06580d909ce185426789e30bc214f429d852f0b6e277c03f89d90b46147c28e87e90e32108c2c28f1704c607b422183c70cd501fe4ef824701b6035406c84a1010601fc3f487190f661bbc211805709aa3b4c0524083854e0a8c0db407f81b6035406c807f0fd61bc438d87b509aa015c35486570ce101fe24680d5090e151c2a2839b0f5901f606a80db0dce013400e80d7012a027c49f407580b6013c00e80d501ae025415184870172) (ReplayFast.packedGroup 6 0x3d60aa80f487930c6c09684e487670264049825707890ec6269852f09350e7624281df050a019a143c50f050e142a1cac31b05690d9624b840f06ca0e0201ec497077600f410a4365892e1254207801d06fd0d2e206837e868f04bc00e8502868b023c13d8520863f0c4c2a04295852a0a840b242db88b20d22143c2870c39096612c8052832b1354731819483030604260836484c3049c13041cd86d2110c0e6419586b20652155c12712290a9e29b83b307010a8e1d8851311b50a6e24a86a2834704b44f885c30231036615683b901a20cf419c837b03460362149c00519310a06061806681930a040644265800a2bd2105c31b041509860968adc848b04b456942378c0a32b466b8393179d086e10d81a9035e355a10dcc0f03562fba105caf3061a2bda0fcc2930cae02920ccc0c3012106560bb805082bf030c034408f8a420eec019808f025d04ce22e8463025d0456083810b00a502c622082610161040e29a84cf072903ce1be82650701037e269811c81b7067c0cd821704aa014a023c4971b8e0ee4023401d803a086a06cc01d0695035e00e855a81ab007408a40d1803a037a031c01d00c502fe00e8102815300740684053803a02fa023c01d059e11641ad837d048a066201ec1e501f2166c25c820b0abe0f742dd403383ba1472012c27f008d00861948908803f049408b401d81e600744a680d5003a0a9c15182ab0536036403483a1003e155c4a7893d1dce257200fc1f909be007601e8021003a123424080db01aa0a8c24382ab0536036400f806900ce163411b841b03f200940ca859d008211fc0b084cf0ad217641df85030aaa0e7a00fc2ab053600cc0fc815f090e124401e831f0c5e008406d80d501ae007c4b6898112f2049425f830f0df6209c1e682f30126014a00fc03d00660aac14d81f902be121c248831f0c5e120400f8325068e155c4ce89a714ce2a2c02cc38b066d00f6010801d05360a8c06a80d7012608f426983c9060500ce2c7802181b60354155829b007a07e405482db007a07e401085570066001401e802103f2155c2c580338afa25f2010c0d501b216a4155829b007a07e40af80a9091a0a9c06b82a3090e03641ce8133004200cc4c2895f1352282c0a4812510561c7402c8748806715741f280010a520daa010c2ab05460a9c14d8a3914563b9c4cd401f81b6035406b80210dd200cc413801f0eb100ce01980370fa902a601e848101aa035c24380a9082e38a420a40a9807a07e42ab857f01520f9445c859c85d7070410780b8815300f40fc85570152155c0fc8572807b0bac01e80f3068a292a01ec40f082600f21a2c0f3129a0f9425f8a5085d703cc1758a5507ca035406c85d700d10bae151829b046e03cc4df894d05d618bc528894d01aa035c248848714960c7c187812d0cd90bae07989bf081a298407989f30283049472c40f381aa03640a0855701e6019c0e082eb0b2210446ec89c885d703cc0a0855701b2035403381c106ce060c151829b047200742b38dd90af50b6e0218563008103ce0a0855705b6036c06a80d90aee019c17580f300810bae0a082db0aae0bac07e858485b716440a0855701aa0aac14d80d90aee019c16d8345021e03dc2b38165171a000c4c089790aca33ba2b3c1830acd0b6e20781c105b516460c1858f85460a6c00e82370b1b035406b80928b0b000c4b482ef12d915de0a08183054e035414d80d91422019c1dd81e685b706240c6820f003a103416d81a9136208944cc42db854e0a8c155829b143e08944da40f381e60baa0a0c14101aa036403483a105b615dc749801c8aef060c151829b046d0b6e06a80d71d26024a0a0c0d501b205040e08066828326a40c481a9141500f601e80d501ae0a8c14d82da807b12040a040358b961d4a012c0d501b21612011c313025a1502010c0db01aa15dc0108023004a1b8c01e86f48047036c06a80d70db600f436b402181aa035c011803500421ca22bbc58d004215da2c6c0db01ae1bf401286de8b17000c4b9458583ba019a2b9c001000628ba2b3c41b0ace15ca2bfca77000a28ca2bec001145d15de06a80d70eb600cc39b44df89be252220dc4810546121c14d841a8ae712041518487053608e420a801c8ad3036c06a83430085159e06a80d705460a6c34d82da883708f420d801c8acb26341c9896883fb14d40fe4563867e05822aec001000a25a42be89a2868b120406d80d509220104021815d0689156e23080fb050a02fa21cc45b025d10062bf85fb080210e4281446181f205e407d43df820e055407b43d98c4219ec230812e87af0f641ef837c840f0f5c1034559844e088c60c41b584fe09e414b8295037e06d4299819e85030a04035422b8456244226bc55918ae135c6c345598aa636541fd8c588aa70fdc1fa8c60878709741e1415b82b612120cec5330339153e2a7855307ee0fe46b845539aee0fec6b6454f98aa31341fa8c4a8a8f151c6158c2107ea307a2a3ce1707f60fe4663434b8c160d2a281c53f06fd086e0d1821a86bf0d7c2818d168a4f07742cf452187760774037438d840a33e467f838d17b90816102868317c508161c9838b1a3507460e8820500cd147e29f819a8a3b14e40cf43d38a620dfa10dc3d3043507f626781fc8a370fd42e3451388ba01a221fc2ad087e0c8a0f9c2a103e5))) (q (ReplayFast.packedGroup 6 0x5cc62e43b7925231fa13ec53904f907560d181d5079a143c62641d5833a07541db829f98d614ac7638c5883bb0e8c2958ae883ab067403181a3076e308414f8c72837b14e40ee83bd1d0206f40ea429f861a049c171854118dd01d629b83bb00ea0e0213ec03303ba09f2031c1a300c63b0414f44739e1e14ac43b8bb888b30ef40ee845903a90e5e09382e2853f067460d8929184e011c25d8c250296098408b406380c60e5c2398c20840f020c0ee8207053d11ce63581011b622b9a1cbc397079a0ede0ce81a3061a159a088c3bb02210e5e0d18535076d018e0318c4d04020e5a031c1a3033a018c29a840885c70b8c239457f865205a22bec16f15d110f60ce803b1851068e0ce843d034631542be83f50afd15f60d18c53185e306c626857d079915862b08e9c8aff0bd41898ae08afb098c627810106f60ee4166853105a227ec62841a3887a06740d1857d19020fd42f68bc08afb10f40d1819d0afa30fc2bd84b7186115f621e81a3033a080426383f50bda15ec5dc4547874238ea290c3670a8e14822bdc3a71c7514862f68bb089fb14c41d144cb861e39ea0d1c19d087a132c7608c2b1bba068c56e44cb982e30fc61a845b02ce30b2263c00518c1128e1dc83da887b10f423ec47d033910f621e819d082e31dc1868e7b15fe317a1d1c30f074512362958c3088b70c341e3443d833a116c21e847d8076314a21ec19d082e30a421e892918f9116e0ce841718a6050c638443d987a2e342518c7a80c700140318c48882f00ec0ce43c785720bd41c183e50a050dce29d837a81e3044c07842e9925230ea100cec70339076e29c81db033d067660f8f0705d1066e299819d0336080410785e50b9107ee1de81fb03a90ba61748c4b06e630ca174c2e918960e2c5dd437385d200140c88c56826714dc10a81e5007a12342cf849b08b617446b2412f8ba211c2088c12f058a01f40ee8521022204ca174cc4b06e6315c1e38c6505aa0ba4633847d17750ba61748c630a623b441be43c7983e15f41e381f703823bdc5dd42e9989610f42bd8c1f078e105c1d08c6318d215f408784af05d23b8c63342e98a62127424d85870b42131c26584fd05d2345a2bec3c718c6119462244179896105c21e457b8776318a21ec37318ae319416a839515c9105e0e081f7078f0dcc1e38c5687b714c41ed88da86e7105c622837318ca307c21e83fd177510f6619810105de2eea20bcc6307d714fc1bdc3b9082d0dce1318c62866707940fb40478a860fac0238c1d18360cc618c8adc86070cc476a404795ba306c18d854307d6011c61282611751011e0688c1f1836011c61088771761080e101819a855b0c0c156843c84cf0dcc133432b87720dea03fc07f066636a41958d9686670ccc1988d888aef0ca4770427784ee08e21bfc2231bbd03260648068803b14dc1bf801d091904ce0998d648adf15bc2b545738ae608841138d408ae7310c1118c60841b0e041bd8531041915be24c837e88c704b42314569827e12ba2b3c3bb1e12123221ac0c31d5602440cb825d086915965d680011a39101e0008c8a8153101c0544563825a396214ec29d0ac3089c1118c408abb157408c425f84be2bba0a4cb89029233922afccf900022e422aec12d024e2bca239c6bd08e5156e007806a8aaf340c1fa8cf888bf117c0214207840e16620d7c393035d07ee0ee81fa880308ac2ec425f80022b0a0fdc353019607ea115c40104be08aa0b6c23513ea108c209816d012d041e1d388e881eb041c07a43c38a0602dc1e18096892f0e241934259861e2bfa051c1d90145067e0cf819a822b09e412c40db822a03da051c461092e028c06d4555800a324a2a8c5291aa60fec6a1452987ee0fe46a641cb81f603e409f80fd03963872293c1270855147e09684948a3b12740be451383a6014a26ac51309aa2de2289c149029e33f2054c3ff0151016e1868cef056a0e0c168805a80eb16cc238859b050601d2100c56f0aea0f74100419f8406067a1abc1e500dd07361e081cc853f14e429341f3853e07ca018c357006111c6296847088e71274239450f8a6e0eda157c2af01ed14360ec806a850b0a1413f80668143049c050450b85aa0652282c31b0421137e0928dfc89ab052c5ca44c1802a019a25cc12d1bf9121e0d68d3d1cd2326220ec5f5090d073620e81cc894b0a840b04463824e2be2122c127048906b60d681a903562ffa0d6c1ad17950eae1d58676884f001467e43cd800a31221cbc00518b10786213839680b71374730805a80fb077401983bb00fa07820e7c1cf03b6118a0f0c53f0b3d07560ee853900660f3424d41b383c2075402941b1836206cc029449586262ea2248c14f1e41123629b838087a30c3c1e882f2820b129c0824487845a176a240cc85191a0b54643447f87ea17320b6c25d078900c60b6803100a1119629f81d908c906be0d7855088fb0b5417c42ff880e11f423c812f08be0bfa232c19b08c7080c05c445d8342147a13ec59b0b3209f4252420384aa085c230820300a50d2e29d834a88b3125c2cd85610335102e166801b01f102ce7138eab04ae02ca153c40b054d05660ac848488870e8415844418a76381a20dc45d18710ede1db841787020f6e1be82cf06b6116421883db01510f3624c82cf0b3e119413e85050a190e5e2f9868d072d) (q (ReplayFast.packedGroup 6 0x362106c0d104c5032625680e901520dcc0f780c881b300046f08d12819303442518dac815302a41dc820c81530ee41bd835b06f2389424c833901b2103c06480a8841b0dec1ad8e25041a0ddc167835b05b50f860008c8287b7156434c43859c022b1a1a4c4ad16e90cae1108698855f07046bc429783522f82131c0011a2908f67008b1683572df47608b68830f06fc14b823c82eb088c6e140e987d6143c1b980e900d605d44fe8b9b1c362e220bac0e913fa2e62074c00100d5036e029815701b501ae1f5806a81970e8c56240c987c20322035c37300d5022e01d8b7280d7143c035808b030e128c1bc8e2505a20c944fe8d311a6634bc2d189fb05ee03f41f280f9065607041c18ecb1d221532045c06b13fa12b42518cb703de360a035c3730a1e01ac4fe8d0080d7061c4fe8263094632146728cff0116168c1dc81ab1dc60704458806b01d2032c4538581113d04160ba810481b3036471242678862099a088c08f022107e606781f8819b0334323418787d6061a14dc3fb093d086e11781b0830306041574187870a0a6c1dc82cf064a061c1318caf09860bca0c3c3b9059e0c9413181871afa3b845a5418787720f6c10d8186841b08341a4443b9c4a0c94484429b84c627f467d428785360a1a1c2c3b91c4a0c945328b1b1dc234aa149c29308763b040d18385088a016c1f18416888b3b041fb8af1097e325a20bc03b19490e160d18385061610ea149c4171d820a4c00281a308760f147608af5097e32a221ec03b198510ee760843b19b2114c7608445193a068c21e8cd51bf2016c0618af9195a0c3c6e1850905e911661928ee0887710ec7608e8b064a11ba222cec1088a113e01d8cd8888b10ec25081d4887b3b042298ec1087600ec2278cd888773b0430c4417800a3b046de41138202044a204c22100b5044e6f28ebf022625c21f1c3bd07c63a0202ac05500810f06208835f172d0eae1e083aa87cf376402d43e38022057a1e6c125162d0f1e01d8b1e878b0f941fb83e700b50ede01d8d6a874b0c2c02d437186e20e16198805a86e30c3c3424369890e03921afce27087602ca006c0c300190d3e01d8c00866308d44fa80c309b60974714432f83560c2218ac3a70d3d0c26184818881db06a417780ed031103ae09280ea861303b407142e7899e18546a7810285c300ec69f42dd89ea00ca0d1c0d503450b0e21184131d56389c11683c485630e2c19b8af4853f00045b2420396ce03445b741a3800a068c269811d1d8232a476084d30406047465d42039d82134c08e820195ea01645e541a3800a3b046de80d100022dbc0508dfc81d7038407586b282fb0aac6fe410f871610ba07dc1d901f203f407d813f05b901b60ec819e80c707641ba405b80b60b8460d405b80da043c031805b033a0ccc19a852b177d01b6031819d00da068c100406d82fa018c087805b033a076c0368c43061a049c4e389cb0b7a3bcc0e08cef056a3b5417a8ee303120e141c38445069e06941f184e48347016c036810e82fb043c02d806d1839043e031836702fa043c62983a70346153c1b841a380c605f423e810f833a043c0d18c81033a0fd417b82c31c75068e1d3881b071638ec5e1410f80b6067401d852b18ee087c087410982aa0422087cc7b021e3bf40d141cd86520ac4193836905ed05f6031819d02fa31240e682018aa637720e6c41718bd05f6031819d0402314c01d84b718a9054608784af02fa0b9c761849d06be1322031c06302a2313402d833318d606747638c590af2079416a89d513a60bec73d830900062d6c1ba8c6d065212cc0e682f682a3018c02d8133877604ca031c19d02a2018c14f8c4c83bb14f40c9c1d904063b6a031c31500b6018c60d8c5508ca1582031c19d062a054402d832f00c611940ee852b032507766238c5b03ba14c463a81ab0af90cbe61189fd0662307218ac151033a105c6298c77061a0dcc73d8c5e85d3049c08c820f0d7a02da0a8c15105c33c1c02d42dd8236083c07181a1032d061e11182dd0382061a16ec31501f10a360878506840f0c3c1e341a380062d7a0b9c4a91df9054602d819d183630a4610843d1856054460e8173184a0c341d285df16ad05ce19485691d1d054660d806393fa067202dc19d00c6016c617848d1d8e30ba02dc063033a016c0d18151185e081c6188173187d081e61f8c3705c208ec61d415180c630d40d18063186e305c02d8c3f040e30ec08881511859081e03181a3182e30bc1cb819c80b7018c02d8c2f033a12341008c2e80b7018c61b81a3185e0674103805b05d1081e29a8409186907460e881be83f70ca416e41d588b207ea0c9cc6102ce310a031c207065e018c60d8c4f188204041778bb680c7068c0ea8063065e0674146819308e50a360ce8ec7098d081e19781a3040e306c6278101051a020a103c1a30a720cbc0ea8063033a0edc1e683f50066081c10785fd0b990f3663c8c7f071207ec17d8c60876f0cbc0ea81a300c6067429083b707ea17b404181a11be62efa1dbc459098d0cbe03181d506ce068c0ce83b70a9e0cbc6288777176d0cbe1e68c5485c316cc29682e1065d064e0c98168879b0f5471d83830742137423885e50bfa146a1dbc1d500c6068c0ce805b031e0edc11d83cc80b7016c0ce42e18a5a396c1708e8a865f3a2c1de832e879b) (ReplayFast.packedGroup 6 0xa5406b844306ad04ae0f28443115902ce0558095051605e4085809f065205a465b8eb518360c4405f8eb31d5502ae04f8329039a32d40b481ae813f027c0b28caa813f02ac0c182bb0166076c0a482c5010606840ed809f0346134c0958aef182e2f141c68de8858b05b404f40b3815602cc1628005059b2bbc02c8bc4858b0b14163c1d9057603d403c80c50362181419341b183621442162c335063905460618078816702cc0ed82bc81670af465a80b31966180c40d40b383b20aec288800316ca03d403c80c5036102ae05580b28153016c00280a8816702cc0a88335178d08be1208b56814302841484151816600140a881df866a2ec45698dd9038207dc18c8bd08167325c1638c1a80f3019c03780790012117c1df40ab815602cc0b2c335179902ce00280b3178e320c1c5800f10363292059c00501660544007c1e5012a0a2c1628461001e0e740b240b3800a000c11780b3066a2f5a059c3a701663b9c5a740b38576030c13b833517b2088c48f83e51d5602cc713847904ae09fc0ef823882cb030c0b240ab9956000c0028b65190a030c13b80ab058b0794406828a84ef108c20983b2815732d464b82bb196e088c48f83e51d5602cc7138479015609dc13f423585ee0f94755820f046a046c0a58c8b07ea325213fc0c309de22b2117cbc509f2324a024c0c300923b340bd8161045e09fc21a4147800a051a151c12d08550a36096802e84fb000c5b142698bce138204fc27d010600cc2da85b3013d091e0028c94815b0974056418f80062dca0a4c149031e32e464c82471976134412ccca902722f2a123cc870346331426880c9183a089c5e5800116ce015c1f2887915e9063e0a483cb06420014642800316c20bc42454149829216ac002814b0d662bd20a4cc89190605246458c87190a054619a8bc4829303546478481190a052403ec53f077601f41c04149992a324c15b8383058a140c1d083e5009a0bac48f41018482016a012c2ed03060092034c0690072013c64d8b170072013c26f8d4706a2351423484aa80d300e40278c9b19d200e411e804f807204040278069031e1164761406981ce325c5898125022e05240a584691a59013e034801702a2063c1878ec1193e013c65382930989063e7608af082a334ac64b83511625040601c810119ca096458141019d8e325c7008b12807300940a88cab00720a8c08041519d8200e2080c017198e2cec6d884df020236946d1846908d500e6012803902a20b3400d8e01167d00e6012803902a332245848125051a039201cc039031e00941348cab15ee15e40a881d3048e16e42248ccd095a064466883830a5e15b42f283c8859b006c6674039804a063c1668cf719122c242248d13093a00e2166c025031e09a465582a395ee01645e64269804a063c7008b2501fe2b620c7c025002e35b46878025002e331c0a88da3002e09a459d4025804a2bfc186802481e7097c0878b4e804b03cc01282a3065e039c1a9822306b6063c00083730a8e0b321b9cde517310d6e00b8cad116a2c9a1a9cd7d14ca3b0c000832517360bdc1f283bd1d561a246c2432f80ee32dc20c8bf6831f063c1f18b92854700940798ec1053a00041f18b64853b00ec65a4225861e013a0f3c125085503ce079801b06aa288c74540f3844a3b1c0f38e0101e508967638355002e340401d855705e9079e65a84ad035f00ec65b40f3965a00ec2568b2e80373a0414581e500360d4a012c05b004a03cc0d78ce901e600940f38c9a841b0e2419b41e7879a3afa0d7c0f3004a0362079c447004a0924054c241191100e61348d10804b0c2c01c80a91df20b4401280171a520fa400b8b1881530c2c01280171aa2327401280170152049458c40a9802e03846fe811701fa39d467540258616009203bcf2101de35e2012c01704823b1c0124069802e3b1c694403980d202a401c80170aa2377201cc0a900d209041858077002e03cc112803916fe37945d54039844a0fec01c40f3802e159201cc2f700720222054c0a90616005c2af40a980d20c2c00b8d29002e12b46bb4069861601a400b84b1004a01de1de843680d70f845b1406986163b1c00b803b1ae9009667c8ec11959005e1f580250152143c1dc8069059a01dc0ce850f06e6005c03480250772299403b806b01e6079c6a58c9b1a9235140d78bec83cf079c667832f1b55079e0e4820d1bc9005e03b80a90772143c03482cd002d03ce68a8ce9044a0a340c540778772123c054406b99ee35bc6938cab08322fd2012c3eb13fa01aa00bc3730a62236c1be80f31aca0b2406382a3116201dc00b802503cd01ae05483b90a1e01ac07382cd06e60a74620843b1a650a7605483b90a1e01ac073829d059b030c0af88ad00ee00240f3827f00810a761dc850f00d629941b982ed00b60a741a38de51af60d44596406987720b3416780a90026004407b803f00d10d1e6fc8cb485f3046c17b813f07dd0b6e77f8118851b0a5c644420d844a0832131c51d051908fe107823e841b36b41f68c0881d30ebc21c85f88193103c1a340a987d603a405480d101922e2c22680e90152034406480d9847a326a064c0a901a203a40648b8f07720b3425182d1174e0be45a940c98152034407480c919560ee416684a305a2333417c8bcc819302a425180e901920dcc10680d10446)))) (q (q (ReplayFast.packedGroup 6 0x3362024c0e919150046009808d0022035c27f8049018200045b2838b066e097a024c06b190a2d840a7805919263a3c1b682b7064a0cb2008c08d00220124176805b019a06ec0358492819b32dc342830f16010126008808d0092035a02cc1bd03a9012602480cd00b206ec0c0405987f22ec460d805915b906065d885ed183503365ec8cd1015232da024cc9500d6124c60b40118022023402480cd02d1004602480d7002602345ec8cb707160db41d0815f00220b241928234819b0c94066404981ae0f8c04680d7002606040248cce8303035c04681810026012464480e9829603a20c0c01319a2012619e8048811b05e404682ed01ae0e94009817b83b2030c40680f8811b02340bcc01302c7076476f8163042e06d40cb408d81ae0234009417580b63a0c09f8ede811b051c046806d8a6601b20a3c11d093201b2099ccc301d317fc066832509ed004e074801700be32a40998b67002603541818cb8826703a400b805f002604cc64381a31972050c654413381d2005c02f80131796326465480e7005a281450080d5028e30740ba8133198505d6110818d0236070c0e381450c82062c0d38e50828f005c06a8cb9172e0e0c2178af481d3035c0348013034603a464282cd191503a603484d3023a03a45b580f588c610aa074c06901d22f1c64b838b066e2bc2074c0bb09a6047407480ff169e0a8c56940e989a604745b28caf029e090460d8519060102ee1318a650a0202ec0fb40d780be02b65e58cbb056232a204ac44916e1023665584491999004e02f8013002e32640468c1d002e09041388c86811b017c009808d0129027e0008c86812b005c04a408d8026017c00b8cc51932005c11184ad190e06340e081c9115a0eec6614013811a329c0098c19193a03a404f844b16c5027e10c8068811b023404f80ad028e119c07a84d901ad051e120808c81eb112c5b240ad811a027c1958b74813f03a4034833d011a017c11080ad048203d4745809f19b23794645409f87f2027c26c8df917ad03d66428e8b068d02b60568068811b03a40098c2b011a0f6c5ab408d80d20cf4615808d0ab203d460b8e8b1bca30a207ac069067a3b0c165818101e904ee0128cc681eb04dc1308c230ab2145c42440e98026017c6628c1d19762f2c26c8ca881af2f14060c001169d027e14c8c92809f05c4642401380be004c176804f1796331465d83d5071632a2035cbc507163212009c013013e01ac27f82230922370c5b0409f80be025404f8c9d178e03fc64b409f895a030204acc99198a12445b3401380be004c04f8095067a03367468ecd02f6002414281608183336c65b80ff17b1025602f8c99198a05d464340138026331c5e68cab0716017c0c88cb88027017c0568095067a0b3c1d080c104460cf416580131431030664e8bc71dce325a04ac05f012a02b66628cdb196e2f64054c33d08ed027e0348cb8812b12b464c408587ba165a00ec40f003901e622b841509060efa02fc08500be01e404a816505f9025667080d50076332a042c05f00f2021423282fc810b017c6718ca1000a12b4647405f80be021410f8310810b021410f805e810b017c19482ed00f2025429f808500b600144848c85032632da042c0850579025602f82ed00f202541e08005190a04cc14e4095992e0ca41768cb7012a321404f82f707ca01c204fc90900b502566bc8dd503920f940398cb480e33aac7138257042e08e202fc05f079e017c0388c9b0796119403c4085818614fc0ec8209142602e409d80f5043606fa038c05f0152017c03c83c119a212b41e5405f813e01e405680c1010a051c13d853f03b2284c001806703422b0c5a78b5700e2027402f4085828e01e4060809501d213a4042818e812b0eec04a807308360d5a042c5590d32035c5b1896f15862d5c182809d16da0b5473d811b123e0adc2128317029a0fcc1c780cd010903a6074834a8183103c060850301d30e0c00183371585030606a84e9028e000c2568b62815b027c03c80d50216030403e80e908ca155412385ff015a083c0028aef02f20f942e641798a0604ae1c18336815b02dc0028aef182e2f1404e8227015a1dd2060c07902160354016808d025613cc06082150706001419b8aee8183091c2aa8223000a3c846bc891f13d627b45778c17178a05340a281c307e602740428119018204a4651412b825605961dd81e50ab60a2a095c10b01aa04ac6538ca50bfe0354653810b0ab2046c09f84af01ee121464f80130c360b5445e412b895a0904615410b881e030c1d9835f0add035e34c8b4e81670e0c1f283d2813f32ac04f807908ca0af204fc2bd00f2035464b84ad196d01e603c82fd00f2335404f8cb101660ccc2958cdc816733842bd803b19c5027e03c8ccb05fa027c03c8cd503b632c400182c716dd027e03c82fd00f22bf404f89b70129027e03c8cd5194232c415d800316de077c061815104ee07046bc8ce2807f0c0401f827680f3027c1d480b3013e32b40ec81f719a60b5415d80d7075a076c0ec80f500f203140d840d7995a08dc15b40b3813e327405983a904823082059c09f016612d466340b3813e32741d4809f0576003c1d680c300f209dc0e08d7919b502ae129805a813f027c055821f057902ae04f832905da02ac75a805a815702cc05580950516042c0f2809f0256) (q (ReplayFast.packedGroup 6 0x24469689291ab5024e01f8087001e004c06c80931a7600ec69f81271a4a0c341cb8ba91a71024e01f8087001e004c06c80911a5a00ec29581271aba0b8c6aa409181220b940fd40918076023e10f8d30810f017c64c403f802600fc080407b8d4e32a201fc07b0026003c01f835d1dfa03f4043843d05de0d3a043ccb905de2fe201fc07b0026003c01f808700f2049c1b44087811e01e40438091024e09d41868e0116662ea45fe40919ad2359c28f8b22810f13c4084810d00a617d4043408f99723804598403f802601ec01f808f001e0edc01d89291b39023e65c8d8d02fe358a01fc07b001e004c04c843d07be14bc0618159011e00fc155822d0bea0f9433d8ef3012209740f98092813332e413a8bf8811f0f7c0ac8512810f13ec0d080a6807f030c01f8eaa80f73c1c02f8013001705741ba81c11dfa002c02080c307cd004e0358013002a023c0358013002a003c16180d28027021c007801300f602367008b1480f70aac03d40899c022b8a03dc2c3049a0fc41108bb8802704dc0448013010e0f7c007806b00f60cd47008ad680f7049c03d84d31a5a2fa4589826f013a34bc280852f1a56149428b8751016210cc06080ae8113004c12780868027004c00782c318820cd45da4013801e004c043403f841202fa009c3fd048a038407e80f7027e00fc009408780d6017c0358079802232fa036c01119a9018e0088cb080c3088c45a405591d2089c1fc8089074202d4157806e8033049416d401580be32ea007cf07001e00640088ce3002a051c0bd8174802b003c00c801119c612b4650400f80aa00540ed800f197636545fd84bd1a6d003e0748055002a076c0308579001e016c26b857300c601b460189a513421a7c0438089121223ec1ea842d08a20d341d5406d83b601b40a08167162901b61cd8d4080c7363c0b38d34801f003c00a4061998a035c64c82af06e900560748055002a32ec6ca8d9317f612f469b806100b6135c113891f00c63642030c055002a32ec6ca8bfb097a052c69b401580c20dd40ec805501d2005402d806106ea070403c8dd917d5005600a806181d20154030808d00da016c26b8141044e2cdc48f8b3480db052c036408d80da03a402a80611806052c26b87771b3e14cc50981a102de2ce2036c0e900aa01b403c8bfd18022fac5fc85ff044611fa03cc06d01d2015403084bd1a6a05c4692406d80aa018460183fd1a81018666280d706ea07046bc81d919310156074807900aa018402d806d06ba076c0468099180a00846054099828204f458c408d83b630341fe8d5280f303a402a806100f2016c046825303b602642568bec813305041fe8b16811b076c1298d4d07fa302203cc35d00bd0186074805500c2016c036807901320dd404681c1028235e40ec8b18811b07040ec808d1aa5026604c802102822d0204ccc0d01f60e6c6a940799b4e089c0a881d91dd901b602f83750382076466d8d7919390186074805500c2026403180e900aa018404c806d00b60c5403c857f02822d3203cc3f71baa36e2036c19d00f236bc60383f90eee01b46d5409981320dd402d81c104a637646a581071a990266055819d013214a46a58d47093e353204cc0791b5e04f46034079874e23a40b4406180aa03a402d825319a2041c667400f86ba003a02ac05506ba015400ac0e90029015607c80e900f2030c007814b02a2015403883e51baa0be404c822302a901560a880c300aa2cac25781f7027e01841f281551e4237546a841559baa36da0a8cda7180a12f46a140f9801e03e40a5c1d902a103e606180e900f203e402ac15500a903e60618209029609fc45680f90982117a0b4cdaf1ae213e4604414b838201841f2814b02d235e40bc857f0af60cd460941799a9613e45f6416982d20ff41c5881b1ac105a660481cd1829052e0a58d791a4e15fc696414b9ae237546c041339db205a203cc05f01d20d7400ac15d03fe3bf41ba83df018601840208079002a057a088cd5f07fa3052079c5691d0503a60358f0701ad034e1fe824f1779033609382da813335445f88d2d04e63552035c33f02ba01aa049c36f070603942ba8486811f380458c408d87fa35e4606406b808a002c07b40618132034c04940138d662b42008c011002e139c02f806b00c2321c0d18cb90026044421e406b89ce004400b805f00d62d9c030809e80d7004400b84e700be33140358c1d00c206ec643406b89ce017c0088017198a004c0308c870296023c09940618022139c2328012802301ac0308cc709ce004c00880d700b2113a035c0cd09ce0044030806b011a039c074800101e503a6066829f00d5033627380d7002601642738013030600440358061011a0a4c14e80cd06e22bea066c4e701ae3b0c1928013002201ac030808d078a0bda046ccab08da2f341c5814b09ce004c29e8af70662016c08d820f0d4237a2035c4e700220184066808d190a01ac2178aee819b139c00981dd191101862738013002214f406b816d0346037c0468b611916305c5e2806b029e0182060c4050bc101861b7811b0102083c3508060811b139c00881dd00250126130842a8023004466d8049184202340dd8c8a811b004402480d7002605e40a3808d03b63362046ccc719b60a6c6104049802201245b58179080d0126009801119b6035c0bd804907c6) (ReplayFast.packedGroup 6 0x6a007c00f0035000600d8001007e2dac00b81b8807f006c00081b90002006c5b0803f034601a401f800100362d840d181ab00b2022a01fc2bb00022dd45b28011040605c45b44001803600fc2038003003600040278c870022323c0688069190e03440298c88809f006c0008003190e004464780d11912013c64a405380760164649403f8036005c001809e805b1344064401b808e006c016803f08ca2daa01fc02d008e000c0298cbb007e03441598cc6805b006c0ed8047005a2d940388b57008e006c0ee81d916ea067c23d853316e101c6023802d003600fc5b28b7302b6076423081b116e20e2440d8047005a2d9401f815b0036076423081b116e23aa45ba84e7040608ec5b4402d800601e401f8047003600b40ad81d900e211841d081b10c0a0db2038c15b03b21434230840b036201c203cc003007e0344268804704b101c66628cb9179633041fa877680d713d405c405388ca006a024c53d0199011e07d801a807f058c00d402d83ba006e00d8f0704fa3c1c01683491e0e00fc016804716d20124186803b0ace2dca01fcf07005a0d24783802d16d63c1c016804716d2012400d805f011614ac24b8b6d16e20c1401f8408808f3c1c0168349005a3c1c00d805f00a62d5c0e980470041014e01680a0809300b47838b64807f185429a84cf0b66022401f8598808f08cc035403f838a06ca01cc4d1093500b6001801b8072006c0168c99095a3312016c069007200b401c801b002201a406884ad19c500e601f8039011900fe256801b00720ff4601403d82620c6c014403980720e14034803901a238042938b1c807312b401c801b07fa2d5201cc039003600f401f84ad002e03446db80ff182900fe25680d11b0100f62488017007e00f40f38b42807b03fc7008ada8037006c7838c9900d200b606880111941006e00d802d009232e40238053197601e4220803d0879014e65c8071099e10f430a807b183a02240438251021a071402940898a5e1072043c61519520c3426782f507ca0a940e981fd0206055c08a407180e22d9a023c049003600b465c843d010e32a418682f507ca040c1078046810f012400d8b67005a01c665c8a29197d01ae11680da809300b400d8e011662049c01d8341166d00b600d802d0482307411f8020808f06b40c5402d8036049c127824b041e0084044401b807200b400b801b16d63804565401b81a200b400d8b6f008e14045b6822f039623bc0104047812a2d9200dc0d1005a02ec023852f0092006c035824116ba107c56040499c022b22023c1ef1c022b3a016c039002e0344016804701ea3352023c02d01a2005c0238e011681011e00b80f5005b00b4024852f0762006c1208046809303440088cb119be083457e402d81a200b4297801b009201ae1278e0115d501261208048803703442698413060200841568339042e176400d8620805b00b40f780d11afe03fc608402d83de053c05d811b041e08840108aed18a2107c63a402189a6104c211843f012d00560088bd28017001c0b2800e800f005400780070016008400b82e08017001c010801500163bf407e84171b620f1a005c015000e008401d808f1ab9001e00a82ed001601ac0078021002a0bb401683c100b601c400b802d01ce088408d818d04d6062c08c88b5034a047c4ab8953166e070c0038edc80e3005c0738cc3140a280465f8af50442046c0c68291000e05340a281c302523b72035c0150122008400a800f07820bb402d824900bd008600a8087001e005c0108b15002e32640b78d2509fa121a010c01505da021c05580211dfa01ac07e805b055236c4590402181260054176808700e2016c05780211ab234cc2658b20815f355458e84cb1a5902ae0438ca700be01ac2ac8a0315e1024e043800f002e024c64c80170119024e2ef801505da024c03880f300b501c603883e500be021c00a82f71baa0c94746813f003e2c72049c087002a357c59085771a65021e00a808701230bb40054087801e021c00b809302ce0242049c08702ce021c00a8111043e00fa048c2751805021e00a82ed001e005c005801280d73bf40ae80c31d61005600a806b01223bf407e80ab010e003c048801506ea07040358241031a016c10784111d550246007801500d6005c04e81530121021e00a806b010e0dd477e81c101fa024c055ce891935024e7718092810f0054035800f002e02740438091824e388c5f6408784ea059c604406b801e0354007801700d602ac04381271c4602445da81271cb22fca055c06b001e005c0f7805f197e331466180a78bfe088c2f385c8813b017c65c4015813a029c00a80990479029e00a809907fa380456c409d802a026400780171972017c22083b51956082c73d409981aa003a00acf07002a01ac1ba81c11936024e6bc8cd08123042c00740159e0e005201fc3fd02ce2fda00ac00f002e004e02f8078801f003c0ee8013001e037c0344013801e077400981730029004e00a803f00260d74663844f001d005601f8015051e00fc00980911aa234dc6a18329133a2c62048c03f002a004c00780911b0e00ec6c940918122003c01d8db5043e35d2048c275180900fe01f8013001e024477e80fd01263a2464c409381260d7401d8d310d920afc76a409382e6326a048c03f0026036404980911a7a24a46924091801e))) (q (q (ReplayFast.packedGroup 6 0x4667680111605020e18f82690a2e2c32020c04100a201fc002805f05da02e40938cfb0a2e09a203fc05f0082001400e85310116033467240518082109c05f8d2d008f14fc023404180fe00ac02880830082000c5664083801a2c6c0e78b0c80ff0144015807f00160014586407f80a200ac5a4807f168a060c0178083161a017c5a580a3024e17fc35e819a80ff00ac0288b45168e01fc58d8083169617fc2f385c70b920f94107822707862ba2041c02b00a200345868b45043e2cf4041805e80ff00ac0288b47168a005c0538b4b012a088457480d5078201fc76a8b3c812b378402f40518056014429f800b012a3af402f409581162c0a028c02b008e0144045800d160501460058047819a017a018c047002500ae096831b00a2025419b82b509ca0e441c985f1042200ac05286550c7200c2028c31b025a00ac19b809507920c6c02882b5026a1b0431c8505006300c43594051825a0c6c10884e3140617042e1821d06360ad4169835902ee18a421480cf0d66000c028850b0c8618e4276865b0d2e02f41608454812b0c6c15c8095016a158c1b3831b025a046427282b504260b4c6e681e0816b0c6c09683371cf6139415a854504221acc2718003058206542758582812b018c0028563017202541878567067633ca04ac02f012a081c00c40958ac600bc05a4015802a368404a80328177005c05d8af48197321c6628e1b1985032600c8c8507a22bba04fc01704c9022e02f80050306002c042c08505da0322042c0050306002c00c808507a205bc0d48bdc810b060c0058005160a060c005800502a6007400c835501090106002809e801305941dd8183018622b40af81e30012010404581610542136a04fc09f00f2059410a838301960bec58640cb8256085204fc165013e30bc02f839b17b9027e0b283bb078222b4157805c80f3001402f80bf00f2128406483d11296251c04f81a915a9032605c822305ae04640d4812515a9027e07280e30312062c091811f03d607a203cc0bf0192001402640678a6e085403983bb054e100c04f807900ce187a064c00500be02fc5ee81a9031607b41118c2f01830f0402e40bf8306002a05dc3a3013902e600c80b581aa0172059c017005e33d2058c00d19c902be00b807a815700bc64240a9802e33d41038b06814304c418d833701ca152c272409f87ae07d204dc31b160d01765888d030636325409282b90056039402e8be681330dfc006409582260032029c0d100a500de01b801d012a025e29980cc812b09246724037824e08a46728e590092340a012c025003100a61928029022e012c01b813f008a004a049c00d0031024600e8de1011d01ee0068ce6804f161c2c485490b8a0daa00ecc91004e347c00e8d0d01a2006467f8017040a33ba00ec093012a33c40138d1f0122134403d8d21003a092461d409580f60b74690409180f6348400c8127004e347c74e820f022e04fc1738d2304460b74678407b824e01ec68d83a70122006401d80030d3e045c6918013187604fc099409180f6346c1d380271a3e000c0098e9300ad01ee1748cf104ea2f92013ccff19222c3c0928091004e006403d8d1b012a34340548be4804f01ec68d802707ee12fc587409580f6024e68d8cff066a2f9203dcb0f012633fc0138c9109ce049403d829119e101ee29d820700fa01ec00c83d9081a134c20040939922009c69182270125009e61d8c91161e04940488095027e26cc0258c91024a046410780270136066204ac01f1921024e45a8b0e8033322467b80930032343a049c09319ed0246215801280330064584809102dd006604a853100322c2204acd13036e2f82049c0931a0a0cd45f0409383220e2c5f0406785120a0c0334091852e33a2047c05f190d02361118c02811709e42528238809b000c009402f83060032009cb7916a2004c5bf802f01fe2dea017c01316fe0cd45a840138002021c5c3801305522d62009c02f170a021c5c3808b081e0d94046849b070213441d08b81024e01340e0801301ca11745bb408d8116021c5c384990a6215ac5c183070a8204c4562408b96f2022c5c18b7d158a0c3c1368b5081172de429880cb16f902260b38000805f2b140968087170e0d140178b76810f005c02c801b16f60b7c00d805902862df41a5812b1589020e04c804680ef003c031c465001500e67608ca880673b0465e401580ee0032009c27516a100460988494801b3b04009800d002200cc00080d101520052019c0d100c50046068801700d90036019800d00c6004400a8afd021e332a006c013001a000477c82d100720e5457b40398002285c77c400d802600cc65580010616003402d40338026005c0368013002e331c0008ef905a21b2465640139d82020c0028013040232ea009c0051932020c00981a3197214fc1d18af4802700140418c990a7e0004073808905da052417f8013007200cc043408999722bd41878089010a3302044ccb9061e09b45e540839d821a72019c0830066022412a81868113020c01980c304aa0742043c057067e122c1ff832306c21224291828703e900e617680e70292004c24e8038810b0ae405982f480f708c40eb8e1280f3099c042839e801b3be41a1800c80e314dc1dd859e80b33b040004053802e04ea027c05f197d00fe0078c8a8017002c00d4007800e) (ReplayFast.packedGroup 5 0x54269805d0552049c74480e503e22c0c19b88b5003e0e6419a8387048608740b581f8802b04e45ed40138032001c675800716162f8c0d48061031607b402e820f004230d2008c00b0022001c58583d119f100460058011160a0cd456a4011824a0c4c01482f28017001c008800f0015004600a8017198a004400986170972013a00bc0070022005465d8013044a32a200ac0eb0027001c0078b071d822bd2008c07700220034003800a8023001c03b80110017341c0058cf48023001c00881a3015a004c0b38b388027049408c80ed011900467608cb88017001c0078bdf0716026c15c4009812e0072003c00700b20024008800b00c6005c13a82e900f500460318009002e2f7a005c00700010026031804d000f0024760800680130044004800a8023001c00b8265000e0014003800d002e33140d183c10676016a005c09f000d0026003828d0019001e03180110012001c17480aa800f004c09680110012018c003802b0152024c05c802d1cb2002a009c011001214fc0318007160a2bbc22d801900ae122c19f83ff060e0c8c1b1806b05720e0c1be806500850046031801700222c1c0428aee8023280c031822104460304005c063002e2b7c617802b186100260318ce500c62c0c01580ae800f00240038079001a002c008800700c6002403c8ce4801700440038063001201e4005802b16050046023800680170014003c00b02ca002c00384650017005c0058d0b1d82013a005c00b0022004c0d18017001a00540e484b9166d005600b800d097235e459c4013802e2c1c09682ed0856004c05c810b1cb230c2008c011002e0064583812d06260b6408b4011802e05f2005c00b0022019c00b801100fa15cc057800b1b860242008c01700e6103400d83e50a6e004476080bb0071004600b8deb160d002e03983bb001201d40978e5c8013002400580170022349458a8d3b084234e2008c465001200340058017015e02cc6848d0b0a2e0052004c00902ca060c00340098016005c0048d091a1633d40088c86802b2c1c04d812d09c5004600b841f160d002600580170012035476080330036013c28f8af48013005c008800b0012005406540098306005c1dd80090ae606340e0806f018a031c30f807080370064760809c8023004402c8035010e016400d8a2901aa006201ac00b002e342c0b28d99007603546c540118016005c0088d9b173e12b404c8d0a8023002c0448017174210ac0968b388017004400584650023022c02f812700a200140208019065201fc026805f0a86020c02e853b0782016c008822b12820bdc74e820f016e04840df82a104ba096c29280810069)) (q (ReplayFast.packedGroup 4 0xc002830901de061408d400780063afc0004005801a000e03b80030003001c002800f190a000400c80c91d8e002a000c007001e000401f8475011e134409c8bc4800b00240028007001a014c0364009801a00440048cab034632dc111855c802300140008475005e01a2004c2ed005e01a4002c0050015000e00380030012004467c8127002a002c00b801902da017408c80cd041e14e42998ee51a0200740d083a70026065a00ac0150032005e0018009019a14cc29e801d00ba008c58240158006002409380d1019a126408b811d09a9000e0048011000602c458288b5051a083c02e80210049004e0e080268013005c004804900b900260938e89002e0054009800901fa0e242f382691046153428a84a705a216842668b0c802f004c00b827515a9005e0098b02802b001c5858013825a004c18d80e5056a138c07081f10209004e18d812d002a004c00c82d90cfd005600180a10011004e093842b00620cf4359813f008a012c01e4011806e30ba001c00b0022004c00a8019002e000c0188335003601746bc8f21038204fc00f80551765007e14080c31c69006e00580110026005400180310032005c19a82491d3a2ecc10784131d55005e00d805d002e083c1108021185d006e11180178ae22f7200ac0b1144a002c00880130032) (ReplayFast.packedGroup 0 0x80050006001c184800901ba03c40c640098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24755 : (runProg 6 (evenMask 217) (s24755,get4 s24755 0) p24755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24755 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5353,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1446 96),(R Z6365 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,(R Z7263 u74 74),Z2327,Z2327⟩,Z3223⟩,⟨⟨Z628,Z5540,Z628,Z628⟩,⟨(R u96 Z1604 96),Z6588,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),Z7488,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3656⟩,⟨⟨Z993,Z5813,Z993,Z993⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6958 u70 70) u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2822,(R Z7595 u98 98),Z2822,Z2822⟩,Z4808⟩,⟨⟨(R u96 Z1245 96),Z6138,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7103,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3018,(R Z7765 u98 98),Z3018,Z3018⟩,Z5183⟩⟩,⟨⟨⟨Z262,Z5414,Z262,Z262⟩,⟨(R u21 Z1483 21),(R Z6400 u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2351 48),(R Z7404 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3261⟩,⟨⟨Z678,Z5643,Z678,Z678⟩,⟨(R u96 Z1649 96),Z6644,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,(R Z7518 u82 82),Z2628,Z2628⟩,Z3764⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5864,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z6991 u70 70),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨Z2865,Z7630,Z2865,Z2865⟩,Z4962⟩,⟨⟨Z1307,(R Z6197 u74 74),Z1307,Z1307⟩,⟨Z2189,Z7144,Z2189,Z2189⟩,⟨Z3052,Z7796,Z3052,Z3052⟩,Z5231⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5455,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1518 u85 85),Z6435,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2390 112),(R Z7434 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3343⟩,⟨⟨(R Z749 u11 11),Z5727,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u3 Z1774 3),(R Z6886 u70 70),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2673,(R Z7536 u82 82),Z2673,Z2673⟩,Z3877⟩,⟨⟨(R u21 Z1149 21),(R (R Z6045 u70 70) u82 82),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2020,(R Z7018 u70 70),Z2020,Z2020⟩,⟨Z2942,Z7704,Z2942,Z2942⟩,Z5070⟩,⟨⟨Z1360,Z6308,Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z7200 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3109,Z5259⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5484,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1561 96),Z6530,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z7460,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3510⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5759,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1850,(R (R Z6936 u70 70) u98 98),Z1850,Z1850⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7562 u82 82),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4763⟩,⟨⟨(R Z1196 u85 85),(R Z6080 u70 70),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7082 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2987,Z7732,Z2987,Z2987⟩,Z5122⟩,⟨⟨Z1404,Z6340,Z1404,Z1404⟩,⟨(R u112 Z2286 112),(R Z7219 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3156,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),Z5371,(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R u96 Z1456 96),(R Z6372 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R Z7271 u74 74),Z2333,Z2333⟩,Z3228⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5557,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1608 96),Z6600,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R Z7493 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3707⟩,⟨⟨Z1022,Z5832,Z1022,Z1022⟩,⟨Z1925,(R Z6963 u70 70),Z1925,Z1925⟩,⟨Z2833,Z7599,Z2833,Z2833⟩,Z4854⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6148,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2144,(R Z7118 u98 98),Z2144,Z2144⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7770,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5188⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5423,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1489,(R Z6409 u98 98),Z1489,Z1489⟩,⟨(R u48 Z2361 48),(R Z7409 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z697,Z5658,Z697,Z697⟩,⟨(R u96 Z1654 96),Z6664,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,(R (R Z7522 u82 82) u98 98),Z2648,Z2648⟩,Z3831⟩,⟨⟨(R u21 Z1103 21),Z5871,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1989,(R (R Z6995 u70 70) u98 98),Z1989,Z1989⟩,⟨Z2891,(R Z7690 u98 98),Z2891,Z2891⟩,Z5058⟩,⟨⟨Z1315,(R Z6206 u74 74),Z1315,Z1315⟩,⟨(R Z2212 u11 11),Z7152,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3060,Z7804,Z3060,Z3060⟩,Z5236⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5460,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z6448,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R Z7444 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩,⟨⟨Z774,Z5738,Z774,Z774⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6891 u70 70) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2677 u115 115),(R Z7540 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3881⟩,⟨⟨(R u21 Z1160 21),(R Z6050 u70 70),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2027,(R Z7025 u70 70),Z2027,Z2027⟩,⟨Z2962,Z7709,Z2962,Z2962⟩,Z5088⟩,⟨⟨Z1375,Z6314,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5263⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5496,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),(R Z6540 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z7466,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3578⟩,⟨⟨Z941,Z5779,Z941,Z941⟩,⟨(R u68 Z1863 68),(R Z6940 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2795,Z7580,Z2795,Z2795⟩,Z4775⟩,⟨⟨(R Z1200 u85 85),(R Z6102 u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,(R Z7087 u82 82),Z2084,Z2084⟩,⟨Z2991,(R Z7737 u98 98),Z2991,Z2991⟩,Z5141⟩,⟨⟨(R u32 Z1414 32),Z6348,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2303,(R (R Z7238 u74 74) u98 98),Z2303,Z2303⟩,Z3165,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z5386,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u21 Z1471 21),(R Z6385 u82 82),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2340,(R Z7287 u74 74),Z2340,Z2340⟩,Z3235⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5569,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z6608,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R Z7498 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨(R Z1037 u82 82),Z5837,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u54 Z1932 54),(R Z6970 u70 70),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2838 u115 115),Z7606,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4916⟩,⟨⟨Z1284,Z6162,Z1284,Z1284⟩,⟨Z2153,(R Z7130 u98 98),Z2153,Z2153⟩,⟨Z3035,Z7778,Z3035,Z3035⟩,Z5213⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5429,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1505,Z6416,Z1505,Z1505⟩,⟨(R u112 Z2375 112),Z7414,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z720 u74 74),Z5684,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1723,Z6692,Z1723,Z1723⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7527 u82 82) u98 98),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3860⟩,⟨⟨(R u54 Z1114 54),(R Z5914 u98 98),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1993,(R Z7001 u70 70),Z1993,Z1993⟩,⟨(R u113 Z2927 113),(R Z7695 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5062⟩,⟨⟨Z1337,(R Z6230 u74 74),Z1337,Z1337⟩,⟨Z2226,(R (R Z7188 u74 74) u82 82),Z2226,Z2226⟩,⟨Z3078,Z7819,Z3078,Z3078⟩,Z5243⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5467,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1534 32),Z6502,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),(R Z7450 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5745,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R (R Z6902 u70 70) u74 74),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7545 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨Z1167,(R (R Z6064 u70 70) u98 98),Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z7040 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7714,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5098⟩,⟨⟨(R u75 Z1389 75),Z6320,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2261 48),(R (R Z7209 u74 74) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3145,Z5267⟩⟩,⟨⟨⟨Z565,Z5503,Z565,Z565⟩,⟨(R u32 Z1580 32),(R Z6560 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),Z7472,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3614⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5792,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6948 u70 70) u82 82),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7585,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4782⟩,⟨⟨(R u32 Z1215 32),(R Z6116 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7092 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2995,(R Z7747 u98 98),Z2995,Z2995⟩,Z5145⟩,⟨⟨(R u32 Z1424 32),(R Z6357 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2310,(R Z7244 u74 74),Z2310,Z2310⟩,(R u54 Z3176 54),Z5308⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5408,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u21 Z1477 21),(R Z6390 u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2344,(R Z7400 u82 82),Z2344,Z2344⟩,Z3252⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5584,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z6628,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2515 113),(R Z7513 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5857,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1941 54),(R Z6985 u70 70),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 Z2843 54),Z7614,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4934⟩,⟨⟨(R Z1302 u81 81),(R Z6174 u74 74),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2162,(R Z7135 u98 98),Z2162,Z2162⟩,⟨(R Z3047 u115 115),Z7792,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5221⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5440,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1514 u85 85),Z6422,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2386 112),Z7419,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨Z739,Z5706,Z739,Z739⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6704,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2669,(R Z7531 u82 82),Z2669,Z2669⟩,Z3864⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5946,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2014,(R Z7008 u70 70),Z2014,Z2014⟩,⟨(R u113 Z2934 113),Z7699,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z5066⟩,⟨⟨(R Z1356 u74 74),(R Z6296 u82 82),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u75 Z2230 75),(R Z7193 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3103,Z7851,Z3103,Z3103⟩,Z5253⟩⟩,⟨⟨⟨Z472,Z5477,Z472,Z472⟩,⟨(R u96 Z1549 96),Z6512,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7454,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5750,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1830,(R (R Z6909 u70 70) u74 74),Z1830,Z1830⟩,⟨(R u54 Z2749 54),(R Z7550 u82 82),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4753⟩,⟨⟨Z1191,(R Z6068 u70 70),Z1191,Z1191⟩,⟨(R u48 Z2050 48),Z7069,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2983,Z7722,Z2983,Z2983⟩,Z5106⟩,⟨⟨(R u75 Z1400 75),Z6326,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2275 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3152,Z5281⟩⟩,⟨⟨⟨(R u75 (R u68 Z600 68) 75),Z5521,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1600 96),Z6572,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z7478,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5807,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R (R Z6952 u70 70) u82 82),Z1899,Z1899⟩,⟨Z2815,(R Z7590 u98 98),Z2815,Z2815⟩,Z4802⟩,⟨⟨(R u96 Z1232 96),(R Z6130 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),(R Z7097 u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,(R Z7755 u98 98),Z2999,Z2999⟩,Z5167⟩,⟨⟨(R u32 Z1431 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R Z7257 u74 74),Z2314,Z2314⟩,(R Z3208 u118 118),Z5323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5359,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1450 96),(R Z6366 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,(R Z7264 u74 74),Z2328,Z2328⟩,Z3224⟩,⟨⟨Z634,Z5541,Z634,Z634⟩,⟨(R u96 Z1605 96),Z6592,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R Z7490 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3680⟩,⟨⟨Z1002,Z5814,Z1002,Z1002⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6960 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2823,(R Z7596 u98 98),Z2823,Z2823⟩,Z4809⟩,⟨⟨Z1254,Z6140,Z1254,Z1254⟩,⟨Z2136,Z7104,Z2136,Z2136⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7767 u98 98),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5184⟩⟩,⟨⟨⟨Z263,Z5415,Z263,Z263⟩,⟨(R u21 Z1484 21),Z6405,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2352 48),(R Z7405 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3262⟩,⟨⟨Z679,Z5648,Z679,Z679⟩,⟨(R u96 Z1650 96),Z6648,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,(R Z7519 u82 82),Z2645,Z2645⟩,Z3827⟩,⟨⟨(R u21 Z1100 21),Z5866,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R Z6992 u70 70) u98 98),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨Z2872,Z7631,Z2872,Z2872⟩,Z5007⟩,⟨⟨Z1309,(R Z6198 u74 74),Z1309,Z1309⟩,⟨Z2192,Z7145,Z2192,Z2192⟩,⟨Z3054,Z7797,Z3054,Z3054⟩,Z5232⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5456,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z6436,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),Z7435,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨(R u75 Z761 75),Z5730,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u3 Z1783 3),(R (R Z6887 u70 70) u82 82),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2674,(R Z7537 u82 82),Z2674,Z2674⟩,Z3878⟩,⟨⟨(R u21 Z1151 21),(R (R Z6046 u70 70) u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2022,(R Z7021 u70 70),Z2022,Z2022⟩,⟨Z2946,Z7705,Z2946,Z2946⟩,Z5071⟩,⟨⟨Z1364,(R Z6310 u98 98),Z1364,Z1364⟩,⟨(R u48 Z2247 48),(R Z7201 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3115,Z5260⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5486,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1573 32),Z6532,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),Z7461,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3515⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5764,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1852,(R Z6937 u70 70),Z1852,Z1852⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7563 u82 82),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4769⟩,⟨⟨(R Z1197 u85 85),(R Z6088 u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2071 112),(R Z7084 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7733 u98 98),Z2988,Z2988⟩,Z5127⟩,⟨⟨(R u75 Z1405 75),Z6342,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2287 112),(R Z7220 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3157,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),Z5372,(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u96 Z1457 96),(R Z6374 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2334,(R Z7274 u74 74),Z2334,Z2334⟩,Z3229⟩,⟨⟨Z647,Z5562,Z647,Z647⟩,⟨(R u32 Z1628 32),Z6602,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R Z7494 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨(R u68 Z1023 68),Z5833,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u54 Z1927 54),(R Z6964 u70 70),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2834 u115 115),Z7601,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4868⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6156,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2145,Z7120,Z2145,Z2145⟩,⟨Z3028,Z7772,Z3028,Z3028⟩,Z5197⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5424,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1499,(R Z6410 u98 98),Z1499,Z1499⟩,⟨(R u48 Z2362 48),(R Z7410 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z707,Z5661,Z707,Z707⟩,⟨(R u96 Z1655 96),Z6668,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7523 u82 82) u98 98),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3832⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5883,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1990,(R (R Z6997 u70 70) u98 98),Z1990,Z1990⟩,⟨(R Z2892 u118 118),(R Z7691 u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5059⟩,⟨⟨Z1316,(R Z6212 u74 74),Z1316,Z1316⟩,⟨(R Z2214 u11 11),Z7156,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3061,Z7815,Z3061,Z3061⟩,Z5239⟩⟩,⟨⟨⟨Z353,Z5461,Z353,Z353⟩,⟨(R u32 Z1531 32),(R Z6494 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R Z7445 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨Z777,Z5739,Z777,Z777⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6894 u70 70),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2678 u115 115),(R Z7542 u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3882⟩,⟨⟨(R u21 Z1161 21),(R Z6051 u70 70),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2028,(R Z7026 u70 70),Z2028,Z2028⟩,⟨Z2965,Z7710,Z2965,Z2965⟩,Z5091⟩,⟨⟨Z1378,Z6315,Z1378,Z1378⟩,⟨(R u48 Z2255 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5264⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5497,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),(R Z6544 u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),Z7468,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3589⟩,⟨⟨(R u3 Z942 3),Z5784,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1865 u98 98),(R Z6942 u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2796,Z7581,Z2796,Z2796⟩,Z4779⟩,⟨⟨(R u32 Z1206 32),Z6110,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7088 u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2992,(R Z7739 u98 98),Z2992,Z2992⟩,Z5142⟩,⟨⟨(R u32 Z1418 32),(R Z6349 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2305,(R Z7239 u74 74),Z2305,Z2305⟩,(R u54 Z3166 54),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5388,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u21 Z1474 21),(R Z6387 u82 82),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2341,(R Z7288 u74 74),Z2341,Z2341⟩,Z3236⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5571,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z6616,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),(R Z7499 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3741⟩,⟨⟨(R u21 Z1044 21),Z5848,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1934 54),(R (R Z6982 u70 70) u98 98),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2839 u115 115),Z7609,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4926⟩,⟨⟨Z1287,Z6164,Z1287,Z1287⟩,⟨Z2156,(R Z7131 u98 98),Z2156,Z2156⟩,⟨Z3037,Z7780,Z3037,Z3037⟩,Z5217⟩⟩,⟨⟨⟨Z308,Z5430,Z308,Z308⟩,⟨Z1508,Z6418,Z1508,Z1508⟩,⟨(R u112 Z2376 112),Z7415,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5698,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6696,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2666,(R (R Z7528 u82 82) u98 98),Z2666,Z2666⟩,Z3861⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5922,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1996,(R Z7003 u70 70),Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z7696 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z5063⟩,⟨⟨Z1340,(R Z6293 u82 82),Z1340,Z1340⟩,⟨Z2227,(R Z7189 u74 74),Z2227,Z2227⟩,⟨Z3080,Z7827,Z3080,Z3080⟩,Z5244⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5469,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1535 32),Z6504,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7451 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5746,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,(R (R (R Z6903 u70 70) u74 74) u82 82),Z1820,Z1820⟩,⟨(R u113 Z2724 113),(R Z7546 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3886⟩,⟨⟨Z1173,(R Z6065 u70 70),Z1173,Z1173⟩,⟨(R u48 Z2041 48),(R Z7045 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7717,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5100⟩,⟨⟨(R u75 Z1394 75),Z6321,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2269 112),(R (R Z7211 u74 74) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3146,Z5272⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u11 11),Z5504,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1581 32),(R Z6564 u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),Z7473,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3615⟩,⟨⟨Z967,Z5794,Z967,Z967⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6949 u70 70) u82 82) u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7586,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4783⟩,⟨⟨(R u32 Z1218 32),Z6118,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z7093 u82 82),Z2110,Z2110⟩,⟨Z2996,(R Z7748 u98 98),Z2996,Z2996⟩,Z5146⟩,⟨⟨(R u32 Z1425 32),(R Z6358 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,(R Z7247 u74 74),Z2311,Z2311⟩,Z3181,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5410,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u21 Z1480 21),(R Z6392 u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2345,(R (R Z7401 u82 82) u98 98),Z2345,Z2345⟩,Z3258⟩,⟨⟨Z671,Z5585,Z671,Z671⟩,⟨(R u96 Z1646 96),Z6632,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7514 u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3761⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5858,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),(R Z6986 u70 70),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2844 54),Z7615,(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4935⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6182 u74 74),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2183 u98 98),(R Z7136 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3049 u115 115),Z7793,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5222⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5443,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1515,Z6424,Z1515,Z1515⟩,⟨(R u112 Z2387 112),Z7420,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨Z740,Z5712,Z740,Z740⟩,⟨Z1765,Z6708,Z1765,Z1765⟩,⟨Z2670,(R Z7532 u82 82),Z2670,Z2670⟩,Z3874⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),Z5951,(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z2015,(R Z7009 u70 70),Z2015,Z2015⟩,⟨(R u113 Z2936 113),Z7701,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5067⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z6297,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u75 Z2231 75),(R Z7194 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3104,Z5254⟩⟩,⟨⟨⟨Z475,Z5478,Z475,Z475⟩,⟨(R u96 Z1556 96),Z6520,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z7455,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5751,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1839,(R (R Z6916 u70 70) u74 74),Z1839,Z1839⟩,⟨(R u54 Z2750 54),(R Z7551 u82 82),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4754⟩,⟨⟨Z1192,(R Z6072 u70 70),Z1192,Z1192⟩,⟨(R u112 Z2058 112),Z7075,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7727,Z2984,Z2984⟩,Z5107⟩,⟨⟨Z1401,Z6328,Z1401,Z1401⟩,⟨(R u112 Z2279 112),(R Z7216 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3153,Z5283⟩⟩,⟨⟨⟨Z618,Z5529,Z618,Z618⟩,⟨(R u96 Z1601 96),Z6574,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z7484,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5809,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1900,(R (R Z6953 u70 70) u82 82),Z1900,Z1900⟩,⟨Z2816,(R Z7591 u98 98),Z2816,Z2816⟩,Z4804⟩,⟨⟨(R u96 Z1235 96),(R Z6132 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7098,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3005,(R Z7757 u98 98),Z3005,Z3005⟩,Z5173⟩,⟨⟨(R u32 Z1432 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z7258 u74 74),Z2315,Z2315⟩,(R Z3210 u118 118),Z5330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5360,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1451 96),(R Z6367 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,(R Z7265 u74 74),Z2329,Z2329⟩,Z3225⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5547,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z6596,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R (R Z7491 u82 82) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3684⟩,⟨⟨(R Z1014 u4 4),Z5816,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6961 u70 70) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2827,Z7597,Z2827,Z2827⟩,Z4811⟩,⟨⟨Z1255,Z6142,Z1255,Z1255⟩,⟨Z2138,Z7105,Z2138,Z2138⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7768 u98 98),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5185⟩⟩,⟨⟨⟨Z267,Z5416,Z267,Z267⟩,⟨Z1485,Z6407,Z1485,Z1485⟩,⟨(R u48 Z2359 48),(R Z7407 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3264⟩,⟨⟨Z694,Z5650,Z694,Z694⟩,⟨(R u96 Z1651 96),Z6652,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2646,(R Z7520 u82 82),Z2646,Z2646⟩,Z3829⟩,⟨⟨(R u21 Z1101 21),Z5867,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,(R (R Z6993 u70 70) u98 98),Z1977,Z1977⟩,⟨(R Z2888 u118 118),(R Z7688 u98 98),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z5054⟩,⟨⟨Z1312,(R Z6199 u74 74),Z1312,Z1312⟩,⟨Z2201,Z7146,Z2201,Z2201⟩,⟨Z3055,Z7799,Z3055,Z3055⟩,Z5233⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5458,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),Z6444,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),Z7436,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩,⟨⟨(R u75 Z767 75),Z5733,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6888 u70 70),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R Z2675 u115 115),(R Z7538 u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3879⟩,⟨⟨(R u21 Z1152 21),(R (R Z6048 u70 70) u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2024,(R Z7023 u70 70),Z2024,Z2024⟩,⟨Z2958,Z7706,Z2958,Z2958⟩,Z5072⟩,⟨⟨Z1369,(R Z6312 u98 98),Z1369,Z1369⟩,⟨(R u48 Z2248 48),(R (R Z7202 u74 74) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3121,Z5261⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5487,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1574 32),(R Z6533 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),Z7462,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5775,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1853 68),(R Z6938 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7578 u98 98),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4771⟩,⟨⟨(R Z1198 u85 85),(R Z6096 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2073 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2989,(R Z7734 u98 98),Z2989,Z2989⟩,Z5139⟩,⟨⟨(R u75 Z1406 75),Z6344,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2295,(R Z7224 u74 74),Z2295,Z2295⟩,Z3158,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),Z5376,(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u96 Z1458 96),(R Z6376 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2338,(R Z7277 u74 74),Z2338,Z2338⟩,Z3233⟩,⟨⟨Z654,Z5563,Z654,Z654⟩,⟨(R u32 Z1629 32),Z6604,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R Z7495 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨Z1024,Z5835,Z1024,Z1024⟩,⟨(R u54 Z1930 54),(R Z6965 u70 70),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2835 u115 115),Z7602,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4904⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6158,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2146,(R Z7128 u98 98),Z2146,Z2146⟩,⟨Z3031,Z7773,Z3031,Z3031⟩,Z5203⟩⟩,⟨⟨⟨Z300,Z5427,Z300,Z300⟩,⟨Z1502,(R Z6412 u98 98),Z1502,Z1502⟩,⟨(R u48 Z2363 48),Z7412,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5668,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1656 96),Z6670,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7524 u82 82) u98 98),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3858⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z5887 u74 74),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1991,(R (R Z6999 u70 70) u98 98),Z1991,Z1991⟩,⟨(R u113 Z2921 113),(R Z7693 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5060⟩,⟨⟨Z1317,(R Z6218 u74 74),Z1317,Z1317⟩,⟨Z2217,Z7157,Z2217,Z2217⟩,⟨Z3075,Z7816,Z3075,Z3075⟩,Z5240⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5462,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1532 32),(R Z6496 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7446 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5743,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6895 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2679 u115 115),(R Z7543 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3883⟩,⟨⟨(R u21 Z1163 21),(R Z6058 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2032 48),(R Z7032 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7711,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5093⟩,⟨⟨(R Z1383 u11 11),Z6316,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2259 48),(R (R Z7207 u74 74) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5265⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5499,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1578 32),(R Z6548 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),Z7470,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3591⟩,⟨⟨(R u3 Z944 3),Z5785,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1871,(R Z6943 u70 70),Z1871,Z1871⟩,⟨Z2797,Z7582,Z2797,Z2797⟩,Z4780⟩,⟨⟨(R u32 Z1209 32),(R Z6114 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7089 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2993,(R Z7741 u98 98),Z2993,Z2993⟩,Z5143⟩,⟨⟨(R u32 Z1419 32),(R Z6351 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R Z7240 u74 74),Z2306,Z2306⟩,(R u54 Z3167 54),Z5306⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5404,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u21 Z1475 21),(R Z6388 u82 82),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2342,(R Z7289 u74 74),Z2342,Z2342⟩,Z3248⟩,⟨⟨(R Z667 u73 73),Z5581,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z6620,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2507 113),(R Z7500 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5849,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1936 54),(R Z6983 u70 70),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2840,Z7611,Z2840,Z2840⟩,Z4932⟩,⟨⟨Z1293,Z6166,Z1293,Z1293⟩,⟨Z2158,(R Z7133 u98 98),Z2158,Z2158⟩,⟨Z3044,Z7781,Z3044,Z3044⟩,Z5219⟩⟩,⟨⟨⟨Z309,Z5432,Z309,Z309⟩,⟨Z1511,Z6420,Z1511,Z1511⟩,⟨(R u112 Z2378 112),Z7416,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5702,Z724,Z724⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6698,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2667,(R (R Z7529 u82 82) u98 98),Z2667,Z2667⟩,Z3862⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5930,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2002,(R Z7005 u70 70),Z2002,Z2002⟩,⟨(R u113 Z2930 113),Z7697,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5064⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z6294 u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u75 Z2228 75),(R Z7191 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3087,Z7828,Z3087,Z3087⟩,Z5245⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5473,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1546 96),Z6506,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2427 u175 175),(R Z7452 u98 98),(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5747,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,(R (R Z6904 u70 70) u74 74),Z1821,Z1821⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7548 u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4736⟩,⟨⟨Z1180,(R Z6066 u70 70),Z1180,Z1180⟩,⟨(R u48 Z2047 48),(R Z7052 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2978,Z7719,Z2978,Z2978⟩,Z5103⟩,⟨⟨Z1395,Z6323,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3147,Z5277⟩⟩,⟨⟨⟨(R Z591 u4 4),Z5505,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1582 32),(R Z6568 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),Z7476,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3616⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5803,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6950 u70 70) u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7588 u98 98),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4799⟩,⟨⟨(R u32 Z1219 32),Z6120,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z7094 u82 82),Z2115,Z2115⟩,⟨Z2997,(R Z7752 u98 98),Z2997,Z2997⟩,Z5147⟩,⟨⟨(R u32 Z1426 32),(R Z6359 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,(R (R Z7249 u74 74) u98 98),Z2312,Z2312⟩,Z3191,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5411,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u21 Z1481 21),(R Z6396 u82 82),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2349 48),(R Z7402 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3259⟩,⟨⟨Z676,Z5603,Z676,Z676⟩,⟨(R u96 Z1647 96),Z6637,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2550 113),(R Z7515 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3762⟩,⟨⟨Z1095,Z5860,Z1095,Z1095⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6988 u70 70),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 Z2852 54),Z7617,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4952⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6184 u74 74),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2184 u74 74) u98 98),Z7139,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z3050 u115 115),Z7794,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5224⟩⟩,⟨⟨⟨Z320,Z5450,Z320,Z320⟩,⟨(R Z1516 u85 85),Z6428,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2388 112),Z7421,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R Z745 u11 11),Z5716,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1770,Z6710,Z1770,Z1770⟩,⟨Z2671,(R Z7533 u82 82),Z2671,Z2671⟩,Z3875⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R Z6034 u70 70) u74 74),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨Z2016,(R Z7010 u70 70),Z2016,Z2016⟩,⟨(R u113 Z2937 113),Z7702,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z5068⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z6298,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u75 Z2235 75),(R Z7195 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3105,Z5256⟩⟩,⟨⟨⟨Z478,Z5479,Z478,Z478⟩,⟨(R u96 Z1557 96),Z6524,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7458,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3465⟩,⟨⟨Z894,Z5757,Z894,Z894⟩,⟨(R Z1840 u4 4),(R (R Z6932 u70 70) u82 82),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u54 Z2754 54),(R Z7553 u82 82),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4757⟩,⟨⟨Z1193,(R Z6074 u70 70),Z1193,Z1193⟩,⟨(R u112 Z2061 112),Z7076,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7728,Z2985,Z2985⟩,Z5110⟩,⟨⟨(R u75 Z1402 75),Z6334,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2280 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3154,Z5287⟩⟩,⟨⟨⟨Z621,Z5531,Z621,Z621⟩,⟨(R u96 Z1602 96),Z6576,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),Z7486,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩,⟨⟨Z989,Z5811,Z989,Z989⟩,⟨Z1911,(R (R Z6955 u70 70) u82 82),Z1911,Z1911⟩,⟨Z2817,(R Z7593 u98 98),Z2817,Z2817⟩,Z4805⟩,⟨⟨(R u96 Z1236 96),Z6134,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7099,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3006,(R Z7758 u98 98),Z3006,Z3006⟩,Z5178⟩,⟨⟨(R u96 Z1440 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2319,(R Z7261 u74 74),Z2319,Z2319⟩,Z3211,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z5368,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u96 Z1452 96),(R Z6368 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R Z7270 u74 74),Z2332,Z2332⟩,Z3226⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5548,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),Z6598,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z7492 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3688⟩,⟨⟨(R u68 Z1021 68),Z5828,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1924,(R Z6962 u70 70),Z1924,Z1924⟩,⟨Z2828,Z7598,Z2828,Z2828⟩,Z4817⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6144,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2141,Z7106,Z2141,Z2141⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7769,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5186⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5422,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1486 21),Z6408,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2360 48),(R Z7408 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z695,Z5651,Z695,Z695⟩,⟨(R u96 Z1653 96),Z6660,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,(R Z7521 u82 82),Z2647,Z2647⟩,Z3830⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5869,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1981,(R (R Z6994 u70 70) u98 98),Z1981,Z1981⟩,⟨(R Z2890 u118 118),(R Z7689 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5057⟩,⟨⟨Z1313,(R Z6202 u74 74),Z1313,Z1313⟩,⟨Z2203,Z7149,Z2203,Z2203⟩,⟨Z3056,Z7802,Z3056,Z3056⟩,Z5234⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5459,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1522 32),Z6446,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),Z7438,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3395⟩,⟨⟨(R u75 Z768 75),Z5734,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1796,(R Z6890 u70 70),Z1796,Z1796⟩,⟨(R Z2676 u115 115),(R Z7539 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3880⟩,⟨⟨(R u21 Z1159 21),(R Z6049 u70 70),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2025,(R Z7024 u70 70),Z2025,Z2025⟩,⟨Z2959,Z7708,Z2959,Z2959⟩,Z5083⟩,⟨⟨Z1373,Z6313,Z1373,Z1373⟩,⟨(R u48 Z2249 48),(R (R Z7204 u74 74) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5262⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5495,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),(R Z6538 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),Z7465,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3572⟩,⟨⟨Z936,Z5776,Z936,Z936⟩,⟨(R u68 Z1854 68),(R Z6939 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2787,Z7579,Z2787,Z2787⟩,Z4773⟩,⟨⟨Z1199,(R Z6100 u70 70),Z1199,Z1199⟩,⟨Z2083,(R Z7086 u82 82),Z2083,Z2083⟩,⟨Z2990,(R Z7735 u98 98),Z2990,Z2990⟩,Z5140⟩,⟨⟨Z1408,Z6346,Z1408,Z1408⟩,⟨Z2300,(R Z7226 u74 74),Z2300,Z2300⟩,(R u54 Z3163 54),Z5303⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5381,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨Z1466,(R Z6380 u82 82),Z1466,Z1466⟩,⟨Z2339,(R Z7280 u74 74),Z2339,Z2339⟩,Z3234⟩,⟨⟨Z660,Z5564,Z660,Z660⟩,⟨(R u32 Z1631 32),Z6606,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2484 112),(R Z7497 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R u68 Z1025 68),Z5836,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1931,(R Z6968 u70 70),Z1931,Z1931⟩,⟨(R Z2836 u115 115),Z7605,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4910⟩,⟨⟨Z1281,Z6160,Z1281,Z1281⟩,⟨Z2151,(R Z7129 u98 98),Z2151,Z2151⟩,⟨Z3032,Z7775,Z3032,Z3032⟩,Z5211⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5428,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1504,Z6414,Z1504,Z1504⟩,⟨(R u48 Z2364 48),(R Z7413 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5669,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1658 96),Z6672,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7525 u82 82) u98 98),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3859⟩,⟨⟨(R u54 Z1113 54),Z5895,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1992,(R (R Z7000 u70 70) u98 98),Z1992,Z1992⟩,⟨(R u113 Z2924 113),(R Z7694 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5061⟩,⟨⟨Z1327,(R Z6220 u74 74),Z1327,Z1327⟩,⟨(R u75 Z2224 75),Z7159,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3077,Z7817,Z3077,Z3077⟩,Z5242⟩⟩,⟨⟨⟨Z377,Z5464,Z377,Z377⟩,⟨(R u32 Z1533 32),Z6500,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R Z7447 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5744,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6898 u70 70),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2718 113),(R Z7544 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3884⟩,⟨⟨(R u21 Z1164 21),(R (R Z6062 u70 70) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2035 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7712,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5097⟩,⟨⟨(R Z1385 u11 11),Z6318,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2260 48),(R (R Z7208 u74 74) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3133,Z5266⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5501,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),(R Z6556 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2460 48),Z7471,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3596⟩,⟨⟨(R u3 Z953 3),Z5787,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1873,(R (R Z6946 u70 70) u82 82),Z1873,Z1873⟩,⟨Z2807,Z7584,Z2807,Z2807⟩,Z4781⟩,⟨⟨(R u32 Z1210 32),(R Z6115 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7091 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2994,(R Z7742 u98 98),Z2994,Z2994⟩,Z5144⟩,⟨⟨(R u32 Z1420 32),(R Z6352 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2308,(R Z7242 u74 74),Z2308,Z2308⟩,(R u54 Z3175 54),Z5307⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5405,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1476,(R Z6389 u82 82),Z1476,Z1476⟩,⟨Z2343,(R Z7398 u82 82),Z2343,Z2343⟩,Z3251⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5582,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z6624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2508 113),(R (R Z7512 u82 82) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3759⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5853,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1937,(R Z6984 u70 70),Z1937,Z1937⟩,⟨(R u54 Z2841 54),Z7612,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4933⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6168,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2159,(R Z7134 u98 98),Z2159,Z2159⟩,⟨(R Z3046 u115 115),Z7783,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5220⟩⟩,⟨⟨⟨Z310,Z5439,Z310,Z310⟩,⟨(R Z1513 u85 85),Z6421,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2385 112),Z7417,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨Z738,Z5705,Z738,Z738⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6700,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2668,(R (R Z7530 u82 82) u98 98),Z2668,Z2668⟩,Z3863⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),Z5938,(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z2009,(R Z7007 u70 70),Z2009,Z2009⟩,⟨(R u113 Z2933 113),Z7698,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5065⟩,⟨⟨(R Z1355 u82 82),(R Z6295 u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2229,(R (R Z7192 u74 74) u98 98),Z2229,Z2229⟩,⟨Z3101,Z7829,Z3101,Z3101⟩,Z5247⟩⟩,⟨⟨⟨Z471,Z5476,Z471,Z471⟩,⟨(R u96 Z1548 96),Z6508,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z7453,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5748,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1824,(R (R Z6906 u70 70) u74 74),Z1824,Z1824⟩,⟨(R u54 Z2748 54),(R Z7549 u82 82),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4751⟩,⟨⟨Z1181,(R Z6067 u70 70),Z1181,Z1181⟩,⟨(R u48 Z2048 48),(R Z7068 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,Z7720,Z2979,Z2979⟩,Z5104⟩,⟨⟨(R u75 Z1398 75),Z6324,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2274 112),(R (R Z7213 u74 74) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3150,Z5280⟩⟩,⟨⟨⟨(R u75 (R u68 Z599 68) 75),Z5508,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1599 96),Z6570,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z7477,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3617⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5805,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6951 u70 70) u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7589 u98 98),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4800⟩,⟨⟨(R u32 Z1221 32),Z6128,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z7096,Z2121,Z2121⟩,⟨Z2998,(R Z7753 u98 98),Z2998,Z2998⟩,Z5160⟩,⟨⟨(R u32 Z1430 32),(R Z6360 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,(R (R Z7256 u74 74) u98 98),Z2313,Z2313⟩,(R Z3206 u118 118),Z5316⟩⟩⟩,⟨⟨⟨⟨Z261,Z5413,Z261,Z261⟩,⟨Z1482,(R Z6398 u82 82),Z1482,Z1482⟩,⟨(R u48 Z2350 48),(R Z7403 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3260⟩,⟨⟨Z677,Z5640,Z677,Z677⟩,⟨(R u96 Z1648 96),Z6640,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),(R Z7516 u82 82),(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3763⟩,⟨⟨(R u21 Z1096 21),Z5863,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z6990 u70 70),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u54 Z2853 54),Z7627,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4955⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6190 u74 74),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2188 u74 74) u98 98),Z7141,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3051 u115 115),Z7795,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5230⟩⟩,⟨⟨⟨Z346,Z5454,Z346,Z346⟩,⟨(R Z1517 u85 85),Z6433,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2389 112),Z7422,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3340⟩,⟨⟨(R Z747 u11 11),Z5720,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u3 Z1772 3),Z6712,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2672,(R Z7535 u82 82),Z2672,Z2672⟩,Z3876⟩,⟨⟨Z1148,(R Z6042 u70 70),Z1148,Z1148⟩,⟨Z2019,(R Z7014 u70 70),Z2019,Z2019⟩,⟨(R u113 Z2939 113),Z7703,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z5069⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z6306,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2236,(R Z7196 u74 74),Z2236,Z2236⟩,Z3108,Z5258⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5480,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1558 96),Z6528,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z7459,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3467⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5758,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z1843 u4 4),(R Z6933 u70 70),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7561 u82 82),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4760⟩,⟨⟨(R Z1195 u85 85),(R Z6076 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2064 112),Z7080,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2986,Z7729,Z2986,Z2986⟩,Z5116⟩,⟨⟨(R u75 Z1403 75),Z6338,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2281 112),(R Z7218 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3155,Z5289⟩⟩,⟨⟨⟨Z622,Z5537,Z622,Z622⟩,⟨(R u96 Z1603 96),Z6580,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z7487,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3652⟩,⟨⟨Z991,Z5812,Z991,Z991⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6956 u70 70) u82 82),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2821,(R Z7594 u98 98),Z2821,Z2821⟩,Z4806⟩,⟨⟨(R u96 Z1242 96),Z6136,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7100,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3009,(R Z7763 u98 98),Z3009,Z3009⟩,Z5179⟩,⟨⟨(R u96 Z1444 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2326,(R Z7262 u74 74),Z2326,Z2326⟩,Z3222,Z5337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24755 ok24755)
