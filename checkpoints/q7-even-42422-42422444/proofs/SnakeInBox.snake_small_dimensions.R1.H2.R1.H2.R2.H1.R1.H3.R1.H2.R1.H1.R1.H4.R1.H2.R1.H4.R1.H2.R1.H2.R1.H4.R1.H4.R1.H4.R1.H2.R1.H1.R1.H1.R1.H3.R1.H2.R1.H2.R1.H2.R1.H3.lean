import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s32507 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372062965723380514840) (lf 1138821) (lf 1138821)) (node (lf 11879702671) (lf 1157536164438687758) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 765690004797308942) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 9003083054849314373668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046280383705464964) (lf 9372062976718496792620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639145) (lf 891802896977936420) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 9002956941965119864846) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 1108013059601662002) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 9371900852629469298742) (lf 3691192343) (lf 3691192343)) (node (lf 1548465) (lf 1157560357452955718) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 8781541973183208931348) (lf 8389369941) (lf 8389369941)) (lf 2105585)) (node (node (lf 99517413531813) (lf 9372081009808703979598) (lf 99517413531813) (lf 99517413531813)) (node (lf 49483258363979) (lf 1098955282677153804) (lf 49483258363979) (lf 49483258363979)) (node (lf 16443547845) (lf 1107994367903711254) (lf 16443547845) (lf 16443547845)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 9372026940224896368670) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 1157518572655034388) (lf 11879702701) (lf 11879702701)) (node (lf 6040502355) (lf 7748371179367729233934) (lf 6040502355) (lf 6040502355)) (node (lf 16846315731) (lf 9002893906963499352106) (lf 16846315731) (lf 16846315731))) (node (node (lf 783713206245908618) (lf 8043708253324154880046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001394393259) (lf 882798996258062378) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568621101254) (lf 882786895388655636) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69277487677498) (lf 9224317900536851087428) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 12550643859) (lf 9150512904345811009594) (lf 12550643859) (lf 12550643859)) (node (lf 46184589230149) (lf 1157555960211685458) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087631) (lf 9076870022348193775636) (lf 6376087631) (lf 6376087631)) (lf 3473689)) (node (node (lf 1333096279248805924) (lf 9372026973210245202010) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 51132458688581) (lf 9002776796880513089548) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621449384) (lf 1126027458379579414) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359103))) (node (node (node (lf 109962438312068) (lf 9150422822457658785832) (lf 109962438312068) (lf 109962438312068)) (node (lf 31339638579237) (lf 1157560354097512468) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 882783596854001678) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 9002956957358282653738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 9372062977818008420398) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 107762944606258) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 8781388850795878055956) (lf 14564368537) (lf 14564368537)) (node (lf 16980599029) (lf 9003056051943247773766) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 9371873840927309676616) (lf 1286173) (lf 1286173)) (node (lf 5302198343) (lf 5460875833932270125068) (lf 5302198343) (lf 5302198343)) (node (lf 761937) (lf 93461844148246) (lf 761937) (lf 761937)) (lf 3457325)) (node (node (lf 3892674603) (lf 1157518572118163468) (lf 3892674603) (lf 3892674603)) (node (lf 1695823) (lf 9224254819355742208012) (lf 1695823) (lf 1695823)) (node (lf 16980517093) (lf 891802890870865956) (lf 16980517093) (lf 16980517093)) (lf 7526956208386795044880))) (node (node (node (lf 42334217805837) (lf 9371927866530652176424) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 141301337702422) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704738771141) (lf 9224254820455253835790) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 945864778902454322) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108525703317) (lf 9150566944242804670516) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292335) (lf 1157540566109143108) (lf 12819292335) (lf 12819292335)) (node (lf 14832853195) (lf 945837291111596052) (lf 14832853195) (lf 14832853195)) (node (lf 140204578889919) (lf 9003083080138081812562) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12819095695) (lf 9371900864724097204300) (lf 12819095695) (lf 12819095695)) (node (lf 128106595147973) (lf 666609714020384780) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 134148203626518) (lf 1712289) (lf 1712289)) (lf 3539273)) (node (node (lf 95119232770189) (lf 666610812391161870) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 9076897039547911536652) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 7453376408669798318116) (lf 62129856700463) (lf 62129856700463)) (lf 9372062961325334003728)))) (node (node (node (node (lf 1597579) (lf 7822230220953321111580) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 1157555955648282638) (lf 16040452267) (lf 16040452267)) (node (lf 14027448465) (lf 909805195020648462) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991730552880) (lf 891806189405749290) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1171471) (lf 9371756733043346669614) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 1157536165915082788) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 9003056021156922195982) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 7748524331441874059332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447049751) (lf 9372026953419035902006) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 945866983227408458) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 7748542319452104507412) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 810742502202318980) (lf 9298239993616737894484) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410416455883) (lf 738667308058443788) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1071967769371164694) (lf 66528037642313) (lf 66528037642313)) (lf 3408249))) (node (node (node (lf 144040721039374) (lf 7600842277067709333544) (lf 144040721039374) (lf 144040721039374)) (node (lf 11879686313) (lf 891801246838079508) (lf 11879686313) (lf 11879686313)) (node (lf 120410819158163) (lf 9076536752677232869390) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867061) (lf 7748524317148222898218) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 9371873826633658515502) (lf 1187857) (lf 1187857)) (node (lf 16845889723) (lf 1157533967294447658) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 1044916484389912596) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 9003083072441500418116) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14698373277) (lf 9150566947541339553850) (lf 14698373277) (lf 14698373277)) (node (lf 117111747322053) (lf 1126015366369067090) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 9224480003735157653524) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 1384613) (lf 9298276037806919712880) (lf 1384613) (lf 1384613)) (node (lf 114912724082885) (lf 909804095509250060) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958123) (lf 1108019656671526934) (lf 1958123) (lf 1958123)) (lf 1080971123422527516))) (node (node (node (lf 11476770955) (lf 7896107275837910876200) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 141298250317846) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1044913185855258638) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 9076870034442821681194) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 8855337974269622157364) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 141300800766002) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 765693303869227028) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980598973) (lf 9224444002425929318470) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736230924) (lf 9150548940839411433544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113263121064130) (lf 639588116256112652) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 945849385739436054) (lf 1827033) (lf 1827033)) (lf 3359035)) (node (node (lf 129205167038635) (lf 891801246301208588) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 9002902897670079692812) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980418733) (lf 1071946878650040356) (lf 16980418733) (lf 16980418733)) (lf 6346391609265000529936))) (node (node (node (lf 112709673787531) (lf 9372062974519473537064) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577405111) (lf 134151224066070) (lf 16577405111) (lf 16577405111)) (node (lf 121510330671253) (lf 8781541969884674048014) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 1107994367903711282) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 9372026952319524274228) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 1157559257807093828) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 1125981278890770452) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 9224471046013926146158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270365) (lf 8043744299713359953998) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 7748299120674179547148) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 909834881834975254) (lf 1876163) (lf 1876163)) (lf 3539285)) (node (node (lf 11611234445) (lf 738678859104550926) (lf 11611234445) (lf 11611234445)) (node (lf 131406606491791) (lf 6272559595874242691086) (lf 131406606491791) (lf 131406606491791)) (node (lf 69276682272814) (lf 9002902910864219226148) (lf 69276682272814) (lf 69276682272814)) (lf 9371648634557661675544)))) (node (node (node (node (lf 1220741) (lf 9371873816738053865500) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651726) (lf 1125988427059118094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 1098956382188781582) (lf 16174948553) (lf 16174948553)) (node (lf 16175194289) (lf 1098971775351799850) (lf 16175194289) (lf 16175194289))) (node (node (lf 96216999387275) (lf 9371783754641110941742) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622809) (lf 1157555957124677668) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 9076870019049658892302) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 9076689904751377694788) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774806) (lf 8855337977568157040698) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105505) (lf 1157552661139882058) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 9076707892761608142868) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 1026919682631049348) (lf 9372081013107238862932) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410282221707) (lf 8560027917512914272268) (lf 120410282221707) (lf 120410282221707)) (node (lf 65978214719560) (lf 1044950569250865174) (lf 65978214719560) (lf 65978214719560)) (lf 3506553))) (node (node (node (lf 13490266245) (lf 9297942731852075089960) (lf 13490266245) (lf 13490266245)) (node (lf 16174686377) (lf 945844442366623764) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 7305676343195658960910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 65978550091828) (lf 9224263843047671382058) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 9731956877) (lf 9371909855430677545006) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 945849391041364010) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 1125981278890541076) (lf 8120901705) (lf 8120901705)) (node (lf 9372076526007534436538) (lf 8560199086184591867974) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14698373267) (lf 9372026955618059157562) (lf 14698373267) (lf 14698373267)) (node (lf 117111747289221) (lf 1157560359734657128) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 891802890870751254) (lf 14967038159) (lf 14967038159)) (lf 3359007)) (node (node (lf 1515689) (lf 141302814277665) (lf 1515689) (lf 1515689)) (node (lf 112713566560397) (lf 1098955282677383180) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 7305676355290286866468) (lf 16846282987) (lf 16846282987)) (lf 963877535123947578))) (node (node (node (lf 13624270987) (lf 8855364989270316662824) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 10804936726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 1125977980355887118) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 909834881834975282) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86321931657363) (lf 7896134304032744914996) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228341815) (lf 141303216980018) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 7748398204264028389396) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 9002956974950468698186) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 9298140907827865796680) (lf 14832345229) (lf 14832345229)) (node (lf 57729259987013) (lf 7748272099076415275020) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 1107978974740693014) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 1053944579064422538) (lf 1157540562351046668) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858300559) (lf 8781559983183671934988) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063198040236) (lf 7305793448880598712356) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 7822230214356251344912))) (node (node (node (lf 95118293082253) (lf 9371729710346070769708) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 137449758998550) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 7748542316153569624078) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371592886) (lf 1098989367538040882) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7822122132367603810436) (lf 8043618185729653817398) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466993) (lf 909835981346619425) (lf 466993) (lf 466993)) (node (lf 14698569931) (lf 8560172037099036901396) (lf 14698569931) (lf 14698569931)) (lf 2105473)) (node (node (lf 1319069) (lf 9371909873022863589454) (lf 1319069) (lf 1319069)) (node (lf 14027399365) (lf 738667307118805004) (lf 14027399365) (lf 14027399365)) (node (lf 133056612303042) (lf 1098986069003108374) (lf 133056612303042) (lf 133056612303042)) (lf 3408225)) (node (node (lf 11611185293) (lf 765690010635943950) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 7453151216593801478158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 8560199067492894195748) (lf 131407411798191) (lf 131407411798191)) (lf 7600842268271616311320)))) (node (node (node (node (lf 11074117765) (lf 9372080982320913285148) (lf 11074117765) (lf 11074117765)) (node (lf 3288703017) (lf 738678859507204116) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 738668407570071566) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 7453367404769078444074) (lf 16846332147) (lf 16846332147))) (node (node (lf 113811198713999) (lf 9371846805035894243374) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450027) (lf 1157562554194542628) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798002144061571270) (lf 9224480000436622770190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 9076707919149887209540) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14564139161) (lf 9371864826031473524794) (lf 14564139161) (lf 14564139161)) (node (lf 1663171) (lf 1107996567665557578) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 9076743921558627172372) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 1491112) (lf 9372062999808240975958) (lf 1491112) (lf 1491112)) (node (lf 8634058123378647646346) (lf 765688905822715916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803241) (lf 1126015363751493654) (lf 136905372803241) (lf 136905372803241)) (lf 3441021))) (node (node (node (lf 13490266265) (lf 7379535391378320605224) (lf 13490266265) (lf 13490266265)) (node (lf 3624304691) (lf 1157555956050935828) (lf 3624304691) (lf 3624304691)) (node (lf 1744981) (lf 8781415869095107444750) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 9076707904856236048426) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850316) (lf 9150666020136072118318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 1098971775351734305) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 7305649324896429572116) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619388) (lf 9224281872839343685702) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 981886983952629906) (lf 9371864833728054919240) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 8412670170696942895236) (lf 1157562559160598638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14966972575) (lf 1071946878649925654) (lf 14966972575) (lf 14966972575)) (lf 3457321)) (node (node (lf 1400875) (lf 725160913262510092) (lf 1400875) (lf 1400875)) (node (lf 14027432077) (lf 7453367388276404027404) (lf 14027432077) (lf 14027432077)) (node (lf 16846250155) (lf 8781415881189735350308) (lf 16846250155) (lf 16846250155)) (lf 1144050657881211000))) (node (node (node (lf 1155085) (lf 8855401018067335692328) (lf 1155085) (lf 1155085)) (node (lf 846777897163456660) (lf 141300532297750) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785941) (lf 8560172033800502018062) (lf 121510330785941) (lf 121510330785941)) (node (lf 69277286588470) (lf 1098986069003108402) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 117108525670547) (lf 8043735278220454035508) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325111) (lf 891820489163980868) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 9224137730163476873236) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 9076870052035007725642) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882882575) (lf 9298276015816687157320) (lf 52228882882575) (lf 52228882882575)) (node (lf 12101532535098593321030) (lf 9224011624975863758860) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777873) (lf 111055640870934) (lf 1777873) (lf 1777873)) (lf 3408201)) (node (node (lf 11068316686594672508940) (lf 1157559254048997388) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122609439695047) (lf 9002956940865608237068) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039062795190444) (lf 8781532974780047196196) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 9371873810140984098832))) (node (node (node (lf 112711552835717) (lf 8855364991469339918380) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639541) (lf 141298250432548) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834291348) (lf 9076707889463073259534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950943288) (lf 1071972167417741362) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7822230220957885309060) (lf 9371864823832450269238) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564849) (lf 1157540566243360838) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 9224254823753788719124) (lf 1810525) (lf 1810525)) (lf 1056881)) (node (node (lf 28590255439909) (lf 9150666037728258162766) (lf 28590255439909) (lf 28590255439909)) (node (lf 15638143177) (lf 891789696731103244) (lf 15638143177) (lf 15638143177)) (node (lf 15638241445) (lf 945864778902454294) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 61026184060971) (lf 1157532865903755278) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965263) (lf 9002677718788222386190) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913600174) (lf 8781596025174830497828) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 1204357) (lf 9372080980121890029592) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 945844441963970574) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 78068681195534) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 9076870031144286797860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980976582794) (lf 9372080991117006307372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639129) (lf 891802894830452772) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 9076743918260092289038) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 1099009158747635762) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 9371909859828724056118) (lf 5838675991) (lf 5838675991)) (node (lf 1548449) (lf 1126008766681628705) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 9002902902068126203924) (lf 6241820701) (lf 6241820701)) (lf 3416479)) (node (node (lf 95119098552453) (lf 9371909876321398472788) (lf 95119098552453) (lf 95119098552453)) (node (lf 5235114059) (lf 1107962482066112524) (lf 5235114059) (lf 5235114059)) (node (lf 16443547813) (lf 1126008766681628694) (lf 16443547813) (lf 16443547813)) (lf 3506545))) (node (node (node (lf 188431) (lf 9372062969021915398174) (lf 188431) (lf 188431)) (node (lf 11879702697) (lf 141297176690708) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 8560027918612425900046) (lf 120410953392339) (lf 120410953392339)) (node (lf 1126035163149394130) (lf 9076680883258471776298) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927828394321764490) (lf 8855364992568851546158) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845873339) (lf 1157532867782803498) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568553951430) (lf 891794094777614356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067229371) (lf 9003056050843736145988) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14698127507) (lf 9298086856935755857978) (lf 14698127507) (lf 14698127507)) (node (lf 5100863557) (lf 1098993768604794962) (lf 5100863557) (lf 5100863557)) (node (lf 6376087583) (lf 9224443974938138624020) (lf 6376087583) (lf 6376087583)) (lf 3490073)) (node (node (lf 1333122668064800809) (lf 9298276025712291807322) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 42336231399437) (lf 9224137725765430362124) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 1099009158747635734) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3383707))) (node (node (node (lf 109962438312080) (lf 9297996775047603634216) (lf 109962438312080) (lf 109962438312080)) (node (lf 33538661834789) (lf 1125988427461771284) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 891790796242960398) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 8781695107665167712298) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 7822239241346715402292) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 141300398063666) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 9002749779680795328532) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 9224416980828165046342) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 9150539933640156676168) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839069255) (lf 639588114377064460) (lf 5839069255) (lf 5839069255)) (node (lf 729169) (lf 882798990016725014) (lf 729169) (lf 729169)) (lf 3375413)) (node (node (lf 3892690987) (lf 88520081686540) (lf 3892690987) (lf 3892690987)) (node (lf 44535523139655) (lf 7453376395475658784780) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175112397) (lf 909817289648783396) (lf 16175112397) (lf 16175112397)) (lf 7822104113566684741648))) (node (node (node (lf 41784394874893) (lf 9298239969427482083368) (lf 41784394874893) (lf 41784394874893)) (node (lf 9002857885867424645268) (lf 141302814277654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 7453376396575170412558) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672183) (lf 1044943972181000242) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516071190661) (lf 9298140896832749518900) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819292319) (lf 1157552660737228868) (lf 12819292319) (lf 12819292319)) (node (lf 16846135515) (lf 1071938082557018132) (lf 16846135515) (lf 16846135515)) (node (lf 140204578824415) (lf 9076870056433054236754) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966579343) (lf 9372026965513663807564) (lf 14966579343) (lf 14966579343)) (node (lf 13490512069) (lf 7231790286609372577804) (lf 13490512069) (lf 13490512069)) (node (lf 9445732885817342951584) (lf 135247849472022) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391821)) (node (node (lf 11611234469) (lf 725160913396727822) (lf 11611234469) (lf 11611234469)) (node (lf 131406606491847) (lf 9224479999337111142412) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 7748524313849688014884) (lf 69826438094895) (lf 69826438094895)) (lf 9372080975723843518480)))) (node (node (node (node (lf 1597587) (lf 9371765730346996776988) (lf 1597587) (lf 1597587)) (node (lf 12819226767) (lf 1157559254183215118) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 945833992576483342) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161131920359472) (lf 909820588183666730) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3154255887) (lf 9371765740242601426990) (lf 3154255887) (lf 3154255887)) (node (lf 16711622837) (lf 945846092506480676) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 9076842997451894620174) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 8560181070686570725444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 9372062982216054931510) (lf 5838921751) (lf 5838921751)) (node (lf 2105529) (lf 1157540566511796298) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 8560199058696801173524) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 1026919682631073957) (lf 9372026969911710318676) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129206509478091) (lf 7231862344203410636812) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 1098989367538040854) (lf 66528037642281) (lf 66528037642281)) (lf 3424633))) (node (node (node (lf 11342585989) (lf 8043564134837543878696) (lf 11342585989) (lf 11342585989)) (node (lf 11879686289) (lf 1157533965818052628) (lf 11879686289) (lf 11879686289)) (node (lf 133605361377491) (lf 9224110705267177717774) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 8781541985277836836906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072140) (lf 9150539919346505515054) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856939) (lf 909820594022334506) (lf 16845856939) (lf 16845856939)) (node (lf 5973385289) (lf 1071938082556788756) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 9076870048736472842308) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14698143891) (lf 9298140900131284402234) (lf 14698143891) (lf 14698143891)) (node (lf 125907840344261) (lf 1157562557281550418) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 765702099425329174) (lf 14967070927) (lf 14967070927)) (lf 3473693)) (node (node (lf 15637749925) (lf 9372063014101892137072) (lf 15637749925) (lf 15637749925)) (node (lf 14027432139) (lf 945832893065084940) (lf 14027432139) (lf 14027432139)) (node (lf 2056427) (lf 1126034055449444374) (lf 2056427) (lf 2056427)) (lf 927848737702264884))) (node (node (node (lf 13624254603) (lf 9371846801737359360040) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299813) (lf 93461307203606) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1071934784022134798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040562678857908) (lf 9224443987032766529578) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46181367611413) (lf 9150485879449511854132) (lf 46181367611413) (lf 46181367611413)) (node (lf 12684992669) (lf 115459526115378) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 7231889370199221420052) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 9076897071433748742214) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312397) (lf 9298122893429356281928) (lf 10537312397) (lf 10537312397)) (node (lf 117661167575234) (lf 7231763265011608305676) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 1044928579017981974) (lf 1827025) (lf 1827025)) (lf 3375425)) (node (node (lf 102816082649227) (lf 1157533965281181708) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556239) (lf 9076689873965052117004) (lf 61028197556239) (lf 61028197556239)) (node (lf 15369609389) (lf 1098968476816916516) (lf 15369609389) (lf 15369609389)) (lf 7526983229984559317008))) (node (node (node (lf 95118293049483) (lf 9372080988917983051816) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577454263) (lf 141303619682326) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206549) (lf 9002902898769591320590) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050661371822294) (lf 1126008766681628722) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136348821) (lf 9372062981116543303732) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 1157560357318737988) (lf 17114325151) (lf 17114325151)) (node (lf 14967070923) (lf 7305793440084505690132) (lf 14967070923) (lf 14967070923)) (lf 9445881521099733975230)) (node (node (lf 270361) (lf 8855401038958056620110) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 8781316788803793485836) (lf 14564270279) (lf 14564270279)) (node (lf 1990891) (lf 945863679390810134) (lf 1990891) (lf 1990891)) (lf 3359067)) (node (node (lf 11879686309) (lf 1157515273717448718) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297862) (lf 666610813532012558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 9076689887159191650340) (lf 140203907735759) (lf 140203907735759)) (lf 7526983234382605828120)))) (node (node (node (node (lf 1351813) (lf 9371909845535072895004) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 1157562552718147598) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 1107963581577740302) (lf 14027399313) (lf 14027399313)) (node (lf 16175145169) (lf 1107978974740758570) (lf 16175145169) (lf 16175145169))) (node (node (lf 113809185431691) (lf 7600959373956556062766) (lf 113809185431691) (lf 113809185431691)) (node (lf 1531963) (lf 1157559255659610148) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 9224443971639603740686) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 9224263857341322543172) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774804) (lf 9150485882748046737466) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9445588753034933305504) (lf 1157555959674814538) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 9224281845351552991252) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 12282355881) (lf 9298140915524447191126) (lf 12282355881) (lf 12282355881)) (node (lf 8634058124478226456770) (lf 9002749775282748817420) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 65978214719528) (lf 1071972167417741334) (lf 65978214719528) (lf 65978214719528)) (lf 3375485))) (node (node (node (lf 11342651537) (lf 9371729708147047514152) (lf 11342651537) (lf 11342651537)) (node (lf 16174686353) (lf 1157540562887917588) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 7453250295785603809294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68177573347380) (lf 7748542331546732412970) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14026940559) (lf 9150566940944269787182) (lf 14026940559) (lf 14026940559)) (node (lf 4094074909) (lf 1157540564364312618) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 6272631656766815633428) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 8781560015069509140550) (lf 2072701) (lf 2072701))) (node (node (lf 14698373259) (lf 9298276008120105762874) (lf 14698373259) (lf 14698373259)) (node (lf 8412670172896167502018) (lf 1157562558757945448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 909817289648668694) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 15637881001) (lf 141303619682337) (lf 15637881001) (lf 15637881001)) (node (lf 14832738507) (lf 1107962482066341900) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 7453250307880231714852) (lf 16040943819) (lf 16040943819)) (lf 1144026468625399884))) (node (node (node (lf 1400971) (lf 9150512894450206359592) (lf 1400971) (lf 1400971)) (node (lf 134702591025301) (lf 17247387670) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 7305793436785970806798) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440148023) (lf 945863679390810162) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516071190675) (lf 8855364995867386429492) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341791) (lf 141303619682354) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 8781415872393642328084) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243729007) (lf 9076743951245441122378) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103914386137229) (lf 9371927884122838220872) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874309) (lf 8559928838321111941132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1810641) (lf 1125993373518610454) (lf 1810641) (lf 1810641)) (lf 3506497)) (node (node (lf 1417261) (lf 1157552656979132428) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 9002920912068589207564) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080992568731861164) (lf 7453367401470543560740) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 9371765723749927010320))) (node (node (node (lf 112710479126669) (lf 7822230229749414133804) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 141304022384662) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 8560199055398266290190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280234678) (lf 1107996566926999602) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7822230220957885309074) (lf 9297996782744185028662) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 96718788214909369626001440) (lf 909835985037639750) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846119123) (lf 8781532965983954173972) (lf 16846119123) (lf 16846119123)) (lf 1056895)) (node (node (lf 1319065) (lf 8855419053356566134862) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 765688905285681164) (lf 14564270277) (lf 14564270277)) (node (lf 1908965) (lf 1107993268392067094) (lf 1908965) (lf 1908965)) (lf 3440993)) (node (node (lf 12684992653) (lf 1157518572252381198) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 7748299121773691174926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 8781559996377811468324) (lf 140203773255855) (lf 140203773255855)) (lf 7822230218754297856024)))) (node (node (node (node (lf 13221601413) (lf 7527046288075924013086) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 1157515274120101908) (lf 7583703085) (lf 7583703085)) (node (lf 49483795300435) (lf 7231862345302922264590) (lf 49483795300435) (lf 49483795300435)) (node (lf 16443662547) (lf 7748515309948968140842) (lf 16443662547) (lf 16443662547))) (node (node (lf 113810124955787) (lf 8855355985369596788782) (lf 113810124955787) (lf 113810124955787)) (node (lf 67623924949035) (lf 93469293297706) (lf 67623924949035) (lf 67623924949035)) (node (lf 999917878962176198) (lf 738671705165316116) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243499579) (lf 8560235113882099269700) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972878685320454292) (lf 7896134307331279798330) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1728707) (lf 1157560357721391178) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 9224317874148572020756) (lf 14832738461) (lf 14832738461)) (lf 3522833)) (node (node (lf 1491118) (lf 9372081014206750490710) (lf 1491118) (lf 1491118)) (node (lf 8634058124478159274122) (lf 7305676342096147333132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789159081) (lf 1071984262045827094) (lf 132506789159081) (lf 132506789159081)) (lf 3473789))) (node (node (node (lf 92369178460292) (lf 7600896320263237877800) (lf 92369178460292) (lf 92369178460292)) (node (lf 3892740147) (lf 1098966829697499156) (lf 3892740147) (lf 3892740147)) (node (lf 48933972369477) (lf 9002776797980024717326) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706483601589) (lf 9224281857446180896810) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220755) (lf 9298239972726016966702) (lf 1220755) (lf 1220755)) (node (lf 8389107741) (lf 1157559256062263338) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 7453223277486374420500) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 9002956972751445442630) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981886983952629898) (lf 8855365006862502707272) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8412670172895966150788) (lf 1157560360539963508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 1098968476816801814) (lf 17114587295) (lf 17114587295)) (lf 3506473)) (node (node (lf 32438747504683) (lf 88520081457164) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 7748515293456293724172) (lf 13758931085) (lf 13758931085)) (node (lf 15772246187) (lf 9002776810074652622884) (lf 15772246187) (lf 15772246187)) (lf 1144052856904466556))) (node (node (node (lf 24740957921293) (lf 9150548923247225389096) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 111061479538710) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704470319301) (lf 8781532962685419290638) (lf 134704470319301) (lf 134704470319301)) (node (lf 65978684325942) (lf 1107993268392067122) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 117110136283283) (lf 9150539922645040398388) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325103) (lf 1157533969039278148) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 882786895388885012) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 9076897073632771997770) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10551960966121102950414) (lf 9372062992111659581512) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12101532535098593321028) (lf 666609712141336588) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105561) (lf 115454224252950) (lf 2105561) (lf 2105561)) (lf 3424585)) (node (node (lf 11068316686594672459788) (lf 1157560353560641548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405532717255) (lf 9224317869750525509644) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 9002893903664964468772) (lf 1957999) (lf 1957999)) (lf 9298140877041540218896))) (node (node (node (lf 112711552966797) (lf 9371873825534146887724) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 882795697723179044) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 9224281842053018107918) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1098993765584617522) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080579607) (lf 7896134305132256542774) (lf 2080579607) (lf 2080579607)) (node (lf 1564833) (lf 1157552660871446598) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 7453376399873705295892) (lf 6241869909) (lf 6241869909)) (lf 2105599)) (node (node (lf 2953117733) (lf 9298239990318203011150) (lf 2953117733) (lf 2953117733)) (node (lf 8560262142083443769540) (lf 909804095509020684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007269) (lf 1044943972181000214) (lf 2007269) (lf 2007269)) (lf 3408241)) (node (node (lf 61027123585067) (lf 891801246435426318) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448841) (lf 9076464695083194810382) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 9002956954059747770404) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371873814539030609944))))) (node (node (node (node (node (lf 1597573) (lf 6346391615862070296604) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 1157540562485264398) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 882783596853772302) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323209264) (lf 9224443983734231646244) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7527046286980775231620) (lf 7600869301964008489006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 1157533966891794468) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 9224317870850037137422) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 1126030756914511922) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447000599) (lf 9298140897932261146678) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 1126008767151816774) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 9076689878363098628116) (lf 8389369933) (lf 8389369933)) (lf 3449251)) (node (node (lf 99517413499013) (lf 8855419056655101018196) (lf 99517413499013) (lf 99517413499013)) (node (lf 6040420427) (lf 1125976880844029964) (lf 6040420427) (lf 6040420427)) (node (lf 15369543845) (lf 945866977925742614) (lf 15369543845) (lf 15369543845)) (lf 3539313))) (node (node (node (lf 581647) (lf 9372080983420424912926) (lf 581647) (lf 581647)) (node (lf 11879702673) (lf 882794047583322132) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 8781388847497343172622) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 9224254835848416624682) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786698) (lf 9150512897748741242926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325099) (lf 891806189405683745) (lf 12819325099) (lf 12819325099)) (node (lf 5973401685) (lf 909808493555531796) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 9076843027138708570180) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12550643851) (lf 9371873833230728282170) (lf 12550643851) (lf 12550643851)) (node (lf 5637734469) (lf 1157559258746617938) (lf 5637734469) (lf 5637734469)) (node (lf 8523604055) (lf 9076897043945958047764) (lf 8523604055) (lf 8523604055)) (lf 3522841)) (node (node (lf 10920940896786848227364) (lf 9372063002007264231514) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 51132458639373) (lf 882782497342373900) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020815994978472) (lf 1108016358136594454) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 9371783751342576058408) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1157562553120800788) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 909805195020877838) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618382004) (lf 9076843012845057409066) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46731190542357) (lf 9371765743541136310324) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 141300532297778) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 9076536755975767752724) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 9003083073541012045894) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958036) (lf 8043744296414825070664) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 47284235075655) (lf 6051171644292049518604) (lf 47284235075655) (lf 47284235075655)) (node (lf 106390194915959185433296928) (lf 891806189405683734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 102816082665643) (lf 882794047046451212) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232104534087) (lf 7748524300655548481548) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174915757) (lf 945846087204618276) (lf 16174915757) (lf 16174915757)) (lf 5829873768000938803216))) (node (node (node (lf 86321394720907) (lf 9372026945722454507560) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 130852689133590) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 7748524301755060109326) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775308983) (lf 1071965570347876402) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136316053) (lf 9371927873127721943092) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325175) (lf 1157555959272161348) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 1098959680723894292) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 9224444009022999085138) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581619609742) (lf 9372062994310682837068) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035271) (lf 7305577262904345001996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 137447141163030) (lf 1925349) (lf 1925349)) (lf 3391829)) (node (node (lf 103915460059277) (lf 88520215674894) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 666610811652964366) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652014) (lf 8560181053094384680996) (lf 69276749652014) (lf 69276749652014)) (lf 6346382606463792283672)))) (node (node (node (node (lf 106662426919044) (lf 7527109337371195686940) (lf 106662426919044) (lf 106662426919044)) (node (lf 16040583343) (lf 1157560353694859278) (lf 16040583343) (lf 16040583343)) (node (lf 16174948557) (lf 1044913185855029262) (lf 16174948557) (lf 16174948557)) (node (lf 16175194345) (lf 945849385739501610) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789811215) (lf 7600896323561772761134) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 1157540563961659428) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 9224416950041839468558) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 8781541999571487998020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 9372080996614564446262) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 1044946171204288545) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 8781559987581718446100) (lf 14832853197) (lf 14832853197)) (lf 3383707)) (node (node (lf 1026915284316102788) (lf 9298276022413756923988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113813212455051) (lf 7305649320498383061004) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 1107996566926999574) (lf 62129453998121) (lf 62129453998121)) (lf 3449251))) (node (node (node (lf 13490069637) (lf 8855220874082240544808) (lf 13490069637) (lf 13490069637)) (node (lf 16174686381) (lf 909815645347594260) (lf 16174686381) (lf 16174686381)) (node (lf 133605092909203) (lf 765690005334343694) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 9002902914162754109482) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389090458612408334) (lf 9298113871936450363438) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1126004373065261226) (lf 1157536166317735978) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901717) (lf 1098959680723664916) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034554964132026) (lf 9224444001326417690692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14698143883) (lf 9150666026733141884986) (lf 14698143883) (lf 14698143883)) (node (lf 125908377215173) (lf 1157555961688080488) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 90163309215766) (lf 17114587355) (lf 17114587355)) (lf 3490077)) (node (node (lf 1450153) (lf 9372081028500401651824) (lf 1450153) (lf 1450153)) (node (lf 121509793849541) (lf 1044912086343630860) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925323) (lf 1126035154961088534) (lf 1925323) (lf 1925323)) (lf 954870335466537012))) (node (node (node (lf 1171595) (lf 9371864816135868874792) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 93469293232150) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1098956382189010958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9076897056040585953322) (lf 2023543) (lf 2023543))) (node (node (lf 46182978224149) (lf 9371864822732938641460) (lf 46182978224149) (lf 46182978224149)) (node (lf 16980091053) (lf 141301337702450) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 7305676346494193844244) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980353213) (lf 9224471024023693590598) (lf 16980353213) (lf 16980353213))) (node (node (lf 12684861589) (lf 9371909869724328706120) (lf 12684861589) (lf 12684861589)) (node (lf 117661570228418) (lf 7305550241306580729868) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 1071950177184858134) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 1053937981860438154) (lf 909815644810723340) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 61028197523471) (lf 9224263826554996965388) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980222125) (lf 1107975676205875236) (lf 16980222125) (lf 16980222125)) (lf 7527046280379342618640))) (node (node (node (lf 112710479093899) (lf 7600842279266732589100) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682408119) (lf 135250735710230) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470204565) (lf 9076689875064563744782) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822262) (lf 945866977925742642) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 117110136283269) (lf 9372080995515052818484) (lf 117110136283269) (lf 117110136283269)) (node (lf 499769) (lf 1126007669787672644) (lf 499769) (lf 499769)) (node (lf 16846151899) (lf 7453367392674450538516) (lf 16846151899) (lf 16846151899)) (lf 9445881521099197104318)) (node (node (lf 270353) (lf 9150548944137946316878) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 9002677717688710758412) (lf 15638012103) (lf 15638012103)) (node (lf 1925315) (lf 1044942872669356054) (lf 1925315) (lf 1925315)) (lf 3391835)) (node (node (lf 11879686285) (lf 765690004797399054) (lf 11879686285) (lf 11879686285)) (node (lf 8191291231262545068174) (lf 7231790287708884205582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 9224263839749136498724) (lf 140203907735727) (lf 140203907735727)) (lf 7527046284777389129752)))) (node (node (node (node (lf 1613957) (lf 9372026939125384740892) (lf 1613957) (lf 1613957)) (node (lf 3288719377) (lf 88520618328084) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 1125977980355657742) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 1125993373518676010) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 96217938927759) (lf 8855337970971087274030) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624059232307) (lf 1157560355171254308) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116164807) (lf 9076897040647423164430) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 7748542345840383574084) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416393365) (lf 9298059835337991585850) (lf 12416393365) (lf 12416393365)) (node (lf 1614019) (lf 1157559258209747018) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 8781596016378737475604) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 12215238824) (lf 9150666042126304673878) (lf 12215238824) (lf 12215238824)) (node (lf 8043708269824413548682) (lf 9076536751577721241612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 65977744687144) (lf 1098993765584617494) (lf 65977744687144) (lf 65977744687144)) (lf 3391869))) (node (node (node (lf 13490135185) (lf 7379508369780556333096) (lf 13490135185) (lf 13490135185)) (node (lf 32439284441139) (lf 1044923634168954900) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 7748398200965493506062) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 8781559999676346351658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14026940557) (lf 9298140893534214635566) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 1157552658992398378) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 738671706104954900) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 9002920943954426413126) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 837756402579685514) (lf 9372062984415078187066) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 7822338331541218279556) (lf 1157559260625666158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 945846087204503574) (lf 14967038111) (lf 14967038111)) (lf 3522847)) (node (node (lf 1908905) (lf 725157614727577612) (lf 1908905) (lf 1908905)) (node (lf 13758980237) (lf 1125976880844259340) (lf 13758980237) (lf 13758980237)) (node (lf 16040943787) (lf 7748398213060121411620) (lf 16040943787) (lf 16040943787)) (lf 1135039060579942512))) (node (node (node (lf 1663115) (lf 9298086847040151207976) (lf 1663115) (lf 1663115)) (node (lf 134702859460757) (lf 107762944606230) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 7453367389375915655182) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 1044942872669356082) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108257235091) (lf 9150512901047276126260) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341883) (lf 141303753916466) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185290) (lf 9002776801278559600660) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243663455) (lf 9224317903835385970762) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8117414157133615890572) (lf 9298239987019668127816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745221) (lf 9002650696090946486284) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105565) (lf 107756703334422) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 24741897609229) (lf 1157555955514064908) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 9076707888363561631756) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063197843628) (lf 7748515306650433257508) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 7527109330774125920272))) (node (node (node (lf 112711552868493) (lf 9371765739143089799212) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 765702099425329185) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 8781559984283183562766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 1126010965704917042) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 9371783759039157452854) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1157536168196784198) (lf 1564861) (lf 1564861)) (node (lf 16846119115) (lf 9002893894868871446548) (lf 16846119115) (lf 16846119115)) (lf 1056893)) (node (node (lf 1319057) (lf 9298140911126400680014) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 76969169567756) (lf 15638012101) (lf 15638012101)) (node (lf 16443580645) (lf 1126007667169984534) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 6936768500368374268044) (lf 88520215904270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 8559955861018387841038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 9002920925262728740900) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 7527091320773662916632)))) (node (node (node (node (lf 11074183301) (lf 7822230222052832739358) (lf 11074183301) (lf 11074183301)) (node (lf 7583703081) (lf 765693303332282388) (lf 7583703081) (lf 7583703081)) (node (lf 5772050515) (lf 7305649321597894688782) (lf 5772050515) (lf 5772050515)) (node (lf 16846348531) (lf 8560172049193664806954) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198697611) (lf 9371864819434403758126) (lf 113811198697611) (lf 113811198697611)) (node (lf 11585104751533025091634) (lf 141298653085738) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1108007568621101266) (lf 765693303332192276) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69277555056730) (lf 8781596042767016542276) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 10671595667) (lf 8043708259921224646714) (lf 10671595667) (lf 10671595667)) (node (lf 1613893) (lf 1157562556744679498) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 9003056024455457079316) (lf 16980353181) (lf 16980353181)) (lf 3408153)) (node (node (lf 1384489) (lf 9150666044325327929434) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7748398199865981878284) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1099005860212703254) (lf 136904835670185) (lf 136904835670185)) (lf 3506557))) (node (node (node (lf 109961364504708) (lf 8043618178033072422952) (lf 109961364504708) (lf 109961364504708)) (node (lf 3892756531) (lf 1157559254585868308) (lf 3892756531) (lf 3892756531)) (node (lf 51132995625029) (lf 9076563774274997141518) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 8560235099588448108586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 9372026949020989390894) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 1157560355573907498) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 7748371182666264117268) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 9076743949046417866822) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 981886983818330250) (lf 9150512912042392404040) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1630279) (lf 1157562559563251828) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 1107975676205760534) (lf 778329) (lf 778329)) (lf 3522857)) (node (node (lf 31888924573739) (lf 141296639590412) (lf 31888924573739) (lf 31888924573739)) (node (lf 14832738445) (lf 8560172032700990390284) (lf 14832738445) (lf 14832738445)) (node (lf 16980467917) (lf 9076563786369625047076) (lf 16980467917) (lf 16980467917)) (lf 5756068777307456864272))) (node (node (node (lf 42333143965709) (lf 9371909852132142661672) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925844) (lf 141300800765974) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 117112149942421) (lf 9002893891570336563214) (lf 117112149942421) (lf 117112149942421)) (node (lf 69277219209270) (lf 1126007667169984562) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 86321931657349) (lf 9298113875234985246772) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325087) (lf 1157536168062566468) (lf 12819325087) (lf 12819325087)) (node (lf 14832853203) (lf 891794094777843732) (lf 14832853203) (lf 14832853203)) (node (lf 140204578889967) (lf 9224471026222716846154) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10551960982613844549654) (lf 9372081006510169096264) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 114912455614661) (lf 6051198665889813790732) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 127550328553494) (lf 1777825) (lf 1777825)) (lf 3457353)) (node (node (lf 11879686315) (lf 1125988426924900364) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 9003056020057410568204) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 9076680879959936892964) (lf 69826572574799) (lf 69826572574799)) (lf 9371927853336512643088))) (node (node (node (lf 6346382602072256233604) (lf 9371909854331165917228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639513) (lf 1157532867380150308) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 8560235084195285319694) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 1108000964973576242) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30238650343447) (lf 9150512902146787754038) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105535) (lf 1157555959406379078) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 7748524305053594992660) (lf 6241869901) (lf 6241869901)) (lf 2105597)) (node (node (lf 3489988645) (lf 9372026966613175435342) (lf 3489988645) (lf 3489988645)) (node (lf 1663051) (lf 945832893064855564) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 1071965570347876374) (lf 1876165) (lf 1876165)) (lf 3441009)) (node (node (lf 61026049810447) (lf 1157533965415399438) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 9224038647673139658766) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 9076743930354720194596) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9371909843336049639448))))) (node (node (node (node (node (lf 1204363) (lf 7526983236581629083676) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 1157552657113350158) (lf 11745452175) (lf 11745452175)) (node (lf 16174948559) (lf 891790796242731022) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323012656) (lf 882798990016790570) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980976582788) (lf 9150395804158429397038) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622761) (lf 909817295487451172) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 8781695092272004923406) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641107641) (lf 7453376426261984362564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691241495) (lf 9371927874227233570870) (lf 3691241495) (lf 3691241495)) (node (lf 1515697) (lf 1157562556476244038) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 9224263830953043476500) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 125906229502117) (lf 9150566961834990714964) (lf 125906229502117) (lf 125906229502117)) (node (lf 6040436811) (lf 6272631652368769122316) (lf 6040436811) (lf 6040436811)) (node (lf 1908841) (lf 1044946171204288534) (lf 1908841) (lf 1908841)) (lf 3375481))) (node (node (node (lf 581655) (lf 7379481348182792060968) (lf 581655) (lf 581655)) (node (lf 16174686383) (lf 1157532866306408468) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 9002749776382260445198) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 7453376411968333201450) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354310794) (lf 9298086850338686091310) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610987) (lf 891806195512819754) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973401673) (lf 945837291111366676) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 9224416979728653418564) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14698127499) (lf 8855419042361449857082) (lf 14698127499) (lf 14698127499)) (node (lf 5637767237) (lf 1157560358258262098) (lf 5637767237) (lf 5637767237)) (node (lf 6375989279) (lf 9224470996535902896148) (lf 6375989279) (lf 6375989279)) (lf 3375389)) (node (node (lf 11879653541) (lf 9372081016405773746266) (lf 11879653541) (lf 11879653541)) (node (lf 12249052440094493409292) (lf 891789696731332620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621220008) (lf 1126030756914511894) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 1135014318145765392))) (node (node (node (lf 1155211) (lf 7600959370658021179432) (lf 1155211) (lf 1155211)) (node (lf 64324987412517) (lf 90170758299670) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 945833992576712718) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150688575524852891828) (lf 9003083058147849257002) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 7822257255745224917044) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 111061479538738) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 9224110708565712601108) (lf 16711884953) (lf 16711884953)) (node (lf 16980599005) (lf 9076870049835984470086) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164998020239958028) (lf 8855401035659521736776) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118211393167559) (lf 6272532573176966791180) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 909820588183601174) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 96218878664843) (lf 1157532865769537548) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 8781541968785162420236) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980418765) (lf 1044925280483164196) (lf 16980418765) (lf 16980418765)) (lf 7822122127965194256400))) (node (node (node (lf 95117487743115) (lf 9298275998224501112872) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258007) (lf 141303216979990) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 8560181040999756775438) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 1098987168514752562) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626117) (lf 9150666023434607001652) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226783) (lf 1098986072023400516) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 1107966880112853012) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 9076897093423981297774) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270367) (lf 9372081008709192351820) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 7453151215494289850380) (lf 14027399367) (lf 14027399367)) (node (lf 1990885) (lf 891820483057057814) (lf 1990885) (lf 1990885)) (lf 3424597)) (node (node (lf 12684992683) (lf 141296773808142) (lf 12684992683) (lf 12684992683)) (node (lf 131405532684431) (lf 6051198666989325418510) (lf 131405532684431) (lf 131405532684431)) (node (lf 61580100878382) (lf 8781541981979301953572) (lf 61580100878382) (lf 61580100878382)) (lf 7526974227183351070744)))) (node (node (node (node (lf 1155205) (lf 9371864809538799108124) (lf 1155205) (lf 1155205)) (node (lf 16040452239) (lf 1125977980355747854) (lf 16040452239) (lf 16040452239)) (node (lf 14027432081) (lf 1071934784021905422) (lf 14027432081) (lf 14027432081)) (node (lf 16175194321) (lf 1044928579018047530) (lf 16175194321) (lf 16175194321))) (node (node (lf 43433863553039) (lf 8855274920576303972398) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 1157552658589745188) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 9003083042754686468110) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 9002902928456405270596) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210772) (lf 8043681238323460374586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105521) (lf 1044946172882255946) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 9002920916466635718676) (lf 16980353243) (lf 16980353243)) (lf 3424519)) (node (node (lf 1026919682362613892) (lf 9372062998708729348180) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 129207314784459) (lf 7748371178268217606156) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 1126010965704917014) (lf 66527500509225) (lf 66527500509225)) (lf 3473785))) (node (node (node (lf 11342651525) (lf 9150368779262130241576) (lf 11342651525) (lf 11342651525)) (node (lf 11879653521) (lf 1157536164841340948) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 7231889366900686536718) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68177774944340) (lf 9076689890457726533674) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10035389090458612408332) (lf 9298122879135705120814) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094124085) (lf 945849385739436065) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1107966880112623636) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 9224480030123436720196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373279) (lf 9298239979323086733370) (lf 14698373279) (lf 14698373279)) (node (lf 117111478853765) (lf 1157559260223012968) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 882795691481792534) (lf 14967070879) (lf 14967070879)) (lf 3522845)) (node (node (lf 15637815465) (lf 9372081032898448162936) (lf 15637815465) (lf 15637815465)) (node (lf 13758980293) (lf 1071933684510507020) (lf 13758980293) (lf 13758980293)) (node (lf 1925291) (lf 7231889378995314442276) (lf 1925291) (lf 1925291)) (lf 1144021519950659638))) (node (node (node (lf 11476787339) (lf 7896134297435675148328) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 141298653020182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 1107963581577969678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 891820483057057842) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46182978256917) (lf 7822347327737772490804) (lf 46182978256917) (lf 46182978256917)) (node (lf 16980091037) (lf 141302814277682) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 7453250299084138692628) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 8560235117180634153034) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345237) (lf 9150566955237920948296) (lf 14832345237) (lf 14832345237)) (node (lf 1646665) (lf 7453124193896525578252) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1098971775351734294) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 1053944578930204810) (lf 945844441829752844) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300615) (lf 7748542315054057996300) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063198040268) (lf 1125990074983792676) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 7600842263873569800208))) (node (node (node (lf 112711552835723) (lf 8855220876281263800364) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655861) (lf 141303753916438) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 9224263827654508593166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028513516011702) (lf 1071967769371164722) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6641530511650192507012) (lf 7379535399074901999670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499745) (lf 1157562556342026308) (lf 499745) (lf 499745)) (node (lf 138003407855819) (lf 7748515297854340235284) (lf 138003407855819) (lf 138003407855819)) (lf 9445881518900173848766)) (node (node (lf 1319071) (lf 9298122896727891165262) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 9224038646573628030988) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1071964470836232214) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 12684992677) (lf 765700456868823054) (lf 12684992677) (lf 12684992677)) (node (lf 8781587041621250719886) (lf 7305577264003856629774) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 7748542328248197529636) (lf 132507191861423) (lf 132507191861423)) (lf 9371720692151699734552)))) (node (node (node (node (lf 10000375941) (lf 9372062967922403770396) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 141297176461332) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 6272631653468280750094) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7305793452179133595690) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124972175) (lf 9150485876150976970798) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624193450035) (lf 1125990077601628196) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 9224470993237368012814) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 9002920942854914785348) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14563877013) (lf 9371846811632964010042) (lf 14563877013) (lf 14563877013)) (node (lf 1630403) (lf 1107996566926999585) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 9002956945263654748180) (lf 14832803997) (lf 14832803997)) (lf 3457297)) (node (node (lf 1425576) (lf 9372026971011221946454) (lf 1425576) (lf 1425576)) (node (lf 8634004080183119200394) (lf 9224110704167666089996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 1108000964973576214) (lf 136904835899593) (lf 136904835899593)) (lf 3416479))) (node (node (node (lf 13490266257) (lf 9371765736944066543656) (lf 13490266257) (lf 13490266257)) (node (lf 31889461510195) (lf 1157552657516003348) (lf 31889461510195) (lf 31889461510195)) (node (lf 8929206034056095482002) (lf 8560054940210190172174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 9002920928561263624234) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14027202705) (lf 9371927869829187059758) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 1157555957527330858) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 7231862348601457147924) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 9076707920249398837318) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 981871590655541386) (lf 9372080998813587701818) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 8412634141899923931268) (lf 1157560360137310318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 1044925280483049494) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 15637749925) (lf 1157503178955145228) (lf 15637749925) (lf 15637749925)) (node (lf 14027432133) (lf 7305793435686459179020) (lf 14027432133) (lf 14027432133)) (node (lf 16846250187) (lf 8560054952304818077732) (lf 16846250187) (lf 16846250187)) (lf 1144046259834699888))) (node (node (node (lf 13624500363) (lf 9371873823335123632168) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 108862456250390) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206611) (lf 7748515294555805351950) (lf 134705007206611) (lf 134705007206611)) (node (lf 69277286588502) (lf 1071964470836232242) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 99516339626131) (lf 7896161325630509187124) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 141304022384690) (lf 8523341871) (lf 8523341871)) (node (lf 12765696388745191374922) (lf 9076563777573532024852) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 69827243663423) (lf 9003056054142271029322) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 34636696838159) (lf 9372026963314640552008) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877828) (lf 9076437672385918910476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810593) (lf 108856349179926) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 26941055082509) (lf 1098966829160628236) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 8781596011980690964492) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135035764260307116) (lf 8560172045895129923620) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 9371864802941729341456))) (node (node (node (lf 95118293049477) (lf 7527109346167288709164) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639465) (lf 1157518573728776228) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 9002920913168100835342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 1044950569250865202) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7822230220957683957892) (lf 9371846809433940754486) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 945864784204152902) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 9076680871163843870740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 1351717) (lf 9371927887421373104206) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 882782497342144524) (lf 15638077641) (lf 15638077641)) (node (lf 15638241477) (lf 909835981346619414) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 1433647) (lf 882794047180668942) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 8781316789903305113614) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788374702) (lf 9076707901557701165092) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9371765728147973521432)))) (node (node (node (node (lf 13221666949) (lf 7527091324072197799966) (lf 13221666949) (lf 13221666949)) (node (lf 7583703057) (lf 765700457271476244) (lf 7583703057) (lf 7583703057)) (node (lf 6040485971) (lf 7453223274187839537166) (lf 6040485971) (lf 6040485971)) (node (lf 16577880275) (lf 8781532978078582079530) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198828687) (lf 7896134300734210031662) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107371) (lf 882798990016725025) (lf 12685107371) (lf 12685107371)) (node (lf 1108004270019068102) (lf 81367216078868) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69277555056698) (lf 9002956971651933814852) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 14698143901) (lf 8855364999165921312826) (lf 14698143901) (lf 14698143901)) (node (lf 46734412161093) (lf 1157552661676752978) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 9003083046053221351444) (lf 6376087639) (lf 6376087639)) (lf 3424537)) (node (node (lf 57727649128485) (lf 9298239996915272777818) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 8781415867995595816972) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621449416) (lf 1108013059601661974) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539325))) (node (node (node (lf 109962438246532) (lf 8855274917277769089064) (lf 109962438246532) (lf 109962438246532)) (node (lf 1482805) (lf 1107974028952256532) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9224137726864941989902) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 8781596028473365381162) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1728659) (lf 9298276001523035996206) (lf 1728659) (lf 1728659)) (node (lf 12685107373) (lf 1157562554597195818) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 8560027921910960783380) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 9224317901636362715206) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 981886983952547978) (lf 9298086864632337252424) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 47834058006599) (lf 1157562559697469558) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 1125990074983677974) (lf 778321) (lf 778321)) (lf 3391789)) (node (node (lf 3087368235) (lf 765700456734605324) (lf 3087368235) (lf 3087368235)) (node (lf 8117504253868195217548) (lf 9002893890470824935436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772262573) (lf 882795691481907236) (lf 15772262573) (lf 15772262573)) (lf 6346364587667236257808))) (node (node (node (lf 42334217707533) (lf 9298140890235679752232) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296204436) (lf 115459526115350) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470319253) (lf 9076680867865308987406) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775538359) (lf 909835981346619442) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99516339658901) (lf 9371909858729212428340) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325179) (lf 945863684692525124) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 909808493555761172) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889951) (lf 9224480033421971603530) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10551960982613844549646) (lf 9371873843126332932172) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 119310502125765) (lf 6272559594774731063308) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 130849266090006) (lf 2105553) (lf 2105553)) (lf 3490121)) (node (node (lf 103915460059301) (lf 1157562552583929868) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439694991) (lf 9076870017950147264524) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 9224254832549881741348) (lf 69826572574767) (lf 69826572574767)) (lf 9372026932528314974224))) (node (node (node (lf 7526974222789667537028) (lf 9372026947921477763116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639157) (lf 891802890870751265) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 8781596013080202592270) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955257345633878072) (lf 1071984262045827122) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47830836387863) (lf 9371873831031705026614) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548473) (lf 1157559257941311558) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 8560181044298291658772) (lf 8389369947) (lf 8389369947)) (lf 2105593)) (node (node (lf 3490021413) (lf 9372062995410194464846) (lf 3490021413) (lf 3490021413)) (node (lf 50033081294923) (lf 1071933684510277644) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876133) (lf 1098987168514752534) (lf 1876133) (lf 1876133)) (lf 3457393)) (node (node (lf 11879702699) (lf 909815644944941070) (lf 11879702699) (lf 11879702699)) (node (lf 7583965257) (lf 738668406630432782) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 9224317882944665042980) (lf 1974385) (lf 1974385)) (lf 9372026936926361485336))))))
set_option maxRecDepth 524288 in
private def p32507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c7c682590c851d1e018800c83b7094418583050e8e076c43ac62504b91d065208677146d1cfe2d685650e021bfc37e855f0b42167c0c08f5f0bb1076e47c81770b5a16bc37d870112121bf448686f100b207c443a821b0572076c39f87410e061c1c3bd879b0d7e150428484ff0c0e202c483888b02463bca47cc74704a216ac2d685af0ad6159437d86ff12161c0448486fd121a1bc42af855506220c140aa880b0a120aec35f87950e061dec7bf86411f463d7c2ec88f903020ff441b821d0b16182a7bfc305061609723a3c2510ad6159437d86ff12161bf4486855506220c1446286430c523e640aa8f831f16202a128c5650df61bfc48586fd121a1bc40608f7f02ee00747d288c5032218a415a82790b7e094447c87470a0a1c143cc86be9f4b3dfc7ca8f990b5616b42d785650df61bfc485870112121bf4486855f060a0bf415688f51f3a189c4808fa31ebe17640c088370b42162c7cf4fa38df60bf418282ad11ea1bfc4858701121223dc2cf85891f3f2b3c55a829b16653e562b585650dfe1bf412b86429eff03042d585af0ad6159437d86ff12161bf448686f1060a0bf47bf8f9f118a190c31482b504f22cf455d8f950b7e23e428286bf0f321c143a3824f05363e8615688f49f2b1bec37f890b0dfa24347bf8f9f118a18a42b2856b0c8616bc38089090bb23e541ce83bb1f372cbc2c48f9a9eff16b42d7856b0aca1c0437f86fd0abe1554187830503ea17641df8f7f08da19027bfc5af1f423dfa7cfc56b0aca1bfc37e830b060a3e7c320825a9f3f005c06d8f9e9f431bec37f890b0dfa243418583051f2d3e7e37d87af1ec53e667cc8017018216ac2d7856500b21bec37f890b0e02242437e890d060a0bf40bb81f110ea064410d82b903b61d04156870711ea1cac7ce86271202039407587f7101605ac28481489f3b2cf455d829b15a53e662b280590df61bfc485870112121bf448686f10ab615547c6817703e221d42ec821b0572076c1dd874108f21c1c480879b0c4e140435f4f8d8df61bfc48586fd121a0c2c1828263118a18a45498f8d14793e567ca80590b0e030437d86ff12161bf448687010de221d42e885d9057215ac1ce83bb0b3e0d3c7cc8f9b0c82190c07280eb0fee202c0b5827d0966142433f81491e533ca43c44f9b86462ba27ccc6fb0dfe242c37e890d06160c143128f978c52096c4624f958df61bfc48586fd121a1c042af8555061e0c140fa85d10bb215ac2d6859f077e0ca432089010c4e3dfa47fc7010dfa157c2aa857f004217442ec85ad077d222e37d87011212157c2a6830f05fa176c10883f11116178447f4f93802200327c7c55506220c147c74f918df6155418883051f063e2c4058f8f817605527c5c6fb0ab60c4418583050176097408d8a3d118a030c3fb4f838df61ebc2aa831106160c147c18a3d02aa202c7c5800d00262a4c13188c51f1b09145694f7f9576276437d830f060a3dfc5494f8b93b21bec2af8311061e0c14029804d017206643e981a900b607d443a4f838df61bf448689b30de203047c1880b1f13142415d8f87828a1cb4384879d0d7d3e16029800c9f0700447c0c6fd0df624343d7830f05fa00340928053009a049c47a890703361a641088b3d0b621ab27bfc1f503aa21d27bec0bf00193dee58383c716713de6026813e9eef1c0437e85a90b9d3dd61d183849ee702fc7b8c04d00193dbe126817e9edb074c0df4f6b8e021bf42d785ce8def1bdc254851f0a893da618b834c824b0494090800c827705c4288813a9ecf05c416082d906253d9630c85709ec7011c006413b8a56158a09cc13b000e04e27aac315080a14ac7ae8f550ac60e2425e833a9ec327144e383129ebf0ca428983be9ebb142c286833a9eb702ec077474d8e9a0bca7aac4051eaa158a7acc31506713d5e30b866c9eab0d7c1f64f53862e00327a8c04700f93d3e38587769e9b151439487970ee13d2627d8f489e971e5c39f4f498a3e129420c854508961dc47a3c7970ec91e863d187a09e8b29f453d83129e8715dc19c4f418b56175a79fc46d04b516762ce86909e7b16ac2e94f3b84520b140c081f4952f2a5c54c83129e7318742b84f378b7215c279ac181058a096a799c5730ae13cc6162822906253cbe2d5857095372a7454d831294431b942fb4a1f943e2884189447f863216ec1cd447d88fe11f42a24f2d8dba19ca3a4c7a30e913cae2d885708db71bcc36d4f298f2e1ca23b7c5450ed61e8c3b74f278b0615c2420c7010dfa1bec4c085df12f520fe2af8311061e01d405c48398e021bfc42088390b1220fa4a1c6ff0ab6155431284790892250a4cac7010dfe2652792c01500193c8e00e800c932b16342c789949e431c0437d85f49e3f091c0bf4f1d838a174278dc39d064d3c3e38086fd1e1d3c6621f841e9e2f007c0064f118e021bf478840ed81da036c0064f1588f61082789c62904753c460f185d09e1f0ebc2e74f0d966e0f1c5804f0b80360032784c0c714793c1e05e800c9e0b1bfc37e830b060a190c78082589e07091c11d4f018dfe1bf422f86409dff0e741c24efd8ca625fa77dc3c7070d3be600d8eee9def1bfc37d84950cd53bd602280b101493bce007856d1ddd3bc60078eef808a0032442c6ff0dfa22144528629114d3bb624d866a9dd71c0437d82090bed) (ReplayFast.packedGroup 6 0x1d3c3be82f30c1607ec1fc8401113a257c3eb809904210a662ec808f0dfa1c042ea86fb0dfe25944b182990302061c426858b0b422cba2ecc08f0bb21bf438086fb0dfe25944b38963119a3bcc31482990afe06a40c746b9817e11ca14cc6fd0e021754187830503ea3dac2b9857d1f35023e2ec86fd0e02175437d87b30dfe25944b389630de201640f881e90ff2023c48388cd056a09e47798abb165e26cc2c4858b1272213401b87d7043e100405787130e2e1c0c38387950ea21afc35c82f30a120a64407812512313bce38086ff0dfa15ec321890d8ad6173a483c0590dfa1c042ea81f10ff21bec37f830b060a24342bd85cf0ad61904483880f01d60962486c6fd0e0217540f8890b86160c1412d47f98dfe1bec4b286fd12ce0c2c18286250c52189c466896104c6030407580e5101e1fe40b4850905760524259827d1213044c055c7290f2e1c72047c6fd0e0217540f480590df6258c378855f0a9a0c3c17e85870ae6173c7bb85ad120e203c03887d702da087c200860b0f061c2438c80ab011208441f8889d011e257a483c6fb0dfa259c37881690a120aec35f879d0e121cb40a349038e0e1dfa480c0670019176637e87010baa003c48045d58bb215942ea4901802624023a2c4b30e89240637f86fb12ca1bf44b3870112c60c3c18281f51ed615cc2bd8901119a18a459785890b1624e4018884c92030c2c182801104c523e638086ff0b4200e42cf48f78e021bfc5978a930b4f06dc2d348c58dfe1bec336464b8cfe0d6c3c787810eb9191632585670c8920de0f885d0901715cc2cf47f7801e00323d7c04900191dee2ad83110616046a3acc6ff0dfa0c2c18285810c960cec00f802104b10bc600b800c83b7012c006412980aa0032035c6fb0dfe242c37e890d06160c1403581290afe15cc2bd8f97165d04a60ed86fb0dfe242c38086fd0ab615542a685cf02520bc425484ad096212cc481890111ee1fdc194846f08e2039432183578c2e1272178c1290e021bf40ed85cf00d61bec37f890b121a156c2aa877b01820bc431286270c522404462846f01ca03ac18e83290fee202c47b816b0a120aec1ab87030e5205121abc6fb0e0224241ff86ff121609f40b586f10ab6153438e87590f12043c1ab867d0912193424e890285e301ac37d86ff12161c0448486fd121a1bc43d782f110151ebe3bd80c100d61bec37f890b0de21ebc33f87890f221c0c38487950e4620dc3fb88f582d6044a445c21f0802182a41bc6fd0df6243437880e101be240446285010fa70ad435f47af84fa09e43fb80df11891dee09487010dfa076c2e785d10df6155418883050f5e1dec405807b02a91dee03586fb0dfe242c38089090dfa243437882f18a120aec35f87450f2a0bc413d827d0e0620dc3fb877b0c1600e41ff88f68f5f1bec37f890b0dfa24342ad85550c4a189c23989008e8b0aec284867f0d7e09463c487970f2904a638086fd03b6173c2e8806b0df61bfc4858909121a1bc42aa8311060a04a441b827b043a094406087af111619fc3c4878b0e061c143ca877d0c16150420086bf0fa60aec03a87449117094406086fb0dfe242c2ad8311061612cc08d87f68f5f094406086fd0df61bfc485890d06160c14312862904ba2312128c6fb0dfe242c094883704f6105c37e806b121a1bc41288627095a140433f844d1e8e1e22128c1290e021bf40ed85cf073a01ac37d890104a228dc22e8725864e2b8a128c6ff0e021682094c7010dfa076c2e886fb0dfe242c48687af06160c1417e82510ae2188479a88c50c5204a47ce8fa08253076c38086fd0ba207a47c8406b83b61bec3d7812900d615ec128c61b0ae101ae37d86ff12161bf448687011212162c41b830b03b609442e88f35118a18a456981290b1223dc018803903521bec37f890b0dfa243446286290f5e2a4c1228a3d017a03bc006806b1f21094609486fb0e02242437f890b0b1223dc2c588370dfa243418583050afe096c0188039118a18a45698a93048a28f405e8f8101dd04a609486fb0e02242437f890b0b1223dc2c588370dfa2434378855b0aaa0c2c18282510afa15fc237825b120200e44628627095a14043fb82b504f226cc35f80c70f3e044c385872484a304a437d870112121bfc485858911ee162c41b81db0dfa2434378855506220c2c18285d10b9e3cd44628629056a094418e83bb0652240425685010d7e1e643828767089e0304064874582aa202a128c6fb0dfe242c37e890d118a18a459287011212162447b858b106e156c2aa846f15d224042208031007228f407c80f500f63e3a094c6fb0e02076c3d786fd0af617442e7839d04a215c437d86ff12161c04484858911ee162c41b855b00721fdc259827d006e1f4c10f816d0c4a1bf448686f10aaa222c31d8471118a030415a81130e3a1c7c38187050e8a1e543a7824f0d7e1ae4179850909fe0a5c4058907025223d2445c6fb0dfe242c259827d0e0224240b686250b1620dc2c486fd121a0c2c182864b1202060428082590182044c38e87030eca0c8c22742518e021bf40ed857b0b9e174437d89090dfe242c2c488f70b1620dc378855b0aaa15341858305063a0ebc19486410c96240430b8619030213dc12c8907006e0d8c06087d3093205b42008f491205076e37f86fd06160c142b2856b04a2)) (q (ReplayFast.packedGroup 6 0x9f4259816b00b21bf44d686f1023a02fc40a87b30a120aec31281471e5219ea3dcc0470df61c0439587ff0f6e1bfc3dc866d0c2e187c3d987e1802e1f4e05d800c8f671bf437d8701135a1bfc4d5855b0aaa0c2c182825d08e61eca3dcc06b008e1bec38087b70f721fda055c8150a12030c0a480ab021d1ee637d86ff0e0226ac2ad854d0f72194c4cb80bf09391ee637d87010e561ffc2ad854d017e29bc24e8105132d1ece4c587b311d11e662bb859e8ecf05ac08980af0e3e1e3438a40eb931603ac47447658dfa1bec38089ad0dfe26ac313862913160394474472b801e1c0437d87b7008e0034188830b0ab602ec08d4705808e0bb235ac1690a463d340a342ed8abe1554176453d84fa19ec08987910eea1c8a293c2170c151406028800c895f0fb41f585a90e021bec10785f6894b16a42fa444f95f62c441e38b2c87ef02ec7b841498576052210dc7010df60ff41fb897c825b02f4219409b8c521f4a036c06d0c4e026c486839d0872157c2ad8f4706f604b45978ae915fe05e61a88322825b004437f86fd0af619140bc864101c6185c096821b007a20fc0588f3b0897081c1e1c7f90335086e008830b05fa034c136800d033601bc0e38f3a825b00442af8555008200fc069883f0162003402883be81c71c0437f86fd0af619042b585d081bb1c0437d80dd0b12257a06ec7010df6212c4ab40d78e021bfc405406d81360374486801100da1bec37f87b90abe15541df80bb025101b637f86fb0f72243400b80e300da003406b884d11d618b41e140e3887202ec07840dd825a1bfc37d87b90136243428080dd102e0aec225862d11d6034c071800d0182157c2aa82ed0df61bfc38089ab00b201bc034814911021f84395821b080202bc383871688971bfc37d890d0136037440b82bb025a140406086f11f0d0f0e57f86ff0df602f41778b2514d6120c4cc40dd8dfe1bec3dc855f0aaa034406e800d00da0bb602a83be825b1bfc37d816902d6205c40080e101be26cc31688ea813710e437f86fb062a007c2be833905da026c0b5816d100200d43f0409b8dfe1bec176801f062a10e42be8339121a0ebc28080c10abe156c2a6809b0a7a1294257899910020bbc250849b0c3e00d421a800d0fc204b40938133009a208c40b893507da0b4c15d814512fe1c9c046870d0e62057a177c55b0a9a02f424d409b8dfe1bec1768701135624341d7801f063a0c5428086f10abe153417783c30136112c2a2409b921a0c5400f83af05da1bfc37d855f0a9a02ec04d89a5025a208c293897f1ee20fb2096c0bb025a003204dc6ff0df6157c2a685210a4625fc41183ed01360032225c3f9080225fc3f083eb07da02641e2c5a90bed0f0e28080c10dfe1bec378855b0aaa15343b887030eca1e5422586bd082e1a4c27b89a50832126c4cc42ef8dfe1bec15d82b1102e049449a42ed887215f448683af063a0e7428080c10dfe1bf4378855b0a9a0c2c17e8627095a113c3b287670e061c1438e87710f121e6435f82ed05de0aec33d864d02260f0c320861b09320f1432986b4878b1bec40980e10ff90f0e3788aff162a0e0c1e183c50a89243621c890d062a3cfa486cf490dfa1c042ea81d301b6023c7c0857f0ae624343138a93165e162c0bd490d8abe156c1bd86ff0df60c2c486895b15d22b8c2c6862d10d23cd44754f8181b61bf438085d5011e1bfc37d855f0a9a173c7bb85ad07d63e04313862d12fe23ac7c1890d15b62b941e38adc9f071c0437f830b1e6a16827c0c55f0a9a0fac37d855b15fe2ba459a8b15063e0f1c4a0873706f53d2606d808f08721c0437f86fb0abe156c3db89ab0c4e3cfc574831f12ae0dec7a3c5730e6d3cfe2be8f09803e0cea486c6ff0df6157c2ad831d063e0dec4ad40db8af6036a407c1130156052206dc0db0dfa1bfc380890d0c8105e637f86fd0ad215bc32040db8e021bf406d85690ada173a06dc45f00221c0437e855f0a9a0c3c182880f0baa15ec77985cf1eee3dac2d585ad03a608fc12b80e501b607d4006804500ce0fc401d8f69033a05e253cc17b14f13bae37f86fb0c2e19ac4b2c47b083924061f88f68901f203c2af855b12020dec2ba873686870d0c192490180221c0437e85d51de6095c07280db113a240401e480f862a203a4b1c26714b905e623d817915322a24546896189a210824afc58f10c924e62c1818e9097162c42540e18dfe1bf407080df0c89246640086530ff9241e3298996919b1bfc37e86fb135e194c4cd489d8e021bf418783050baa15ec7b581f4909b1bfc37e80d901ae1912407c46d0eb11fe618582fd04d91ece3148f088ea315d42d0474f86160c1479f82588e7f0dd419b47378e021bfc0da85a08e4b1bfc37e855b0aaa190c322861b08e11ad6136806a8bb312cc08942998b6a3baa0c3c5790e021bfc0d585a0811f1bfc37d89650e02258c37e830505fa175404785d9030e15ec2e78f6b0b563cec2d0884d055a162c7cf8918830f023c37e87010baa1bec37f896512ce258c2af855b0aaa0c3c18282990c4e25840c381f51ed6159c2b9857d08de1c9433b858912720dec77b832115d5061e37d86ff12ca1bf44b3862712c2176404787010baa258c378830f05fa05dc0c081e3030e21342e78f7704f608742c585ab0e7e2ad44d88b2d16661ad40d287370e0a) (ReplayFast.packedGroup 6 0x55437e89ad0dfe26ac313862901d5025e04b809b0dfa1bec38089ad0576142405587b70dfe26ac378855f0ab615542a680fd1316135c3ff84b304fa17c4312810f011e3d7c1df845b0d7e1e5438187890cf6193424e8997090a12241a58af8821f02ac37d870102d21bf44d685090576043c0a3806110fe0e7426b87ff0dfe26ac259827d0e0a030c47485f10c4a1bc418582fd113a1afc0c087950e061e2433d864d0d6b09b40cc45f18dfa1bec38089ad0a120aec26b87ff0dfe26ac259827d0e0a030c474853f81823dfa087c6fb0e02135c3ff86fd135a142415d86ff135612cc13e8705018623a4060830b060a21d439687090f3a1bec380810e89af1bf437d8701135a0aec28481690de2156c18885f081fb1bec37f870113561bf44d68627057614240b486f10ab60c44185838f0ffe046c0608f86812f1bf437d8701135a0aec28486ff1356156c188830b012e262c1c787ff023602ec07e438f895a05a413e80c50d6903f637d870100aa1edc7c940978e021bec04b89a109e2015404d86fd135a0aec28481690de2156c2aa80fd071e11c423780c10c4a3e1a1c7c7010df61edc79240fd89e21c0437d87b70ab615542a6831106160bf400180bb0256046c238847310421ffc2c080fd01fe01ac4cb826d0936199c2b88363071e0cda10ac5ad0ae1025e38086fb0d76147c4cb855b0a9a14844be82fd0622148c410816507ba126c20b86fd135a14241be853f0112025c3ef809f117a085438e870d0ed6135c34984a10c3e1edc26580bf086a01540068141027a155418282ad0b7607341cc85cb03c60ebc782801108f11c760b4871101591aee37e86fb0e0226b438e89310d321aea38ec72900aa1c0437d87b7060a0bf415685bb0e4e1c74395c0bb1f251c7638086fb0ab60c44185811b0e3a1ffa393c7010df61edc2ad831106160c14060811b0ffe030c06288e91316096412e85830c7615c235dc37d0dfa1bec38089ad057614240b486ff13561bc4185830509aa1dac38687270f26051435d80c10c4a18a412e88e88e53132c1be809b0dfa1bec38089ad057614240b4855b0a9a0c4418582fd0d2616dc26a86a90ed61874310870d04da1274393806b132e051408280c102361ffa38ec6fb0dfe1c044d5827d09661bf44d682bb0a121c160b486b5921205122f8c30b023603043b28f8684a3094433d40d38e021bf42ea409b81a61c0c3ca87290dfa1bec38089ad0576142437f89ab0de20c2c182809b0d7e23a4312825d0dfa1bec38089ad057614240b480c102890ad602b800c8343013c00641498b0a0ce2087c6fd135a0aec28486f10d7d034e37d870102d21bfc4d5871d01a61ffc259827d0221034e37d8701021e23a43c487b70dfe26ac37e855b06220c2c17e811b01a61d9400880e514d6262c06d84ad029209d4035826d001a185c38285810c810526188830b0ab6046c3b28a6b01b602ac4de82fd0df61bfc38089ab0de219fc33d81490c9a1f7c136805b00d621fc483861b0b963c020a4c033006a0372087c6fb0dfe1c044d5871d021e1ffc2ad83110616046c37e86fb0e0226b437f89ab0c5208fc05587b714d6004432280db08da0354176800c821f09e40b484b30186043a055c6fd0df61c044d686ff1356016439587ff02d612cc13e81a111d205240558149001e1bec38087b910421cac3ff816b0f6e011c09282b5001a24c43c9812305a61c344d087310a46057215ac6fd0df61c044d686ff135606844748629056a003c3db86f1008e049400689310246268427f86990d75052637e86fb0e0226b437f89ab034223a4314800f0f72208439587ff04fa12cc02c87b70de20c2c17e80ff01fa265c035826d0c9a199c33d87890e061ca40a48815008e052c00680bf0f66212c2c08642829305ac28480c3029114f63a08a3c83431c0437f830b060a26cc0d081870ea2096a10dc1f10319078639087810e71068629e89b3001e1cac01d81a10162257c2c088811366003c37d87010f6e06340f08071107e205404787590c761bf437d8701135a0aec28487b910421bfc4d5872b0ffe12cc02c87b70de215542a6830f05fa065c2b882110b6616c42f884f704361ad44d0453d9366292437d8701001e1bfc4d5872b0ffe09f425980590dfa26b43db855f0ab61554187830b060a0bf41bd803b016206640cb81a10c4a14f412c8583031a078403380710422003440a850905761c1c062898b0c7611c42b884270be23da2383c16b101d14f637d86ff0e0226ac39587ff096605ac378830b05fa030429e41a18df61c044d988650dfe26ac39587ff04fa12cc0b5830b060a097412d80c102ee044c39081f10e0e21fc39c821903412926007872b008126ce18589b3060a06a412d49b392ae03040ce823f0df61c043dc88210dfe26ac39587ff096605ac378830b05fa189412b89b301fa01ac29ec26d0c9a14f24d9c17d1491257e37d87010f72208439587ff0dfe1bf418582fd0b021d3c44086410c2e09b403580fd120d255e185830503520962486c6ff0df63d5a483c6fb0dfe1c044d5855b0a9a29bc24e890691031bfc37e845b0c361902426c64d04d91c7e3c6871e9047096439247b986160bf43dc826d008e1bec38087b710461fda425c6ff0dfa156c2aa87b308e21912411c6fb0e021edc02387e10c9a1bfc4d5872b0ffe))) (q (q (ReplayFast.packedGroup 6 0x1cc4325815d12ba03fc1b1872c8e13298c2418b1e88fb11f437d86fd0e1223b406d86ff135e1eec04b855f0ab61ca42c4858b12ba21ac1bd8031006e026c7b1830b060a001c03e818104b11ca639486fd0df6036c384895711d91ca637e86fb0dfe26bc312872904fa12cc378867f0f1e1e0439c80db0e1223b404b830b060a21ac10e81a502ee0962394c6fd0df6036c33cc3110ab60c2c33c447d8df61bf406d86250dfe26bc04b86f10622156c185831d08fa2574325827d0cf3046c401447d8df61bf440c86fd0df61bfc4d7847d090f09ec13e886b0072200a23ec363028e036c31286fd0df61bfc4d780970de2156c2a68679100612cc23e858b10d600dc3f1821f08021cd433d864d0932266c2438967065226440628a330e5228aa243c1690a0e0174057871b0e2e1d5c3c087770e42151424381108e6b025c200821f0dfa1bec37f89af096605a43c587910f1a1dd438a8723015e044c02e80c512ce0ca44c8447d8dfa1bec37f89af0cf2200c2598363028e05a406d8625012e1bc42ad854d146e2c7c33f80c50f161e444c8878d0eea0ca43b9872312ce04441fe850708fa1cb624d899a8cf30d8c0a381690af6189437e86fb0dfe26bc04b86f1006a00e43f1886b043e10042c58b1f15f61ca459886790c2e1e2c320878d06521c544b3805d015d1ca637e86fb0ab6153432684810932266a384c6fd0df615ec06d86250dfe26bc04b86f1047e09e43928645063a1c24325c3ff0b1212c4325470992ba0ca47794653808e3df206dc57b01b50ae658f8a630906266a0c2c61b1e09036e39b86fd0df60ae406d8653030a0e7437f89af012e157c2ad837b12ba162457180e30e0710e41934653857211b4071439189ee0e443e942b98572036c37e86fb0f76157c2aa865308da0efc35fc0550e55194e15c86ff0dfa0c3c182864504ae07d402986fd0df614263dd872a895315d42b842b98df61bf406d806f04eb1eec3f0418581360c5c07341098dfa1bec37f89af0ab6153418582fd093a09b44cd806b0ca60424537410d8ad6190a073c0470fc1034e0b48f8881370c5c04d80e701a6036c05d8f170309034e07380d3021a01ac18582fd030a09b430b86ff0b021bf432086430e9e0cc4139c1a90319094618b801506c60cda086c0e7021a051c37e87010baa06162af8555077e16b42f841478b022202086c265121a0c44185855b02360c142aa815501ce189437f86fb0a9a12740868147102e204c3298728828f0994486855b0a9a127431280e7060a155418881550616046c086818502d60c5c38086ff0dfa1bec37881471f1203144c784710e6a17520c2c6fd0df62334394899a828f12cc139816b012e1bec378855b0aaa3e2428482bb0e8a031435f858b0b121e543ce87030e121e24396867b028e194c43e898310ba253402d806108e200dc19487d6821b1bfc37e86fb0de21fbc3f4880110061ff43a882b90a1209d425482510d7d039e04d8625062e1bfc37e86fb0de2156c2aa854d06220c3c18583050af6039c0fa80fd02aa061400680bf0e82046c08687e91002200c28482bb0d7e1e5438187890eb201ac4868275093a1ff43a884a90cf51d66188830b062e026c182830f01ce07d407e855b0af60614006811b017e1d623a0c09b062e0c1418780e703ea15ec07e8185001a02fc37f86fd06160bf453087930af6156c2a68265121a12740cc8f3b1de61d04392410d821a15ec182830f01ce07d418b809b01fa061400680bf0eca155418881550c4a025c37f86fd0df61bc42ad854d0eb201ac4868105093a266c4cc88130e8a030c2c588df1e7621723acc57b060a0c3c0fa81850dfe1bf42ad855506160bf413686170c86190479d875908e11d9637f86fd06160bf45118a1714661d943c9c06b04da185c77584390c811d961328267121a290207ec0bb1e45039e2bd809b062e157c2aa80fd01b602ec00680e7003e0efc2df87648e8b09f43a24765862e156c2a6876508fe13c47b4849d0ed7185c2b847658a9a0c4417e83dd0712059409b40fd83c603f23acc36300811d4637f86fb12311d0618b86ff0dfa191439ac329069506160c280210e491ca60828a6e81fb0c142bd83170dfe1bf42ad854d061622742df85710c36185c12c86450e4a0ca407e47278b0215c20e4c57b039215c238ec5af0e1b0c5c385c57b0ae11c1618b85708d771bf437d80ea8c771e7c0af870b0e69189e185811b007917c638086fd09af15ec2e842ed8e021bf42bd85af0ba1038604b86ff0df624d42c58844815706a40cb409b8e021bf418782fd009a014c04d8ef30af6175479d8f770422065a04dc55500aa157c0268001062e1c0437f86fd0ab615341df857b1102026c7af80e10ba202ac321861701fb12741a540e1862e157c2a685a907e20d22055c63b0af60c5c2df8570813715542af857b077e0c5c1b18338812f1c0437d855f0aaa0c4418783050f6e02ac04b881502aa3e3c008809b01c2036c07e800d009a0bb405c810f86c600f207ec3050156155418886fb0e02025c40a81550136036c0088f8f0dfa26b43db800d05da11b4036898a81370c14055855506221bec3808097102a0554008809b1f1e1bf44d687b7001a0494093893113421a6459e80eb8b561ab2073c6ff0dfa039c074864481370c14055855506221bec3808097102a) (ReplayFast.packedGroup 6 0x35c01a815d002203044d880db165e2a3c1ff84b1005a0cf41ac875d0f021c843af87750ea61eec37883110abe153418782fd04f218ac12581131322200c06a800d02ca298c023882502ae02e4179821f0fc5057606d8b2f151e1bf437d830b060a1ca2064ca0b140e19dc50640af88de10fc4c840a98b5e069201ac0a9018205dc37e86fb0dfe26bc04b80af043a032401b803510d6200c2c5827b02ba05ac25981e10225032637e86fb0dfe26bc04b80c90b1606a443541a58afe3c42064c6fb0dfa1f8c0b680af005a0d8c23e821d015203040bb86ff135e025c37880c90bb618243bf87850f021d5c390873d02ba21ac01c880304fa17620aec27b0349032605486fd0df61eec18782fd0352065c108805301f902be054801d02ee036c37e86fb0dfe26bc04b895d0b1223dc05781a9007d02be05786fd0df62574054801d0f760c442af830f017205740648585003a052419b806900ea03b40c840c9812e1bf437d86ff135e162406d855b0aaa2b8c23780c91321057637e86fb015200743dd80bd1ec5032604b86fd0df61bfc4d785890f760c7c21f8967163e01a478340af8e021bfc2d340a982ee00b406d86fd0df61bfc4d787bb012e0c442af830f06160c1405487e30172004c057895d0b1223dc1fc8585066e01d412e8190815f036c37e86fb0dfe26bc04b836306da00dc1fc886b0b162cba054c02d01b61bf437d86ff135e025c188855b0aaa0c140578155103202a41b1836d08f20fe44c88b2f147a2764064858b00b623b44358181110502a618880130152156c31340af812e100410f816d005a0cf437e86fb0dfe26bc02c80af0e361c5c3ab87810eee1d84390815d12ba1624258835882bb00b406d86fd0df61bfc4d780970de20c442ad85550a9a0bf41b1836d08f2264425682b707f2282c5978ae90b16111443585450072200c13e815d02210fe637e86fb0dfe26bc06d855b0aaa11e44c8830b060a068a15bca3d144e14f421f80ff1465068e315814384ba23b207fc61f1ded03661d8804b00fd0196188854d05fa0592016c6fd0df61bfc4d787bb012e0c442ad854d05fa00b42c4858b12ba21ac10e8039006e00c440187e302d609f4259840100ca02bc3b387190e361c5c3ba87570f021d4c3bb87210222059441280ff1336126c32986fd0df6153417e831102ca209406086f10aaa0c144db815502ae056440c82f302861512032c6fb0dfa025c37f89af005a162c43581a900b2025c37d86fd0dfe26bc016858912ba162c43580370fc600e440180310abe156c2c3837b01b6019403880d9121603d47c780f881b3016437e86fb0f760c3c182832912ce017402f8819110603647c281f480e3036c37e86fb06160c1451e8263143623b41238a2280cb036c37e86fb062215541858305018205541318819018623b2016c6fd0df61bfc4d78447090e111c10e83f906ea11f437d86fd005a1f8c0b680650eea068c3bf87810f1e1c8c37f89af0de201c44358039036e200c25981130cfe030439a41a3812e1bc43054071833a1c0437f85730b41019637d86fd088e0fe410e86ff135e1cec0da886b04f6068a016c44707f20dd410e80db0dfa1bec37f89af0622157c187802d017200dc01a805910d6200c13d816b0966150c0328991056e220c0388819018a150408982b30e4623b43ba890b0e7605dc0d242b78dfa1c040e985d480cb1bec37e854312ce1bfc4d784b300b2036c3dd855b0aaa11e423780c1017a003403280671032220c28382b70e0d150e37e86fb0dfe26bc259805901b61eec2ad855500d201d4039800d1106206415b8541132211e405e846e8a830314281870688fb036c37e86fb0dfe26bc04b83110abe156c2aa830f0a86150420083fd0fc6259c05c8037006a01d4039805910d6200c441881904f60adc38380c50e590fe6223821d012e1bf437d86f10622157c2ad854d061e281c1bd8afb0e6e11f4304840107f20ff43f1898112ce02e41d883ec88fb157c2ad844706f6005437e86fb0efe1e0423e867d10051ca651b8263049a23b233ec3110ab60c2c394811a88fb1c843c789b115f61bf437d86ff135e1bc42ad854d04fa12cc33e81110c9a122423e421d812e1bf437d821d043e21ac01b87e28e6f1bf437d855f0a9a176c1e683f313011cd606d86fd0df61bfc4d7855b0aaa0c2c182826308f223b43158990888f1bf437d895d01b60c442a682fd02ca209439a880301ae2cbc5038a6302b2111a39ac3110e021bfc2ad830b0236004440587298dfa1bec2a687bb0abe281c57d80bb001a0154394444782ce1bf437d86ff135e12c404b858907fe036c378855b0aaa153413e80ff13361284326867d0f161e3c3c8878d0f021dd43b9875d0e4615141ad8113088e0c74396c0c108f22642394cb1107da0f244c0467b8f06192e3ba871882bb05940ac882481b7036c2c3857b0c4a1bf437d86ff135e1c04378815d0cf6200c13e84b30cfe1e2c3c6877d0c96161c04b86fd0df61bc444587e28cf7036c2bd88f88c9700dc2d0447d8942266a084c6ff0211057637f80db0af60426380859e81b70c1406d8555062211f40aa80470af6189437e86fb0dfe26bc3dd80970de2156c2a6830b001e003409280bf023a048c49b8825134e046c08482d302ce148c401864d0c2e09f4259867b0c821e1c23887a3063a)) (q (ReplayFast.packedGroup 6 0x18ee31d89708a07140c59b45a78dfe169a283c7010dfe141a394c71b1579189e37f862710711af630486ff0dfa1af434b883b0b162482391cb070e522cfa2f0c72d0e462bf22d3c5a70bc220bc2c488268e372acc2408aa8888f1bfc223871a8e5b0f2c1e68af48e531204595450395fa120459044478dfe140c4ca84468e470f245894721848a05fa38dc5031292162c42447198dfe1bec04b89a50b16218238bc5550a9a1c4605f84f687fb0ff41fc86fd00d60ff434b89048e0f1c0437e8097133e1a5c49346f78996108235ec8550b1a24fa15cc7010df60ae235cc6fd0df625bc4b8869512d11a6637e86fb129a251434a894a8cff1b4c3504639852608f22d3c7010dfe169a313c58b1225181e30386391601181e31386068cfb25fc45285df12f1121e38086fb090e227a33cc1d5038118fe37f86fb012e26642c4894c8c7723ec328896c8c732be42428a588c4f12042448a608a071c04281460b83ee070a304c0dd0e021bfc2148697107224b42c7891088531c0437f86fd0851181e593848314dd178e57d802714c5140e42c8995128d037637f86fb012e0374281858d12b517862c5858d112d176637e86fb106620c434a882a8b4f22e4416858f1129167e0138a728a870bbc38086fb123e177c492454184ca08f229fc481084114f658d8af50df6156c2a68a5d0942122445845238dfa1bec45488a70a131a541c3450790a2214c2c488468a071bfc37d80dd10d113fe36985e8895b1c0437f88a511461624449448792e2177c4b5447d83a61742223c58910b5111614981c2885326a4431858f12a90ff637e806b11e21a5447943f98d361a64016438f867225dc34b897486b33db42e843398dfa1bec48e89250d2a248a197c86f0bba21b2188c39d07050bbe2f185e1012d0b4e1e583828573224c4a085df1275098e2aa855b08f20c2c18282630dfe28bc5888b1b15ba2a2458a824d089219dc46d42b78c7218fc2b842b381d20b2c0aa427b845602e213cc52d0ddd09d62f2858b0cb1092e08a80f4843b102c2868562842f1be430441e1882602e20d1c2170c0d05560b8815482bf13fc37a852302ce0ac434c82d30c761af20aec61d1e5d03e600a85770e7d03ce07c800301e5055e1418034822715f419b41098afa0cea06dc4b70a6210142b140c98b5217f2063c247049a3372062c61b063602f422f8434806b12ec08d402d8df61bf401a88030ef61bec37e802d018e013c2844035805a031c02786fd0df61eec01a872b022500d601a80db0dfa1bec188855b0aaa0c140608479018a055406440c7818e031401680450dfa1bec13a40c5801e00b402280890dfa1bec3dd8097016200343f180c502da087c20080ad10321c44092811d02461e8c49b8825134e1cc4169852302bd031e01a80db0dfa1bec1878305018e004c00881f50e6a220c54989d903aa2aea063c5550abe00d406383bf005a014437e86fb0f7600347c781091031050e30e86aa818b00d406d86fd0df6156c2aa84791322044c062867882271bf437d80db0ab600d42aa847913221bfc4d7830b060a068c51e4109806a036c37e86fb0dfe26bc188855b0aaa0c2c18280bb023611e412e8803132223b428182b3071d031e37d86fd12ce1c0418783050baa07d42bf85cf0b5a06a401a86fd0df61bfc4d780970e0221ac2d0858b16222b8c1d189d2815f0dd42cf4035806a0dd401a8577021100d6016808901b61bf437d86ff135e025c1858305006a264425680af0b12162c4ae886b006e00e410e87e3100605b420080ad04fa1c5c3c08721022603040638142815f02bc0ab86fd0df61eec57d815d146e007c125800c82bb1bec37e803513221bfc4d780db165e18ac29f88ec806b02bc0ab86fd0df61eec0f0803504f20574010800c84f3055c0f08035015e1bf437d87bb1e2d00d657d86fd0df600d451b824b817a0bbc15c403581b62cbc37e86fb06160c14060803483c302bc016808901b61bf437d86ff135e1eec04b855b0aaa16242c5895d10d60ca41978037043a00e44b3800d0fc6200c1fe816d04fa12cc056871b0e2e1d5c3c087770e42044c0608473084e10a44cd89a709fa1bda0acc57d0671055e04b86fd0df61bfc4d7836312ba162406d87bb0ab615540ac80af0042052400680fd0d71035e10381d0819326440628818815f0134016403584ba2b3c12488ec805b1bf437d86ff135e025c0168035015e0324503858906c62572064c7010dfe0d843cc40af806a00b406d86fd0df61bfc4d780af01fe035c06440af806a27e406d8a0b0dfa1bec2ad8555015e281206bc7010dfe15cc1b6859e806b00b406b836d006901c600b87ae806b035c01a802d01b61bf437d86ff135e025c2ad855506160c140ab826302ba23b42c5886b06c600e403884791006031c4c8415981b62cbc54786fd0df60c2c182825b159e091c476415781ae00d401686fd0e02157c2aa830f060a0d8c00880bb1ea6011c029805501bf07d41df85d481af00d4016833d0dfa1bec37f89af012e25741ff858909620d643ae87810e42035c4d8815d0182037c401827d0225037e37d86fd02ae23b401a80970dfe26bc4ae858901ae05744d883ff096200b419e83590eb61e343b986f10622153417e80e501be05945318991103220940ac85030a89055e04b86fd0df61bfc4d7895d0b12) (q (ReplayFast.packedGroup 6 0x1812088c16b02211ade37a86b68e5f1d5c39747598eea1d7a014c78d00511d4e3cb876c8e1f1e5c3b145458ee61512179c7710a890ace3a982f280531c3c0144167862a3be20adc16702b502b60b680ac80ef01dc15942798df609e213dc17504f507860ba81e081b3006c06c403582e600d20a4c0210291044e18a811282130c540844755803223fa3a8c3151e1104b618d812c8e970c547ae4747862a3d0a3a0c2871e691cb61778840866f0c5419b40b982ea02e21cbc319072d05960b781648c2b1c0430a4335862a0cd219dc315067510ce18d843288630c6c218442f863610ba199c31506650d2e18b834a86930c5c1a44435863610d221bc31b086d0e4e18c839287370c641cd411b82e6046a1cac31907290e6618c83988e4716b478746918dfe1a42377c6fb0ddd1a3e37f868e8d1b1bfc346468b8dfe1a2a344c6ff0d111bb637d86ec8dd71bec37546cf8dfa1b3a384c0490ef903e618a80f882af05cc0ab447f80ae11fa356c06d15511a8617985451e9e1d5231dc74b05e5167e05d813e87eb01140588080869b0c5c1f3834c87df0fd42a583ee889729cc0118a12879b06d40cb406d9e8e01b20d2cb1b09022c2a036c6ff0dfa1bec1e6806d034a16e43108ac50d560a4c22584878a8219b2225c299079a01b40d286fb0b721bf431086a909de2b142af854d07d6156c580844b13fa128431d41a58b5e0a641e68b0700da0c6c37f86fb0abe153438483f313fa069430f8ac50cda099424380570e71121e2cf8af4834b0f3438489fd0a9a157c14c83f315fa2c1c036831b15f6156c58086d3034a2a1424385e100ae0e5c1cd83af09960dec06e819d0d4205ec303c29303a6073a243cafb0dfe1bec2af855b12fe1d9c33b837b028e2bfa036c5af0dfe1bec2ad854d00da121c03683cd0e4627f42a6855f05320fcc57c8ac50ab62c0424c863b0632015c1cd84cb0c0e108231dc6fd0df62bd42f0863b04ca08f414986550d5901b61e6872313fa15342af829907e62be456286ff0df62c1c036872d0632015c1cd84cb0842107c23d866b0ce2185c1328aff0472110c12387508e5b2bd42f0853d89a20e1a036c3cd15f20a6457e8b070e4627f42a6855f07e62c04369802d0a7a0c6402b839707360ebc2658adb00da107a391c5af0e130f343ad8265158a18e406b406d888201b4515453d960e2be437d85550a9a2bd427b85e109a225da1e6c5af0a7a0f3430f8709004e00944f347098636156c2aa804f040e035c0e68197017e00340158015002202840e48479025e10d22cfc5e1047a0fe41c340d7809e035a1e6c53d0dfe1bec2ad854d079a121e30e8eec879b14f437f86fb0ab615341e6856b1dd90f362ad854d09361d742a6855f05321d641f9853d0dfe1bec3358567090e2ccc3848a07079a1d1c3bb44878a7a1d7414c8759090e167c02b853d0dfe1bec335856f0a9a157c14c83f3072e19c4132855b0e4608f414981d103261af41d7837a890f1bec37f86710a9a157c1f9855509ee1dec3a0829306722cac53984830e5a121a3aec2990ec21d6602782070eb60744149874184ca08f4391c02714a51bde37f86fb0cda09943ac453d8dee1d9429e46f7853214f402b85bb06321bdc1cd84cb08961d8439183cd140a14fc50647238dee112c2a6855b09321e1c3ae46f7853215342af87408a7b14f414c86fd0df6157c2ad854d07d61bdc391844b0ef61e142dc86210d52132c3c084a10f0f0c2c17e826d0c751e160128a128e471bdc29e855f053215341f586fd0df6156c24c844b0ef61c8c2dc82ab0d5a132c3fc863b0f030e1c58d477f802a0dea3a3c7010dfa3c7424347238ab6153424c87010dfe2cfc59987230c7625b4243896b0b16064c427472d83261cb232ac4cb070d18ee32a86ff0df618ea29ec53d0eca1d1a3b3c6ff0df6025c4bf858912811d1e29e86f70abe0a642a683eb0636014c05f844b0ef61d1c0128a068e8f1d9c37f86fb012e25fc2c5858910ae1d1c4a0477d8b5e07a40e7477b8bc20f1c50047778dfa1bec4b7891b0d2e25c23b2c5bb00ae0c6c14c855f0a9a1ce43a0c44b07e51bde14c844b0ec118fe01580a08a7b1a4c2ad85550a9a126437b863f0b7614f231fc6070dee1d9402b83190ab6153424c82990abe1ddc0e8820707e60e5c3b386fb0abe156c4b883cd140e18fc1bd87411e1d1dde02b83190a9a0a642af829308960fcc1cd84cb0d421d9e369875c8ecb1bdc2ad854d09321a4c2aa853d89ee181c29e475d804a283229ec55f053215341f586b90bc20bbc1e38a011636081c369853c8def0a6459085030b5e1bdc3ae4761804a282237bc30b05fa09b402b83190532157c2a6875b07e61bdc1cd475d96422584589475b840e066a3acc23d07f210823a8ca8501fa28aa1c7c2ab02871bf437d814286730ce41fc838e8e9f025c38086fd0e9d0e3e37e86fb071d1d3e48f869712f51d160118a6e8e83157c2ad832b06f51cfe5548ab506a22a8a32ac6ff0df6195477e806a8cab193c32a88fc8e7b1bfc37e89590d2a253a39dc6770cb5141e38085070e76163c2c5893a8e771c0437f89790b1a24f239cc4f107351cde37e86fb09de1aa239ac7010dfe20a4452858b11451cc604b897f0b16215a35ec60901ba177435e472d8e021bfc37e86fb123625ac4b8896d12de213c2c586971665) (ReplayFast.packedGroup 6 0x255c2af83c50a9a251c1f587010dfa15541df887112eb15fc2e7495d960e2bbc1a88b329137157c1e2854d128e0fac4ab87010aaa25744ba89770a460f2c4fe8ef5077e023c2ee889a92ef156c2af837b078a15344a383eb12ae2bec2d382b90e7e01b40fe89fd12e306a44b849758ab6157c1bd83c50a9a251c1f5895705721cfc03683c706a2148c0cb81fd0352281c4b8cef501bd25764198ada92af251c1e28ae516262bf4596835112ae2a4419187010dfa0e741d185d503e227524abc3c515ca2bf41a8806d128e05dc06f895712ba2cd43cc810d8e021bfc37e817b02fa074c11f810d0ba1257638086fd06460c941ce84490b9e28e42b680e692af15a42bd8b35064a112421f8a391642005c05e80251dde282206fc7010dfa157c2aa830f060a037a4a3c06d078a1c0437e830f060a1c8c0db894712ae15fc44c81f50baa0e744ae8871860a01b418781f50ab6157c1bd87010df60ae439f896d12de0754197c969065e21c24b7c30f06160c1417e8a8f1e8a0d44542496d861e0c2c18282fd13a6272c1a88f6092d30bbc38086fb10f2177c43d48998b5a012c1da83968b4f169c1778506912b06a40fa42b98e021bec15c82ef112a177444c495f80da06fc551894d8e7e0c8a0dbc5ad00da1c0437f86fd061e0c142b985d10b9e16841da81b703e9251e2a6855f078a0fcc391806d129a065c0ce89570afe251c4af89cb150a259c356495f92be2ad44e98967151d257e187830b060a0bf44af896902f23d824b4c1791546259e0ea817a92bf0c3c185830505fa05e47a2494780a20c641da894692bb2b9457e81791659255e182806d0e021bf42d685d1061e173c1da8955815607d23c2c4830f09253e14d823c8e4715f4391494d8a9a157c1e283f300a216b418c806d0e021bf41878305073a17542e7857f128e07d21e2c7010df60f124a3c00f016201fc006811d0141251618b81770e021bf41ce85d50ab60c3c1858305033a065c4a28947013a026410381f5001e003403f803b01a2046a4a3c19703ee066413287010dfa0e742ea855f061e0bf44a38b150b5a0f6c2e782110ace07a413d894d002228f43c88ad2929b1bfc37d830b05fa00fc1a3866b04d9251e38086fd073a17540e9855f0a9a0df41f88299037e2aea4a2c19d02ee065c18b87010dfa0e742ea86fb061e0bf44a3894b162a25144ec81e9094a08424a5c7010dfa175418782fd0b5a3c841cb81c70421251e1ce8947162a01444a4c5ad072d251e0bb839d128a2764022800f016201fc051811d0019251638086fd073a1754187830500b20e8c0fa8ae90afa3daa2f9c5f30ddd250e142868e9283000405c822f008124fe0108336927b06cc0cc493b8422088c0cc493793ee27e42b149318c4213cc05f84348b2719dc2c9492d83ee1eca43ec1f7037621f2493c1ab113e06640c7827f124b0b84136492380421614466818c92430d3c1a5491f82c2082c053491d890a107248dc265033124660d581989217009c6af49098a820662483c439085d23fe27980bf107d1dee3bd81c091fb23ec5a986538636194a47dc31b1ee523e61628221062523de1a484b7093923ce4e889cf062523c62d8820d144123b633b859491d3063c11f823891bf130408d48cd83a6070245ecd5d06a23552458c4070691227e0d58196913b08cc05248978872224e265841e911700647774883890a1e3a440c41d10ff0d3c23d834a90fb15040cd48759bc621be0138d348e8f0dd43a340879a5e008c60d4083810e0004041486d8c4210d4219848b09cd21ae1e9882490d30b8410848658d5e1aac172827890c7099c3c84861850a1a323dbc25106c60e743db485d804e35aa42dc2650cb121661b1834a90af132c77f48558d6618ba429c4cb0e0610d2428c2670479116605e84590869213e2c0845b0675212e1a787b69093210421a44e789b6139c2b14847804e3642422c45b08662106001833a907f188421b483b8b6220aa41cc0271a5d20ce1e38382906316c4393482f840620b60d7819690571864254482984ce1e02413c439083d20961ae8348904307f40df4747802a1d1a40cc3c70689205e1ce8439067520560088040902702c401f480f84ca202e0ce8198831306a40c448038cee18c2400c677049218c23f4c7e10fd11ffe21c841c8ffb066c0cb81610fdf0a0413647e185461f823f4c6190b621ac435786e50d8a0c4a3f1c24904711f8615483128a3b131c07a42cf8a3a0b3c0aa47df8406069e0d381968faf379c3e9c0271a711eee11f86468f7312042428d308f6f1db41a447b384ca066a3d7c1970f4706740bd479f870e1e7623d87708f3306740cb479789961aba3cac0471e151e4e10781968f23091411c478f888610723c6c2650f17066c3c4c1f7037d1e1e13281c303ee066a361c6190d861aba3c2c44108391e0612382388efb05ec0df819d03ee065a393c3150c321c9a3bdc1d303211dde21f841c8eeb0d3c1a4477385261d823b8c3c11ed11db61e083828ecb18647934763808e02ec0a5813c8ec3197421086d109961ac2236c46d0b021d421c8c50d0721056618a81588ebf03044a1475d8bb61dea39fc06d0e7d1ce602a87388e5301b4394471b80da1c6a0d1c6f90345092e008824a8a4f1be42934757850e3cc22cec6ff0b3905160b481448db31bcc36c46058df2))))) (q (q (q (ReplayFast.packedGroup 6 0x149c57446db80a60aac0e8464f95c215542a68add09ee134415c464b871213da2f0cb1f087e2cba2ecc543164a110451e4543887e112451945278c52222216bc7010df60b5c44845038ace1bf4380856b0b9e0e74045819b0a0614961a58523869e0c8a282c34b0a07199c3fc44b180a20f7405284ad806e0d221ffc2470cee10fc46d43a7957607f4505435b957e1b4c55e4339893a3da2197c49d12010b5e2ee888e85770c2c1828822834709b40cd406b878a022c2b386fd0e0215ac2e7806b16261c8c572839d033601d459b80ff0c2e2c8459a816d887e0c9a03ac30b05fa2132035c7b306fa022c1e287010dfe15542a683c30c9a03fc30e861716422ce427b8ad1166a134415c806b00ea0b5c0d181bb08422674292840102da1b6a0d1c2d70c9a1c0437e8905133e199c2008993034614943bc87a10db501d637f86fb005a2694314823880d70f1404583c301fe2c8430e8b3909a215541be854d09ee1c0437e85670ad617442e786fb0abe0aec3ee807500d50aee04585670dfa1c042b585cf0ba20df41e183c501fe2c8430e8b3909a20aec568869704790aee2aa80ff0a9a187427b86fd0abe1f6c482807580ea199c42c83be85731bfc37e86fb116e22cc45a81bb8d2e3c4a045cf470115023e38086fb065d022e03687010dfa0c3c18288710afa0aec04589550ba1022e036808b128e0f145898aad0abe15341f5830505fa16ac19c85bf011e25a40dd82ad0a85023e4a3806d011616ac58e8aad078a2c4c588855f0a9a0fac38086fd011e0ae4256889b0b12025c4ab88ba811f251c2af83c50a9a0fac438808b1626065c2d58315006200dc0fc808e867301b415d8197060a0c3c38086fd112a1752047cb1d00da2ab40478af485770f144a3806d10e2022c5898aad15ea15f418a855f0a9a0fac38086fd00360eec2e785ab163a3bd4047ca010eba07f4293408b811621c418a808f000e1e540cb83c513aa01b455b81a905672a44158c1d50ef907ee1ce85d482db068c48187a4811f0f140458871062a251c0b68a091e4a1784036855f0a9a0fac18282fd011e2ce438b82ad067105b61e2808b10e2157c2a6894707d63bd41e2854d00da2adc37f86fb0ab60c2c17e801515a2023c59c829b02da15ac0cd826d0cd623ec24d416d861e01b455b857d0e021bf418285d103ea06a4491408f80da2adc2be83150e021bf437d85ab0ba215c40e986210c3a2c8428184210382132c14980ea811721c418a89470abe0f142a683eb06b60ae400a808b0796113c17783c7113627f402680a5006e023c0068f7b0d5a01b4380830505fa1c5c2ec82ad158a162c14d888e811f1ab42be88b8811721c42be806d0e021bf41878305011616ac2e785d107762552045c2b110e2157c1e2854d128e0fac1ad8015062a01b437f86fb011e2ad455f808b02da1cc2045cabf05721bec01b816d0fb2022c4f981f9809a02920b6c72d0e02177c34a874f0a4625ca047c2b10abe0f142a6894707d60d6c15c8871032e07f40fc81fb0abe0f142a6894707d61cb418e806d0df600dc01c83ff0a12025c3ec816d080201641dd80ad011e1c4c282870f074d05b637f86fb0de21554182809712fe1f643fd816d080202b413e84b30e2a192c38f82b311ea0aec060815510210ffe0fe86fb061e0c1443c8a130bbe3bd40d489df03ea2a640ea887a856321c42af83c50a9a251c1f5835b0572005418a806d0e021bfc37e86fb0de222a445188a7114a0ffc39a86010c0600dc01c87cf0fe205b413e84b10a4e2c1c2d3888d05620b54159864b004a02b22d3c30505fa0ab2293c6fd114e1bec45486970d2a223445085238e2e04cc00644b18abe0f142a6894707d615f403687010dfa16ac45c85cf0ba21c9c55d83bb1e7622121ffc55f078a15344a383eb10e215f403683fe86b721c42be89470abe0f142a683eb00da0d3c4ae83c706b612b41ffcab50a4622e4599435b92ba0f1c438831d0abe0f142a6894707d601b439685a7032e0d6c04b864f0ecd0d6e37f86fb07fe177c293897f0f0612c43ac835a8ecf2ccc18282fd12e1169e2af83c50a9a251c1f5872d12ba0f1c1a7887100da169c3b385df0c9e142443cc701061e0c1455f81fd14263bd40d489df03ea2a640ea88788c9f1bfc38089790afa0c5403686fd0ab615342d585cf0ba21c9c2b883bb0c42187479d849911a625ac314864f167525761a788710afa0c542af83c50a9a251c1f587010dfe2bec4ae84ad0ece177c4bc89770b561c9c2b88aff0c3a19dc580497780da0c1417e8b0712e30ab43a7495d8d5a1c0437e82ef1136162404b88bb11722c1c4abc697038522e638086fd0b560d6244dc2ef0e021bfc37d88b90bba2302438c55f078a15344a383eb0ab60dec4ab82b910e22c4457a835115b921c64ab855b0abe0dec1e2854d128e0fac15c873f0e021bf4438839d0baa074c44d83c712ba2b8c1d1896d1dea25ec0df495d8ab6157c1bd83c50a9a251c1f5895700da169c256897112f5226e2ad855f06f60f142a6894707d6255c15c8afb15b625dc25683a3079625b477a89fc90e3156c2af837b078a15344a383eb12ae0ae439f87010dfa1bec44d895d0b5621c477a897b038606fc14981d30d56159c2e8497b8ab6157c1bd83c50a9a251c1f5895705721cfc2aa81fd12ee24dc1a88a0690e3) (ReplayFast.packedGroup 6 0xbf41c88211129601b41ce86f08e1f06740e9817a872301d419c85ad0e462ba40288397073a0e44378c52306910e4603a83390e462ba40db8aff02f22cba19cc7230b5a0c6401687010dfa0c3c185830505fa15ec2f885df0b9e185c1da83911e420ce403681f50422014407e872503021ad219cc3910bbe185c30d855b0a9a0ce21c8c5ad0dfa1c042bd85cf076a177c30b839100da0f6c1ee809b0c9e1b4c35dc7451419193e504802314cd0e46016830f05fa0e441ed83dd04210e462d686fd0e0215ec2e785f1073a074c391802d03ee06dc4af40758b5a0c6401687010dfa01d42bd85f10b9e074c1da808f072218ae3c48abe87230c642d685f10dfa1c042bd85cf076a023c2ef861b0e4601b405482bb0c5611fc2a68011072118ae1ee844a8bbf16b42bd81c9863215c2047c6fd0df60c3c18286190eca1aac0e481f480eb2cf42d687010df6023c55d8075166a17d41f083db1416009457f44b18e46022c574408f8b5a01b41d383c507120d241a7808e878b00b438086fd0df617542e781c50ace1aaa1d3c02d0e021bf437d86a90d76159c78e408f805a081c3918ae91296022e1ce832280eb176c3918ae9005a0c3c17e81b9042201d40db8aff165e0d4401681f70e021bf40fd832280eb01442d683dd07363da426584ef08f61084592402d8dfa1bec1e2808b005a01d42d6862b0e1e12c42bd8b351576177c59d808f07ba193c1d387131679023e258862b0e1e15ec55d808b062e00b403a85ad0cfa2a4c1e28b35061e0c1444c81f5011e2762327c3c107ba0e9c27f45df81fe2c9437d86ff0cd611ec37e842109961aa459e86f715a512c6045802d00ea16b425887230c56164c37f86fb0bbe2af407f866b0c9e2aca2efc6f10f5e1bc4045802d00ea16b439184b10b261c0437e830f06160c1417e81d303aa17541ce83b5064e276c21f80ff11e5164e37f86fd0df62bac07f866b15c211ec21084cb0d522bbc281c6f7158512c6378862b00ea0f1438086fd09622adc3cc817b03a607542ea83b513a912c628184b10cee066c0cb8265033a19642ef859289631c3c2b9862b00ea022c55a81fd140e12c40cb45038e1e1bc42b9808b062e00b403a85ad0cfa18ac18783050a062ad438a889903ea274c047c1d5011d1c5637e86fb078213fc5998713888a1aaa281c6f10c9a18ac03a87010dfe1bf437d86771136140c46084ff0e260d6c0df81d303aa17541da89de8e271bf437f88bf0de2189403a87230b5a00b438086fb0ab6155435484ef071211bc2ea88ab03a618b40bf46f18e1e15cc0458317005a01d42d6867d0c560f1437e86fb061e0c2c18282fd152229dc3788a95151e19dc44d850307ba27ac0fe81c309fe0a4c3558a968e1f01d42d6802d0e0a022a378c08b062e00b403a85ad0cfa0c2c1828723061e0bf47a286ff0df603fc3358a8d0c9f11ec3bb462b80ea1c8c2d6802d01160c5c37f86fb061e0c2c18282fd0152015c2b881d1039a07242e58399099618ac3278f4515261bc454a80ff0cd63c5454646f18996015c0e882930de219fc54c46f1899613bc20d8a8c8c9f01d402b85ad039a074c3d7462b80ea015c2d681cd03a602a41e2862a883710fc192887f083518ae3d78a9080eb1c0437e808b062e00b403a85af0ae215f42af8555021a0efc2ea81d30152014c0cb819d033609940e88293047a29e2086c5af03d201240e640758df61bf408685ab005a1aa435580750156037c0458317001e068e0988f62821b193c0d1807515de02ac54c8b1d157e1c0437e8197033a04342bd8b3d0efa074c0be862b0ba9043603a80ab03462bbc54c8b1d157e193c0cb819d0e021bf43be81d302fa04342ea8b3d0c570e741c183270c56226a177c7010dfa0e1c1c282ef03f5193e0d1802d078a1bf437d8b13156e2ce42d586ab0d520a4c265864e8cfb15fc2b8464f919a1c0437e8eff0ba9149e1d183828347066c1e281a3156e2c4c18582fd0a4e09b2282c5050e021bf41c281fb83f606fa282c3f9038507ee0e981fa8787004c06f42d788720c920d1c30b05fa068c16b8aad005a022c37f86fb01fe19ac559847b12c10b5e349830505fa0ab401683c30c9e2b5458d829b0a0a0b5a1e1c64d078501d60cd807501160c5c016857d0ae216ac33e87b7163919f63d9867c85af0b5c035467d8cfa2af44a78ad48cfb022c01686ff0df603fc335847b0cfa2ab44b08ab28cfb00b4327c8c504ca149c4a78ac88a4f00b404588c50df61bfc335847b04ca03fc4b0894f15991416177806a8a07226c38086ff0df619f2035c7010dfa0e0c1c3839d07f223342ea402d811600b40cd83630a0900b6035802d05de140c38086fd0ace15ac2e7839d0a4e0e0c56e45278116065c0ce802d0a0601ac38086fd0ace15ac2e881d30abe156c2aa854d096224dc0fe8aa303c605ec53e42b9848e08da016c08b033614140168363011500b6045819b04ca065c281806b0e021bf42b3856b0ba2173c37f855b0aaa00b42938ae905722bac36986f115de22fc310846f0e8222ac316888685732ba437e855b0aaa03fc30e866715c211bc5778ac31ed2193c1c482b90d2a22bc20c88ac8de3149c574867715c6061c561878114f9149e30c861715de1b4c575402d832e066c28187010dfa159c2b585d106160bf413686ff0df6230401686170e82)) (q (ReplayFast.packedGroup 6 0x16a42d7813303922adc55e835b0cee256a035c149036e01d401687010dfe1bf437d806b030a2b7458d8aad0cee25644ad86971226071404585d4830b01ac0a481b70dfe1bec0c28aa315d619dc4ad86d305322b920c2c06b029206dc0c283170dfe1bf437d830f06160c1417e8321157a069433b895912b61d7c34b873d143e244c00b81a2864306dc312802d0e021bfc37e86fb06160c1405483ff0cee25644ad8697122607142ea825b073a232c316832087ff1c0437e8323073a0e8c2ea81e913b501ae0c281b906920f04035813285731c0437e857f106d069603a87010dfa157c2aa83bf12ea037a099c185029206dc18b80750dfe1bf437d8add163619dc4ac895b0ebe1a5c39e8a2f122604cc07380fd01bd05260db8185062e1a4c38086fd0afa06941a582b90b5205242e842b980ea06dc2be8185034a0d2c1a483c105721bfc37d806b16362c4c33b86d312b5052615d83bb0afa189418783050b7e07d42b88149084a188a15dc57d0e021bf418783050baa24fc089801b03e90ae634986ff0dfa1bec2aa854d155a2af433b895912b61cf434a838109ee108c1ce8332834b15f401687010dfa16bc15c85d1038a069215cc57d062e1a4c03a802d0e021bf42aa854d0b5e15c42e881c5057613dc215834a836f061403a83ff162a07240db8abb057210b4574857d1dfe3daa216c7010dfa0c8c1ce8724857316bc03a8b15005a1c0437e84cb034a13440e28b250baa174405f839d0ace15f421a82b915d10ffe0c283170d260c1417e83ff085a0ab40d2442d830a0c5c216861b0af615c42d483ff06961bfc37e86410846051c34986fb12a60e441ad8ab6885b06141a5841b8ab6153424e41a587f21bf437d81a487ff15ec3498075005a1bf437d85550a9a16bc1768571038a186c27b82bb07f2069215dc6fd0df6243c4a9869712a106de54980a91575069648b86951229061603681850d2600b437f86fd0df60c1417e81a5036e2af433b895912b61a5c15683fe836f06140d2857d00ea00b40fb87010dfe1bf437d81c9163619dc4ac895b0da61a5c58981bd0b5211f20d2c0750d26156c2aa854d036e072458a814709ee126434c81a515e906de03686930ab615542a68abb028e13dc24c87290d31061603a806d0d26161c01681f7036e0e445568aa315760ce40e9818503e227041d1895e830b0c1417e82ad0af601d42aa854d01be061415d84f70ec50ffe38086ff0df6244c48b89110ca2189c0c988ee872301d401681f703922b7458a8f6d06731c0437e85d501c60e7415cc4390641072601681f70a0906de03680750e021bec0db8b1b157a01ac1e084a51e1906de03686930dfe1bf437d830505fa19dc4ac895b0d2e0ab4489416d83a605fa03ac72300ea06dc2d6802d03ee1c0437e816d03921c8c03a81b7005a07dc38086fd067217541ce83b5129a0c8c4b682b912dd0ce603a806d005a0ce43568027149d0ce60e9878883931c8c03a806d005a07dc38086fd15461bc40e4872314fa01d40db806d154600b40fb839d076a271c15cc1d512bd07263918075036e16b401681f70e021bf40b6c57f0b9e17441ce81d312bd01d639185ad005a07dc38086fd02da01d42bf80a90ba23db455140758e4605b42d6807514fa1c0437e82b90e4616b419c816d15ca0e44577807507fe2b8401681f70dfe1bec0e4857308361b4c575866b08f6140a20dcae306722b942f483c11ed211ec2c986770cad0ffe39185ad067205b4572839115de01d401681f701fe2bac36983ff039215cc571867709fe1e7432b41c98b5a07221ffc0750e4629f42d687010dfa0ae62b382b8872305b403a872314fa16b437e86fb0722159c35582931e062b0a1c8c0750e4629f42d687010dfa0ae62e881d31e3e2b0a0b6c5ad0a4a015c258807508960e442bf85250b5a015c0b681d30b960e64265841b085905b62d68339005a1554391855b00ea1894225846f072215fc292856700ae15cc38086fd0baa073c1ce838905260e9c1e081f70dfe1bec0b6866d04ca0c9c21f8a8d05722b320b6c30b0c4a0c1412d86ff0bb2167c0b68b2d16422cdc1ff8ad08b3f1bfc5958b33167e0ffc56b416d89fe05b4593444b8722159c01685ad03ee167c1ee83c10e6e03fc19c86bb089613fc32745d995222a5427f8a988b3f16b429280570961149601685ad06720c3c17e821100a20f74258c349072e0d3c0454391805a16b419c83190ab6153418782fd072212c4054867d04220f747b481a90332199c24e44b180ea0e4438086fd0b5a17440e985cf073a0c9c21f842d951a3c7c56643918e021bf42d685d10b9e0ed41ce802d06320c3c182839103ea015c0e2857109620f741c485250a9a0bf42168165027d12c67b4842b08fd0e4601685ad06720c6418782fd015219f4108805107ba3da4215839a86731c0437d83db0be901d6391807506722ba4016830f05fa0e4438a83db07ba084402b8b35078216b40fb87010dfa153427f8b3b01fe2b4c59284b1069e0d2c23d86f7083a10840b285670bb2132c2e881c50b3d12c6391807506722ba4016830f05fa0e4438a83db07ba08440548a930e021bf425883230e4b17540e9894502f51c56391807506722ba403681b715fe2aec5978351096200b40fb87010dfa1bc67b685d4872301d419c85ad1e421c8c574802d061e) (ReplayFast.packedGroup 6 0x1d458e829b005a07dc38086ff0dfa1bec2a0866d0ace17440e981bc811f0194071818b064206142a081fb0286023c38086ff0dfa1bec33686710ace187c23d85d103a60cbc07087410376258459241bb8376072455941bb8dfe1bf426881bb125218a4495418586420194071818b03f6050c04787010dfe1bf437d8f9d030a19b42b385d103a60cbc1fc83fd046a06ec3a080e083771bfc37e86fb11c2238c0dd88e4865f18ac0164185805a09940c9818b00ca038c0fd8143011e3e74190830f060a038419c8a99065e1e44522876303ea061219cc57f0572069401088e8865f1c0437f830b060a096c54c8247119620d42c588c886430194071818b03f6050c03a85550a9a13dc18d861f0ae215f40d282d7801e194a0fdc6ff0df60c1417e8293055a1874243418b860a0bf40c582ad061e0c2c18282fd07222a6a0c5c0e300ca01d4187830b060a0bf40a18ad71592072454d40e380ca023c2c38075005a1bfc37d855f0aaa1534187830505fa15942b585a90b5619b4108826503260ab407180e109ee03fc47d83eb03f61af40c58ad083f7157c2ad877e83171af43048ab70536189a071c02d03ee0c3c185830505fa2afc56b8b3d037e08e40e9823f048e062c54b408f8b0e01d401686ff0dfa1bec2af855b0a9a0c1417e857b0c2e243433586410872023c2d485ab03260ab407180e1163a3bac59580ff028e0dec1f58f7b0a0d038e2aa854d084613da047c57b0c2e243403a802d03ee15542a68321011e064c07184f7088a050a071c6ff0dfa185c32084390df60c1417e86a9055a03847758b2a811f1bfc37e86170c8210e47758ab280cb00b437f86fd0df601942d58391011e15ec30c85f10d56190c14981c5047e08ec54e408f85ae023c07181fa86530d8c10383f1069107ee0168417040e01b403a855f0ab6153419740e38532023e04782d700ca0e4455e8abb0b561c0437e86fb01c6173c1ce8a9d070a132c075829310a2293a071c57d154610fc192406581c60f0c1e08065011e068c14c8abe834700b40fb87010dfa07ec1c140e385ae019459f80e3167a19dc2ca819d0332099453984850e75038e03a8065011e157c2aa857b01c62afc03680a905da3dac54c81d303d20e741df838302fe0f0411f81a30691038e03282d7011e00b420b854d03ee1c0437e855b037e074c2ea8339073a2bbc24e838301c60d2c7bd42d780ca1bfc37e832916560d6c59e857b028e186c57782d70c810d6e0328329167e023c01681f70e021bf433b835b157e06fc2ca859103a606742ea839d07060f041e18b390332177442d43c38e021bec252435b80ca0ca40548a99167e19dc312830b060a2b5c12d82470dfe1c0447386fb11d601d4016855f0a9a0a641038b3907e2177446a4329811e1bfc185830506522c9c1ad8b250cee0e44559806d0152072c546825b159a091c1b188ca872316ac01681f70dfa1bec45c85670e250d6e2d587010dfa1bec2bd86190b9e215c354435989960e12194c5ab0c421bec37e8328865727cc0118a4e86430c6c385408f80ea023c0328b1d0b561bf437d832116161884194c4f30d510c8603a8add0b5601d438086fd06460c941ce843f0b9e15ec58a41cb8b5601d42af8555078a0efc0e3c2ab0e11023e0328075163a16ac58d87010dfa0c542be85d10b9e0eec0478b151592071c55680a91512258c3c041c780ea019458e86fd0b561c042be85d10267074c092c789005901ae48d823880cb01ac032812502660a4c0dbc60b005905262d48570826715f403a802d03ee1c0437e814903922c6c33b81330da62c4c2d4835883471bfc37e8ef3065219120a4c075005a07dc0e48b151eda038e38086fd0baa0ca4071413380ea1bfc37d893505360724564412580ca06e4035869300ea00b409287170b4e03840c983fd029201d40db81a3026506de03a86ff0dfa0fe434a8933034719440e48b1a829301d4349806b00ca049438b81b90b4e06dc0e483910cee2c6a070c14901c104960dc855b0abe161c1bd802d01360c5c18782fd001a04942d4804d042104962ad855f0b0e0dec18b81b90136003402381a4813701d400783c280cb01ac016809b00da16bc03281250e1206140e38f5300620c2c17e86b481c303841fc8718830b01d438086fd0abe15542ea85d106560efa092c06d062e16bc03a802d0e021bf42af8555039607142ea85d106561fdc1df4065813616bc0358075005a1c0437e855f0aaa0c2c17e8007000601940e285d50ba20cac1df812500fa00dc35a4125800601b418b812480cb01d43498717013600b43848f8f00ca04e20a4c7010dfe1bf40a483f90d2a24bc499858b1085052637e87070266162c42f8697107904ce37f86fd13461a5c4944065840e019204dc06b0d26161c03a802d03ee0c3c17e8aad157a04cc55d857b0292084455b835b030a0c5c04d800f008a00340d18f69078213fa0dbc6ff0df626941fc893483471bfc37e841b0c36109c32041858d26157c2ad85550a9a0dec35683eb028e0f1c27b84990e361ae20a4c57b1eee0e7437d85a90e0217d41e0807507062ab2099c075005a1c0437d855f0a9a19dc09986d3156e16a42fa83c1041e0fb41a38075155a1c0437e8383073a0e1c2e784cb0d2a13442b3862f120e2aca099c6770cb2203c2ca406b8d261bfc37d81b700d6))) (q (q (ReplayFast.packedGroup 6 0x10922c4c057072d062600981888ac719b433984b90d21157e29b86ec8ab714dc2f945558a5614c421b454d86a20c922a1c04f040e16d424cc49901ad1506277883e8a4b074415f81cc843b12dc10e450987960e1a283c5af0ae1141614289430d22197c385450383ce139e15081ce890f065c24381d089630eb41af82ba895f015c2dd80af0933065c243c1cd05b20a04114447d83a208a40e642dd85ba059206fc5bb01bd08a611482bf04c1113e22483248897291c223c17502e6004c0d4803a888b05d40b7842d840e0282215c2ad026910a628c86ce884f101c2f782270c2910962eb85d1081a185220dc20903350ffe25a83fd8a620aea1fcc6dd0cd50fd62778398878b199443043c389721a3a1d3c28f0b390e4629982e50cd21baa1c7c3af12910d6e263869086af13bc3108399000e10d219fc60d0bf10ce6286851308690cbe30685d2865716ac799432983660c861348198805b00b447c4313805a1fa2187c02d10d90c2e01684e6860b00b43f0421d805a087206dc02d01b50bf60168f54827700b409d42ef805a1d5a176c02d1ecd0aee016856284c300b4189425f84c20bfc12f42b989020d12159c615044e07760ee81cc853300b40e6819703360774140831284e716ec2b84263835206620fdc443083d072e3108f368393187479b41c58f421b620dec0bf09e604da046c81b0f9a02341c141b7816200f20d2c5b90556073a0d1c595101e196a0d0cf151ed1064e31c81d0831716e436d4187801e0fd20c2c047029602120c1c017029602ec07b414780a2029a099c485084104960fe81c281ff0154278839881bf015c0e740af80ae0742054c4810839025e133865a811f007c19b4075802606a4020406d802609ca032c6d30cad00b638086fd0abe155403a802d0b5e01942e785d103d206141df4065811e01d40578b1d1e8e2c4403286ff0dfa1bec2ad85550afa15ec56e8b1500da2c2c237843f0152025c2c4898d0d2a263a04bc7010dfa025c34a89888153023c03a857d15ba15ec58a806d161610fc2aa855b08de02bc2a684f71e8e2c4403287010dfe261c2c4898480db00b40368075011e3d1c2be80a90af60c5c07f826314ba02f400881a1024902be0168185039500b603a808f0e021bf437d802d163a16ac06f86ab0ace02bc2e841258046280206fc29300ea023c0db8aac805b01d40478aad005a07dc56480d18536070a057c1d300ea023c0928aac811f023c06f80af01a20f9c099832a81bf0a64068c0d100ca0d3c06f82bb073a023c3b680ae8267023c05783c10345037e04780af01a215f47b580dd873a1db2068c55f011e02bc03a854d07e200b4103802d011e02bc2af80750a9a0fc404e831701a2003406e800f01bd03767a387550306051c06e81331569037604780af078201941a780dd0a120d3c37f86fd085216342c48866828f061c2d5808f015e0f040a34187857206920a3c1a3157d0346001808f005a01941a780af0abe01d42a683f1013202741e0855b061600fc01e81a90236037c068831100fd02be3ba8064811f01941a7802d0ab60c3c18582fd00da02bc2b285690afa0694007808f0786084402280b1001a00f405d811a815f00b40fb80af0d5a051c45c8b06828f02bc0e486ac815f01b404783c31e8e01941a78075015e113c19f83c706a22adc572831505760eec00a89d5028e16fc13982b2828f0c3c0368065069e1c0437e855b0a9a0c142e8857103ea06a40cc84470cce1282057c1a300da3d1c032834f0e7e0c4415d408f80ea157c2a684ae80cb0194047857d0e021bfc05740e3849a05f2032c08f00ca01d458880e3028e2c7c0c38ab5031616a42d58b2d16661344177418b80ca061c55a80e3005a07dc7b685f0830f019404780e3028e2c7c03a8b110afa16bc7b58727073a2ccc0a1c4d10709038e0328b2f00ca178c032808f0afa1c0437e80e30b5e02a42e88a8f03a605fc1238ace81c7038c1e08065030d03b60ea8f6e81c7023c04dc3630691023e0328075011e038c5888ae3156a050c18b818b07820f0c7b48b2d01360f2c076819300ea00b40fb87010dfa157c2aa83bf0de1064e7b4847b00b223f458f85e1083903b62ad854d0af6064c00680ed0c360d5a076c6ff0dfa156c2aa86430c8203b42138470832700b418782fd042201d4022809101be06940d48f950332055c01d418b80ca038c0478187956a01d40d18b108287019404780e3156a01d458881a300ea0f041e1844e81c7050c1ce86ff0e0215cc2d0802d011e064c03a86fd06462b74551878b03a617442d580e282871bfc38085730b42023c0c3819d0dfa17540e9812502f629da071c1c915dd023e03a87010dfa157c2aa85af011e15cc2e885cf01c307a41df408f80ca2b8c191807516221c0437e839d074617540f489d280cb01d401687010dfe1bf437d855f0aaa019404785af01c60e9c0a1870903160efc2e785670cda064c0708b1d15de277c0ddc3a30645062e047818580da01d4016855f0a9a0a64194414380ca1bec37f87010dfa023c2d7802d038a17442b3866b08f601d42ea855f0aaa15f41df806d05da03fc18b80e702862b345618ad30a8610720a1c065011e00b40e286fb0dfe1c0437e85af0ba2159c33682650c71038e03680ff0aaa15341c784f6811f019403a80e3031607ec0478aad0286) (ReplayFast.packedGroup 6 0xb1c078460f808e183a466c027180122260b8817500f91ad614382608c1f1ad4307856905e2097a3fdc4b508f11ad635a823f0ae6222460e8c6b0b1e319a307c0bd04bd02160918084816b183c21c81830ff502061dc80b501011fee16b87fa84f309e435546b58d6a223421f88908d6b31ac21f8c64835f0be418381af0d69232e1bb803e91930b6413047ef83361fbc0cb48c5836a06623fdc7e90ff522d616c88b49177159c45d48c18cee025a45fc36b06951e660fb879902f922e635288b89177122c311843291730b0c36748b784ce08e23c3c78704790ff61cd871307f922d616d819a820b0414066420d8aca08340cd82e50bf922ce2a3854908f122c62a9855908f122be36e86a8915b098413488ab83620662454c5670aca17d42e086a8914f009c60147df833a05f2307c2d70fbd0b9e278874082cb0b9c0b2439187a6183c1c848a382e6228a452c247191d228e0b880ee9137226c5fc824518990da624583690695139e02484e68a4b0824292487183e607b413047df8ad221fc3ef847701ce32044388bf281bf074c14980de914305f40bf8633033a074c3598197084e175244dc247049a2faa44ac247110d22460138c0a8fbf1f7c447c56901cd1f7e3ef8c6b111b009c60847df90fe22245f7800f008e1f7a444c573004e1534606458f82fa0c942c78630910f05f4035c19d00d5202e405817c90ff21fc23b8c20910b06d4020487f8fe2307243dc367069121e6245834a90e30934318832501c6163c2b98c7c90db11bc26080ee90cf142c289839890bf02f45f2485b86a223b2426c5690fed11de4b28476908b16fc1cd43ff89de0fd41ff839a9087142c15d483d86da0d2a23bc921064911d623b855108e920de123817c830b074c0c24835817a01c211bc265046d208e0138c08902318c423d82650cea19ba273c1e509cd203e1ed880d86923da41cb821d07351fee5f9844919011fe62b287e08fe3009c5ff47e9887e11045fc47e1883e0c9c265839d07311f7e224824d064e0e743eec0cf1ede05040e98084853316bc14c47db85b209b203ac1a900e917be22385ee89630d742584487890e066a3c1c4030f0518ae140862a8d7b0ebc35e46f1800e1bc23ecc5b11e711f3e1028196895f12bc0cd41a783fe069a0dbc00f036d1bd62c0884481a71bd406940d58982035238dc5ad0e351a662d886988e0f16b43834185802e061219fc5a9067d1f36141811a8a87150c2c645038b72140a1fac5b707e911160278444885b013c21643578b6e0d5a3d2c61d1e590fe630e83f88e730c6c39c46718b761e9210dc57f043514de0288670894714dc25146518afe1942313c2eb0c4d0e9e26183a686b70a441ad43c589720f120d2c053034902be2dd80ae80ef145c03b4273863209ca3dbc00d007a02ec3d9c28d02351ebe20480b88f4b015c1cc47a18c1a1682273c5b909cd1e5661d8209191d1e0e2a98559080a0cdc19a858108e51c7e28786ce8d470b0c35186ce8437006410d41118e3e04423bfc6210ae11de62d487168eeb05bc0b881388ecf012c1cc41a38cee068a3b2c2470ebf07540bf475d85f60c24136455b8d5e03ac30e855a8eb316a430685f68eaf16a4799475587c21b623a7c6d30cb91d1614d81c08e8316b402583b507311cfe02d880c8e7b08240cb47378aea1a042d040d581aa046a39ac4810f1d1cc67ac834f10311cb631182ba8d871434361472992ca3da2392c725198611046ed4725887e110c65b47238a52126a2c4c207032d119e2dd858888c3118423382ba8e370ebc1cc4719869610147b445f9858a09622e2c5a907b6015c2c485c50bf11c5e30b870a8e2b18742d586b08e270e64201839a8e0f0eac07f47018b56186436086ae8dff005419a46fd880e185237dc23f087203da37bc319017e1ce4278856b086d1bc6001812101091bae122860782fe181c11d43ff8806188419c8621107e0ffc21a46db892a3da236cc5b307351af61c7852b07311aee30c857b1e6d1ae6001807e8d5b07dc27f46998dba17d22e2c5c503991a5e220841e8d2b10fc51d467182ea05bc1ee80a28cd3091411d465b8d02190a32cc3c10145195e0d885e30085178620485e0823306c408c8042850f0a1c13f81988ca300640f881908c9f14440aa463786da0d22317c5a1051618dc12e462d80760104209827a8c5709fc2bf818e8c53010401d84b708260aea10bc21f0802085a251c317063217ac20383ea893f128c2a4849e8a8b0c5418b85610aba0dea1d0c317063210141f6439f873e0e842a246278a760592311c4bd096a0d2a0f7c6730cda123c34841eb83de07ac130460b808a082c05082e3033517ee02883dd072d0e467b485f90bf616c41c846098b2222c430a45f3844e109c2c883488be3120c20e45ef802606a403680ab0fbe063c1068075005907860c7806d03320b8413f802c80eb004c2f1803b03c201d20c4c18904fe098a2f1c2830331178611280990171177629b82e50dd517662dd858908fe16fe1a48f69043b14a410e459d89a2107a0c6c1cf039a06340c8859d057a0b6c11182608b4f146c0aa459f8a2e05522cec191050e06322c9c0510b5a0e5c2e883ab0c2916462088614884b004c0d484248b1b083c0cd458b8a260aea212c18d058a063a0efc57f0b5e077c18081cf000206440c682c90356)) (q (ReplayFast.packedGroup 6 0x1df249ac0bb000e06e44af89351301233e2fd85c70af602ec20b831d08ea276446783269437163c73148cf873a113c20f837f119d276605d844f1a06399c066c245019a040c20e47b78f6e00fa467c57f0af6097c2b980c7119d171e05d857b0ace1594001843f0882276450d895900461fa43be81d303aa21f45b681c3030e02c47a882930536171c09186af1a4d286e05d802312bd276605d89d8942f125c1f18f688bf715fc2fd49a989ea0e62454c5670aca1b7445486a907c60f4c36382ba915b07fc45645fb9352008c2fd8477087e110405d899293e709240668101047117ee4f9843f088215ec05d85fa9353113c50b8de11cbe113c2bd8eb5087e15cc4d48eb0942f27cc22780bb0af623ba456c2051159284e2b28a0d800e27aa2fdc565000e28ec2fd8bf89417008c6224a09816201fa503c0b516910f9e05d8cdc83f30f9c1078793095a07e2502c0bb19991db620e847b0eda3da2500c0bb197127f60118c32917f123c45f49f98cee121404b49f38aca1f824f5c5370bf5279e05d8cd4934f0f7429b85d89103110444089a6939f02ec67d47e1800e1f824cec023183d266e0118c628c8b1acc3224983804626722afc2e50abd16fe1c485be908b099c3a745fb8bf60f74422495d8afa32da227c02712ba113c2bd85731ac235744c1899b139d2576013844f1306113c2bd85731ac225746ae49df8176327a4edc57b1cb127662bd8ce493ab0a1434849d3817e39da4e8c0bf1ab5273e6ad80bd193d261e05f8986939702ec66f49c7817e34d24d9c87d038523961ce8186889f26cc22788e4938315f42bf8dd2936701ac22780270afa26ca4decd6b017a32824dbc0bb193926ce05d8ca093471e343c8499d81762fda499c57d126525fe0da87928c1f02ec676444f8c1e25fc1a88027133a113c2bf895d13452676013860f133926c62bf857b1be925fe30780270afe25fa4d7c351134f1104192460f8c1e269c01382450af615cc4cc8449135b163c05f8d90934f183c4cac027131524a665280bd1b09183e30784410a9a183c1228441004e105c2bd831d018211d40bb825f0ae6367449481fb064e0e741bf88cf9142233a494c0271329183e2b9857b0c1e009c4d38929135710fc4d4c2470b1d24a66c58179074624a45c049a7817632a24cac60f1329269605d8ca49347326c05e8d34934302fc05d8cbc933f02ec65f499d8afe15ec69d499b86a2113a4ccc0bf1b29262e05f898a932f15ec71b49738ae625ca4cac5731b0d264e2bd8d0e932315cc2bd8ed6931f009c6a3498d804e362a4c4c57f0afa2e2a472c0270afe23924bcc57b0afa376a3fcc0271a59183e05f80270c1e1fe42bf8d3492db15ec2bf8dfa92d725ac6fd85851d3d25ae2c185811ba9183e05f87f9004e356c05f860e90bf11242c7460f92d6091c013885f0ff2183c3af8b7c92d7009c4b5857b1ac125ae013885f0ff225ac0ea8979017a25b40bf49798af636524b8c57b1a2d25ae013860f12e1246e0138b7c91cf15ec2b98bdc911f15ec2be8e9e90bf009c4b58989004e239c012885f12f2091c2248573111e256a473c027004a15ec473485f817a327448d885e931702ec6534989804e1fe46a480270ff2009448d8c0a930f02ec67048bd8af635c23fcc027117a1fe44c1c57d1aa91ac636e86b092f315f44bc8d42917b15cc3fc8027063a22f42bd8983064926160ea878a930710fc6b049819c22246c626496b804a350448d8c029227332448d8bea91cf25ac6a747f98afe244c3fc88e692271fe4013891312ff15cc69b491386a215ec489832492fb009c5b8497b8596073a4bcc91b004a30124bbc0271a552566220895892eb110421f8d1c92d3110421f8b6c922b15fc48a47f9817625a4158857b0c1e001c2be806b16c62db421f87f880d70914035894a92e715ec6ce49718af62e024b7c24516d925b6122857b195925a64b480270af6353c4b6857d1a8525b64ae85731a9525a62be896892d7246c6084969804a009c2bd857312d2246c608895d180925a648d8c0c92cb15ec7104963848e091466a495f92362fe24aec43f0a99256e2a68d4a92b310fc66a4957804e356a4aac0231ad5254e27a839a92a3009c6a1494d804635524a5c24502f9251e0138d40928b009c6a9493f804e357249bc6750d5e19bc75745958cea165249ac5650dd5246e003891a926715ec2b98ea2925f066c1408196925706a43c9460f8afe0cf4012860e9253002c0738cac924709a40cd491b888a245e2b28499840e12643ad49158afa15cc6eb4913887e34ea488c5230079183e2bd860e911f001c2b286068c1f223c307490f804e35223b3c0271aa9183e2b2860f01620ed43b348f588820c9a3b3c003000e1d9c091807e8c1f02fc2b2890f18d62fbc63288f50c1e0ec4629490f817e15f4487860f18ba2fb460284430be1243e05a8c5686e70dcc37f490d849a110c0664907804e34ca482c0b1000606dc3d9c7b3007d154e2a3855307d51316262803a9203009c6cb48fd804e366247cc0271b2923d622188930ecd1f760018007049a1f72477c43f0882340a475c027194123a60138caa91cf009c472c57d1a5d238e0138be491c3009c60244c58236131401f48d58a8e154424d40b591aa02d21dec3bd057523562b480e704bd212e42583228c1f183c05a48d384b6) (q (ReplayFast.packedGroup 6 0x132c34b49b38d8219224d5c43f1db5249e52d818c8e53000c49340df848a037a0afc9b302be2b74394806b1b6a16bc4f9880e82bf2b4c08e8acf15ba26cc55e872901822ca46ff82450ebe2f6c0af89aa945b134434b41e1800618340f049b391021ca24d5c023190906362d7818c8e531ca44d5885f0e52002c2d78717023a02ec5188d17031a26144d049ab8e520474567858f05362b744d089b30ef91ca605d87288ccf06d433381988e531ca408e8a2c930b091c5614975800e2b92394c11d001626142b886170c3a001c52189ab146a25d468e88bf0e52296456b8d0a94b30f3c1ec82bb076613841cc49ab957a261408e800b0ae2187430b8a43023a002c2b886171356283452c49ab823a1e7c51e89ab15d12b962d989e38046278a52cc023023a000c5fc822113562962521cd27112a2b924c2c0bb130928b61b6883d036a16940cc86810789261655e8aeb023a2b3c2d685af130a2a3c3cf8cce930b290c3cf8a2d129e008c1328bf102be26145b34a43823a2b3c5218d131096008c1d18bfd16de057e2fd88bf077a057a575c11d159e2b942d6811d0f3e2ba6001822119752b9608e8003044228ba2cac23f0b2a191a56dc43f08ed2b56001822112e12af656a8abd001604745678adb0e2e22546ca4ae3853619a256dcd990b5e352414d866913152af608e800b15c615c430b861d15b6220455e4ae38b5a16ac44089a5017632c43cfc4d10f3e25820c6c003000e078c0c64ae183860a6c54c4add800604741104ad595aa2b4408e800b0ae2185c0018ae115ba2b3455ec0bb157a32b2570c11d001615c430b800315b62b7611089c695b7220405d8cb1134a32b456bc4d11e312b565688ad51b3216bc5698d4895ab02ec2d78881196226dc569c29b0f0d2b4608e8acf80160572566c4410fc1282e5058d58959330b4562c0231a81274e4e98d4892bf110420f895f064d2b0e003860681bf05fc06f823a957f02ec6724abb80462aea55ec43f0fc12aee05d8bea8d6b008c35a4ab78176345a2c7c0bf0b1d217e05f885e8fd302fc05d8d188f7708e404b84390f751d763f4891c8837001c2da875d08352ad60b98171156703cc50a4aad901a121c356c3c10d592a1621c8a84955302ec6924aa393e629de0118a768fd3008c3f44a9d817634a254dc0bb19ad2a6605d8cb0952f02ec68f49fd93fa351a54ac0bb1a4d2a4e05d8d22952302ec6694a8f81763362546c0bb17f11fa605d87e8951302ec5f24a858cea191a53ec0bb195d29e621e843b0d4129de05d8bfa8f7719d43dd4a73804634e24afc4cb12bd29be242884494d702ec3924a2181762882533cc17004634aa317c5b7073507860f081ab060618bc0c74a6381762fc2110c447044129862d88f6494bb008c52c45b5841216d42434a5981762f9a529c4410e51293e05d8caa949302ec6734a45817633a2520c0bb1a2528f605d8d0e947702ec6884a39817634320afc5fb0006001c45f815e946f10fc48e4a3381763312517c0bb198d28ae05d8cc0944f16e40e84a23817628c235ac0bb17e510960118a028443109405581a900da06640c7822105c21ad20f0c89f035607822afc66f0cd6157c7b44a21800e286465d85b31981064e00385b5083608241328192943f1aa4503c2df0ddd27ce003844509310f0e324864105160f0a407cd35004630822d9c5b3101d2766133894e8eff16dc3bf49d3804630d242fc0bb19a1163e05d8d1a823b113c08e858f10be26b605d8ca2933f35e405e8ca2930302fc6bc4935849237a242fc58f023a113c42f85731af5217e060858f023a113c2b38565001619f42bd8d311afe031c42f458f823a24d44ef8935023a15ec6b085731aba11242c7811d126a15fc6964935823a24d44c0857b133322544c3c0bb1959260608e89350afe25c605d8c9a926b220449a824512e2112408e8573135925c608e857b1331257e1ce8670926b220408e857f138d047605f811c874f0d2c1d3866e9013017440445c7804630c208ec93512be15fc01185c7023a30844b8898108922a2c425839d07460c945c7834f0162061c32b860b10e126062e3811d134125c62e3811d12d9257e49a85c7023a008c2bf8def1426308249ac44f023a171c2bf8de2877b0ee41de491383a6239246cc8a11755171e08e88d90b8e15cc4e988dd130d057e058890500fe0d9c0af48dd8892163e126858e91b322542e348cf88923342450c3a310951da62bd85731911171610485c482db05b40c34259850e0962397c72f0ed121fe2bd85731d810f561f283d5057517ee24b83e51ed1172627a87408b8f047405f80bb0af625c40358e7a824302d45aa411d817615fc2e388a1023a04844408cb4824315ec2bf80bb063a1c9401187290ae617ec090839d074627cc05d8003000e28644cf8be716ba27e405883d507ca331403f88bf02bf054415d41218af615fc18e872513010476450857b0afe02ec18e85c70e4a097c20b84750bf6113c0018007197237041248327073a0e8c5c6802310fe02c40c3807f0b92048c090811d11ba2364463815f103922862bd857f0176171c2278de91102330a2e3c0230b8e15cc2bd857f0bf6233c3948935112a26041ce83a3140e244c12688a0922702ec489895f16c126063b685fa926b02ec49a8327073a0e8c4408b6d17f233544afc18703a6) (ReplayFast.packedGroup 6 0x1f84220877303260634066811d103201ac39487730326033469e8d3909021e1240cc0a91b191f863b98193031a0334081800b134a29f42408785149e20ec3bb89868f0b0f1c20e88190de30c7c1c146d98b56040a0c9c18d019a040c2c789ad1aee11043c28d310ee636040c9841f09960c9c1ce83a316f21b640f886f10e01064e2c780cd0ee61e140c98d308f771b047a047858b1e03342a1c06b135906362c780cd0a86355c4ef8441020616dc0c6877b8152358a36ccd7f100235ea33ac0a91a79150e36c80cd023a150c56a466781762d6a2a1c1030b6e033408e800b112a15c430c8986810b000c00380848a4b11142a14193823a1ca20c8c4810eed033601380cc82d316dc4d441058b6e254a066c58f019a0f9c22087730a4903363b98193088205a42c7811d00060334082841d047e12141938eb71bd60e8c0c881f11795033606681938b1e1dcc5158103023a199c5008675032628a2333c58f1456040c08e81930ccd1dce08e8acf020505a6081858f0b6e05a456683e68ceb163c515811d13f226820b4c1030b6e2b3408185b70b1e04743f0843f145218640b48a2b090a099c3b988508ccf163c51588291451064e30c87ba831b04740b4c00b1e71040e08181691532163c14c8d8282d3040c0b4858f004e39aa0b4c0270206163c0b48add1bd905a62c781030176341c066c4410199041620e81050471040e0818193031a28b436c8d58819705a406541938326063414cc4410685032e0b580ca8327064c081818d0b1e16b45168d7683270a640c9829b0206063408e8003145a08ec11f82450ef634ca0c9c2990206063422081930cce040c0c68441023a16744938d3283270a64081818d0882064c333c59d1a8d064e0c9818c85332b340c64193848a2b0a081c18d088217c40c98103031a11042c785ad0b3a397a0c9c18d0f0a0634081819308820a62322c26b0416066a0c9c58f0b5e16b45168e268207009c08181930b1e2b746e041038326063422085f10882163c292858f02ee1104060811d0016105c18e876b0ae2399c23a825f049a286c12684410182047419486450216040c46187f3036a197c08d83790b49191612684410cce235a292c91d1cd1064e0138192853328cc20e4193831a01ac08e8003044211042c78acd083e13446f0418d831a273c56989de831b06344e785af136d06360c9811d0532009c4db8971031a02ec50a42998532273c4ef42998326047400389cf136e26143228a4f0412149405d81d1142a0a62322cac3047e28bc53e84810e9e1b4c032841d046a1a7c33a84390c8928be005876a85330a9414c49cf804e064a4d0c729145d064e2c7819315ba28020c9c58f032626841f389ad0b5a273c4b08a338216253a4d0c58f07ce26b451989d91455064e2c78a05135a0f9c08e8193017626824c2c985130d064e2c78193140928be05d8cfe8327163c2d78a331456099c242874f032628ba519c58f023a002c3b58895145128be05d8d00945702ec6824a298176340a510c6170d021902506cc430046355a4f9cc1d13cf008c69849a19452063465c4343868610724c1c025180125d60138d588b1f105c2c7487d8d82173a34ec6d30d391a862d786a08daf16bc0f3829f039d1ad60cb85e1007d02163a083b503e202122c7c6b50b1e057c36b47e98b5a296236bc881139616b45068aba8abf185c340855e8d6b057c2c78881023a1e7c5228acf1486292451b8abe8b1f22040af89de834318342d1415f8b1e01ac0af81a10d69057e2c7806b0b1e1b5c0d0815f023a2b746da8dfd04ce253c6ff8a430fc637ea36bc1a115ba271a35ac5af13e62b74407458f8342163c36b85af13e61ad22c7c87d0342217c0d0815f0fd21b5c08e89d90b1e22545218ab690fb068456e89a08daf06844c546d585d61bba35dcf1b0bad180e00586ba8837186479b41a19102068443e815f083625d43018267090a16bc4f9874f13051a860f483b50ba5180e0af85af1545180630086030dae1b54350497592ea16bc4f98a3292eb25d444a811d001616e479b861913e6008c546497595ba16bc4f98a5c90fb22040d0815f15ba04740038a7d12e222542d7898714862a6420d8a4f158608fc3cf89a50fc22ab421c8ab4834322040d0475d801629820d0c1a115ba057c08e8a21112a25d43ae8a911536279c133848514861d3c547475d912a04740058a390ae221f4506875d0c3229dc4ec8a328ebb1d74554487d823a002c44a8a390ae228ec30c8a2b090a28bc09989d910fa290251dc8951472047454b8aa9147a04cc43ec77d03a621f4425839d06fe174c2ff85e6947316b408e856b0b5628ac4ec87bb152928be51c8961152528ae51d879f15391eee48e8267090a1eea4bac15f0b5225d42d48a2f145525d650680bb12e928be08e800b0ae228bc30c81f914d6008c5314a6b890a2584519c02301762ff2517c1f9017622540118bf8945707e453b4a21823a28cc1338485144228ac5358a430e9e28ba521c00b14852886242811d0016176c2d4857114422584517861914d70c74535891c8db316b456641a191022b7455e81a1023a002c0038971136e293c44a85ad13d6261c2b88a890c3207f457041a1800e0f6c36c84cb03412af656e811d001625c44d28895130e1e7c54c8a438b563d9250fc6c1143e1c0251ac39b1463)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2952225c3c913ca023452d8319018629a42ae854f0af600943b58a5714da1c343828a710c3613fc24e877087930f244dd808d14b605d40b78051085a293405081f7089606fe0ea81be901310b44f247f3811a296c001805702de05c400a801114aa285407981371462297a32cc57b0a0d0f260468a5b06b305d40b880d9009629540078a32811b030c53483c914760d6404686590e1716ac385465980120014444408d8cb21fcc1ac837d079228ec0618a6902ea05bc2b0855713ca24442d88727077e023232cc17502de0e0c02686588fe726ec1ac83c9149a0df451d80c314d215842ab81d5148e160c2d586c10bae1c9c1df435987920c0c17d8359055a1dd23e8c57b02910f261e48a71070a132c2688a5f017e298a1e4c0c314d215ec22289e507060f2452b83170835194622287c68967175c2ea85730c29096e1d1894914b5030e52080c2822305bc0b8805514f604da061c0c30c4a0c24181825a81e705bc0b884b28187290408886250aba05c42ab8173148e03cc32889bb103a1fcc08886250aba05c42ab8a1508f2093440480c28ca3044440e8651073a2954312817502e22a440258083142a1f440e98f6f148d19461ce8a5502ea05c452d83a31376020c328806f83d201ba40ec7f302220c9c52a40f381e611bc05e801111451fce0888a5502e205cc21c844915651f4600c8a328e6705bc0b887328f8f09f44f241118222297c13e89e50f87005447d4733809a04d2259c4f100aa04da13ec17302ea09f2088c17502e6044413ec10f02b7009452b40c382ea05c40b987d10f8e030c3e1411194a2155c54986250aba105c2398a1508860c240b78173049220743f9811111b61d1c3484111888612cc13e841d083e147c0ad81110e652a4e0b88173003e3d6a548c55d02e2155c0b980f3002e11bc05e88a2951f008c4fa4a8d84120fca545c0cd159529160b7817114892a262be85d694f713c427a8a5894ef132c0ba816f02e20c0c17d8047026a0ab427a8a3b158e3bfc0414a3382ea05c44448a3300fd1c860ea8720885701342154a6b84b6228a03cc55d02ea15840b9807894c705bc0b88053026d29861d7811294bb014c52cc16f02e20c0c17d8a19055a015409a4a49862e1e8a522c04d026d290e01189fe9223244452d4a4182ee112a51dc44700dd28e62158a198a9e0c0c2ab82fb055a13dc3ba442b82de05c418182fb017e06f421547a38b5619f235cc17502e2001c35c4545800a15c2037c06f061a0c0c0fa817502e215140e9830d060607d40008045143205d40b987a3007528664f48023148d1516007807e80f300ec0da837a80df2864186830303ea0eec5508a7b00de01e40e9817502e62b0401e803b036a151400680bb1346289251ac54f02de05c42ab8137026a0aac27b4a19873a28640018468943328e40f18a3b0632015c0068011148228642dd8a4307121ce451a8a8a9487015c0b78171026d29061ce81d302ea05cc3d18523008528f64fd802314ad28ee51c831d01c315842ab80e0915f18744574a3994660c34181844703e928ce03c839d08d128be2a7817502de158405080a3041e0faa488ca6505a62792234c17502e62442231c46308d20aea514c5310939219626580c48ea7130c43044d5897e10ca111c1990446066a260c5ab10c9039626080e484df12d428a82ba849f09bc11a824e82530c6409442f385e61d4c26a4a21835a08040cb4a1b863215b42b483150ba2175c28d840d077d27b616581f48457103c1df4127845607d2091c127024600324f5c5730b49074617082d903a1105611281cc8467105411948c9804e2a92163c02313d90556163815488af115c4e7427f84fe23224efc50b0a5a0aea072c0e5023526163dc84831bd51cb639683f292f7219c4c248f780a625ec09a463b91ee127a13bc2af04ed07462d781d084ef09dc31d4233846602e24e7c61b086926a6170822704c126862e985cf059a145436749878c36116c2194985896a0ff2457c5b1115d254e28584b50a520aea323cf3b0b45087610e8f588a3b1474323493984fe0a14321421d8676087421a46bb88721aea2c5cf59066e12d42c5452f826a14bc09e48cf887e233a12bc2571271249e0088be88fd301543f4477f86321dfa1ffc5b707fd0206007808080eb0c1c03a4207809e081a081c5750205248e2ba8a20922f15ec52141cb8636072a3d0c5730f411af62d686bc821f005408746f58c361bd20b4c05502d1041602a81048daf014c36b4813801e204a46bc14b0269230e21c8182856b0c6415a483b862e3bba386c6190b561c3224cc445009e1262415c6c10d51206628685d68e17186438547e187b60d2223ec0130019081e1038445124611f23bdc36d0b49163e222858e8ee715cc31b883d06da06d429885a509721272394cc29112a325236cc207088a013c2d784868d6b0c642db882a8ceb0c5c7c9465b8b5e035a0c7c013031d163e027891688fb1624103864508f914062d6818c83c318dc1b681b500221ad20c9c3190a01063602889ea8207185c32d40cd819a06344ef84410b1e355c0818ad10ef506360c68441032602a40c680cd03261dcc0f089af1b3d063606681930ee60634081811d134a29f424080a90f0a10fc527875d130d078636c87e1088203043b98193019a047400587290ae201ac0f086748e53) (ReplayFast.packedGroup 6 0x9ba1dec05b13510d6602d897a8627016c1fe430f80b6277a186c05b12a509fe02d827e8617016c396430980b60ef2182c05b0b690c0e02d87e885fb016c2df42fb80b62032177c05b11590aee02d83d48507016c454427d80b60ffa130c05b0b65097602d88708453016c23041eb80b607aa10ac05b0c5107c602d8228837b016c258417580b617620b9c05b095d05c602d8486805b016c016416f80b60c4a0adc05b061d04c602d830a8223016c18240db80b6036a087c05b05f9041e02d82ee8203016c15d40fb80b60982079c05b1ed214ac38c84331176210a06cc05b07b20f6c15d851501b1038602d83af0afa0424199800106c20d7c1ae86bd0b661c6c15d850f01b3173c2eb80d5845a1642061c8c5110a0a0c06a40af80a21d52046c0510d7901be0078f6280c302e413d841480bf0c542c0876a80b701bc013805b00be023202dc061009a016c0ba8173021e28ba046c05b02e205d406c89c900de05bc01189fb085a111c0288aa7150202840ea8788811715f41d7838f00020cda041c015032501e6310842e80c328f402fc17300b605d4087405d875e16b42e7405b80be022c02f806100b6020c03c84cb00de04cc18c805d0d2e28fc38b8695083d022e02d811101e60d6202fc05b00ba017c037407980b6015402e806f02de05c409b805f819a017c03c40838b5a016a03cc027015d0186215805a80bf016c079805d02be056a02dc5570ac2016c1df8175001e05cc01e834f00ba022c02d405d80b6017c4e281f113ee011410a805d001e222202fc5570ac2016c02c8215077d01760708a3a80b701e4037817502e205cc0f889f7088a28ec041808d138a03ec02d805f00ba01843df405f82ea05c40b9805b0fca017c3de408d80f205d40b880830262271203cc07902d2040403c830902de05c4181830d05f60234029825d037a1ae4083408d820201e4184817502e20c0c18682fb1476020c06188f3019a16ac0ba8171010601bc0138023139226d43998a4503f21a9404640c380de05d40b8808300f205bc0de804d018509760b7817100a606f451a410180f209f41d1810102de05c402981bd04ba28d213ec06f0792111451d805b01f604c613e813080b705c40b9805b0fcd0f260378079004605bc0b883c9084a014c15581bd026a0334501442580de28ec4f7844700b627a407d81d50261016e0ba81730fda016c3e043c980de05bc0b88173100e03ec3f3427d82ea05bc0b8827d100e016c3e5427d82ea05bc0b8806100be1f1212dc57b0f7504060ba81711476020c0378173155627342238a8703aa04c407d81010f7d04c60ba816f02e2206c402805d0f9104060b881730fca01743f640af81e62bda046c561061a12ca03cc54f02de05c42b0807900a602340808293026a096c05f80ae820301e4080813101e601bc0ba816f085a290a098c13100f20234080827d09960f240298a35084a10ae0088128884b01bc0ba816f0d2e10b44f143c980f20d66037817502de10b4212413180f20234080827d0a9e15842ab80bf026213dc057c15b02be02bc2338445151909f6029816f02e219c409b80bf04bb03345844107819a23ca080c079020201bc0ba816f020e05d40b881e90105041e21680c2820301e4080826500de008c0ba816f085a08f44fa4101811a0e8c037816f02e6097408081070fd50976037816f02e6207c07d87f484b7153c0b781710aae1dd43888134811b01bc0ba807902de023210ac06f04fa01bc29b8358811b008c21689f680f301e42ae8557089611e4181830904ba0f240468a5905f60ab40b78171026a04442158047042a26e44eb89c513ba096c4df444b811a01e41848303088e004453543c9811a0c0c17d82ad15821dd4265811114ee2b1c7ba89c2811b01e405f830305f60ab42ae83090aae11bc0ad80bb04ba0f245738aa115da2b7c512829b088602321e4c0cd16462ca45588a2304b70a6c224808d8492231a03cc08d14b22864001817502e6096c29b807900790d660138ad884b701bc12d827d804627da12dc06f019a10920adca8b1581023618182fb055a01bc0b78171011a04d4088842b008e056c5478215947601bc10a802313dd085603782150046284210ac17502e20a6c0f889f713fe0e8c43b873f0fa907c6011806e82b701bc061c023136902362bd80071472186c18d821480df02341ce806f0d7226ec0618a550746033452d80f314bd030e0618a69011a0e740378003109e297c2c0833b0872056c18182fb083e132c3ba82ad14761eea0adc06f017e297c066865114a901be037825b0f8d01be0ad8a5b011a0e740ba817114aa0e8c4dd808303e201ba12dc15b088a030c5348581011a0e7451d87bb1432116c00a833a82b7096c0618a6902b61604139811084b7056c0618a6902ea05bc30d861914b209f4404415b818629a40ad825b0c36186452e425b8186177c534415b818629a41ac89bb011a29542bd85ad06320e7412d83990996056c4f283e1079215c20adc15b011a0e741ac89bb14aa16b41cc84cb04b6030c534857b07b61c141e4ca65018629a40b781710c2e18645368a71026a0a4c33f408d879202342d68a5a8793023452d8319018629a418482fb079227942258a65004a11a452b87e1006206643bc826c81e702fc079444b8792279422581fd149a1fcc234c27d08d2)) (q (ReplayFast.packedGroup 6 0x189c0398111044e2272039c7e9008218642bd86c10c82189c12d85ab0ba210343858319062a1b0c1df80050d5e047c0398f51012a066a039c28b0b561b0430c807305c6089435540418c3215ec36086410b5617443f4828b008201cc35582e5044b198c1364073857a0b641de8711032d01063f486190af61b04320828b04b616ac2e8870b00e60dec0204073862e0c6420685ab0d82186426380730d56089429583eb0c220442112c009014e028c112858a80e7103418c83150a1a0efc005800909461a9c05180730269131e00487e70e02128c15e82df014e028c11280fa86f70c6c18b849f09721c8c33087e68083096c2d5857b0d82174420686190c82137c02089230c1a1a1450f850d0201010612d85ab0af61b042e8840d0c321fa402082310c2a15dc0cd85ed0d55010630c857b0d82190412d85ab0ba210343858317062a08cc00280408467130c1bd4041807e010411984c70611137e12d85ab0af61b042e8840d0c3219043f4828b0b32152426f86730d1d16662d5857b0d82174430c86410b32066226fc5490dc509ae29584df079e0402134c26b04d203ea40ec01111f5206e007883a89df16dc27783928d7b0ebc2be8a61097a0cea047c57d075e0e3c35e808e901b09dc124824716b91d4600183750695171630f8436811f1d44047840507910a264d380570b5a141438d86bd071e03842e2850b0615039614480e4810b012c00c80850019202618b815f0019079617f81e50399201e0a58f5086df13c402a80ff072a15ac1ec83cf086a10dc15284b50a2e04020dec1bd06750d861b0836e81ab1b042c0833704b603542e744d78d82135a402c31b0c3e05223fac007000210562c08414853f0c6c029829f00191fb63f68cad1ae211046ca47ed8fda329c2248d6a8fe734ec696824919351fb6221843f1941192e2a485510c951fae15186aa8a5f002c004852e8dc71b7c371868f060e1852243cc4900463572148c4c705221a3a234c48708d23902379cce119ca10fc66d42d5997a345c1238ce084ef2e4c4b78bb0838b1bcc16a81c504ed126e2a5855909350ea61d481008fd318642bd89b289ab0c6c1fc8779029213543d247e78c3216ac41547e587260c347b447e188b6273a282c3cf10490236046805104520f441c744d58ae615a42b38565078a13542824577857a22d411185768fab014413e47cb886e10d43ddc49108aa04022bbc28701f50dbe2bb834b06920dbc2bb83748f070d2c51483488eeb14e404f8164825b3d642b3812c8dd3009c52544b189e210c2065ca4b019623220b5c44f0019032e0658a9f06c605aa1f1c3e3096105ae0658a9f002a05ac0618a748a2721643dd834882d7032c54f816b143a0d2c1a485310afa1dd20b5c0c101962a7c00a841702d60d2c1a4878306ea24342c08ab888df144c08040cb8196292a163c51708dd032e1638a1d0882032a163c011058e0c5c46442c787ee0b1a2b1c6e904d6158a3e4c62106363caa3e3cc2f0f8b008c6a147c18046314a034c1b500d11efe0008335071a0d223dec0030e8f1254358c43708661a567b487190a56142c311810083bb16bc0ee41f185b607c22c2c2e90d6109fe15e827e87ab14ac201810086eb14c41ea40f98aee005441e874704a218dc25a85130a620dbc08040c38b0a0882048c783104901a60cb831506ea00543a380f9018600fc207800d012201a434a46a1821a1a8421388988f7714c43ba47a38c3e10d421984d9091a040237bc5350a721bda3c4c13f026e0b042d342578796149a00ec01d04ad1dd600f83371eb2100c1e447718b6e1864382473f80ae09f2209c0410076104c1bd431391a603d216ec5670aca116418942a5826e0b7409e429f80a624c427981a5055601dc09e41cd80a6073c0e682a5053e1cfa3b5cee1048e37e23aacde3048e3aea396c56709e21cb421b473f83fe03ea399c45d1261117e22f89308e5b159c2b284f100aa0d6421a40f38ace03cc21b472589de10d2388c231050203ea35cc7a303e917de36e85b10bed1ac637686ef0422139c17746998ab212e41a583f28d2b089405c467b8a560fc2328c5810c362122314c4550ca218a42a88547068e15f4424861f0941194619a83330006159c21a4629885e10c42b388408bbf0e4c1ca856500020cea2ecc2c301f5085e18d800b062a001443680f6815b085c33d80ac8b7f186c22f812c8b3708c42cd85908b6b3a4c14d8e168b671a1408044018a26102c08042cb801e01140c382cb00fd02b620080ac8b170af416d80fa8ac3014c18244a58c1a1292087c38f0afa1c6c0878a608ab716ec082818b09ea0aac2ad41a18ae606822aec4c30aaf1014080454f892e3da229bcd8b1a66091c6ac44b39ac634f41238da889630f4c08044af87760cea256c4cb027912763928dd51bf6112465e424d849a2d82243c8cf1c36110c665446992b2388210fc2930d5d02b610f80ac80b702f400f845d00b5118e7b487190a560402033c067007511860048f2a8897113c2b84447826e0b041564445853e23da0d6c1ad036203ea196c32d04de0d2a216c61d0b621ac21b7c40306de0cda212c531066e100c1ea44158c36116c02d43ff8636188419543fd8576085425680a287b716dc0c6405b80b610ca10ec40508221a6202dc05b04390f5602d858a8793016c231426f80b6) (ReplayFast.packedGroup 6 0x228443f832306820e0a2d4c00f03b5168e2b285990ed2063443f802712e51666011897285b70b6c2ec432f809a029a06ec33f01ba16a42b9832e8b2f06b40cb458b808e235a0edc31903b5128e2bf85731bc90dd62518374876301fc1d882508b0b1c4c1cc83b3020115761ef81008a5b009c4e3435f86be21e2227c5670492110c3f188110f1d01fe2be807e87fb008c6bc4035851a00d21e9c0231abd0a3614685e2869b008c6ac4283817e2ada131cc31043b008c6a2411d804635f203fc21d00fe0f4c08e8023117908761a6807f07a604742bf81fb804634ba0f7c0231acd01fe03f80bb03de087405f811d03f625ac6ea87e304ca098a0fdc21d07fa113c03f80bb03de04742b38565091e09243f1844303f608ec4018265083a1674319863109960a4c23d86b3126d0876141821c8987138c080428381760a0a247c57f12f1113e08e844f14263944307806b023a2702227c11d089e123c2bf8dd0891f02ec0f7806b00fd0f4e08e857f0af6306c08e8c5d069b225410e428380d607ba10ec11d00fe2534620407f823a163c703821d00fe2e942bf857b1b7e03b472c407f823a08746aa80bf1ca60a0c03f8e5a8507247422189da80ff04742278e4f0016000c00385fb016222fc3db8367020205447a885cb00fd087605d81ef823a336c08e858b19ee113c67581ef19e608744de8cef092a0d34296421d823a113c67581ef19e6162c67b8a17043a3da41a5828319f21e941fc84c3050a165c2ae86910c7a138c4574283823a07bc679844f19d608747b483c1000e098429e8cec843b04742278ceb000e07bc679826119da162c67b848f043a1e7c67c421d942e0a0c271810107a608741a4453b8a7a33e20f7c11d089e33ac2c58cf707fa161c2ed85670a76332c2bf857b196e33d41238f030f021d7c14d826516c622fc4558cf90446066c0f786df05d20c242c2825d030d162e08e85a319e6162c2b38565017e3284677848504ce1d3c2cc823c8b4704742278ceb000e0984676858b0ace159405f8ca119de1214133885112c21666149876119f1162e08e8cda8a7704742b284990a673284296c02317d90ff62b983fc88c7008c62f43fd823a35b4299811d1caa02fc74d80bb19e214b42cc81d307fa110c751858302fe375a1fec11d0b1638742278e8b1caa14ec05d80bf1d3635b414d8ea70526159c2b28003000e247475285fb117e0ff4058890506ce04040a884e300fe146435743fd823a14ec2c58e1d1caa02fc6b680bb089e3a2c74d891d1d4a22fc2fd859905363a9c14985670aca002c001800714421ae417f82cd02361abc09584e307fa118a2ccc11d1caa162c70e80bb19e214b405f8e9b0b322ef42d18625088611d448a817703aa097c43945a3823a24ca2ccc11d089e3a2c05d8cf1017e3a6c2cc84431265166605f8e9b1ada247475285fb030e22fc184458b823a35b42b284990a6514ee08e80bb19e23954296823a8a67008c62c452d8492091475185831bad0b7605e80f30922015c0ba82dd079e147626c810088d310e400284688a27190c32484bf128513e65a881d518410dd600a885906c602441ba834884a7094c12544df88ca14720f5c62503d50dbe05f836e898f130c34c42df8b560b7a251c3630a25126e49585ee810b0c64042444b8c960ef20b5c56902d5103e00b88068817116c32840c3802a030a200c6210e490fae005844a81c316b4070405d8afa0172110c01304410f5630f87bc877b14341ea43b9817e1cb21bdc4bd08010be628788b885d714ec36a40cb81962aba172c6e915490b7e30c8a1e83bb07fc0ee42d98ae218d42e742d18be6065a157c3151e2d0a760c98319001a00f402589408517126c18642778ce619b446a849b0a6a12e4080424f8d82010205cc0b90079093629885330be908ce20385fc844b040413784bb0625086e16785d6842b091c67a407381460fa40394213891e040205cc101097602e20f5c6f30886112472940b9817208bc10a40c780f6399c0638dc083030af4077412f88ca17e2093c6c50fd5047e36486aa820f203413b824d1711034e15782d1049e08d43a18749053902b621c800480f701ec12282471a0501ee49a8cb880e70f5c080404185d20b6c3554005800a1c2a01fc533140d00b6357852d0d5500761168614800b0c5418c87e900820b1430c857b0d82190414585ab0c4a1a4c03985cf023e04bc016818b007e0074002807b0b0e248c2d1825d01f60efc093821309f2151c28d86ef0bb60cfc2fc83a10182022405686b701a61e6c3d489030c0902b63da80ad0f4d00fe1628107030201ea016c2e90059001630c857b0d8219043f4828b00820b142d580730b9e047c097801d062e0c541198005031601ec12e8127007d00760058009003a07ac10d85a705be0bac09a407b8016002417c82df05d607d403d8134825f0c5418c85ab0d82186435587e70552143412e83be823f1b042d5857b0c3219043f4828b00820b1403985cf000a103c1dc840b023e1aac1558f3b007d047e2d585cf08160ee42ac828b023e041c0168196823f0a2c37082e90d1e062c32340738b561b0430c822d022203ec35786ab0dca1b9c37084e300e61564309868e80e716cc30a4041808216ac360861900e61aac09787e680e7010438580090b5615ec36085d10c3219043f4828b0946))) (q (q (ReplayFast.packedGroup 6 0xc9420e8145083d0fee0c188970ec5051628f84fd094e0fec179406383aa0e8c7ba817f00c60c9c19184fb048e090c0a284ab0e5e11322c5c7630b1613b40b2475b8e02215c12d4753862a3c92127c6c10c3216ac155818b005a1aac12786ee8ea31c0401f87e6849f16ac30c824e8e93011c3a4474b98860f0c6204461848e3042119c5b10dba08cc2fb4459899614246b740f38c42118445d862108c203cc24883e2880f188422c43ed880e0fb23a4c3170fed1d1e220843f1a1d1d0e2a5801c8e7b001475a472d80fe1dfa2e6c323064e0d3c21c84c88ab7033469742e989ea05a4155818b034a17342ad82e901d51c9603f87508e4702ec33a471f983a098461246fd9b6209846dc46f58872001424e426b875609aa352c5b70e820ed444c8709021a07a435283328b87005c0ed408f80a2023c0464493802a043a23fc3d909d211fa217c493116610ba126c3ab0b8609322c4c4390d7103561dd80d4850316243ad804f0502074413646f3840a06b2378c07f10991ba624189608dcf110c401415b90d61eec0ad42f1808a0bc2100c20110590dfe1a8817906fe0ae220cc3c70f0a0d0c20c838685430a842cb46e589a204ca371c3cb0a791b862d782068dab01fc56744db80921fda22cc4db08b115c63ef873c87230824310831b0b5615c403f86b1092222ec0cd8391125e0f8c098826d0d8e1b522efc3c70bbd08de14d823710151b7e0da877a8dab22d4357436582020d9415d455f892a157a362c61d0c8d1b0e2b285c1080e04c435446bd8b96187418d8f2e8d733bfc19d46b78286205c2ce445d8afa0f0a0acc45d02b117761e3853c884b0c542be81488787005442c8363084a0d221aec35d07850cfe19f85dd0eb11a9e24089608d3315cc28346918c3619f2347c3a3064d1a161d181788cfb0e8c42983848ce70c6c38542bb85760d2a2cac325087216540be4671836a0db40d0466d832e06640fb826509fe1e743a74651802e20ea314c1a10ea61e8213ac19d032e06640fb826504e9125e21c80a88787125c37a835f077a3da21aec4950922122c2c0845b07860d7408042bb85760d222efc79909fd171630f874688df120439d43f989b6115a1f1c10107c621ea14ec6dd07f212fc14e403d8f6600f2201c40308dd15761e38526888f111c09f42bb89160aea1bdc37b06910d6630f843506b2171214ec66b13aa19ca128c5ad1511026e00a825101360d8c42c801f00fe0f3c0ab829c8667175c19985d48823187c3d184e50869022e203841101150cce2b9842681b7160422d86f501b60cca1a3c57d0b5a017438d83470ba5155e2be850f8b5a26821e4c3d10ab90d1e166871e803f026c42c83d9003e0f3c1a383c906690e5637e808a86df0154278836f072913be26c86290bbd0cde001807f066d115622a83b302020e641db8007086d0dce2288372825b007c22e812c892f116c30d842e881710dc218861b11650ec61d8801b03b50dbe1ee836e8787160430d83c30a32143c2054159802a0d8c0ac435d86ba0ccc20188248427125c1094467800601fc7ac43a9875211542778557066d0ea61d683a884d7119c13586708437119c33883cf076501de03b821a861b16b407083af0a0a0c3438d839300020d1c53043b78a5214c41c94371876e0dc400a81128c97186c3e84647862a15f4797463d8bfe3cf202dc61f00b518d602a84e1073518ce63080231ae918c60118d348c27008c5be460f988e18360118d5a8c0b15fc110426180aa098228ec02316b10ece272851c87570ecc1d5810088e72e4c21f8b8a86cf0d9c08042cb81620b2a046c051075e1af438d833b0e96023423945fd8c321b14321455580fe159c2aa45f590ce12f4080459996f6008c5a7447d80fe15a4792434596e6008c5a3409d868a02742b485670aca19f45c4409d868a15ec5d8809d08fa0d142e58bab0afa2b6c5d2409d868a2ecc2cc857b176211f42be85f5175601fc079847b174a068c04e88dd16c102761a2847d0b3215ec5d88bb30afa17d45d58b7500fe03cc23d8675069e0d240118b49013a066c132873a8beb2e9456d8bb08bdf008c5ba45a380fe03ca2ccc3450b310e9e1a283a688fb0d145d383a7804e2dd21a2c3450bea17ba1a2c5f50c0a09942bd847d033206740cd81f7068a0e9c5e4802516aa163c2fe8ba0874f3da423d8612868b17d42bd860504ca06642b383450c1a2f241d3860e868b17d4302847b0782168c2bd83451792184e2bd807f0ad2184c5ec8b81083a008c4b48b55009a3e4a2fec1c3046a05f22d1c5a30af615941a783511792184c1a4834b17b20f0423d85fd17a61bc420e46138b96183e5f08267170118360138b808bfb06342fe8b808bb300442ec46058bea15ec23e879116da00445c085d90bfb008c5aa45f980462de22fac47d0f0211f412385f384ca202a23ec5690ace159433e897d0ad2159c2b2867d131215ec5c9807f171a11f40798adb171d11f623d85a3131215a42b385650cfa2e342bd8b9315b62dc45c785cb11822e521adc07f0ad211f2147c35b0d220a3c20945cb80fe172a2f7c57b0afa2efa2f6c2cf0279178e02a80bf04f917662b483f68b97125407945a38ae6168a2d9c43f0685168e1a085690ace159433e8895172116662b98bac86830d042cc87688683168c4c8893300fe15a477888e70746) (ReplayFast.packedGroup 6 0x1e41ae420380f2080c50580bd00f2105c1de806b12510ef6011806b17e10e460118c548407080c18b8f8486bb2674699420380f2194c1ae8d3300f2080c5bd435d80f2267403c802306830c745a7431f97520ac4705431d856230ca101c2b11a8d077e38685ab08f2145401f4189977e23045de406783be08840d480ab0de20664170826d03120a3403341df835201d405581a3924a06620adcad3172d03ce3e4807f01e505462e588048243008c6a940f981f6080c2cb40b791422dca03cc0b70d7a02dc22a80b701f21c34310812100f205443238c4082a3313460c862111ba2fac2d580bd0e0a02d433e8b4880f3188432381210c420df40a8807908f6008c6b08d631aaa357c33b85091096132c2d581a3063e215401f415182421f242d184050922008c6b08d2d1aaa23741f18407193d048631081510c8e0df418b815b00f211ec20586211e5e048444a88c11851056e31087c90816168c23d81211182317c05a88a116ad048603f8c5d0cfa04820a8c6210c8e056c0ef862106fa0c5c03c85ab0e0a008c0a8831d013a35bc6a18d2f066b07f40df415b83be0c5c3e4807f0b4610140ad802302a20c7404e8d431a5e1d946b8431d8b460c5c498815108721a3c04e41df8c42072c1c886470046077c69788951179077e03f831703be225469c825709b6027207cc0b70e1a03e418e848682a324c407381510ff50c7607c80b7063a308c44a8c88863b0c5c18e86211e5d01e63108f690e321ac41f8867b017a22cc03c431d8682008c44a8d36816f02dc0e8c0bf0b89069e0118d648187172c11040b781f202dc06181a703a2160c30d83171832196461682b105ae2d220e8c605034e313c6288c4d00ca312c2b08c2d03a2312c620886b06be0cf43a58859002a0d8c2b3807f069213743e583bd0669074660c831711ba0ac45f580e71691019633b86d300ca09d423d892111d9069e30281a70c360744615871d187e0ac416b8b5883a30d7430d8591082e2b4c6178c1700d6249c42f86530cfa2d1a0d3c1a71856225464b41a78e522b4c2058267034e08e418e8c3a834f069c0cd892f04da014c0e8440b97fe225460841a784ce069c11c85db04121e5418ec247182d069e0fb81a707823da423d88c1108a1e520d3c26709fe08e44528c248187181420540b7816e008c061845d1aa9030e011884b07460b5c5ba40b781f20c7405b80230b06069c0618d74834f069c0618ad31a8502de01180b708ba35d205bc023016e0d74697806b15a632846a180c50ac2116205bc51906fa158405b8d71112a34ba05bc31706be21641e1801506c60564248807f069200f426d83f1016e1eba18ec0230c0a0c722c1c58304410c7618e864b1a7e13546d3806b0a122194658464b8b222b4c69584d500d6353464e88650a11164618b85858c36196218ec507063a146211bcd3d1aa212cc11b451995a6353c44a8d2a8a0f36ac44a8d3e863b0c7418b856103be225469c825716e213bc26d41df9a76368c0358257195a20d45c041a7834e0c5c2bf85af0ac2078c28386090ba2174c28c86a303be1b3a00cc0190ca5158e77488291c0910ce2598886853b187c3ec829d00fe10ca22ac621149103ce20380f30ce903e61ff80f888a3188436143a988a20ea203bc0e900ed0b66228845481ab15ec16c401b80360352226c0bb089903ce00380f2853b187414e4557875e155a1a3c3af068d02362be808c85bb101416e455b8d1a1a22277c55b138d023e2be808e89bb11443dd43958b220e5226bc5ad0b09131e2a484c684a30ebc12844d58636192a24ac3ad09dd108e2d584d68517108c145440580fe22ea06cc40501b10bde17b8562885f187c26a43658c36115c358848b06c9102e33880f908160c6c05f87b300a63c92205c42f01f219c4243840b092a1e9c23d84dd181a366c6cf87a90796157e49684fe89bb008c6458845190d102e1be8f690e320fc433d87b3017e014c33a840a885f03e433885610f6503e607c842f06d213742b3861f0f6d137618d8698885f10bc30f84dc885f0df418d87df017a1f9c24a86db0e321d5c2af867b085e0fc23f3c31b0eae06ba3efc5c509b91ef605f85c506d2159c3dbc61b0f6b1a3436f47b3986e008c6a547a99b361d3c6cf47a79b42008c64646718f4e19c461180231a6d19c605f85c5037219c42ed81ae824b0a6c09246718f5219c469c47a9804619c461247a78f4e1ea405f85c50f661ed41e581fd0046367c27f8da08f6b2b4c64647b38bb602fc2e287b28d1b1a34430893c8f531ea405f85c50f6a008c64589d919191ed618d8d9b1b4208dc123864b1b391ece0dc81ae8f5302fc2e281b909bb19c40d74457817e137422b47a7817e1e9c2e285db037206bc24347a7817e06e42e287a70ce2121a3d3ce7f035f06bc46288690799054602380bf0a8e054426e82a48f4b001470047a3817e0a7a3cecef117491e6e03f81ca8f333bc45d345898b12107a3aec07f0eb903562d580d48f0b01343a9477b8872110c0028e968c7b179c1ce81d30c7907ae20b8e5903d6247472d464f826a193c7bc436589220d923b4c011009a052c50444ed809a13b40b181368d532ea440d8e5e8a47148c0db403f8d5200fc3574749890635ca397cef116e5162e2658efa89fb3a1c3a48bb889570a4c016444d8556162c0c54145864e)) (q (ReplayFast.packedGroup 6 0x24c409e80e90a2e1fea032c67d0e5d006604980790a0201e40fc8065003239bc72b88a105ae2eba00cc07903f2019400c8ed91d560ce4773809708922074690409785ae1a3c5ef401980ca01e40fc8317012e36246b788a116fe00640738d39015701ac655409780ca025c03c81f901fa06ac0558267129e158a04bc07903f203f40d58267012e253c75641ab80f207e4133823d05260c2a07ec079009a07e418b8e1f1c92353413380971c8e1f8c44a8cd301fa36e2055c1a9002602ac0cc862b041609b20accd3f037e2e12032c0650127024c03c406583be0c5c10d806502b2358c6a08d6505fa3584336819d035634b424380e301ce327a0acc21b03be01941b48079062e013405f82fd0ab6056411b85790356246444f80fd0b4209940fb85ff0576253c6d642bb85761b4c2f242bb9b561f8c658423782b20aec11b8dac8577013415d829b0cda034433f81b303ee132c0cd87db05bb09b40b0813e857734fc03582b1196219445c241599aa2354c6a7866d033a06ac41b8d2a80cb086c0ef8079082e0c5c0ac82dd069a358c6b28d5d13a20c7c3368d59033a01946b088a10c36115c5ba82bb0af6222c1a785951a590d3603c85010436077c0ac82dd069a00641af8ad31b1d0d7e56988a117090d360ac821b03be0ce4569850685bb35545698d7482b3086c0ef8d511aa6352c05f806502b2353a10dc34d043509be2b986de849322845cc421b80f223ec00981df04360d7c1b28249063e39cc16b82dc8493086c0ef835f06ca0c7c03c88fb05ae09bc124866d00620d2c1a4847b0782157c3a7424985ae09221b2c07911f602fc72e8e5b00260c5c6df866d033a259c3ce435f8436077c05f8e151c1e384c03281591c210d361b485730f6a0bf605f836500f1086e03c88fb0026077c17e821b069a077c569831f00f202fc76f88a110362f8a1a6cad31d5d086e18f834d04ce01e411c8097103a0b5c10d88a1020d025e1338239047e01e405f861b08ae15ec35882bb08f60d3c04b8a8506490d361338079129e08e46ef8245103a33e217ec07905fa36f4035881d19ad0bf603c8339103a0bf219cc0bf02b3186c22b81590d610c7e05f8079031a15ac1bd41df8c42191c47f848b00f224c427985db0c4220740ef431d85261e1a0acc4910916056403c430b8c4201e402680bf11fe13cc49888fb027a122c07481de82b30d9c15d409386be05641b183c3012611f217ec2670472258c65987e31b750b764508bb2854b01fc11042739c7622845d1426f863e370a124c8a11769026604c8042818736bc665806b1c0d024e0008349012600f203cc249018601e2124c06700f1087e47f84f30ea1086e11e823904360a6c66782491c6d086e76e87e31a25019e0098066840701ac652407988ba01e20a8c07f078503ce4b18886818b015c33a407980f2031413080f3188a09841a640f380f2031413080f302a231e42b08c331812099c101894f18f5080e1308079183e1c343c08c7681e703141308079004634cc07980c50ac201e4011826115a6351a079c0c5004601e41308d8f0c4216c43e488ff09e624c420284910406362c07988b11e0609bc10f420391fe124405f83f907c5072e3348ca4818b080c000800307aa03140e58c19189601e4622827d18a2313c3368429033a30b44b385a91691072e0e582030006000410d41cb8046031403c8d58818b03140e58c0f04060f5406281cb0006000403c8c7504fa30946488267192609cc4a78c3884e73244133807918ea05d41e783d90672186c3c08c8e8397080c06280230002000c0e5821b89e20dbc1bd856b05f61c4c1ec82a4839701e46c440c584060c2c0628bff07aa30a41338003000201e460f827d185621444a78293182e05cc0ba84f10eea04fa062c30b040603140e5821b07aa304a10dc21b0cda01ac0ce8be502fa005c1238b4318220ac430d8c0105ba09ca10dc003000209f460a41cb80f23022062c1cb0616080c18e83d500d622545fd8c95002e03142df8b5705fa122c158821b18790c76133831d0e9e11ec001800106963da4358871907b215ac2fa84b0863b000c000827d063a05d41e783d90672186c3c08c96863b116400b840683970c2c101807907aa31e418e81b90396145463d431d863a01ac5a7801717e1072e03c83d518f2072c2bd882918ed0c2e101830b00460e2c1dc83d51a790ee61dc8125085234aa1dcc003000209f469f438b804601e4699430b8406000c185802307aa0e2c1dc843102ea0f3c1ec83390c3610ca218c1251aa10ee6336806b033a05f41238125077210a60b986ad02e90ee664e8d4f09e203121c5c2030616000c000827d00460c5c1dc85bb02e605d43ba83cf07b20ce42b3861b07150ee66a982b100d62e140738cb08617008c10183d500f2363403c8203077219b40ce817d06160c5c2c285368773080c03c83b90f46363a1dcc0790617351c03582b1194a005c5bd42a5854a146c1858101091610c21c5c4f106de11143de813f08520acc78e437b87720dbc27886b10e0a10d4248838b06f50ce6358848b04360ce4080451584ce000c00088510cda22543a78293033a11ec0bd86b103a615ac30d81cf1c6d142601184dd9a82121e1588b7488b330fc22ac2b116b1080e101840b817e04a2203c06b17f90fc60ea8744877b09944a742038406) (q (ReplayFast.packedGroup 6 0xe404880b90346062400c83170376057c440806f03a20ac45b341d1862e00640af806f00220fdc1588598837706ec6b4831700220fdc1c841898576062418b801107ee307c011830a834702e4048803903a2374c0d1818883a30744440889513260ac42ec831700fe01bc2cc41d180fe0cf427e81d503a2268c67641d19ad217641c841a38bb20d7205cc091007202e40d181d100a61c8c0fc888106b634420fcc35b1d310746029872303a2062415d41d18ac2014c39183170376220444a8d0d1a1e106c68985af0dae19b43798170837701ac67641a3812200e418b8e191102333c00883f713f902e604880390aca01fc0d180b900a61c8c0fc8e99110234420d1c3170072159c2b280910172014c3918171040a196436b81ad033209940d18cbb0fc626c20d1c03900a61c8c18f8881112a264a0c4c881197502e66d98895132d024601c80191d2a024401c80191bde02e4719415b9da21e041338d848173006418b815f00de0ac45e7409180320a8436c8c70807b00541b1801910b202e41a44035862e005400c837500fe00341b1834b012200f401a894082431e343c040f580fe0dd201cc45d007102e629887830ab202e2061c3a3064e0e141c184fb0a4206ec269835306aa1dba05bc29b0cfd02661e588210c7a0e0a033c0bb016e03d201cc06703a2030c01c80991102228418b801902be01bc1b28121009a1c8c139412195a614745c240998032057c04c831700de0884090815b034606220fcc49906cd068e1d183690eda1104663418986b62e1a0adc317002219d41fb805314cd048618b81c903f1026644a801902be026409088a10032057c440831700de0d6c5af4121862e01bc008867507ee014c1a28369024230fa04cc31703920c5c0c44039813200e418b801902be01bc11081a31142056a0d1c8a10e1a11cc23b4039813222844408317044200640af806f034600e4139cad316dd068e44380390e1a041a01cc0110032057c443823f08ee10e407a824b022e1e0c01c81a3032d026604c8317044200640af806f04e607e4029872311422d745168b9684e7026418b82210032057c037827300320c5c0fc841b093a11da139c31700de19d402981f991422e1a05bc2c71eb5026605b83170032057c037809903f21584450806b16d62dbc36c86e3168107e6139836900d62d7a04cc3170032057c0378895062e026420d888111422db205bc3170032057c03780110cea0fdc02981f904e60da45a38023016d0da62688f7483f300640af867500a60c5c44a818980de026645080988187074403380c3044207e40c4836515a6377a0fcc1f906ca1e7c0358cf886cb0c5c0ae41f983120c5c00883f702ba2b4c3194189844206241ad8dae8313062418b81f90f3e0d6c71241f983920ee20c4c3170176004433a83f700a61f1a061c1d100ce078406182210312375c6ee8ad31bbe1c341c58dda831308840fc8189056201ac5b14189844207e418b801107ee06242318d7283130ac45698b7717821214386818883f3006418b80e703f237746eb8d2f06da12144b0870d1bbd07e618b80e706d207e4058860b06ca0f041f286ef15a601ac3c3838719ee33e46508293099620a407586c119e90dbe44a8c5c818707841108019062e030c6ee8dd71b5e014c2b087231bb20db420d8ddf0dc60a0460d436d86f6376a061c22106da0134391828101850db618b87c700a61584391806b112a2fb46798cf50796106c29d436980d614ca1afc83d118a199413741d18032019c0e88221062e057c037835f03a2228400c831702be01bc1b48b510032184a1b4c3170032057c037804d0cea01ac4508b6883a3088400c81d11ba90d6e02986d70b5e0ce6177817083a3006418b806b19de02ec07386751776014c1588e1a80cf0744033836900fe206c1b78339091e01342ec835b089e257219cc07f103602742c785d906720db40ea878b04ca1e043c88cf48673189419c436987aa0da42bf808686d301fc2b2836706d20f5618b807f00de0dba0a7c011029e03da1b4c31700fe01bc1b443b980d6332a1b4c565062e02743e381d50f1609943c088bd00461c5c62e406783a20da4033436f914202721b4c369009a0d6c1dc43698b1e01fc40d836880cf019c18b807f03a201bc1b780530cea0ee42b38317013a228403588950cb233d21b7c1d106de0ee618b807f00de027445089151bba25e41c5c9f91a5d0dee24e8801196d0dbe18b807f00de0da21b6c89512c90da604e88a1112a0ce6158896483a3074418b807f009a003400985d9103600641b480310332099419c8cbd0fc625b21b4c31700fe01340068013103600641a483c1067237542938b8e8673027400c88a10671074618b807f00de07421b3c05302e20bbc22281650eea153a0e8c019013a22840e84365809a00647b480a302c618ea1afc8a1171d02e625d855101710d367b78d1486732254447431f85fa3a5a185c2211a650bf64148d68857708846e942a180320a82153c8951da10a860118d84846f0c24165421b808a14342888a0880f30db40da8813107a0db431b80791189078600c877283bf0a9c10482a083a3255462b401983a200620abc269035a066204cc70d174101e60da83cd03c2055c04c401980f20a0400c41ab817a0aba07ec5b90931025e3fd86c7007d024e05f88ff09e6) (ReplayFast.packedGroup 6 0x640468de112620b5c21c868f1719023639687d4805301e4014808d01721a9408c408d805201e404680b90b6e063440780b9013636fc0e3cadb0e1a372a04dc09901361bd423b409b8b6e063460d8daf1bae07f40e18293020a13d41e085e90da21c3438a82e6813309bc41e86b5078a2312046c45d0051010628282eb06c616dc1ba834b0692159c2988207071a1efc04d832d0336010449d402980f2036c0468dd1045200a407e8c1d05a60e8c0e3402981b601e404682291972378c6e880db1b6200a460e81fd07960e0c1d18b8d0132011c37840298882036c5418a7f01120c9420f841d069e129c2668327073e0e741d18029171a261440982cb0c8a06b2179c03b051a03ea114cde31ba237046f080cd0b522e3465c8441150629fc34982291bca0c9420f841d094e0d4c28f8327074a0bca114c8c50d6a09943f18de8811b036c6e08de300f202340348de5062a014c1148f24811b036c0468de100f236c41b38c1d03fa15f404c436781b637046f180691bca01e43c2822980fe34c418a85ab06e205746f589f91bd2186400286c1045212ac428408d811a0d5602a849285a3306c3868adb184d08c616882310c110b9e1b68ddc838f071c5c6407981b601e400c82e7183a0d5402980ff1bc202fc00c831b05ae3c945c682571ba10d5600c8366868f005420a42e780f2036c00c8cb9003237046f68ad31b620c6c05f8ef1171a1e146e883651bc20e8c7ba8327099610e422489cf1bd103fe05f801905ce03fa175c3c300fe020a103c31706c61c9479241dd8a0202e2084c0391bdd023600a808c80f301e408481dd0172014c1bd81190de21a820eec9a70171046636b85bb00a605cc17d81dd040a178418180fb06d60462084c07901b637b406d81091bc2036c6f184d11a62008c60e85af0cb6081c149867f1bd5042606d8de3197204244af8dd08213014c08440f58a5613da03cc0db01ea0df403c8cb91bda378c268859d087211042218dd11bd200542c086b883a307440f540f581b60bac1aa80db01ea0d9c1a38dc5196a22046df434786e62b4c1a3437b8c6e09bc263830286e732cc6da88811b5d0d9e6e08ded1b62049460e40f580aa0c6406d89f301ea3c92186c30d0e361a5407043479bfe377c4408cc685d70bac1a38def1976374c22080db08ee37821a3c50101b60d1c6f68dff1bbe331c1ee8a5286ab02e46f042eb81b61e1403f82eb06ea0d1e6e0834595a636c2175c07f06ea37b2128c4bf0cd503fe02b85af0dae1ce427880ff0e0e169c09b86f707e5036e06d86d904a104362d7810c81af0d1406b8e0301b60bac2d780da81af0d541a28df901ae0d1c0544355868a37e41aa8df30d4e3812175c20705d50d561a280db06ca0baa1a2c0d706aa0d121b2c5bb0931035e3e9883906ca0d9c437802701b60dcc2dc807f001634cc79c83c701b616e419e89711a7a0304155824f0902127c3f9825f11a2035c1f74373804e271c03f80031a7e1adc699436785f20d960138d2f01b60d86029875286ab009c0668d3481b7036c1aa835f804e13ba1aecdaf019a36d21aac7d306aa25da1abc48910890d56128835706aa036c18d8ef11072009c1e3852716e1025e2d58621107e10d43a8809686af241c12883550ff22b4c3ea82dc81d310d421b80e908a60a2a1aac3450fa50d1e21c843f0f490d1643780db068a106441c434581b620e448381290022009c14c8c9a8667231414281b513d50c7e082809f06010c2e2d68716860301540b484f50f11036e06d87d285170a2c2508535026d036e06d87c304a300943f840db90de15f418a80db04a2057400a80271a7a0b662be8481092e1cc2128c0db078e009c29e8d3e81b7036c4834109862a0be479240db84a2036c1d7857d0b5a18841fa835705b200042a583a881b7036c1d785ad002a01a41b88373022604241d985570726166c213819684a30be400a8128811701441e4862e803b015438d834709c2022c1ca801d06021b3c12842f98006001c047810e85d7009461240db875e116c3fa849501b504363848899076a04343a081e905f20cca06dc0db071d0b760138d3e858f36bc4d78cb2857716b402883c907560e5a150c2cf04e70bac075424999f2039c5e0423797da039c5a541f9887e1a3a0f5c04d05b90786000836083a313dc28881348393225464041bb80a6068e05d82ae820f0df405c403986fa00e205cc605003202e403c8e6d020e01fc06683c31ca1041e05c80791b86041c705831700de02e403c818985622ea20b8c35f03c1041e05c80790ac239bc029867519be0064736835b0b5e1b5c7398171040a06b43368e751ab21c344418e7080f31174302818900f2033405c8d5503462e946df80bb020e0ac47034107819a01fc18b81070f3e39720d1c0bb019a0c5c0118c410162288430581a3117e17ec11b81568347396c0f5813309a21c2c72e41078392106c0f540798346013439181bb062e01bc0c480b900f207444508317175a2d84220809d0b3a2ed4385815d1762041c4018bb283a302e418b879d056236fa0ddc31700de02e40d186d90492381a0d1c31700de02e40d18c4111422d220d1c0b9129a22842f74189817200647298605017200646e288a11756062462386d91c1a212c489877c8313006405c88a117560c5c037802313a102e6302809188ba))))) (q (q (q (ReplayFast.packedGroup 6 0x370a039c02709b900ee00e804d05b6013400e8f9300220c64052803b01621da410d844b014500ee052801d007619140268f93144215bc2b683190bb200440a782ff041e16343c98597029a01cc10b827f1e760b24297881909ed01ce0a6804d04aa137c07780f70066142c0c08072814b013401d8645088e058c00e8f93144215bc2b685d9002209dc10787930b2e053409e82bd057e0b0c07780f7022e00cc05284030bad00ee026801d1f260c64008814f026e0db401d80f503e20d1201dc04d1f260c641b68a210022068c01d82c102b2092c10580b10ec60d9c07d436d9d8e35f476486e51d6505660268f930632056217fc2ff068b036c0138b7f1a9a0fc46d342ff9c56379c76483f1178d053e026801d029e0b6e7c9828f8ada12620a7c04d003a3e4c2b7814f144219140d182db09960d1412580fb029a03c6008841f05fe10e4132842101e203dc23d811704aa0a3c337434585b6132c00e814f144200443228329118a03ec132814d05fd085e07b850b042d0bfe11c86fb083d0b6e026801d1f2615bc0a78a210c8a176c223816304ef1bb413b826504d2053431c813c83e302c410d80a3814606060b184f6829f013400e85db06c607c407a891f09960d140d182db049606040b184f70a160a440a74181809a247c51081810145092e008828d050e06c440a824b097a104a0c0c01104da03ec0cc814d0066060409a42db918a09b41438827049503d62a980f4852308fc44341f186c60d142ed801d009a3e4c00885d90ade288401d82c10416111c04a82f305fe0534136813d03320a4c2bb81f105b63c0c07b80ef08720a44321836d081e05621b6c41f1d6a134476642f3835a0bca0acc04d1f262884160820b03ee004401d856f0bb205641328199115606b40a6813d052615dc16d823b01ee03bc21c8291015217c432184b28583066c49787db03d500ee02688c5036a0f34105844704da0254146803a82b3009c160894f02b10d9e15f840e86c7007402683191f250d2e44a8e2d05622f221a2c5db01ae0d146f6433392ae3982185c0271961034606b8028803b00743708281003902ae4ba8e5e803b007405c8501003b02ac199801d01560c2c00e80ab069603446838ad319b903461b1819b033207dc0ce836706da06fc1b8816701a228b4727436d833607dc0df8bcd02ce3a4c47a89130f150d9e4a58e5e86c709941b1836709a20db41b881670d2e1e4472743718b3a11043c28bb686db13444a787851eea393a1b3c7911cd50d8e3c88e5e869737b46d880291b820d261de858c8667378c75f8e2919fa2b8c730430b9c4e33347188a2d0f0a385a176c027129e34b20c6ce3f12fe38f2055c0ab031a009c6a082eb80d6327216acd4112963272160cd471aa617746a640ab831a0134055858d0f2606743a982c1004e356c4a58ca68583099401382c105a90b8e3f6854c85ab35d414c8cb08583253c16a40ab831a02ac0138d991ab62b8c65340ab803a0634026875304de009c16085dd0156357a16acd550532327a163c0270583369c20c8d7484df25d401382028453009c6c741d1804e35920cbc0271ae9063606b858d04ca06346ff8db5129e37120c6c0d7031a25fc6db8785058d063600e818d1b86373c3748d2c831b035c2c68265129e0b7209bc20f125e163402682e704da1f6c1f482e303a1035644a8eba81070c64185402f99b201ac70a40298052379a00ec193013e00bc04182d5005e0c6406d85ad026e1c5c00e80d500d623a209bc0db05aa00bc3c280d5026e132c1608d151dc6218c6c941378b5a02da06ace7919c6395c4d78e7e816f014409b82ed0735027e02883e1041e09ba041cde71cca3b247158ae31a0100c644a806b1a3d00be01783191de100be04d8051063202dc2d68083005e1c5c063809f00a200c42658137045205f204fc39b099600c61a4841f110e23bc727402f816e00bc7308ebf1c523af44ec8d78805f127c16a80b7010616b42ed818d05d6132c20f8439032e0bac27083c907120f4402881930632288404f8615006200bc06a84c8831b127c028839b072e0ccc265839d083e06340cbc8ef0fda04cc748418d8bb6026c51082e7041606340d680fb03320a3434382650b9a393c3c88cea831b15ec17f86cb04da164c3878198813f06640cb820b013e09b417f818c85ab16b41a54229833a027c0cb40b781360c642d6808305aa02dc38b822906930cb444a806b1a2d08a60288229099604dc1cc809f073a066c132802705a61fb419340b785d6132c1608957004e35246cb80b71b310cb65d582b11c190bae028832c85ab16b41a580830136014418c839b072e132c1ce83490e2e08a4175806b05aa221a1a4c051072e0e741a5808306c60bac03583491a32099c65343638736132c160434b80a215cc059833307be0f2427084d68667014431a839b09d60aea059c3cd041623140da837906661694341826c808715641bb80b30f9a010a1a4c06b1a36253c66842c18a7e10841608748865b04dc176c161013e1fba175ce7702f2394a173c7fd065d0b4e6a18d75129e3552160c41f088210842418cae855b0b0c2f6426f814a00ac0cb4229883e009c3f64137827e04dc16088b50559081e09f82ed026d0636156864e8137176c01440798f721072014c0290032036c4f980290032036c03c87c31ba2) (ReplayFast.packedGroup 6 0x59c0d18bc30e4233ea021c6110e22044408f402d803a00b430e86470c8a013409180430166288406980f100d6009c65082e31951034e151811104d222aa059c005087218743238095083a120c4ad8d42812b001421c841f00cf132c18e8700805b013400e85ab01de00b4107858d0f2605b4497832f01420f5c1f4822f0222081c09a84cb09c604ec1e68785005600dc01980b1045605ac4f6803184b6175c34582cf044a209c264402d809a048c00e803100ce1e1404a843908d200147c9849f0ade2884016824b02221ec478184811c9902560548e230a9a3912033c04d003a03dc3c280670ade3e4c0794067879a082c46280f70ae616ac1958545016609b4146828700ce11a423a89630f5900c604a8123003a040c0268787052600b42b78f931de200c42c58186805b0a4c2d5802d0d92034c3c082650336066410581ac81a70a4c0358693004e221c6d480d3029d00b62d584c1005a1aac0cd820b0ddd040e00e8005087201dc20e841f09960b7c38085470a9213b41498471029619e409b40778d8200142bd8619009a16ac18a8167001a0cc403b825b10fa13b411681f505be0bd4151827881ef1b0430c85ab040203dc0cd8199041606cc08882790e0103de360857b0c3224e408884c0812b00740cb861d0c8e19142d5812301de28840818043022a10e40e880110bb2092c08880fb06261b240a681170d5e00b407b84e3058a04042e8840d0bad010e51086450c3a16ac2b98329036a231408880fb0166025436480430d5e00b426141038c3a191c00286c10872040c08ac693022a15345868b0f0289045608a841c82070a440814197824603bc00e81970395074621c80050e8e1dec67641cb8d26072c21c800503a226ac74c41d1931a10fc17e41cb81522c5c58c81451d31065e02685ab03461c9c03588951a1d0636240865c81e3092c0784095836a0f34026809481e303ec0a6813d099603c204ac0110bb2053405984ed027a04d42718095119604020c3c04d027a0a847bc412381de007406b858d0b621e4c10781230c3a19142fb86dd0e22060636487ea82472884107892f0f2616340268785022207ac26584e302da0cbc050813507ae00ac01980b1024627b41df8a1b04b60b3c413831282db083c3fe4163829a04f2045c00508ca11ac15d84e9011505867488ceb02b209143738e8e82b316dc002843910ce11c420f854909960b7a0a7c4810ec1051e15887988213031c44340ef81de172400e40ef803a064c0088a2100a216dc27a8301063e03bc0b0892f0b2e187408882ad0d5d03be180831f0ff9007636c81dd003a042400e80ef15a60cca07ac2cb05e5027e04d8dd8803b007405c85010039023e66d80e31cb100e604d8e04803b1b64047801d019a00e404f80f51c9e03342da80bb0cd233aa07ac01d019a03d44a84115890635a207ac01d019a03d42c6876704ca253c0cb40f5803a03343b3801d019a03d4163829b017619a447540f5817609ba04fc039011e00740668dd31ba2377c4b0848309dd00e600e8039013e1e4c0ce80f5022a38244a58a04822b023c07a809f0072007403f8003017604540a386b71cd5051e3c9819d00fe000c35b894b1a0d045675c81471cbd03d604f8039003a03d401380bb0f26067416a40f5813e00e4047801d017603d40e8811512e903d63c9819d0b1a09944a7894b0615027e01c801d01ea027c704806b1409027e07a809f011e00e400e807f000602ec0a786b71cbd053e03f829b028e13440a78133047608fc12280c71456185c322859d121210e40d686cb0c91053e14d807f0006167421c867906760eec5bc4147853619a467d40f581ea027c047801d131e045603f80030d6d03d604f808f007203d40138d590bba357a07ac027003a02ec047801d053601fc00180f5022a167421c84ae822b08ec12286790ccd03d614d81ca813f00e400e809f1cd638c405d8d070e422f341dd818703a6268a04fc945007200740e880bb013e009c05d8cb1048a0eec0b6409f804e2e143908cb0807303d42c682650072027c07a80390b1a0994176897681eb0074068c0bb01a1023e1b2801d019a03d40478e17019a254207ac01d019a045407a4143804e01ac6584115811e2b4c08a41378902120c5c1412b804e0baa08ac7671c9d023e00e8003011d03d600e80cd0006023c07a40af841e02bc1f0812b028d04264878e28813f027c6d840f5832e3a4a052c9471c11027e4a78dc08077027c0c9403985ba37b200ec6d90076007402681a3014a194407a8109007239b446c8e52807300e47198ed507e22f3a084c1091b8903d628080a58076007402681a306c602947368e531b8a0cb40588769081e0e74291811507060f0448f825c814b013400e8f9314420d8c01d81a3014a02c40a58769081e0e7409b8523022e045407a8703030504de70d8ad31d41029643a80a501de04dc5ce8e331c520e8c2ae8179031904de1f88bc507e2246a077c8fd1d7d029642e8e8880e7035c6f1403b803a013433a801d009a068c01d8f9306320a3c03980590ed20e740528e6b02861aa2052c0b1081e1da41ce814b14420c6402681a3014a148c08b811501de120c07a87ff030503d616280fb061222d429740ef9aca050c6ac40a59cba35543748e5080e701cc051ce091b820ac45d340738ece01cc6e78b8906d2)) (q (ReplayFast.packedGroup 6 0x8e2016c02b000a006c2968793033a252c4ca401b805601fc005801d02ba0014015807300363af403989810176218c67e401b80fe002c00e815d005a006c480402d922e007200dc06b131620a414140058056007400287930eba067400d802d1b82399c07183e6805b002c06680af0eba01fc3ec802d0f2606741078007017605b417380a1078200dc018808f06220cda018ce7101c6272a016c58d04ca083c6e58dcd08de371c3ac86d10319006e015801d000a00b43ae807f00161f6400d8de91a6228044c2878e805b0074016801b8f26067403f800b0fb21d7410780cd000e02ec0b687ef01420bd415480b1006e006c233894b042a05f2016c07f003a002c3ec858d041e24bc3c98007017605b43ed87ef01420bd405880370036119c1af401b8872167c4498138800b00c40528031005601fc005801d003605747348d5707ce247421c8443000a399a00dc031005a00ac0668767003a00cc013801a8067033417c8766806300ac03f800b003a00c4019804302ba38bc50288631a89010e013806b136d00ce06b8db0806300ac00e80d1006200cc03f800b017605742a18043008a3414133885102660a4c26582390e02031a022c2450472099c085817f04761e3c0e982930eb63b2a021ccfb10c63ada019c03100560344019802700fe0074005815d019a35cc05d8481083a10e400287ec8067009c00e801b80fe002c0ae80330036010c6d28da30e6a293a021c00305b220cc53e8da9073a03b43c784430fba04da00dc00501ee017c21c801b01522e0a019cd8d134a02a439a8439000a362a018c02b01a2033403f800b000e00742db8f3900620be40198e8f048e1d7c2e48bb680671ad404581611d1500c6068801d00620be403f800b0b6e3ce4003808b02b100c6013806b133100ae077802b0062011473080431c1a39b46e28793033a083c73e80671ca600cc73d817b03a6037442d8e7680cf1e4c0ce816712ce2eaa022c02b00ce01140188793033a00cc3aa817c808700c4021801c80cf01140188793033a00ac019883711f101160158874806300ac0778073006201147068e791cc239b41588bab014e0f1c4728382808b00ac039804501aa00ac0228073006238a403b8e8905622f1400e85ab0af6001436080a70d7501160188645003a1874015807301de019c71f8e3300ee386c1e3855d00d62e74668804505e2005c2b680b114420bcc1658153073a01f41c082bf059a1e5a033c02b00e601e403380aa814f074c0f681f304d21e2a033c06701e2029c0598bd70eca3b82078ce9d1d3e0f1c123806b07061d7c677839d0ed22eea033c0670562029c5eb80b38aba246a033c01d1d3a019c77d40ab803a03bc0158073006201e474a806b1a120a9c0028103087215347674079806201de362801c806300ac199802b00e600740188e291d7a01dc74480791d7620a46bc4079800a017c21c8bc5064a0c9c1a7839d102606dc3b481b111bd01de039801d02ce2f1402f87550ebd00c6015890f005601cc07780310f0a01dc03c891b014f009c0358d9310660e743b48ca680f307540bf82470ed6157474f40778f0a00ac00e8005087203dc42e854d108d017e36086190cf2259c0df8293033a07dc26081948063007476980311d2a056c00284390a9a03dc767403182ce2f3c01887651da100c603b801c805703bc00e802b0062010c02f80791cbd017e019878500be01e6107892f0f261634026816d0142029c11783c10caa081a02fce511ce606447384033841e24bc3c9858d003a16ac30c87d10af600143608009008605b405080a7045e1024088816f0d560f342f5830f0a2604bc211403180560074016805f1c1200c4733803300f2393c21f8e4f064e0ac41ce8ba70156398c46e876919b902ae32285ab040215cc19480fb04ba1b242eb40799c9e10fc03c403382ce2e9c0768cdd009a0aba018c0310056017c00e80331c9e02ac2bd86190b5615143228a2101a61c042658f75070a2e9c1ce80b101e902ae002843900f339a448e8d5680bf00ac018878500be01e472b85b31d0501e620c876680bf00cc00e805f000a10e43b3854d00f2040c49f407985321064671405f80660074002843901ee017c054854d1d01017e0548e5a806700742d5805f00ed00c601580ef015500b606b8dc0805700742d580ef009a00b4107858d0f2624bc021816d065e02841eb83e9045e044410381350996138c1e6813b0f0a00dc0158033016200341df89ed0ad200c2021c20f125e1e4c2c685ab0c3a19142fb86dd008500b601680ef003a02cc03c80f1028a052c0b1c8951c59052e30e86471c2e001421c806b064e33341ce83a30ed22e6a0a2c079023f025408b40f1803a00b403c811f1c5e03c4091ce2d048e08e41338d44823f0074016807901e2045e3c3888706960a4c11f83fb018d03c607b807701e2045600284390d8215ec2d5841f064e132c1ce82df04b61d0c2e740f1800a10e4748891d1acd01e60268de71b62026c0d18dd100f2187432280951bd210fc08a87870526288407841159bce026c449811480f301346f3809b034637446f580791bd21ee43bb40799bd6001421c807881672bc4579869301663a1c0a28439087e1cf2059ce270166378208ac645009a080419480fb0222058a081c64504020ca4340857501f609542fe40b3809a) (q (ReplayFast.packedGroup 6 0x1f603085b91586091401189ac80f306ec5f74061812201260ba83cf001601fc003841b0b720434019c061009100c601880331b6202446d886fd00e7011404d407180320102019c9f3062e00cc03c807317ce01c45a282e9183e1c3460d8019184207e461340738122031403940798182026c03c8561184901e6060809100e7026c1308a7280670a240484031806600c4039807780d63332039c70d01e5019e0f0830c807703643f24033806600ec0ba81730b521784024c17303fe081402b847f0a0603ec32b836b04d500ee048803386c200c42dc8033007616a402f8b64807700cc01d8ceb18a63a1c5db82450092139c26d825900ee0fbc74683cb0f5500ee44a803300ce00ec03940778412077c5134073818e097c5e48ebb08ea136c47787ac80cf0c6c26d8b4d16ca09142b88bc3178e0f2c18d809d02ba195404b403385d200ca02fc0570dd500ce3d18895006600ee0c58209049e1b5c17740339a063a3c75a8ebb074623d2018c033006200ec02f804181720984020405f84c600ee0dd803380be00ec019826280cb09941114033809e0194226803280cb11345bc403b8076017e05c804580aa19d201dc26300760114027c0c5017101160228011056a266a022c011056a35da01dc37d012200c401d80450f82008c6328c6d146e31ac0c58209049d01166b3803b031608240228895049e31aa022c2571af900ee2dc805303160aac7c982ef088a05342978164806300c400c826300321cfc6318037804635da018c733006200640228037007500fe10480190fde23c401f820c807700ec3108019063619642b882471afd011661880438032087201fc55507d900ee00c8037180e35f412b8d66806f188400c867d0f8100c601880191a8a006418d807116f100c600c80310067008c5a64031863601c400c85c6805f001405f8031005e009c36c8d40806300c4002802f06363bc4013848680631fe4017c02d005e1b54002802d005e00c406d8033103a001414f812a8067001447d802f009a0c6c01982f108be1ccc0498293000a00b401880db063607040ea83a702b900ce002802d005e187c18d86471de2001447d804d09e624c447f861f1442034c09e80930a2e0b3c0aa86af01d6159433086428063187c18d820f0b621f642fb86dd07d60324217848d08a100be00280bf006200bc00e8525000a00b430f83490066263c013831b00ca350a019c0050c3e1092018c02f041e0f34002831b1de21634132801d0a4a00b430f8425004e363c5c28da10d0a0b4a017c0270066001418d8ef1005e00c43c28ad3006e1b646a18d4d0aba2dca01bcd47009e3e4c1014033800a0c6c7788785006208a40138b851b4e15746ba4031805a001430f864500a216b41ac84d909ca0aec3768559091a0944208402f81b614942c68265004e34ac4a78d3e805b001405f8033005a00c4002402d8502001405f802d005e001400c831b006e38243cc80191b821f0c40e875f1c9e1a440634037806e00bc016800506361f0c77880271aaa35743428b74806f00bc0028019006e370400c8e090636051a01bc037007600bc016890b078e3bec26582c103ee13fc2f48e130d36070a01dc005005e00b418d8e851de201a45da855d1cb900be1408005017e00ba01bc58d041e0cfa017c033006e001401d802f003201ac40e8ccc805f00bc01d8037005a001400c831b007e0a6c1f8866900860bc468288511945010e0028019179621445bc403f809a006418d84171d862c14581803f1d26030c7788bcc807f00640b381ab179a1c84683403b805e00b401b8043000a0c6c01d803f1c861e1470f86851de22e7a01fc00500320b9418d83c70f0a011402c82f1007e0914334894b02fe08e414a8297033a09c410c81d904ca3d2c0ca874d03ee1be42f34045804e352c6a1868516e500ee18d87c31de200ea021c037000a009c021829b07e219a418d8ef1103a2d6a017c02d006e001400c831b005e0114717806b199a0bc45cd805f1c2e19f430d812280bf001402681aa808b00bc002803715a6006418d82b100d62f341788d06805f00b401b8005008a01ac017805f103a334a02fc31b103a00fe665855d1de22d7a017c04d007e06ac0174043800a010c01b4045800a00dc5698043903a050a01fc573007e186c00c898708b61f8429484a1096e12e437f85bd0c8100fe18d861b095100ee7258ba30aba3892017c06b005e258c66985df19ad00de019800500321f5c002881d013500ce3c9820f000a013447d816d0c7d00b600280bf000a00b4279804d0062083c2c6816d125e288410340318b56188400c88ff126213cc02688fb043e00fc25a86c7051603a423c8167059d00b600280bf000a00c40168dc300661b64705403383120c6c778402d8062001418d802d041e14942c6879309aa0cfc132819d006e252c11c82471c6e343c1788032806f00646fa8de11bee37c439d88ed0fc611ec1a78351197604b46e9402d8db200c40028019006e389c71d8e39005a38d201bc00506363bc40188005003200ac01b83f116f62f445e1835717a900de1148eb880673b741f88bd2806300140468005017e00141b285ad09e202da016c3571a8d00ae06d8de0803b02bc01d401b85622ec2002c005003a0f6c05c4005803a03f40028333000a00ac00e801b0b1a1d74132802d0eaa) (ReplayFast.packedGroup 6 0x6c00f806b17dd00de00d8007003e31bc01b8ad3186100de6328c6f006e318c268806b17de02ec02981bb1f260c14629856d18d23dd45a681e5180e29bc19c8c6c806f0c6402b80df0e562fba00fc01b003e00dc037805d15a6010a037c31b00de01f6029803c80df01bc44a831b05ae02fc0298f25060a01f40418ec50d222f1a041c31b1e4a01f41e5806b0a4e2d9203ec06b19d501be0358cfa806f0174569803700dd01ee177856d03c900de00d83fd0ac2006c00f803700ba1b8c00d811c80f30914067866902820a4c256841e80e30a341364035879a231417081b50422089c39b81ae803f001c00d801f15a600d200fc01b003e0872037c01b0439007e00f801b01be015c2dd831900de00f4303858500f501be67e808f1f25017600d8007006900f605e8f92806b008c6c1401f80360d5400f403180ae0c1200fc21d00ae16ec18c86eb0046359c0668f931945006e00d8031000e007c01a8c51188a00643cf8c46806b006462380350762025c62085c317d6110400c8477188d00d61588b48806305c400f801b006202e400c8261046200f473c804b006900f61308231007a03342d4403d80960ec41308e57006b20840e985ad076a1bc42e940318036007c0dc8508803f007c00d8007185a02e46288289188200646238261006a312a00fc171003600c405c801f0032183200fc01f076216a4066805d1c0d007e00f8ac504c20f4c01ac429019a013c4af8ce701062b6c672401f84c208c400f8e071cae05cc0ba8429040a07fc1e783d91cb622fc0ab810103ce0eac36685d4803f007c01e4031800e069c00dc03115a6006c01880070069019e5fe80e716b100d618b806b17fa039c22a401b812200c4003803502e2006c569801902be098477288810856348a00dcad304c208c400d8eac806b049400c803502be16a4033833517b5019e440801902be16a41588b6f00770154391403595a60c5c01d801f066a01ac124401f917e0ec4282885904260eb400f803480770c5c035882103aa09241d8803c8063001c01d809100320984018815f00ce30e463f8881009e2fda033c03102e200640af82610462019c61f80cb186e30d44f88881112a221c5f48c3b08ee090412185c3168e16b4041857b187a1b4c13a817b03a6075c2e985d1073a1acc191869f0d3a0d4c14b84cf14f1019e00c8067190a10a464180830391019e0ba83c102e607dc00c815f00ce013c4408bf513c201ba033c8810032057c0278bfc806309840188c390512316a018c031185e01c4630403180ce00c2038c42918be020c1b7403b812205c400c807113a600ec03887c50032057c011842b11023272038c05d023101be44384770482090c21e843b0bce17a437c860080c3057c2e1405d8d4215ec086403b8122019c003803184c208c400dc3170b5a15f41d780e100ba0adc2874007800e006c6e080311b7e00640e38dc48063006c0038031037201c46e0401b8036001c506401b8e1a041c003801b0032183a00dc01b04c202e200dc00700363134622803b15b6310200dc0b90062001c04c803b0462018406685a915b6006a030ce57066a20845d281d300960ed43788f3c807716ac28280670afa0c341d780e10002044c311803a806718640934007800e00cc4f94041836a18a44624007808200cc0188061000e0254632831b00de01fc05e815d00f901be04a8c6518c613cc49887e10872314c347800b85ae2d32003c03300c231ac0378007017e3192003c07f0016001c20b808b180e068c5f78443123a0574636406f80660184635803100f2319418d876500de2d3203cc031006606e408b406180c200cc03c82d707f9028636e82f7014101e6018803300f1028605081ad064203e2050c5ab030101e60dc811e80e70a8c07c4061806617e41588030808300cc0208c1d112a011463540418066010403980791bc603340308dd080f301fc05e87c9005101ce18c85b7008201fc7b28041006601cc03c807f0efe1d544434079819a07ba039c04100c3000c003810e808300cc4f38041008b0c6438540418066015418c8f93021100ce0188033012200640af807f062e01e43b8804118363174123806b0ebe08da020c01900f2057c0fd801900fe1dc403c815f112a008c6b84033812200cc01880410e1a00646108c81008a076c00b804980d62fca022c019184213e40904041806600c40dc804100e20b42020c03300621c3402081db002e226c4434041912a0ac45aa4033806200cc0488019008218c40208261003216a40228bd703aa01243868ee0809304a4008834c808b010438685a9112a006419a8bd880830104130807314e501063868041112a09847548881008a347a020c1fd038616a41308293025213d40828055027a04fc0088303059e22fc1394033803200c40dc8040806300c450680330062006403080491c0e03347064097988e03346204049809202e2030c151006700c45068031159202e40ba83cf00ae16e42d48032806300c403089f30006001c00c880902a2021a030c03100c2098c0018007003220240388c2f000e006400188090f8901e603f8003000e16dc28282fb07b21c942fa81bc80c300c403c879b00c2022c030860303de033406a408f8046267a045cc65019a314a03cc079006101f66368bef10c6301a03cc0610b72001c03e86eb00f1)))) (q (q (ReplayFast.packedGroup 6 0x400c800d000635f46bb801d010a126a001c001001a006c004892b000500260098d8900960092000c001004200646a2801b004200346a380191a8a004c02589828003003400c802d1aee0024009804b0352003c60381250afe360c01c800100d900260068019005a35dc20b8009000e003c0468b7907e2360a016c00311f6004c00d400d801a08842bf800d8036006420b800d008e0104003400d8afe00343268221002d003620b800d008e00640168c070083010400f8b788083006401082b11a89003600c802d180e360400c831b009e2de430f804d001a014c6b3402d81120102010c02d0042078c03640218afe00b2006c31500420032002c0051ee100d6002803480af00141784055800a1e62029c0050cf9013e002888a809700140c9401f800a007a006c0050019003e007800503b501260448014800b02fc002404780360022022c605003500161528004808708fc01c40418442001a01fc0050636057400b403d8f86001a01dc0bf068d007e778831b0ad2088400240038c0a001a000c001003e18b400180e5017a100201cc1a9031d007600e800680071314316800304f500de3028004806b3bc45f740038ab2046a000c001000609f2019c48d026100960128c0e80630004049402f86360a72014c0db005100b636c8006803f01d4003401b805e001a00bc02d000d00560bb8006800b001400340118c3e006418d857d0292016c01440099a6a00646984007802e00243f8800680171f242fb85c1115d00260038017114e001c00b8011003600c40058015003e0b5c05f841700d60d0401984d5001200d45a38685186d00ce0058011000e005c00d8031002a007c16b834100d6105c019803580c62b4c5ac4033987215745a3401f98c230bc16b801e801700c40088017002a001c01982d70ac2014c005806b17e22d042ae8bf6806701ac5f68053001500c600b8011006600c401a4033802e0044019803585ae01ac205803b124e0ac45a040338022015c00580fe803f0fc45a5401b8022006c00f84f3085a034c1838040803f00f4008801b0f92188418d8017000e007c01987d1016a0274498843905621a3c61940338f9201fc2d8833d0802150425a824d076e128200fc01100361f24018803e8037001c00a80170022238449884390bc60b5c1ff854d190e31cc2ae8b528023005c01c803d002e001c00885610036007c6428ad31869007e2b0806b003e233444382b1047e2b4c1a188c316b1007e5f48ad317f9006e0038015002e00f4008801b112216c400f88c5105e00d436e8269006616cc4464035918a0994417806b019a16c401a803700861864443823d056208fc14983fb029e2d5a021c0cd001100de2b08c3d015214fc44a8439099630ec129816e806b2fec0c880a9015a2fe200fc0cd0b62158419e801f0496010401a86dd0c3a1aac36080a0806b00dc44382b1047e0fec01a4041855201ca01acb53169e00d45ab4037986630dc61e803586fe14fa00fc06b17d2225404a8bf8803700ec0358895008a2fe2008c03d002e0054003801f0082004463f8c8518e20f1c2938b51003630d414d83830cd207041ce818517e5006e63f83c70a4e2d44007804702d6006c1e6806b03ee2fcc27f80e700f6320a00dcc7d02f20e7401b81e9010100460088043006a013c14c804b110e0ac411f801b030610e42a685f1181900461ad8055036a2314035804900a61cac2b6801104ca1f3c443823d047e0a4c0e783fb00e218b202ac053019a0cf403580490e5615b412581cd03a605ec0ce81990f9e09b2024cbfd17e217745fb40418076012401d80cd0b52010402a8bfd17d20fc45a04055819a01542208078808300ec2dd805f11c5007e00b80071122001c00b803d0082007c0218035000e005c01e8041003e013c02e806b110e0ac4025823f00360fec14980d300ca08f202ec03d000e005c02081150085013e61c84191865012e5f8841917ed010e44a8c8f083231da00fc03d019a001c00b85b90316007c12782ef088a189c019401f834a074c00f4041867a0c6402a803b0b6e04140b484f50e260fcc29c804100fe033479c8bf31816218c6414041807601542d48788807b001c00a801711c1002646281b50f420a140d0882f079a010401e8663001212943ba83a10a56081a01ec757036a2314020865f0f4100ee18c86be802b005c00a8039914e001a00ac017002a001c05f83470075007e013846102fd005600380171122001c01c8017003e15f42b085db00d2005418a802700d622544438c010f0e2b4c2c48235099a00f44188779191a283c0338c9912ce120432e819f038900f64468006803f001c01c8017002a009c01e857d0b121344013831507060e74089834f0572304c0ae806b112a007c2368c96807b0f1c607403b912a223201cc017000e0d54411403783d216bc15985d2803f2ff43628bfa8037009c5a14017804a001a005c31b0079001e00589f30172002c00382611b9200ec04d40078032002c003801b017216a413083b1006e005c0af809f1bb2007c092835c802f0ec402580190e3e306c04d8017101100de00c8261076200e40308dde8037006c01d80b8803f0064027807f02be0dd4043401b8016001c04d80b904c2381408c8ad31b71002e00d8a0d0036001c00f8c6f006e010c61883f10015010e01b831b00fa) (ReplayFast.packedGroup 3 0x418d80231862004c002400d95a6002400c86051bd9002600482b10012006c14d8293001e091400a800d0092006418d801d000a00c4012845f16c9009600c831b00ae00d200ec01906362f3402b8d0680371e1c004400f8476003c004801500320a6c158801f1799003e339800d0012005400c831b001e075411d83f10f160a4c13287811d9a00c4002400f80320054007801f1791003e2f98780801b05dc01e4009804200640048e170076058a004c021003200240068177002e187c5cd80531c4d003600f801480130064010801500a20c6c39580768007009c000c00d0002000c00c8d7d1aee00242bf801c8013)) (q (ReplayFast.packedGroup 2 0x6418d800f1e72014c75b8043116d003e2d58004801b002400580050f92088400c80171ba2016c014400b80120064005857f002e00446e8400b8012006400585870945002e002800d0afe001c00b84d5041e00bc1198033001500360028621001200642bf8007011a014c01540058032003401080091b62) (q (ReplayFast.packedGroup 1 0xc6c001805900a9000e01080450032181405180018006181400080090032001c00f8b8c80030014005803f0002178c0024001801a001400586210002) (ReplayFast.packedGroup 0 0x37008a00643028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32507 : (runProg 6 (evenMask 217) (s32507,get4 s32507 0) p32507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h77 h83 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32507 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5055,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z1180 83),Z6140,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2050 48),(R Z7056 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z7561,Z2846,Z2846⟩⟩,⟨⟨Z296,Z5507,Z296,Z296⟩,⟨(R u96 Z1444 96),Z6366,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z7155,Z2203,Z2203⟩,⟨Z3080,(R Z7721 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u3 Z520 3),Z5692,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1649 96),Z6596,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z7261,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z920,Z5837,Z920,Z920⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6929 u75 75),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2556 113),(R Z7368 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5309,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1229 96),Z6188,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7088,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2936 113),Z7649,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z347 u67 67),Z5561,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1501,Z6454,Z1501,Z1501⟩,⟨(R Z2240 u75 75),(R Z7178 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7753,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u77 Z650 77),Z5729,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6640,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),Z7288,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3436⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5865,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1929,Z6979,Z1929,Z1929⟩,⟨(R Z2676 u115 115),(R Z7387 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5370,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1309,Z6228,Z1309,Z1309⟩,⟨Z2145,(R Z7118 u89 89),Z2145,Z2145⟩,⟨Z2993,Z7670,Z2993,Z2993⟩⟩,⟨⟨Z459,Z5585,Z459,Z459⟩,⟨(R u96 Z1548 96),(R Z6494 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z7211,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3189 118),Z7784,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z671,Z5767,Z671,Z671⟩,⟨(R u3 Z1772 3),Z6884,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2462 48),(R (R Z7332 u75 75) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3531⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6056,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,Z7000,Z1977,Z1977⟩,⟨(R u118 Z2771 118),(R Z7513 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z4742⟩⟩,⟨⟨⟨Z267,Z5411,Z267,Z267⟩,⟨(R Z1358 u89 89),(R Z6268 u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2176,Z7136,Z2176,Z2176⟩,⟨Z3031,(R Z7698 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z498,Z5644,Z498,Z498⟩,⟨(R u96 Z1603 96),Z6544,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2330 77),(R Z7241 u89 89),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3250,Z7827,Z3250,Z3250⟩⟩,⟨⟨(R u77 Z764 77),Z5801,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1847,(R Z6906 u89 89),Z1847,Z1847⟩,⟨(R u112 Z2485 112),(R (R Z7350 u75 75) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩,⟨⟨Z1127,Z6101,Z1127,Z1127⟩,⟨Z2019,Z7034,Z2019,Z2019⟩,⟨Z2797,Z7531,Z2797,Z2797⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z1187 83),Z6156,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u112 Z2065 112),(R Z7060 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2865,(R Z7634 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z300,Z5520,Z300,Z300⟩,⟨(R u96 Z1451 96),Z6372,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z7160,Z2209,Z2209⟩,⟨Z3099,Z7734,Z3099,Z3099⟩⟩,⟨⟨Z531,Z5704,Z531,Z531⟩,⟨(R u96 Z1653 96),Z6602,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z7265,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩,⟨⟨(R Z930 u81 81),Z5848,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1899,(R Z6948 u89 89),Z1899,Z1899⟩,⟨Z2645,(R Z7373 u75 75),Z2645,Z2645⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u19 19),Z5332,(R (R (R u3 Z113 3) u4 4) u19 19),(R (R (R u3 Z113 3) u4 4) u19 19)⟩,⟨(R u96 Z1238 96),Z6198,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2116,Z7093,Z2116,Z2116⟩,⟨Z2959,Z7653,Z2959,Z2959⟩⟩,⟨⟨Z353,Z5565,Z353,Z353⟩,⟨(R u77 Z1508 77),Z6460,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2248 48),(R Z7182 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,Z7763,Z3152,Z3152⟩⟩,⟨⟨(R u77 Z654 77),Z5744,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1749,Z6650,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z7292,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z5869,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1951,(R Z6984 u89 89),Z1951,Z1951⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7395 u75 75),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5376,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R Z6240 u75 75),Z1317,Z1317⟩,⟨Z2156,(R Z7122 u89 89),Z2156,Z2156⟩,⟨Z2997,Z7683,Z2997,Z2997⟩⟩,⟨⟨Z478,Z5613,Z478,Z478⟩,⟨(R u96 Z1558 96),(R Z6504 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,(R Z7227 u89 89),Z2292,Z2292⟩,⟨(R u118 Z3193 118),Z7793,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z697,Z5776,Z697,Z697⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6890 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R Z7336 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3589⟩,⟨⟨Z1077,Z6066,Z1077,Z1077⟩,⟨Z1990,Z7006,Z1990,Z1990⟩,⟨(R u118 Z2778 118),(R Z7518 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z4769⟩⟩,⟨⟨⟨Z277,Z5416,Z277,Z277⟩,⟨(R u83 Z1395 83),(R Z6282 u75 75),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2180,Z7141,Z2180,Z2180⟩,⟨Z3044,(R Z7703 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z503,Z5649,Z503,Z503⟩,⟨(R u96 Z1607 96),Z6560,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z7247 u89 89),Z2335,Z2335⟩,⟨Z3255,Z7850,Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5823,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,Z6910,Z1852,Z1852⟩,⟨(R u113 Z2509 113),(R Z7354 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩,⟨⟨(R u118 Z1131 118),Z6114,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2023,Z7041,Z2023,Z2023⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7536,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5171,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1198,Z6166,Z1198,Z1198⟩,⟨(R u112 Z2073 112),(R Z7065 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2870 118),(R Z7640 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z329,Z5541,Z329,Z329⟩,⟨(R u96 Z1458 96),Z6388,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z7168,Z2226,Z2226⟩,⟨Z3104,Z7739,Z3104,Z3104⟩⟩,⟨⟨(R Z590 u4 4),Z5713,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1657 96),Z6608,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z7270,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3392⟩,⟨⟨(R Z934 u81 81),Z5852,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1906,Z6953,Z1906,Z1906⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7377 u75 75),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5338,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u96 Z1245 96),Z6206,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z7109,Z2131,Z2131⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7659,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z380 68),Z5576,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1523 32),Z6466,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z7187 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3157,Z7770,Z3157,Z3157⟩⟩,⟨⟨(R u77 Z663 77),Z5749,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1756,Z6668,Z1756,Z1756⟩,⟨(R u112 Z2432 112),(R Z7311 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5930,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1957,(R Z6989 u89 89),Z1957,Z1957⟩,⟨(R u113 Z2718 113),Z7503,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5393,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R (R Z6250 u75 75) u89 89),Z1333,Z1333⟩,⟨Z2164,(R Z7127 u89 89),Z2164,Z2164⟩,⟨Z3006,(R Z7689 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z486,Z5626,Z486,Z486⟩,⟨(R u32 Z1573 32),(R Z6520 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z7231,Z2312,Z2312⟩,⟨Z3211,Z7800,Z3211,Z3211⟩⟩,⟨⟨(R u77 Z706 77),Z5781,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1821,Z6894,Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R Z7341 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨(R Z1094 u81 81),Z6076,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2007,Z7012,Z2007,Z2007⟩,⟨(R u118 Z2782 118),Z7522,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z4831⟩⟩,⟨⟨⟨Z287,Z5430,Z287,Z287⟩,⟨(R u32 Z1418 32),(R Z6290 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2184,Z7145,Z2184,Z2184⟩,⟨(R Z3050 u115 115),(R Z7709 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z507,Z5658,Z507,Z507⟩,⟨(R u32 Z1636 32),Z6569,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2339 77),Z7251,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3264⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5827,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1857 68),(R Z6918 u75 75),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7359 u75 75),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3759⟩,⟨⟨(R u118 Z1140 118),Z6123,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2027,Z7045,Z2027,Z2027⟩,⟨Z2829,Z7540,Z2829,Z2829⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5192,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1212 32),Z6178,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,(R Z7084 u89 89),Z2084,Z2084⟩,⟨(R u113 Z2924 113),Z7644,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z336,Z5550,Z336,Z336⟩,⟨Z1481,Z6400,Z1481,Z1481⟩,⟨Z2236,Z7172,Z2236,Z2236⟩,⟨Z3115,Z7746,Z3115,Z3115⟩⟩,⟨⟨(R u68 Z611 68),Z5724,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),Z7276,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3397⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5861,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1922,(R Z6971 u89 89),Z1922,Z1922⟩,⟨Z2672,(R Z7382 u75 75),Z2672,Z2672⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5363,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6220,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,Z7114,Z2136,Z2136⟩,⟨Z2978,Z7665,Z2978,Z2978⟩⟩,⟨⟨Z403,Z5581,Z403,Z403⟩,⟨(R u32 Z1534 32),Z6481,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z7206,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3180 u54 54),Z7775,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u77 Z667 77),Z5760,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨Z1762,Z6700,Z1762,Z1762⟩,⟨(R u112 Z2436 112),(R Z7316 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3512⟩,⟨⟨Z1042,Z6034,Z1042,Z1042⟩,⟨(R u118 Z1966 118),Z6993,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2725 113),Z7508,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4728⟩⟩,⟨⟨⟨Z247,Z5404,Z247,Z247⟩,⟨(R Z1354 u89 89),(R Z6260 u75 75),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2169,Z7131,Z2169,Z2169⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7694 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z492,Z5633,Z492,Z492⟩,⟨(R u96 Z1599 96),Z6534,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z7237,Z2326,Z2326⟩,⟨Z3235,Z7813,Z3235,Z3235⟩⟩,⟨⟨Z742,Z5786,Z742,Z742⟩,⟨(R Z1843 u4 4),Z6900,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2481 112),(R (R Z7345 u75 75) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3653⟩,⟨⟨(R Z1119 u54 54),Z6092,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2014,Z7019,Z2014,Z2014⟩,⟨(R u118 Z2786 118),Z7527,(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z4882⟩⟩,⟨⟨⟨Z292,Z5484,Z292,Z292⟩,⟨(R u32 Z1426 32),(R Z6360 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2188,Z7150,Z2188,Z2188⟩,⟨Z3074,(R Z7714 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z511,Z5679,Z511,Z511⟩,⟨(R u96 Z1645 96),Z6576,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z7256,Z2348,Z2348⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5832,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u68 Z1864 68),(R Z6923 u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2552 113),(R Z7363 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩,⟨⟨Z1152,Z6132,Z1152,Z1152⟩,⟨(R u48 Z2038 48),Z7050,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2836 u115 115),Z7548,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1181 83),Z6142,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2058 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2847,Z7562,Z2847,Z2847⟩⟩,⟨⟨Z297,Z5508,Z297,Z297⟩,⟨(R u96 Z1445 96),Z6367,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z7156,Z2204,Z2204⟩,⟨Z3086,(R Z7727 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u3 Z521 3),Z5697,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1650 96),Z6597,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z7262,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3331⟩,⟨⟨Z921,Z5842,Z921,Z921⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6930 u75 75),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2557 113),(R Z7369 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5311,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1232 96),(R Z6192 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7089,Z2110,Z2110⟩,⟨(R Z2942 u89 89),Z7650,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z348 u67 67),Z5562,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u77 Z1502 77),Z6456,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2241 u75 75),(R Z7179 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3138,Z7756,Z3138,Z3138⟩⟩,⟨⟨(R u77 Z651 77),Z5730,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6642,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),Z7289,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3437⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5866,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1931,Z6981,Z1931,Z1931⟩,⟨(R Z2677 u115 115),(R Z7392 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5371,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1312,Z6230,Z1312,Z1312⟩,⟨Z2146,(R Z7119 u89 89),Z2146,Z2146⟩,⟨Z2994,Z7674,Z2994,Z2994⟩⟩,⟨⟨Z471,Z5591,Z471,Z471⟩,⟨(R u96 Z1549 96),(R Z6496 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z7212,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,Z7786,Z3190,Z3190⟩⟩,⟨⟨Z690,Z5771,Z690,Z690⟩,⟨(R u3 Z1774 3),(R Z6885 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2465 48),(R Z7333 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3563⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6058 u89 89),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1978,Z7001,Z1978,Z1978⟩,⟨(R u118 Z2772 118),(R Z7514 u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z4744⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5413,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1359,(R Z6272 u75 75),Z1359,Z1359⟩,⟨Z2177,Z7137,Z2177,Z2177⟩,⟨Z3032,(R Z7699 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z499,Z5645,Z499,Z499⟩,⟨(R u96 Z1604 96),Z6548,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2331 77),(R Z7244 u89 89),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3251,Z7828,Z3251,Z3251⟩⟩,⟨⟨(R u77 Z765 77),Z5813,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u68 Z1848 68),Z6907,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2487 112),(R (R Z7351 u75 75) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3672⟩,⟨⟨(R u118 Z1128 118),Z6102,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2020,Z7036,Z2020,Z2020⟩,⟨Z2807,Z7532,Z2807,Z2807⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5137,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1191 83),Z6160,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2067 112),(R Z7061 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2866 u54 54),(R Z7635 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u3 Z306 3),Z5531,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1452 96),Z6374,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z7161,Z2217,Z2217⟩,⟨Z3100,Z7735,Z3100,Z3100⟩⟩,⟨⟨(R u3 Z532 3),Z5706,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1654 96),Z6604,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z7266,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩,⟨⟨(R Z931 u81 81),Z5849,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1900,Z6949,Z1900,Z1900⟩,⟨Z2646,(R Z7374 u75 75),Z2646,Z2646⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5335,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u96 Z1241 96),Z6200,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2121,Z7094,Z2121,Z2121⟩,⟨Z2962,Z7656,Z2962,Z2962⟩⟩,⟨⟨Z377,Z5569,Z377,Z377⟩,⟨(R u77 Z1512 77),Z6462,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2253 48),(R Z7184 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3153,Z7764,Z3153,Z3153⟩⟩,⟨⟨(R u77 Z657 77),Z5745,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1750,Z6652,Z1750,Z1750⟩,⟨(R u112 Z2429 112),(R Z7308 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩,⟨⟨(R u83 Z1019 83),Z5870,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1953 118),(R Z6985 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7396 u75 75),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5381,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1325,(R Z6245 u75 75),Z1325,Z1325⟩,⟨Z2158,(R Z7124 u89 89),Z2158,Z2158⟩,⟨Z2998,Z7684,Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5614,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1559 96),(R Z6506 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z7228,Z2295,Z2295⟩,⟨(R u118 Z3202 118),Z7794,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u77 Z702 77),Z5777,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6891,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),(R Z7337 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩,⟨⟨Z1082,Z6068,Z1082,Z1082⟩,⟨Z1993,Z7007,Z1993,Z1993⟩,⟨(R u118 Z2779 118),(R Z7519 u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4775⟩⟩,⟨⟨⟨Z281,Z5417,Z281,Z281⟩,⟨(R u83 Z1404 83),(R Z6284 u75 75),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2181,Z7142,Z2181,Z2181⟩,⟨(R Z3046 u115 115),(R Z7704 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z504,Z5651,Z504,Z504⟩,⟨(R u96 Z1608 96),Z6564,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2336 77),Z7248,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3260⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5824,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1853 68),Z6913,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2515 113),(R Z7355 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩,⟨⟨(R u118 Z1134 118),Z6116,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2024,(R Z7042 u89 89),Z2024,Z2024⟩,⟨Z2821,Z7537,Z2821,Z2821⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5182,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1201,Z6168,Z1201,Z1201⟩,⟨(R u112 Z2074 112),(R Z7066 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 Z2878 118),(R Z7641 u89 89),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z330,Z5543,Z330,Z330⟩,⟨Z1466,Z6392,Z1466,Z1466⟩,⟨Z2227,Z7169,Z2227,Z2227⟩,⟨Z3105,Z7740,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u4 4),Z5714,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1658 96),Z6616,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z7271,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩,⟨⟨(R u83 Z967 83),Z5855,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1918,Z6956,Z1918,Z1918⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7379 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5339,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1247 96),Z6208,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,Z7110,Z2133,Z2133⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7660,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z386 68),Z5578,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1531 32),Z6468,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z7203,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7772,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z664 77),Z5750,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1759,Z6672,Z1759,Z1759⟩,⟨(R u112 Z2433 112),(R Z7312 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3463⟩,⟨⟨(R u83 Z1024 83),Z5942,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u118 Z1958 118),(R Z6990 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2719 113),Z7504,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4620⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5394,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1349,(R (R Z6252 u75 75) u89 89),Z1349,Z1349⟩,⟨Z2166,Z7128,Z2166,Z2166⟩,⟨Z3009,(R Z7690 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z488,Z5628,Z488,Z488⟩,⟨(R u32 Z1575 32),(R Z6524 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),Z7234,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3222,Z7801,Z3222,Z3222⟩⟩,⟨⟨Z714,Z5782,Z714,Z714⟩,⟨Z1830,Z6895,Z1830,Z1830⟩,⟨(R u112 Z2478 112),(R Z7342 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩,⟨⟨Z1095,Z6080,Z1095,Z1095⟩,⟨Z2009,Z7013,Z2009,Z2009⟩,⟨(R u118 Z2783 118),Z7523,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z4848⟩⟩,⟨⟨⟨Z288,Z5436,Z288,Z288⟩,⟨(R u32 Z1419 32),(R Z6292 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2185,Z7146,Z2185,Z2185⟩,⟨(R Z3051 u115 115),(R Z7710 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z508,Z5661,Z508,Z508⟩,⟨(R u32 Z1642 32),Z6571,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2340 77),Z7253,(R u77 Z2340 77),(R u77 Z2340 77)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5828,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1859 68),(R Z6920 u75 75),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7360 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3760⟩,⟨⟨(R u118 Z1141 118),Z6124,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2028,Z7046,Z2028,Z2028⟩,⟨Z2833,Z7542,Z2833,Z2833⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5213,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1216 32),Z6180,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7085,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2927 113),Z7645,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z341,Z5555,Z341,Z341⟩,⟨Z1484,(R Z6450 u89 89),Z1484,Z1484⟩,⟨(R Z2237 u75 75),(R Z7174 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3121,Z7748,Z3121,Z3121⟩⟩,⟨⟨(R Z614 u75 75),Z5726,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),Z7277,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3399⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5862,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1923,Z6973,Z1923,Z1923⟩,⟨Z2673,(R Z7384 u75 75),Z2673,Z2673⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5365,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6222,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2138,Z7115,Z2138,Z2138⟩,⟨Z2982,Z7666,Z2982,Z2982⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5582,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u32 Z1535 32),Z6484,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z7207,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7779,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z668 77),Z5764,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨Z1763,Z6704,Z1763,Z1763⟩,⟨(R u112 Z2437 112),(R Z7317 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3514⟩,⟨⟨Z1044,(R Z6038 u75 75),Z1044,Z1044⟩,⟨(R u118 Z1969 118),Z6994,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2726 113),Z7509,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4732⟩⟩,⟨⟨⟨Z261,Z5405,Z261,Z261⟩,⟨(R Z1355 u89 89),(R Z6262 u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2170,Z7133,Z2170,Z2170⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7695 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z495,Z5635,Z495,Z495⟩,⟨(R u96 Z1600 96),Z6536,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,(R Z7238 u89 89),Z2327,Z2327⟩,⟨Z3236,Z7815,Z3236,Z3236⟩⟩,⟨⟨(R Z746 u13 13),Z5787,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R Z1844 u4 4),(R Z6901 u75 75),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2482 112),(R (R Z7346 u75 75) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3654⟩,⟨⟨(R Z1121 u54 54),Z6096,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2015,Z7021,Z2015,Z2015⟩,⟨Z2787,Z7528,Z2787,Z2787⟩,Z4896⟩⟩,⟨⟨⟨Z293,Z5487,Z293,Z293⟩,⟨(R u32 Z1431 32),Z6362,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z7151,Z2189,Z2189⟩,⟨Z3075,(R Z7715 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u3 Z517 3),Z5681,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1646 96),Z6580,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z7257,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5833,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1865,(R Z6924 u75 75),Z1865,Z1865⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7364 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3827⟩,⟨⟨Z1163,Z6134,Z1163,Z1163⟩,⟨(R u48 Z2041 48),Z7051,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),Z7549,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 Z1185 83),Z6144,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u112 Z2061 112),(R Z7058 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2862 u54 54),Z7563,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z298,Z5513,Z298,Z298⟩,⟨(R u96 Z1446 96),Z6368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z7157,Z2205,Z2205⟩,⟨Z3092,(R Z7729 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z522,Z5700,Z522,Z522⟩,⟨(R u96 Z1651 96),Z6599,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z7263,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3333⟩,⟨⟨Z926,Z5843,Z926,Z926⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6931 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2558 113),(R Z7370 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5312,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1235 96),Z6194,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,Z7091,Z2112,Z2112⟩,⟨Z2946,Z7651,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u67 67),Z5563,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u77 Z1506 77),Z6457,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2243 48),(R Z7180 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z7757,Z3141,Z3141⟩⟩,⟨⟨(R u77 Z652 77),Z5731,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6644,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z7290,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3439⟩,⟨⟨(R Z1015 u4 4),Z5867,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1942,(R Z6982 u89 89),Z1942,Z1942⟩,⟨(R Z2678 u115 115),(R Z7393 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5372,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z6232,Z1315,Z1315⟩,⟨Z2154,(R Z7120 u89 89),Z2154,Z2154⟩,⟨Z2995,Z7676,Z2995,Z2995⟩⟩,⟨⟨Z472,Z5597,Z472,Z472⟩,⟨(R u96 Z1556 96),(R Z6500 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z7213,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,Z7791,Z3191,Z3191⟩⟩,⟨⟨(R Z694 u13 13),Z5774,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6887,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R Z7334 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨Z1070,Z6062,Z1070,Z1070⟩,⟨Z1988,Z7002,Z1988,Z1988⟩,⟨(R u118 Z2776 118),(R Z7515 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4751⟩⟩,⟨⟨⟨Z275,Z5414,Z275,Z275⟩,⟨Z1360,(R Z6278 u75 75),Z1360,Z1360⟩,⟨Z2178,Z7138,Z2178,Z2178⟩,⟨Z3035,(R Z7701 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z501,Z5646,Z501,Z501⟩,⟨(R u96 Z1605 96),Z6556,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R Z7245 u89 89),Z2332,Z2332⟩,⟨Z3252,Z7829,Z3252,Z3252⟩⟩,⟨⟨(R Z775 u75 75),Z5815,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1850,Z6908,Z1850,Z1850⟩,⟨(R u113 Z2507 113),(R (R Z7352 u75 75) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩,⟨⟨Z1129,(R Z6106 u75 75),Z1129,Z1129⟩,⟨Z2021,(R Z7037 u75 75),Z2021,Z2021⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7533,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5139,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1192 83),Z6164,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2070 112),(R Z7062 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2867 118),(R Z7636 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z309,Z5534,Z309,Z309⟩,⟨(R u96 Z1456 96),Z6376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z7162,Z2218,Z2218⟩,⟨Z3101,Z7737,Z3101,Z3101⟩⟩,⟨⟨Z565,Z5707,Z565,Z565⟩,⟨(R u96 Z1655 96),Z6605,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z7268,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3341⟩,⟨⟨(R Z932 u81 81),Z5850,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1901,Z6950,Z1901,Z1901⟩,⟨Z2647,(R Z7375 u75 75),Z2647,Z2647⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z180 68),Z5336,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u96 Z1242 96),Z6202,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2125,(R Z7107 u89 89),Z2125,Z2125⟩,⟨Z2965,Z7657,Z2965,Z2965⟩⟩,⟨⟨(R Z378 u4 4),Z5570,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1514 u89 89),Z6464,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2254 48),(R Z7185 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3155,Z7765,Z3155,Z3155⟩⟩,⟨⟨(R u77 Z659 77),Z5747,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1752,Z6660,Z1752,Z1752⟩,⟨(R u112 Z2430 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5871,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1955,(R Z6986 u89 89),Z1955,Z1955⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7397 u75 75),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4444⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5389,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1327,(R Z6246 u75 75),Z1327,Z1327⟩,⟨Z2159,(R Z7125 u89 89),Z2159,Z2159⟩,⟨Z2999,Z7685,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5624,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1560 96),(R Z6508 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,Z7229,Z2306,Z2306⟩,⟨(R u118 Z3204 118),Z7795,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u77 Z703 77),Z5778,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6892,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R Z7339 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨(R Z1091 u81 81),Z6070,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1996,Z7008,Z1996,Z1996⟩,⟨(R u118 Z2780 118),(R Z7520 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4804⟩⟩,⟨⟨⟨Z282,Z5423,Z282,Z282⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6286 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2182,Z7143,Z2182,Z2182⟩,⟨(R Z3047 u115 115),(R Z7705 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z505,Z5652,Z505,Z505⟩,⟨(R u32 Z1632 32),Z6566,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u77 Z2337 77),Z7249,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5825,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1854 68),Z6914,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2516 113),(R Z7356 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩,⟨⟨(R u118 Z1137 118),Z6121,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2025,Z7043,Z2025,Z2025⟩,⟨Z2822,Z7538,Z2822,Z2822⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5189,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1209 32),(R Z6170 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z7067 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,(R Z7642 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z334,Z5547,Z334,Z334⟩,⟨Z1473,Z6396,Z1473,Z1473⟩,⟨Z2229,Z7170,Z2229,Z2229⟩,⟨Z3108,Z7741,Z3108,Z3108⟩⟩,⟨⟨(R u68 Z605 68),Z5715,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z7274,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5857,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1919,Z6957,Z1919,Z1919⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7380 u75 75),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5342,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1255,Z6210,Z1255,Z1255⟩,⟨Z2134,Z7111,Z2134,Z2134⟩,⟨Z2973,Z7663,Z2973,Z2973⟩⟩,⟨⟨(R u68 Z392 68),Z5579,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1532 32),Z6472,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R Z7204 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,Z7773,Z3165,Z3165⟩⟩,⟨⟨(R u77 Z665 77),Z5751,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨Z1760,Z6692,Z1760,Z1760⟩,⟨(R u112 Z2434 112),(R Z7313 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3467⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z6030,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨(R u118 Z1960 118),(R Z6991 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2720 113),Z7505,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4716⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5395,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1352,(R Z6254 u75 75),Z1352,Z1352⟩,⟨Z2167,Z7129,Z2167,Z2167⟩,⟨Z3018,(R Z7691 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z489,Z5629,Z489,Z489⟩,⟨(R u32 Z1576 32),(R Z6528 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u13 13),Z7235,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3225,Z7802,Z3225,Z3225⟩⟩,⟨⟨Z723,Z5784,Z723,Z723⟩,⟨Z1832,Z6898,Z1832,Z1832⟩,⟨(R u112 Z2479 112),(R (R Z7343 u75 75) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨Z1101,Z6088,Z1101,Z1101⟩,⟨Z2010,Z7014,Z2010,Z2010⟩,⟨(R u118 Z2784 118),Z7524,(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z4850⟩⟩,⟨⟨⟨Z289,Z5453,Z289,Z289⟩,⟨(R u32 Z1420 32),Z6353,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2186,Z7148,Z2186,Z2186⟩,⟨Z3052,(R Z7711 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z509,Z5662,Z509,Z509⟩,⟨(R u96 Z1643 96),Z6572,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u77 Z2341 77),Z7254,(R u77 Z2341 77),(R u77 Z2341 77)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5830,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1860 68),(R (R Z6921 u75 75) u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2550 113),(R Z7361 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨Z1142,(R Z6126 u89 89),Z1142,Z1142⟩,⟨Z2029,Z7047,Z2029,Z2029⟩,⟨(R Z2834 u115 115),Z7543,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5240,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1219 32),Z6185,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7086,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2930 113),Z7646,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z342,Z5558,Z342,Z342⟩,⟨(R Z1489 u13 13),(R Z6452 u89 89),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R Z2238 u75 75),(R Z7176 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7750,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u77 Z645 77),Z5727,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z7280,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3433⟩,⟨⟨Z989,Z5863,Z989,Z989⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,⟨Z2674,(R Z7385 u75 75),Z2674,Z2674⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5368,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6224,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2141,Z7116,Z2141,Z2141⟩,⟨Z2983,Z7667,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),Z5583,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1546 96),Z6488,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z7208,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3182 u54 54),Z7780,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z669 77),Z5765,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨Z1765,Z6708,Z1765,Z1765⟩,⟨(R u48 Z2457 48),(R Z7318 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3515⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z6040 u75 75),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1970 118),Z6995,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2768 118),Z7510,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z4733⟩⟩,⟨⟨⟨Z262,Z5407,Z262,Z262⟩,⟨(R Z1356 u89 89),(R Z6264 u75 75),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2171,Z7134,Z2171,Z2171⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7696 u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z496,Z5636,Z496,Z496⟩,⟨(R u96 Z1601 96),Z6540,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2328 77),(R Z7239 u89 89),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3248,Z7816,Z3248,Z3248⟩⟩,⟨⟨(R Z747 u13 13),Z5788,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1845,Z6903,Z1845,Z1845⟩,⟨(R u112 Z2483 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3656⟩,⟨⟨(R u118 Z1125 118),Z6098,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2016,Z7024,Z2016,Z2016⟩,⟨Z2795,Z7529,Z2795,Z2795⟩,Z4897⟩⟩,⟨⟨⟨Z294,Z5498,Z294,Z294⟩,⟨(R u32 Z1432 32),Z6364,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z7152,Z2193,Z2193⟩,⟨Z3077,(R Z7716 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z518,Z5684,Z518,Z518⟩,⟨(R u96 Z1647 96),Z6588,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z7258,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5834,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1871,(R Z6925 u75 75),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7366 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3828⟩,⟨⟨Z1164,Z6136,Z1164,Z1164⟩,⟨(R u48 Z2044 48),Z7052,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),Z7550,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1186 83),Z6148,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u112 Z2064 112),(R Z7059 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2864 u54 54),(R Z7633 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z299,Z5518,Z299,Z299⟩,⟨(R u96 Z1450 96),Z6370,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,Z7159,Z2208,Z2208⟩,⟨Z3094,Z7733,Z3094,Z3094⟩⟩,⟨⟨(R u3 Z529 3),Z5701,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1652 96),Z6600,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z7264,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩,⟨⟨Z927,Z5844,Z927,Z927⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6947,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2628,(R Z7371 u75 75),Z2628,Z2628⟩,Z3858⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5330,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1236 96),Z6196,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,Z7092,Z2113,Z2113⟩,⟨Z2958,Z7652,Z2958,Z2958⟩⟩,⟨⟨(R Z352 u67 67),Z5564,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1507,Z6458,Z1507,Z1507⟩,⟨(R u48 Z2247 48),(R Z7181 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7758,Z3147,Z3147⟩⟩,⟨⟨(R u77 Z653 77),Z5743,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6648,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z7291,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3451⟩,⟨⟨(R u83 Z1016 83),Z5868,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1950 u54 54),(R Z6983 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2679 u115 115),(R Z7394 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4044⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5374,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1316,(R Z6238 u75 75),Z1316,Z1316⟩,⟨Z2155,(R Z7121 u89 89),Z2155,Z2155⟩,⟨Z2996,Z7682,Z2996,Z2996⟩⟩,⟨⟨Z475,Z5601,Z475,Z475⟩,⟨(R u96 Z1557 96),(R Z6502 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z7214,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3192 118),Z7792,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z695 u13 13),Z5775,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1796,Z6889,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R Z7335 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩,⟨⟨Z1071,Z6064,Z1071,Z1071⟩,⟨Z1989,Z7005,Z1989,Z1989⟩,⟨(R u118 Z2777 118),(R Z7516 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z4761⟩⟩,⟨⟨⟨Z276,Z5415,Z276,Z276⟩,⟨Z1376,(R Z6280 u75 75),Z1376,Z1376⟩,⟨Z2179,Z7139,Z2179,Z2179⟩,⟨Z3041,(R Z7702 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z502,Z5647,Z502,Z502⟩,⟨(R u96 Z1606 96),Z6558,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,(R Z7246 u89 89),Z2333,Z2333⟩,⟨Z3253,Z7849,Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5816,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1851 68),Z6909,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2508 113),(R Z7353 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩,⟨⟨(R u118 Z1130 118),(R Z6108 u75 75),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2022,Z7039,Z2022,Z2022⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7535,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5164,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u83 Z1193 83),Z6165,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2071 112),(R Z7064 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2869 118),(R Z7637 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z310,Z5538,Z310,Z310⟩,⟨(R u96 Z1457 96),Z6380,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z7167,Z2223,Z2223⟩,⟨Z3103,Z7738,Z3103,Z3103⟩⟩,⟨⟨Z588,Z5712,Z588,Z588⟩,⟨(R u96 Z1656 96),Z6607,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z7269,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3343⟩,⟨⟨(R Z933 u81 81),Z5851,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1905,Z6952,Z1905,Z1905⟩,⟨Z2648,(R Z7376 u75 75),Z2648,Z2648⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z181 68),Z5337,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u96 Z1244 96),Z6204,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,Z7108,Z2130,Z2130⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7658,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z379 u4 4),Z5575,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1520 32),Z6465,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z7186 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3156,Z7768,Z3156,Z3156⟩⟩,⟨⟨(R u77 Z660 77),Z5748,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1753,Z6664,Z1753,Z1753⟩,⟨(R u112 Z2431 112),(R Z7310 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3458⟩,⟨⟨(R u83 Z1022 83),Z5872,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1956 118),(R Z6988 u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7502,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5391,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z6248 u75 75),Z1330,Z1330⟩,⟨Z2162,(R Z7126 u89 89),Z2162,Z2162⟩,⟨Z3005,(R Z7688 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5625,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1561 96),(R Z6512 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,Z7230,Z2307,Z2307⟩,⟨Z3207,Z7797,Z3207,Z3207⟩⟩,⟨⟨(R u77 Z704 77),Z5780,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1818,Z6893,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z7340 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R Z1093 u81 81),Z6074,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2004,Z7009,Z2004,Z2004⟩,⟨(R u118 Z2781 118),(R Z7521 u89 89),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z4818⟩⟩,⟨⟨⟨Z283,Z5427,Z283,Z283⟩,⟨(R u32 Z1414 32),(R Z6288 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,Z7144,Z2183,Z2183⟩,⟨(R Z3049 u115 115),(R Z7708 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z506,Z5653,Z506,Z506⟩,⟨(R u32 Z1634 32),Z6568,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2338,Z7250,Z2338,Z2338⟩,Z3262⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5826,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,Z6916,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z7358 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u118 Z1139 118),Z6122,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2026,Z7044,Z2026,Z2026⟩,⟨Z2823,Z7539,Z2823,Z2823⟩,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1210 32),(R Z6172 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z7083,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7643,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z335,Z5548,Z335,Z335⟩,⟨Z1479,Z6398,Z1479,Z1479⟩,⟨Z2232,Z7171,Z2232,Z2232⟩,⟨Z3109,Z7745,Z3109,Z3109⟩⟩,⟨⟨(R u68 Z606 68),Z5716,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6621,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z7275,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3395⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5859,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1920,Z6958,Z1920,Z1920⟩,⟨Z2668,(R Z7381 u75 75),Z2668,Z2668⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5362,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6212,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2135,Z7112,Z2135,Z2135⟩,⟨Z2976,Z7664,Z2976,Z2976⟩⟩,⟨⟨(R u68 Z398 68),Z5580,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1533 32),Z6480,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z7205,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3179 u54 54),Z7774,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u77 Z666 77),Z5752,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨Z1761,Z6696,Z1761,Z1761⟩,⟨(R u112 Z2435 112),(R Z7314 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩,⟨⟨(R u68 Z1031 68),Z6032,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u118 Z1962 118),Z6992,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2724 113),Z7506,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5396,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R Z6258 u75 75),Z1353,Z1353⟩,⟨Z2168,Z7130,Z2168,Z2168⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7693 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z491,Z5632,Z491,Z491⟩,⟨(R u32 Z1581 32),(R Z6532 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2320 u13 13),Z7236,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3226,Z7805,Z3226,Z3226⟩⟩,⟨⟨Z741,Z5785,Z741,Z741⟩,⟨Z1839,Z6899,Z1839,Z1839⟩,⟨(R u112 Z2480 112),(R (R Z7344 u75 75) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨Z1107,Z6090,Z1107,Z1107⟩,⟨Z2013,Z7018,Z2013,Z2013⟩,⟨(R u118 Z2785 118),Z7525,(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z4875⟩⟩,⟨⟨⟨Z290,Z5455,Z290,Z290⟩,⟨(R u32 Z1424 32),Z6356,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2187,Z7149,Z2187,Z2187⟩,⟨Z3054,(R Z7712 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z510,Z5671,Z510,Z510⟩,⟨(R u96 Z1644 96),Z6574,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z7255,Z2342,Z2342⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z883,Z5831,Z883,Z883⟩,⟨(R u68 Z1863 68),(R Z6922 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2551 113),(R Z7362 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨Z1148,Z6130,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z7049,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2835 u115 115),Z7544,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5249,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1221 32),Z6186,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7087,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),Z7648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z346,Z5560,Z346,Z346⟩,⟨(R u77 Z1500 77),Z6453,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2239 u75 75),(R (R Z7177 u75 75) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7751,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u77 Z648 77),Z5728,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1723,Z6632,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z7287,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3434⟩,⟨⟨Z1002,Z5864,Z1002,Z1002⟩,⟨Z1925,Z6978,Z1925,Z1925⟩,⟨(R Z2675 u115 115),(R Z7386 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5369,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1307,Z6226,Z1307,Z1307⟩,⟨Z2144,Z7117,Z2144,Z2144⟩,⟨Z2989,Z7669,Z2989,Z2989⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5584,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1547 96),Z6492,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z7209,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z7781,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u77 Z670 77),Z5766,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1770,Z6712,Z1770,Z1770⟩,⟨(R u48 Z2458 48),(R Z7319 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6054,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1972,Z6998,Z1972,Z1972⟩,⟨(R u118 Z2770 118),(R Z7512 u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4736⟩⟩,⟨⟨⟨Z263,Z5410,Z263,Z263⟩,⟨(R Z1357 u89 89),(R Z6266 u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2172,Z7135,Z2172,Z2172⟩,⟨Z3029,(R Z7697 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z497,Z5642,Z497,Z497⟩,⟨(R u96 Z1602 96),Z6542,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,(R Z7240 u89 89),Z2329,Z2329⟩,⟨Z3249,Z7817,Z3249,Z3249⟩⟩,⟨⟨(R Z748 u13 13),Z5795,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1846,Z6905,Z1846,Z1846⟩,⟨(R u112 Z2484 112),(R (R Z7349 u75 75) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3658⟩,⟨⟨Z1126,Z6100,Z1126,Z1126⟩,⟨Z2018,Z7032,Z2018,Z2018⟩,⟨Z2796,Z7530,Z2796,Z2796⟩,Z4900⟩⟩,⟨⟨⟨Z295,Z5505,Z295,Z295⟩,⟨(R u96 Z1440 96),Z6365,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,Z7154,Z2202,Z2202⟩,⟨Z3078,(R Z7719 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z519,Z5686,Z519,Z519⟩,⟨(R u96 Z1648 96),Z6592,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z7259,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5836,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1873,(R Z6928 u75 75),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7367 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3829⟩,⟨⟨(R u83 Z1175 83),Z6138,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u48 Z2047 48),(R Z7054 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7551,Z2840,Z2840⟩,Z5053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32507 ok32507)
