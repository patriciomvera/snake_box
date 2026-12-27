import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s28475 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 11879653521) (lf 9371864818334892130348) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 115458116829196) (lf 5436465225) (lf 5436465225)) (lf 1675405039931916340)) (node (node (lf 927837191354318991) (lf 5829873768000938803216) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 8855401025763917086774) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 8781343815899115896854) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658288700)) (node (node (lf 120409073885339) (lf 7822131141761518780444) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 1157507577001721868) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 7748380198661611896868) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 11745435815) (lf 9371846796239801221150) (lf 11745435815) (lf 11745435815)) (node (lf 127557309112518) (lf 11946434610) (lf 127557309112518) (lf 127557309112518)) (node (lf 131957033337000) (lf 134153975529546) (lf 131957033337000) (lf 131957033337000)) (lf 3342661))) (node (node (node (lf 145140367032344) (lf 3441023) (lf 145140367032344) (lf 145140367032344)) (node (lf 33538661834789) (lf 7600959373956556062766) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 7453160223793056235534) (lf 16174948497) (lf 16174948497)) (lf 1684415537923154006)) (node (node (lf 936845490254913676) (lf 8043681215233716191248) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 67624059232307) (lf 8855364999165921312826) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 127553416003606) (lf 1794139) (lf 1794139)) (lf 140204310388927)) (node (node (lf 17044242358287) (lf 8043591149838238384156) (lf 17044242358287) (lf 17044242358287)) (node (lf 466993) (lf 1157533965415399438) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 8781541981979301953572) (lf 17114587355) (lf 17114587355)) (lf 3490077)) (node (node (lf 128104984289445) (lf 9150368779262130241576) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519691929477130) (lf 17248927854) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 69826572574827) (lf 137455463252086) (lf 69826572574827) (lf 69826572574827)) (lf 3162451))) (node (node (node (lf 42334217805837) (lf 819741997224189982) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 6863008549512073887796) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 7748380186566983991310) (lf 14564368595) (lf 14564368595)) (lf 113643749955258445145505848)) (node (node (lf 1252047977422454807) (lf 9371702677753190219800) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126003273486450842) (lf 8855365006862502707272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139083) (lf 8560235088593331830806) (lf 138003542139083) (lf 138003542139083)) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 8043735265026314502172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 1157536164975558678) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 137450094542886) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 846773498580074636) (lf 8043681228427855724584) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1157555959406379078) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084812974) (lf 9076897071433748742214) (lf 139654084812974) (lf 139654084812974)) (lf 3440993))) (node (node (node (lf 43432789811215) (lf 1144014369366392867) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418967) (lf 9372062981116543303732) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 8560181040999756775438) (lf 119311441748119) (lf 119311441748119)) (lf 69827243499579)) (node (node (lf 972878685320454294) (lf 9371783742546483036184) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058221) (lf 9371927891819419615318) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 8781397861293667696666) (lf 6241869909) (lf 6241869909)) (lf 3178761)) (node (node (lf 10773132750418941878306) (lf 8855220868584682405918) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 13893181639) (lf 17248321572) (lf 13893181639) (lf 13893181639)) (node (lf 23757406242) (lf 115460666966066) (lf 23757406242) (lf 23757406242)) (lf 3440955)) (node (node (lf 8781505959783715618958) (lf 7895990184446622285868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 1126035157578367094) (lf 131405666967755) (lf 131405666967755)) (lf 2007251) (lf 3285391)))) (node (node (node (node (lf 1630351) (lf 3187075) (lf 1630351) (lf 1630351)) (node (lf 11289668611578937106466) (lf 9372062976718496792620) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965261) (lf 135249326424076) (lf 7583965261) (lf 7583965261)) (lf 16980549845)) (node (node (lf 3288473615) (lf 6346391609265000529936) (lf 3288473615) (lf 3288473615)) (node (lf 12416639145) (lf 9372062982216054931510) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 7305649325995941199894) (lf 8120901657) (lf 8120901657)) (lf 16980549821)) (node (node (lf 119859250954395) (lf 9150296715071022415900) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325179) (lf 10805673996) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 115459727441956) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 1384489) (lf 8043744273325080887326) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 13288611910) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 130855977467986) (lf 7449960523) (lf 7449960523)) (lf 3260743))) (node (node (node (lf 1812062219) (lf 711647908310794256) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950966136882) (lf 9371846805035894243374) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823237144659) (lf 9002686725987477143566) (lf 185823237144659) (lf 185823237144659)) (lf 17114800375)) (node (node (lf 14295670941) (lf 9372026932528314974224) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450011) (lf 8043744288718243676218) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909840411) (lf 137449020801046) (lf 52232909840411) (lf 52232909840411)) (lf 9445881518900173848766)) (node (node (lf 52231030431771) (lf 9371765730346996776988) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 1157555955648282638) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 9076743930354720194596) (lf 17114587343) (lf 17114587343)) (lf 3490079)) (node (node (lf 1044936279962468516) (lf 6863008542915004121128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13826097355) (lf 16509747233) (lf 13826097355) (lf 13826097355)) (node (lf 69826572574767) (lf 9076689894855773044786) (lf 69826572574767) (lf 69826572574767)) (lf 3293523))) (node (node (node (lf 95118293082253) (lf 1144001175226703902) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 7896044232040197341236) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482325) (lf 111060204470286) (lf 16443482325) (lf 16443482325)) (lf 9445854497302812360888)) (node (node (lf 100615985504407) (lf 7379508360984463310872) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 9150539933640156676168) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 9076870023447705403414) (lf 122610245066907) (lf 122610245066907)) (lf 3260675)) (node (node (lf 270365) (lf 9371927859933582409756) (lf 270365) (lf 270365)) (node (lf 178126521466952) (lf 1157560354231730198) (lf 178126521466952) (lf 178126521466952)) (node (lf 1826977) (lf 9002902911963730853926) (lf 1826977) (lf 1826977)) (lf 3195187)) (node (node (lf 61026049777679) (lf 7896125290236420390952) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769868) (lf 1157562556476244038) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 9224471026222716846154) (lf 1974385) (lf 1974385)) (lf 3539297))) (node (node (node (lf 43433863536651) (lf 927851479636181027) (lf 43433863536651) (lf 43433863536651)) (node (lf 9076653869361651925142) (lf 7896044233139708969014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8781559984283183562766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13946306040904549089338)) (node (node (lf 50029859676187) (lf 9371846792941266337816) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9298239996915272777818) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 108861986488346) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 99517413531813) (lf 8043600158137004769310) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1098968479837356068) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 135251876560946) (lf 62129453998121) (lf 62129453998121)) (lf 3375425)) (node (node (lf 3288703017) (lf 7527091331768779194412) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 7305586270103599759372) (lf 113813078204559) (lf 113813078204559)) (lf 2023603) (lf 3482023)))) (node (node (node (node (lf 108862792450190) (lf 3375485) (lf 108862792450190) (lf 108862792450190)) (node (lf 102816619602099) (lf 8043600166933097791534) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 8560181039900245147660) (lf 14027448525) (lf 14027448525)) (lf 139104933028021)) (node (node (lf 5436219409) (lf 8043492064049366286352) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 8855337977568157040698) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 9224110709665224228886) (lf 14564384921) (lf 14564384921)) (lf 69826975227999)) (node (node (lf 10478164998020239958042) (lf 8043537106642709839900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 1157559254048997388) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 135250937036836) (lf 6376054863) (lf 6376054863)) (lf 3473689)) (node (node (lf 57727649128487) (lf 9371927861033094037534) (lf 57727649128487) (lf 57727649128487)) (node (lf 50032947060747) (lf 13557047370) (lf 50032947060747) (lf 50032947060747)) (node (lf 16174915757) (lf 134155988795496) (lf 16174915757) (lf 16174915757)) (lf 3244363))) (node (node (node (lf 1155085) (lf 900799095143424016) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 9150539919346505515054) (lf 12148170917) (lf 12148170917)) (node (lf 14430150867) (lf 84671925010446) (lf 14430150867) (lf 14430150867)) (lf 136905775308983)) (node (node (lf 14228553884) (lf 6862891440528599253016) (lf 14228553884) (lf 14228553884)) (node (lf 138001394393243) (lf 9150566947541339553850) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 9076599807470062682134) (lf 67626072694811) (lf 67626072694811)) (lf 1056889)) (node (node (lf 86441664369572614550765582) (lf 8855274910680699322396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 1157509776696098838) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 97867675353126) (lf 778329) (lf 778329)) (lf 3309861)) (node (node (lf 1351112876781576204) (lf 7379535391378320605224) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436448843) (lf 16778272890) (lf 5436448843) (lf 5436448843)) (node (lf 61030076637231) (lf 9003056040948131495986) (lf 61030076637231) (lf 61030076637231)) (lf 3539287))) (node (node (node (lf 94568470151309) (lf 900815587817930787) (lf 94568470151309) (lf 94568470151309)) (node (lf 65425170161703) (lf 7896125296833490157620) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587159) (lf 134149948997646) (lf 48934106587159) (lf 48934106587159)) (lf 2056315)) (node (node (lf 118209782161559) (lf 9371756720948718764056) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 9298276015816687157320) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 9224480004834669281302) (lf 138003407855819) (lf 138003407855819)) (lf 3326211)) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 21743960140) (lf 17248239642) (lf 21743960140) (lf 21743960140)) (node (lf 1810593) (lf 9076707902657212792870) (lf 1810593) (lf 1810593)) (lf 3326259)) (node (node (lf 131403519221927) (lf 8043735271623384268840) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1157560358258262098) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 9224480053213180903534) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3260771))) (node (node (node (lf 9961593105863934074890) (lf 1117010363385823267) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1515577) (lf 7896107283534492270646) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 8560235084195285319694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105067032763)) (node (node (lf 50029859659787) (lf 6198817663272125448220) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341807) (lf 9372063014101892137072) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 130852219371546) (lf 6241755165) (lf 6241755165)) (lf 3293453)) (node (node (lf 12080971941) (lf 7600896314765679738910) (lf 12080971941) (lf 12080971941)) (node (lf 7047028807) (lf 11141390374) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551554600) (lf 127556637229126) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506497)) (node (node (lf 7583703081) (lf 8043618180232095678508) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 7453223273088327909388) (lf 131406606491847) (lf 131406606491847)) (lf 1126035163149123762) (lf 3277173)))) (node (node (node (node (lf 4899282969) (lf 3506557) (lf 4899282969) (lf 4899282969)) (node (lf 102266796671155) (lf 8043618181331607306286) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 6051207674188580175886) (lf 14027432137) (lf 14027432137)) (lf 69827109511255)) (node (node (lf 792721505079378060) (lf 7896026197850478526480) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16711622809) (lf 7896125300132025040954) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 97866601611286) (lf 16711885001) (lf 16711885001)) (lf 115457138711701987074490430)) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 516157) (lf 10805690382) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 7748434241857140441124) (lf 6375989279) (lf 6375989279)) (lf 3277083)) (node (node (lf 97318121824421) (lf 7895981175048344272936) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829174300683) (lf 14093918290) (lf 58829174300683) (lf 58829174300683)) (node (lf 16107798700) (lf 135255903092846) (lf 16107798700) (lf 16107798700)) (lf 3490125))) (node (node (node (lf 42334217674763) (lf 963853888912646168) (lf 42334217674763) (lf 42334217674763)) (node (lf 12685058213) (lf 9371909855430677545006) (lf 12685058213) (lf 12685058213)) (node (lf 5973385299) (lf 7453223274187839537166) (lf 5973385299) (lf 5973385299)) (lf 2039929)) (node (node (lf 47830836387863) (lf 6862900447727854010392) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844221082) (lf 9372026955618059157562) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961242) (lf 8781559988681230073878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105593)) (node (node (lf 105014032031887) (lf 8043681221830785957916) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515697) (lf 10805755926) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 127554489745446) (lf 729169) (lf 729169)) (lf 3260711)) (node (node (lf 103915460010125) (lf 9297996775047603634216) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493458444) (lf 1157560356110778418) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735727) (lf 7748542346939895201862) (lf 140203907735727) (lf 140203907735727)) (lf 3539291))) (node (node (node (lf 918828892453732493) (lf 1116991671687872547) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101717107957927) (lf 9150566944242804670516) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 8560090969007209201678) (lf 65426781003799) (lf 65426781003799)) (lf 68727732002875)) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9372062995410194464846) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 6567788572444494970906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 319523) (lf 7527046288075924013086) (lf 319523) (lf 319523)) (node (lf 179225630408775) (lf 1157559254988521498) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 9076743931454231822374) (lf 2105553) (lf 2105553)) (lf 3359031)) (node (node (lf 131404458745999) (lf 9371927866530652176424) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330831) (lf 1157562558757945448) (lf 61029271330831) (lf 61029271330831)) (lf 16175145169) (lf 3211625))) (node (node (node (lf 13892722831) (lf 1144046255204073507) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 9371864823832450269238) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 9224470993237368012814) (lf 5973401673) (lf 5973401673)) (lf 1144052860663316666)) (node (node (lf 10404369013426501156891) (lf 6862900449926877265948) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228309023) (lf 141302814277665) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 9076870025646728658970) (lf 16980353243) (lf 16980353243)) (lf 3408145)) (node (node (lf 1324083581899038754) (lf 9150422816960100646942) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 860233) (lf 1157559255793827878) (lf 860233) (lf 860233)) (node (lf 132506789159081) (lf 137452242026566) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)) (node (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 7748380185467472363532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528305913909) (lf 3277175))))) (node (node (node (node (node (lf 17314365450) (lf 3449251) (lf 17314365450) (lf 17314365450)) (node (lf 16174686353) (lf 8043735273822407524396) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 127552744914956) (lf 7583965263) (lf 7583965263)) (lf 1675407238955171892)) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 9076491721079005593622) (lf 5973385241) (lf 5973385241)) (lf 14020102025499227422780)) (node (node (lf 102265185861787) (lf 7895918118056491204636) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325111) (lf 1157509776025010188) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 97867541135396) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 12282306727) (lf 8043699237328807100446) (lf 12282306727) (lf 12282306727)) (node (lf 127557845983430) (lf 17248436274) (lf 127557845983430) (lf 127557845983430)) (node (lf 136355079848104) (lf 135253487173706) (lf 136355079848104) (lf 136355079848104)) (lf 3162439))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299827) (lf 7822320302841473335342) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 7748308128972945932302) (lf 1728595) (lf 1728595)) (lf 1684415537923153974)) (node (node (lf 12147990681) (lf 9371846788543219826704) (lf 12147990681) (lf 12147990681)) (node (lf 67624059232283) (lf 9371873833230728282170) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978123) (lf 130851950936086) (lf 67626206978123) (lf 67626206978123)) (lf 9445881521099734106334)) (node (node (lf 34636696870935) (lf 6863008536317934354460) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056825) (lf 909805195020738574) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 9076689887159191650340) (lf 14967070879) (lf 14967070879)) (lf 3522845)) (node (node (lf 128105521160357) (lf 7379508369780556333096) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519692063694858) (lf 16375513121) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856929871) (lf 7748524321546269409330) (lf 62129856929871) (lf 62129856929871)) (lf 3195219))) (node (node (node (lf 9887797112474236461066) (lf 927828389891694622) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772698647) (lf 7379517383576880857140) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804051) (lf 9002758783581515202574) (lf 14832804051) (lf 14832804051)) (lf 113643749955257345633878072)) (node (node (lf 1252047979033067543) (lf 7822194189957278826520) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004372998078618) (lf 9371873840927309676616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733373595) (lf 9076743922658138800150) (lf 121510733373595) (lf 121510733373595)) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 8855419025868775440412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 1157540563022135318) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 7453286337776762372134) (lf 1827033) (lf 1827033)) (lf 3522861)) (node (node (lf 1433647) (lf 9371846801737359360040) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1157559257941311558) (lf 13758980237) (lf 13758980237)) (node (lf 131957436039342) (lf 9224471024023693590598) (lf 131957436039342) (lf 131957436039342)) (lf 3473761))) (node (node (node (lf 43433863553039) (lf 900822184887795747) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322663) (lf 7379535399074901999670) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 9002902898769591320590) (lf 135804250415303) (lf 135804250415303)) (lf 67627146502203)) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9372026971011221946454) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 9076545766473557393434) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 1315075283132653602) (lf 8043591150937750011934) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14430052551) (lf 801730896981164065) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 127555295051826) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1157562559697469558) (lf 114912858300559) (lf 114912858300559)) (lf 2007219) (lf 3408241)))) (node (node (node (node (lf 1368215) (lf 3219847) (lf 1368215) (lf 1368215)) (node (lf 1378131176279400482) (lf 6863008546213539004462) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 137448349712396) (lf 5436448785) (lf 5436448785)) (lf 16980549813)) (node (node (lf 5435957263) (lf 6862900443329807499280) (lf 5435957263) (lf 5435957263)) (node (lf 12416639129) (lf 9372080996614564446262) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 7453223278585886048278) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345000124)) (node (node (lf 119859250970779) (lf 9297870667660967264284) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292335) (lf 17248124940) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 127554355527716) (lf 6376087631) (lf 6376087631)) (lf 3375385)) (node (node (lf 26940786663461) (lf 8855419026968287068190) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 17248600134) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266891) (lf 134154512400466) (lf 8255266891) (lf 8255266891)) (lf 3293511))) (node (node (node (lf 5033287691) (lf 756683904920084496) (lf 5033287691) (lf 5033287691)) (node (lf 11363716799950966136868) (lf 7822347324439237607470) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505580115) (lf 9076473702282449567758) (lf 185823505580115) (lf 185823505580115)) (lf 16712130743)) (node (node (lf 12080873624) (lf 9372062961325334003728) (lf 12080873624) (lf 12080873624)) (node (lf 67623924949019) (lf 9298122885732774887482) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 7305712376390724501526) (lf 67626341195803) (lf 67626341195803)) (lf 2105473)) (node (node (lf 34636696838159) (lf 7379535384781250838556) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 1157559254183215118) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 9224416962136467374116) (lf 14966972575) (lf 14966972575)) (lf 3178789)) (node (node (lf 1044936280432255142) (lf 7379517376979811090472) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14631403723) (lf 16510099574) (lf 14631403723) (lf 14631403723)) (node (lf 62129856700463) (lf 8781560004074392862770) (lf 62129856700463) (lf 62129856700463)) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 783718697226534947) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 8043618184630142189620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716114) (lf 115458251046926) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445854497302812229816)) (node (node (lf 118208171548823) (lf 7527082313574408159256) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 9371900862525073948744) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 9224443976037650251798) (lf 138003676356811) (lf 138003676356811)) (lf 3285391)) (node (node (lf 270361) (lf 9372026939125384740892) (lf 270361) (lf 270361)) (node (lf 178126521466952) (lf 10335035418) (lf 178126521466952) (lf 178126521466952)) (node (lf 1810649) (lf 7748542329347709157414) (lf 1810649) (lf 1810649)) (lf 3227955)) (node (node (lf 11142112670088899641358) (lf 8043699242826365239336) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 1044946175029739594) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 9076843034835289964626) (lf 62129856913457) (lf 62129856913457)) (lf 3162467))) (node (node (node (lf 43433863667727) (lf 1117002666804314147) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 8043618185729653817398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 9002920913168100835342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114833147)) (node (node (lf 50029725442059) (lf 9372026936926361485336) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091037) (lf 9372026973210245202010) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 111061009776666) (lf 8389369941) (lf 8389369941)) (lf 3358987)) (node (node (lf 98967590600869) (lf 8855256897381701435422) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436416071) (lf 1157559255659610148) (lf 5436416071) (lf 5436416071)) (node (lf 66527500509225) (lf 137450899849266) (lf 66527500509225) (lf 66527500509225)) (lf 3408193)) (node (node (lf 3288702993) (lf 7822239236948668891180) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 7748308127873434304524) (lf 131406606491851) (lf 131406606491851)) (lf 2056403) (lf 3506545)))) (node (node (node (node (lf 2751668241) (lf 3391869) (lf 2751668241) (lf 2751668241)) (node (lf 12282405043) (lf 9150404811357684154414) (lf 12282405043) (lf 12282405043)) (node (lf 14027448521) (lf 9002902897670079692812) (lf 14027448521) (lf 14027448521)) (lf 136905641074869)) (node (node (lf 82209907429036952849072140) (lf 7895981161854204739600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 9150485882748046737466) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 91269531746326) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634747998)) (node (node (lf 10478164998020239958028) (lf 6862963500321660567580) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 1157507577135939598) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 137449960325156) (lf 8523604055) (lf 8523604055)) (lf 3490073)) (node (node (lf 57728185999399) (lf 9372026940224896368670) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829040082955) (lf 17248632906) (lf 58829040082955) (lf 58829040082955)) (node (lf 16980222125) (lf 135255500439656) (lf 16980222125) (lf 16980222125)) (lf 3342667))) (node (node (node (lf 15944059559947) (lf 927820693310300176) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443154611) (lf 9298113871936450363438) (lf 16443154611) (lf 16443154611)) (node (lf 14698586323) (lf 90169483231246) (lf 14698586323) (lf 14698586323)) (lf 17114783959)) (node (node (lf 116560313417880) (lf 7895909108658213191704) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015911276699) (lf 9298140900131284402234) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072629275) (lf 9224173760060007530518) (lf 67626072629275) (lf 67626072629275)) (lf 1056881)) (node (node (lf 87421577519247) (lf 9150422815860589019164) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 747686058896179222) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 108862791794726) (lf 778321) (lf 778321)) (lf 3326245)) (node (node (lf 97318390243469) (lf 8043618178033072422952) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 17249026170) (lf 5167996941) (lf 5167996941)) (node (lf 69826438094895) (lf 9224416969833048768562) (lf 69826438094895) (lf 69826438094895)) (lf 3359067))) (node (node (node (lf 112160656195725) (lf 927837185984806947) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 9371864822732938641460) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 135249460641806) (lf 52232641470487) (lf 52232641470487)) (lf 69827377979499)) (node (node (lf 14429708439) (lf 7822239225953552613400) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 9372062992111659581512) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 90170288537626) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 1319065) (lf 7895963155152276619294) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 801725399423000602) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 9224281855247157641254) (lf 1777873) (lf 1777873)) (lf 3375413)) (node (node (lf 131403519221903) (lf 9371900844932887904296) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534031) (lf 1126015366369067090) (lf 52232104534031) (lf 52232104534031)) (lf 16175194345) (lf 3309923))) (node (node (node (lf 9961593105864873598986) (lf 1135024762163740707) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655861) (lf 8043681236124437119030) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 9076842997451894620174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816731)) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 9372081028500401651824) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 134150754304026) (lf 8389369885) (lf 8389369885)) (lf 3326221)) (node (node (lf 12081004709) (lf 7896044219945569435678) (lf 12081004709) (lf 12081004709)) (node (lf 7047094345) (lf 17248337958) (lf 7047094345) (lf 7047094345)) (node (lf 1621361843598065704) (lf 130855172161606) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522881)) (node (node (lf 7583703057) (lf 7822320301741961707564) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 91268860657676) (lf 131405532684431) (lf 131405532684431)) (lf 2007157) (lf 3309941)))) (node (node (node (node (lf 145138219417616) (lf 3539325) (lf 145138219417616) (lf 145138219417616)) (node (lf 1482805) (lf 8855274920576303972398) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 82472901722126) (lf 16174948557) (lf 16174948557)) (lf 69827109511223)) (node (node (lf 936836693155233932) (lf 9371765723749927010320) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9150418326558640242840) (lf 8043699252721969889338) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 108861718052886) (lf 14564270233) (lf 14564270233)) (lf 140204578889967)) (node (node (lf 14832345229) (lf 7895990175650529263644) (lf 14832345229) (lf 14832345229)) (node (lf 516153) (lf 9530515470) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 9002812838871671652388) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979607051) (lf 17248698450) (lf 58829979607051) (lf 58829979607051)) (node (lf 16913105068) (lf 137454926381166) (lf 16913105068) (lf 16913105068)) (lf 3539277))) (node (node (node (lf 24740957921293) (lf 1116976278524944408) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 9150666020136072118318) (lf 16443154597) (lf 16443154597)) (node (lf 6241820755) (lf 9224110705267177717774) (lf 6241820755) (lf 6241820755)) (lf 66528440393833)) (node (node (lf 47832447000599) (lf 8043492068447412797464) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 9298276008120105762874) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104576584825608357357895706) (lf 9002920917566147346454) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105585)) (node (node (lf 122606218076303) (lf 9371846795140289593372) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 1157522970835828758) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 130853024677926) (lf 1056857) (lf 1056857)) (lf 3309863)) (node (node (lf 12684992677) (lf 9371783751342576058408) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 945864784204152902) (lf 14027432139) (lf 14027432139)) (node (lf 132507191861423) (lf 8560199086184591867974) (lf 132507191861423) (lf 132507191861423)) (lf 3318163))) (node (node (node (lf 1171471) (lf 963870381587218467) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 9298140896832749518900) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907479) (lf 9076599803072016171022) (lf 65427317907479) (lf 65427317907479)) (lf 68727731871803)) (node (node (lf 10330573028833030774806) (lf 9371765728147973521432) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 9372081009808703979598) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 7305658335394219212826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 417827) (lf 8043555122140730982430) (lf 417827) (lf 417827)) (node (lf 179226167279687) (lf 11006148641) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 9224317884044176670758) (lf 1712289) (lf 1712289)) (lf 3424567)) (node (node (lf 855780697969049742) (lf 9372026945722454507560) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100948774286038799349235726) (lf 1157560360137310318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445818464106941382832) (lf 3309929))) (node (node (node (lf 13892837519) (lf 1135043453861691427) (lf 13892837519) (lf 13892837519)) (node (lf 3825639465) (lf 8855364996966898057270) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 9224480000436622770190) (lf 8120901719) (lf 8120901719)) (lf 2072701)) (node (node (lf 10404369013426501148682) (lf 7379409283991684235292) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 141303619682337) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 91270471270436) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 1324087979945549858) (lf 9297996769550045495326) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107668906183) (lf 1157560355305472038) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 115462277578826) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 11879686313) (lf 9371846803936382615596) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 97865930522636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329169461) (lf 3309943))))) (node (node (node (node (node (lf 1237135) (lf 3506553) (lf 1237135) (lf 1237135)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 130851279847436) (lf 5436465169) (lf 5436465169)) (lf 16980582645)) (node (node (lf 1140973581) (lf 7895909104260166680592) (lf 1140973581) (lf 1140973581)) (node (lf 8120639513) (lf 9298140897932261146678) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 90170020102166) (lf 8120901705) (lf 8120901705)) (lf 14020102025498824769596)) (node (node (lf 119857371906203) (lf 8043492070646436053020) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325103) (lf 747686058225090572) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 108862657576996) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 12282355879) (lf 8043708244528061857822) (lf 12282355879) (lf 12282355879)) (node (lf 1044953874766045382) (lf 13288128545) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117024664621220008) (lf 137452510462026) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3211591))) (node (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412517) (lf 8855337970971087274030) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 8559964868217642598414) (lf 50033618231379) (lf 50033618231379)) (lf 1684412239320891446)) (node (node (lf 14295474329) (lf 7896125277042280857616) (lf 14295474329) (lf 14295474329)) (node (lf 34638576115739) (lf 8043735281518988918842) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 134150485868566) (lf 52232909905995) (lf 52232909905995)) (lf 9445881521099733975230)) (node (node (lf 52228882915351) (lf 7896026204447548293148) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 909805198712061966) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 9224263839749136498724) (lf 14967038159) (lf 14967038159)) (lf 3359007)) (node (node (lf 828759099802173604) (lf 7527082322370501181480) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120410416455883) (lf 16375881844) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 8560181060790966075442) (lf 62129856929839) (lf 62129856929839)) (lf 3227987))) (node (node (node (lf 9887797121270329483274) (lf 963857187447529502) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424767508519) (lf 9371765743541136310324) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 97866064740366) (lf 16443416787) (lf 16443416787)) (lf 136905775554793)) (node (node (lf 1252047979033116695) (lf 7895981166252251250712) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 7896161336625625464904) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 9224416954439885979670) (lf 138003542139035) (lf 138003542139035)) (lf 3227907)) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 1157559254720086038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 7453376409769309945894) (lf 1827025) (lf 1827025)) (lf 3457327)) (node (node (lf 26941189316623) (lf 7600977385056530694184) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432077) (lf 1107994370789785670) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262788145326) (lf 9224444004624952574026) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3490145))) (node (node (node (lf 25840603750411) (lf 963872580610506787) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010591510958326464662) (lf 7527109351664846848054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9076689875064563744782) (lf 135804250415255) (lf 135804250415255)) (lf 13946306041455445884986)) (node (node (lf 17044376608779) (lf 7896107267041817853976) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091061) (lf 9372062999808240975958) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 9224119719063502241818) (lf 8389369947) (lf 8389369947)) (lf 3260681)) (node (node (lf 1315079681179164706) (lf 6863008537417445982238) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14430101703) (lf 801730902282879012) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642313) (lf 130853829984306) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 3288719401) (lf 7527082324569524437036) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 78074720927756) (lf 122609439695047) (lf 122609439695047)) (lf 2056439) (lf 3441009)))) (node (node (node (node (lf 1630359) (lf 3244411) (lf 1630359) (lf 1630359)) (node (lf 1378133375302656034) (lf 7600878309163263246382) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 7748434228663000907788) (lf 7583965257) (lf 7583965257)) (lf 16443416757)) (node (node (lf 3288473613) (lf 7526983229984559317008) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 7896107285733515526202) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 7748371183765775745046) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 891801246301208588) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 130852890460196) (lf 8523604059) (lf 8523604059)) (lf 3408153)) (node (node (lf 2751782949) (lf 9150566932148176764958) (lf 2751782949) (lf 2751782949)) (node (lf 43435877294091) (lf 13556596769) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980517069) (lf 135254024044626) (lf 16980517069) (lf 16980517069)) (lf 3342663))) (node (node (node (lf 5033385995) (lf 783705503086960656) (lf 5033385995) (lf 5033385995)) (node (lf 101716973740197) (lf 8043735274921919152174) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505596499) (lf 9224047654872394416142) (lf 185823505596499) (lf 185823505596499)) (lf 140204444672215)) (node (node (lf 14228357272) (lf 9372080975723843518480) (lf 14228357272) (lf 14228357272)) (node (lf 11585104751533025091610) (lf 9371909862027747311674) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694859) (lf 7748434234160559046678) (lf 67626072694859) (lf 67626072694859)) (lf 1056895)) (node (node (lf 86441664234464075638292494) (lf 7527109337371195686940) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564833) (lf 1157560353694859278) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 9224471005331995918372) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 1044936280432255140) (lf 7896026211044618059816) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14631420107) (lf 17248993398) (lf 14631420107) (lf 14631420107)) (node (lf 69826438324303) (lf 9224281861844227407922) (lf 69826438324303) (lf 69826438324303)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 1116985074618007587) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 7896107282434980642868) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448)) (node (node (lf 12282175639) (lf 7822230218754297856024) (lf 12282175639) (lf 12282175639)) (node (lf 4094074925) (lf 9150548940839411433544) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 9076897045045469675542) (lf 122610245001371) (lf 122610245001371)) (lf 3293443)) (node (node (lf 270353) (lf 9372062967922403770396) (lf 270353) (lf 270353)) (node (lf 21743894600) (lf 10805788698) (lf 21743894600) (lf 21743894600)) (node (lf 1810641) (lf 8560199068592405823526) (lf 1810641) (lf 1810641)) (lf 3277107)) (node (node (lf 11142328850567662002214) (lf 9371864816135868874792) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535523139599) (lf 1157552661676752978) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132323012656) (lf 9224471042715391262824) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3195235))) (node (node (node (lf 9961448981879765196810) (lf 963886874261880867) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 9076707889463073259534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980599003)) (node (node (lf 50031738724379) (lf 9372062965723380514840) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9298276025712291807322) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 115459056353306) (lf 6241820701) (lf 6241820701)) (lf 3178765)) (node (node (lf 98967590600869) (lf 7379535385880762466334) (lf 98967590600869) (lf 98967590600869)) (node (lf 7047028807) (lf 1107975676205760545) (lf 7047028807) (lf 7047028807)) (node (lf 1621361844068098120) (lf 111063962566726) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3440961)) (node (node (lf 7583703085) (lf 7379535393577343860780) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 84671790792716) (lf 122609439694991) (lf 122609439694991)) (lf 2056371) (lf 3539313)))) (node (node (node (node (lf 4899151889) (lf 3416479) (lf 4899151889) (lf 4899151889)) (node (lf 12550840499) (lf 9297978763947629002798) (lf 12550840499) (lf 12550840499)) (node (lf 16174948559) (lf 9224281840953506480140) (lf 16174948559) (lf 16174948559)) (lf 1135043461982617780)) (node (node (lf 97316511015053) (lf 7895990169053459496976) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 9298059835337991585850) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 7453232285785140805654) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634616894)) (node (node (lf 10537361549) (lf 8043555121041219354652) (lf 10537361549) (lf 10537361549)) (node (lf 17114325151) (lf 1157516373229092878) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 7305712384087305895972) (lf 6376054815) (lf 6376054815)) (lf 3522841)) (node (node (lf 7046766631) (lf 9372062969021915398174) (lf 7046766631) (lf 7046766631)) (node (lf 58829979639883) (lf 14093533217) (lf 58829979639883) (lf 58829979639883)) (node (lf 16913400012) (lf 137454523727976) (lf 16913400012) (lf 16913400012)) (lf 3391821))) (node (node (node (lf 24740152582155) (lf 963849490866135056) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416622757) (lf 9371900848231422787630) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461395) (lf 6567779558648170446862) (lf 119861130461395) (lf 119861130461395)) (lf 16577650871)) (node (node (lf 1237015) (lf 8043483061248158040088) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 9371927876426256826426) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961290) (lf 7748524306153106620438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105599)) (node (node (lf 105014032031895) (lf 9297996768450533867548) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 1157516373765963798) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 111061815083046) (lf 761945) (lf 761945)) (lf 3162407)) (node (node (lf 11879686309) (lf 8855274917277769089064) (lf 11879686309) (lf 11879686309)) (node (lf 5436448781) (lf 1157540564901183538) (lf 5436448781) (lf 5436448781)) (node (lf 13503584176538449985582) (lf 9224443991430813040690) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391835))) (node (node (node (lf 112161729937549) (lf 819754091852234787) (lf 112161729937549) (lf 112161729937549)) (node (lf 93694038668630720082395158) (lf 9371900851529957670964) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 137448483930126) (lf 65426781003847) (lf 65426781003847)) (lf 69827377979483)) (node (node (lf 14429905047) (lf 7896026202248525037592) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 9372081006510169096264) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 7305649328194964455450) (lf 138003407855771) (lf 138003407855771)) (lf 3416479)) (node (node (lf 1319057) (lf 8043537107742221467678) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 801725404724740122) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 8560235097389424853030) (lf 2105561) (lf 2105561)) (lf 3391797)) (node (node (lf 131404458746023) (lf 8043744278822639026216) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 1157559260223012968) (lf 61028197556239) (lf 61028197556239)) (lf 16175194321) (lf 3342691))) (node (node (node (lf 10671497359) (lf 1144031961552699427) (lf 10671497359) (lf 10671497359)) (node (lf 3825655849) (lf 9150485880549023481910) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 9224416950041839468558) (lf 1777753) (lf 1777753)) (lf 140204578660539)) (node (node (lf 50031738707979) (lf 6420178592157042720796) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 135250265948186) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 663625) (lf 1157522971909570598) (lf 663625) (lf 663625)) (node (lf 136905372803273) (lf 134153707094086) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 11879702701) (lf 7896107278036934131756) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 7305658327697637818380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093) (lf 3211639)))) (node (node (node (node (lf 145140366901264) (lf 3359103) (lf 145140366901264) (lf 145140366901264)) (node (lf 31339638579237) (lf 9150422825756193669166) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 6567716508253387145230) (lf 14027432081) (lf 14027432081)) (lf 66528440148023)) (node (node (lf 7674638256168252850316) (lf 8043618164838932889616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9371864826031473524794) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 111060741341206) (lf 16711884953) (lf 16711884953)) (lf 140204578824383)) (node (node (lf 8117414157133615939724) (lf 8043564128240474112028) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 17248141326) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 9224173767756588924964) (lf 14967070935) (lf 14967070935)) (lf 3440925)) (node (node (lf 128104447402149) (lf 7527055300772736909352) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175256455500821782538) (lf 17248878696) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 138554572898476) (lf 135256305746036) (lf 138554572898476) (lf 138554572898476)) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 1116978477548199964) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 9372062977818008420398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433491) (lf 91268994875406) (lf 7852433491) (lf 7852433491)) (lf 66528306077753)) (node (node (lf 47832447049751) (lf 6715371531134182948888) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 9372062984415078187066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 9076707893861119770646) (lf 121510733439179) (lf 121510733439179)) (lf 3162371)) (node (node (lf 122608365592731) (lf 8043699236229295472668) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105529) (lf 891801246972297238) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 134151559610406) (lf 1056849) (lf 1056849)) (lf 3326247)) (node (node (lf 11611185293) (lf 7822320299542938452008) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 1157540566243360838) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 9002920943954426413126) (lf 140203773255855) (lf 140203773255855)) (lf 3375457))) (node (node (node (lf 17043571204107) (lf 1116992771199516707) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015642841239) (lf 9371927873127721943092) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 9224173755661961019406) (lf 65426780905495) (lf 65426780905495)) (lf 69827243630683)) (node (node (lf 12416393367) (lf 7896044216647034552344) (lf 12416393367) (lf 12416393367)) (node (lf 12685107357) (lf 9372026969911710318676) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 7453232287984164061210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 1351717) (lf 6862972508620426952734) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 11007172644) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 108863597101106) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522871)) (node (node (lf 1071961176731410598) (lf 9372062974519473537064) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929432590) (lf 1108019656671526945) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023669) (lf 3342697))) (node (node (node (lf 13892968591) (lf 1144050653250650147) (lf 13892968591) (lf 13892968591)) (node (lf 3825639449) (lf 9371900852629469298742) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 6125012669280108625942) (lf 5973401625) (lf 5973401625)) (lf 14020102025499227619420)) (node (node (lf 102815008792731) (lf 7526983236581629083676) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 134151224172660) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 7305658340891777351716) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 1324087980348203042) (lf 9371783745845017919518) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1044953874766045382) (lf 11945787425) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136355549880520) (lf 127556905664586) (lf 136355549880520) (lf 136355549880520)) (lf 3260741)) (node (node (lf 11879686289) (lf 7822338316140471222316) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 108861046964236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1675407239156768852) (lf 3342711))))) (node (node (node (node (node (lf 1368207) (lf 3539321) (lf 1368207) (lf 1368207)) (node (lf 32439284441139) (lf 9372026947921477763116) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 134149814779916) (lf 5436448841) (lf 5436448841)) (lf 16712114389)) (node (node (lf 26939175854093) (lf 8043483056850111528976) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 9372026953419035902006) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 6567779563046216957974) (lf 5973286937) (lf 5973286937)) (lf 16980599029)) (node (node (lf 981886983952629915) (lf 8855148809891132719132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9395511308) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 111061680865316) (lf 16980353181) (lf 16980353181)) (lf 3293463)) (node (node (lf 100067236446375) (lf 8043735266125826129950) (lf 100067236446375) (lf 100067236446375)) (node (lf 127557846040777) (lf 13288874054) (lf 127557846040777) (lf 127557846040777)) (node (lf 8255299691) (lf 127557442535506) (lf 8255299691) (lf 8255299691)) (lf 3227975))) (node (node (node (lf 5033271307) (lf 684626310546522128) (lf 5033271307) (lf 5033271307)) (node (lf 11363464596172608782372) (lf 9150485876150976970798) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1522266157846528083) (lf 8781325797102559870990) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1684415537855774774)) (node (node (lf 14295670937) (lf 7896134284241535614992) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450035) (lf 9371900854828492554298) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626341195851) (lf 135249997512726) (lf 67626341195851) (lf 67626341195851)) (lf 9445881521099197104318)) (node (node (lf 52228882915343) (lf 8043600157037493141532) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 945844441963970574) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 8781559996377811468324) (lf 17114587351) (lf 17114587351)) (lf 3408159)) (node (node (lf 1044931881915957412) (lf 8043591156435308150824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119860593524939) (lf 17248977012) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 9002902918560800620594) (lf 69826572574799) (lf 69826572574799)) (lf 3277139))) (node (node (node (lf 9887797121271134789642) (lf 1116979577059827742) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 34638307680295) (lf 7379535397975390371892) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443449557) (lf 108861181181966) (lf 16443449557) (lf 16443449557)) (lf 9445854497302812360920)) (node (node (lf 10671562903) (lf 6862999526919656341528) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 8855392028460266979400) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 9003083047152732979222) (lf 122610245066955) (lf 122610245066955)) (lf 3252619)) (node (node (lf 270367) (lf 9298140883638609985564) (lf 270367) (lf 270367)) (node (lf 5704884297) (lf 1107974029086474262) (lf 5704884297) (lf 5704884297)) (node (lf 2105567) (lf 8781541983078813581350) (lf 2105567) (lf 2105567)) (lf 3162419)) (node (node (lf 34637770711055) (lf 7822338313941447966760) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738445) (lf 1157560357452955718) (lf 14832738445) (lf 14832738445)) (node (lf 139654017433774) (lf 9076897073632771997770) (lf 139654017433774) (lf 139654017433774)) (lf 3514795))) (node (node (node (lf 43432789794827) (lf 1116994970222805027) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651925158) (lf 7822257256844736544822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 7748542316153569624078) (lf 122609976631447) (lf 122609976631447)) (lf 13946297033705294348346)) (node (node (lf 32437673631771) (lf 8043681219631762702360) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9372081014206750490710) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 97866870046746) (lf 6241869853) (lf 6241869853)) (lf 3293449)) (node (node (lf 1315079681447600162) (lf 7896026205547059920926) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117661570236615) (lf 945846087204503585) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 134152364916786) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 3288719377) (lf 7379517379178834346028) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 82472767504396) (lf 131405532717255) (lf 131405532717255)) (lf 2023635) (lf 3457393)))) (node (node (node (node (lf 1630375) (lf 3277179) (lf 1630375) (lf 1630375)) (node (lf 1378133375436873762) (lf 7896026214343152943150) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7583965201) (lf 7748524300655548481548) (lf 7583965201) (lf 7583965201)) (lf 139104933028053)) (node (node (lf 5435957261) (lf 7895918111459421437968) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 8043681238323460374586) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 9076536757075279380502) (lf 16711885015) (lf 16711885015)) (lf 69827243729007)) (node (node (lf 51129237069837) (lf 6862945485923151052828) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 1098966829160628236) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 134151425392676) (lf 6376087583) (lf 6376087583)) (lf 3424537)) (node (node (lf 57727112241189) (lf 9298140884738121613342) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 13557309514) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517037) (lf 137453047332946) (lf 16980517037) (lf 16980517037)) (lf 3162443))) (node (node (node (lf 9814001127880497659915) (lf 819734300642795536) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 12416622771) (lf 8855392014166615818286) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 6125012664882062114830) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672183)) (node (node (lf 14228553880) (lf 5829873772398985314328) (lf 14228553880) (lf 14228553880)) (node (lf 103916399648923) (lf 8855419042361449857082) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 8781451902290172985366) (lf 50033349713947) (lf 50033349713947)) (lf 1056893)) (node (node (lf 86441664369572614550798350) (lf 8043618171436002656284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1157562552718147598) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 9224480012531250675748) (lf 778333) (lf 778333)) (lf 3260709)) (node (node (lf 1417261) (lf 9371765736944066543656) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 16778535034) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 9076743938051301589042) (lf 69826438324271) (lf 69826438324271)) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 819750793317302307) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 9371846808334429126708) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 130851414065166) (lf 48934106587207) (lf 48934106587207)) (lf 9445854496202495295672)) (node (node (lf 14429659287) (lf 7896017195049270280216) (lf 14429659287) (lf 14429659287)) (node (lf 4094074909) (lf 9372026963314640552008) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356763) (lf 9224470997635414523926) (lf 138003676356763) (lf 138003676356763)) (lf 3318163)) (node (node (lf 1319071) (lf 6715371534432717832222) (lf 1319071) (lf 1319071)) (node (lf 21743960136) (lf 10335821850) (lf 21743960136) (lf 21743960136)) (node (lf 2105565) (lf 9002920926362240368678) (lf 2105565) (lf 2105565)) (lf 3309875)) (node (node (lf 91277957943850287122137102) (lf 7896161319033439420456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 1157555960211685458) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 9224471046013926146158) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3228003))) (node (node (node (lf 9961593097067841052682) (lf 1117009263874179107) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9224281842053018107918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980598971)) (node (node (lf 32437673615371) (lf 9372080980121890029592) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341815) (lf 9372063002007264231514) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 127553684439066) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 11544101029) (lf 7527109338470707314718) (lf 11544101029) (lf 11544101029)) (node (lf 598087) (lf 11140382753) (lf 598087) (lf 598087)) (node (lf 1621361844068098088) (lf 115462009143366) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473729)) (node (node (lf 3288670225) (lf 7527109346167288709164) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 90169349013516) (lf 131405532717199) (lf 131405532717199)) (lf 1728691) (lf 3178869)))) (node (node (node (node (lf 4899282961) (lf 3473789) (lf 4899282961) (lf 4899282961)) (node (lf 12550856883) (lf 7600896323561772761134) (lf 12550856883) (lf 12550856883)) (node (lf 14027448465) (lf 8560235083095773691916) (lf 14027448465) (lf 14027448465)) (lf 2023543)) (node (node (lf 114908697059469) (lf 8855220860888101011472) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 9371846811632964010042) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 7748380190965030502422) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186097745982)) (node (node (lf 14832345243) (lf 9297933718055750565916) (lf 14832345243) (lf 14832345243)) (node (lf 9371806279240076607646) (lf 9529729038) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 7453286336677250744356) (lf 8523604047) (lf 8523604047)) (lf 3244315)) (node (node (lf 7046766629) (lf 9372080983420424912926) (lf 7046766629) (lf 7046766629)) (node (lf 50033081278475) (lf 14094180434) (lf 50033081278475) (lf 50033081278475)) (node (lf 16913399980) (lf 134156391448686) (lf 16913399980) (lf 16913399980)) (lf 3457357))) (node (node (node (lf 42332338626571) (lf 1116971880478433296) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443187381) (lf 9150548926545760272430) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 7305649321597894688782) (lf 1744981) (lf 1744981)) (lf 1144050661371592886)) (node (node (lf 30238650343447) (lf 6198817661073102192664) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001260109979) (lf 9298239979323086733370) (lf 138001260109979) (lf 138001260109979)) (node (lf 104575551798932480008470554) (lf 9002902903167637831702) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105597)) (node (node (lf 122606218076311) (lf 9371783744745506291740) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 10066599958) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 115459861659686) (lf 761937) (lf 761937)) (lf 3211559)) (node (node (lf 11879686285) (lf 9150422822457658785832) (lf 11879686285) (lf 11879686285)) (node (lf 6241755149) (lf 1107983372787269665) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735759) (lf 9224480020227832070194) (lf 140203907735759) (lf 140203907735759)) (lf 3490139))) (node (node (node (lf 112161730035853) (lf 963869282075574307) (lf 112161730035853) (lf 112161730035853)) (node (lf 93696104730989123407757334) (lf 8043744285419708792884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 7453286324582622838798) (lf 47834326425623) (lf 47834326425623)) (lf 69827377979451)) (node (node (lf 963870386419859607) (lf 8043600154838469885976) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 9372026966613175435342) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 91269800181786) (lf 138003407790235) (lf 138003407790235)) (lf 3449251)) (node (node (lf 303139) (lf 6862963501421172195358) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 909815645750247450) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 9002956955159259398182) (lf 1777825) (lf 1777825)) (lf 3506485)) (node (node (lf 131403384938639) (lf 9298140890235679752232) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1157560359734657128) (lf 61028197523471) (lf 61028197523471)) (lf 16175194289) (lf 3178857))) (node (node (node (lf 11745239183) (lf 1117012562409111587) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 9371846809433940754486) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 9224443971639603740686) (lf 5973401685) (lf 5973401685)) (lf 16846119099)) (node (node (lf 10404368998033204142090) (lf 6715326497336932417564) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 88520082333708) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 137449289236506) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 30239724216359) (lf 8855274911780210950174) (lf 30239724216359) (lf 30239724216359)) (node (lf 729161) (lf 891803996489564198) (lf 729161) (lf 729161)) (node (lf 136905372803241) (lf 135253218738246) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 11879702697) (lf 8043681230626878980140) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 7453232280287582666764) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 68727597867061) (lf 3252619)))) (node (node (node (node (lf 145140367032336) (lf 3383707) (lf 145140367032336) (lf 145140367032336)) (node (lf 64325255864371) (lf 9371783754641110941742) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 7305586271203111387150) (lf 14027399313) (lf 14027399313)) (lf 69826975031351)) (node (node (lf 936845490254913678) (lf 7896107262643771342864) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 33539064487963) (lf 8043708259921224646714) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150562459341049888920) (lf 115458787917846) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204310388959)) (node (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 1157522970298957838) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 7453376408669798318116) (lf 14967070927) (lf 14967070927)) (lf 3473693)) (node (node (lf 128104984289447) (lf 8855220874082240544808) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328513094859710474) (lf 15973228654) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1957999) (lf 137455329034356) (lf 1957999) (lf 1957999)) (lf 3457359))) (node (node (node (lf 42334217707533) (lf 783713199668355102) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 9372080992216517935150) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 7453232281387094294542) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950812216)) (node (node (lf 1252030385236410391) (lf 7895963151853741735960) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 7896134315027861192776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439131) (lf 9224281846451064619030) (lf 121510733439131) (lf 121510733439131)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 8043708243428550230044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 1157533965952270358) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 135251071254566) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391789)) (node (node (lf 12684992653) (lf 7896107275837910876200) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 1157552660871446598) (lf 14832738507) (lf 14832738507)) (node (lf 139654084813006) (lf 9076707920249398837318) (lf 139654084813006) (lf 139654084813006)) (lf 3408225))) (node (node (node (lf 25840603766799) (lf 1135007169977434147) (lf 25840603766799) (lf 25840603766799)) (node (lf 100617327796375) (lf 9372026952319524274228) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 7748524301755060109326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69827243630651)) (node (node (lf 14563877015) (lf 8043618169236979400728) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 7748380193164053757978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 11006910500) (lf 118211393167559) (lf 118211393167559)) (node (lf 876579) (lf 111062620389426) (lf 876579) (lf 876579)) (lf 3391803)) (node (node (lf 1071961176731410574) (lf 9372080988917983051816) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 1157560360539963508) (lf 114912858300615) (lf 114912858300615)) (lf 2056437) (lf 3244399))) (node (node (node (lf 113811198828687) (lf 7895891089861657165840) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 8043744286519220420662) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 84672461881366) (lf 5973385289) (lf 5973385289)) (lf 14020102025499227619388)) (node (node (lf 120407194837147) (lf 7600770212876601507868) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 725157614727577612) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 7453232293481722200100) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 100617059377319) (lf 8043681222930297585694) (lf 100617059377319) (lf 100617059377319)) (node (lf 118761216090310) (lf 11946696754) (lf 118761216090310) (lf 118761216090310)) (node (lf 136355549880488) (lf 130855440597066) (lf 136355549880488) (lf 136355549880488)) (lf 3293509)) (node (node (lf 16174686381) (lf 8043699245025388494892) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 111060070252556) (lf 5436465229) (lf 5436465229)) (lf 1675407239156768820) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p28475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151c19b832f0d0a206436d87210222038c76c85e30bbe178415e84dd157a03b45774a618d721ad476380a314c217ec76ccbc30ab215541bf86b90d6a0dbc5694afb8d721ad40a4814b129a23b476380a315f617ec5304725903e1c9276bc0c71c3d3b5635a86b90d762bc42ac85470806103c56c88ab00f20fd2769c6270e921fd640587f49da31b240014ecf867a0cbc2ee8266841705641054dfb86f237ea766c0a111513b2e2b589da9d93159c4e14ec78d721adc05280a30c2923a62ac8555070e1aec35c86b511d623b476088e89d8b18745714af58d721adc35a8af50c3a2b9a761c341067a0cdc197800b1ccd3b062b28dfb86de2efa4eec6b90aaa15641bf86b515a623b400c89dc97731aec35a88eb13b600645674b7b977237ec5bd4eb78d761ae42ac855506fe15f2720c5f705a208a43218755102a1ffa6f0cde10ac11cfe720873e9ce31aec35c819d0afd2a2612582828f971f2c2b04a878e3620543864a458db21f9a494c6bb0d7215f244dc5590aaa0d0419e8e708fcb002c70f45399bce1e0a141ceb70d6a1ae454486bb150e1adc54586ab0aaa153c2cb859505061f9429a85390902122453e88db089617cc052892905ae1a1440986d51d7a1f8c44d81f30ba11f9614186b70d6a1ae45448a8b0aaa153c3f285f30bea112c53e47e59d6e1ad435c8a890d762a1c35b8a8b0d5615641a183410fca24a40a484f305ae2a0c34283211026206436a86db0fc61c842e88113081e00c4050889a8fcb1aec35b85950b2e3adc35a86b915122a1c3558a450c86200436b87e51d7a226c75fc1f3081e1742759c2d10d092916142827f11b6028c5224a8385ae13cc32186850ffe26be40a881285071ad435c8a891d6626bc14184230d761adc2ca85971d6e2a2c3558e7d14fa3afc54186430bee291475e889b0026029c46d4ebd8ab20d0c1a08ebc95071aac35b86b515161ae45448eb708463acc4d782831cfa29f423d843115053afe35a86bb150e07c435b85950b2e3adc355855906860d0440086d70fca1744207889b1d7b01340504e7d8bea12042758643087e39f43ff4ebb8e621dfe3dd877e9d671aec35b85970d6a1ae45448a8b067a17842f78e651d66291275ac5591d693ae635d86b706820cf474585968e2b1b7438a4eb78d6a1ae454486bb150e159453b85590ac63ad62aa83869d6717dc5d34eb1800a387a757c5610eee3ab640487ca9d5700ac1cf4ea98d761adc2ca4ea7885a1e9e00187a70fc21b2215bc2b702051cd600f87350dc32024370473d8e7a38ae715835a9d4b0d04197800f0012076a751c341065e002c00281da9d4315dc3274e9f83f605a40d249179d3e0b2c16389169d3f244c16a89349d3b10641bf4e9b9d06044a74cc32f0a8e050234cc53f0d3220743de4e9382a213ec7494e97861607dc0bf81da9d2b054416e830306893a4e28f855c9d230e941fa4e8f8ed60c92746c4350bd6137a73bce7706493a2e0b481ac9d1318dc2f3836308d53a1e36e87c89c0705fc13247039c061c0a742c6d710013a0e29f871b102a1efa740c76b1c93205439f49f993ea27e43588e489cdb0bbc7364e7f8302076a73ec8150f591f1636d87c50a7d39ee2a183f48f331f1c3cc4e7984e6187c19286991cef1da440ec81f103939d640587029cdb0b141398207064a39b41134e73902a1d52738c1ab001e0e12737c3251cdb1d5440a876a9cd703ec3d287178fee1c5a734c57b0c9d399e0a98e1f0aaa0d12732c1691cc70b8411e4e61892610641c34e5f97062dfc1a24e5d8d3a170272dcb7116e60d1272cc235033605c272bc0ab1ca602c272ac2951ca7125c70f4e51846202aa727c1bd00a139360a9849b01c1387e0a980e08e6f387c39b4e4785ae391a725c7f70ded392622984510a7d1a6635686989c8f1abc279832502261dac722c8150e35390e19287e70fd21dba720c8150fc520363d287f7101938fe29f87b3103e1ef23d7c81f0f5d38f640f879c9c770f0c0294e39847605ca71bce0b02f11f363e685609c6b1ce4382c7e10e0938ce0e48b1c936f15641a18341009a02724dac6bb0d7226dc4d88565136938a671483588f171eec3c546c58d8a000a369c73d085a1b4c3d54e319bea1cd2367c0030d9b1b3c3664e2f8da61cf2716c73d06ba38ae369878c8deb202c37a46c382b21b0c0be4e298f161eec39d4e2788aa38961ae8e23885a38863c28e1f90161e8a3c8c7f70f2138761a88e1b8eee1afc35ec6bd000537e60ac8df88e671b4c3994e19887a385e2158e1586a2384e6f387a09bcb000c6f2816694f716cc2d48a7a9c0b05647024e118bee17d41068e0f9c0e10aa3d4c7bb0f511f462b0842b0fa238363f087a69c17158439b880b0f993826216820f1c0f1ea43dd874e9c0b07240be4e0390161d22700c18f02f537fe0ac824b1bdf15846f7820e8d871cdc3618749041d37f66ec87488417082c3a486c30e6e05ea6fdc249169137e6125820e9bef1f442b04df590121caa6f9cdf11bde15826f8c22504191bb640486ec9bdf1f446f6c7e10e99378e3fb86c4947b187c51e47cf8f9e378a6f5c6c7074537a61d086c78d8e1e426f3c8090eed379639588090d79378e0ac85609bc31f346efc80b0f091b1e3638ddd8f9e15826edc7f70f9d376640587369baf05645b94dd582b205f26e9c15b0415) (q (ReplayFast.packedGroup 6 0x1bee2b186b50d721aec5788341067a3ad4392800b03551b5e13f81490912036a275c6b50d721aec57885550a8e2d242368ec486c7200c38742d58eda0c92095ce810649013e1a0832f1cfd012e35d86b50d72151c1a18341067a0cbc0068009001e050c0d5899306c615f4571836101722b5c0308b1280931ad435d877711d61adc579833d00960b5c16882d51296297c5038049115200540098acf13b6226c74f800f1d6d012e35a86b90d762bc43bb88eb050a122401886b715e61aac1a187ad0a6e13cc275894b15ba3aa408a80a9009e012c52f8a07115217dc0f587b91d32264c09586430ac600540098acf1136276a095c14b1002201436b86db0df61db43898093064a04ac06d47b98d6a1aec475855500123a7400a8ace8f5b1ad435c86bb15e21ddc475828509121aac3d687e70012001c47485631276190432186170be622ac3dc493b8d6a1ae435d8af10eee23ac1428489029600c435b8af30d5615542a38343067a0cbc3ff88050daa1b6c38d87130d7e036c4a58115027e264c05c80b715c60a0c23582650846081473e8e4111db2b740548a5e91d315642aa8341067a06ac1c28bb891571aec35a85550a8e0cf4197847104da228e57180bb05051f9e3d686b50d761ddc475854706860cbc0a189930fce228c05c8ae306c601de35a86bb0d6e01dc57948a38d6a1ae435d8af10eee23ac1428489029600c435b8af30d56153c2a38b4101b61ee438685f30daa1c6c40986bf0d02252c328811509be2cc42598aea8fcf0f0c75443638d761ad42ac834306820d8c04f87c1959e005445447b98d6a1ae435d8af10eee23ac1428489029600c435b8af3168a036c2fa85f70e1a2b7452f86d501521c6c35f894a8f5b1ad435c86bb0ab21554006837f159e15f46fd477780621adc35a86bb15e61ae457886ab0ab20d0c1a087550f72033406780050dfa264c1418ae3013e252c0a3827905f211ec28a88a909e60b5c72380911d351d7635b86b50d762bcc35c8af10bea17dc56e80a714bd1b7640382570dba1d723acc81f0eb11bf635b86b50d762bcc35c8af1014a3b1c56e85f50df91d561a0833d066e0cbc73346fd8d6a1ae435d8af1019a033c141863715c618745ef434b8f8e1c4a03bc6bb0d7215642aa837f0afa01da0f8c36f171501de2aa855906fe0d2c06986bb0d721ad41a183411bf62b3c5698acb0dfa2be45ea85f7149e02a4053893b11d20a143aa89c303e2004c45180a1013e00c4723807500ee260417e8a288eab37ec2aa855906fe1ad435c8ad306961bf45ea85f71d72293a37ec34b0aaa1ad42ac837f1bf61ae456986bb0d6e0d0419e8725035a06ac2ca85971d7a1b640de88a3149e17dc5888085000e2caa37cc00703b91afe16b8112881b17dc759434b8d721ad42ac855506fe3adc6fd8ad31d6e15542ac837f0bc63aa42f980d30d761ad43558341067a0cdc1978acf069606b40d5815d047605cc52785df1d7a09fc168822b0576228c3aa8a97029a07cc36a8e6d0ed60a0c192817f05e228a21a5c6b50aaa15641bf8acb088a3adc75483af0e4a2efc5e6834b0eee1afc3d0842908aa17745eb40d3887e15641a08343081a027c2aa837f01a612042fa84370d6a1aac19e86f91d86387c066828304f224a40d586fd01461c945df8a8306de24ea392c6bb0d6a1c942b28eca8e4b1aec35a8ec9159d1bf619e8341035615542ac837f0d721adc35a861502e22f545e18b7916d606341b689c28df302bc75b85550ab20dfc35a88e90db22ee476088a30026270a36cc341067a3a2a206c0d31d5210dc35d86b90d6a15642aa834306820cf419b832f00b60014003837f1cce02b4057840d014210fc74f8bb90b0a3b0445189c3002623a221fc6bb0d6e165a206c341065e0cdc19e8e670aaa15641bf86b50062013c025892911d206ac5dc8ec11146103c0a684810bea1aec35a8285081a024c00a81f3159d10360a684eb0d721aac2aa85470df21bec37e86d50dae1b643d688130e1e1f0c21f868501b6108c16a801508d627e2069cea909d610dc35d86b90d6a2bc457d840d11da120c05680af129a034c01883c3009e012c08a8a09115607b44ee86b90d6a1aac2ac854706863a641fa899515b21464030853f012612dc3e140d3929a1ae435a86ab0ab2153c1a18341066e0f2408e80e313ba034c04e83ad15b222ac07f8101132a2af428c806105e614fc09787250f79034e35a86b90d762bc435585590a8e0d0c19783a515de1f0445581f307f6167c2e687e70db21f0c29f85090a1e2b944ca80d30285277635d86b7067a001c4ee8e9f0b2d1f062ac834306821f024a6c6b50d721aec578855906860d04201840f1daa2b6445583c30f8301e404e47238e1e200c3e0440d95f61ae435a8ea909d629844a682d7081a3b6225bc6d90df9103635c86b5129a1aec57886ab0ab215541a0833d066e0cbc3dc899506fe399c56980cf08fe103457285151d3600c439184b68f73155419e8ed68e4715642a783c90d721ad408f8b21020a0e9456c44b78ab2153c1e483890d721ad476d899516422b641d28aef01d2143c088843d0e4612dc36e87b896431ae435a85590aaa0d0c1a0833d066e0cbc1bf80a11cce2b4c45580cf000a0184572835516413b6e2a38343065e031c09f4ed98d721ad4530894d05ae2bec27586ab0a9e) (ReplayFast.packedGroup 6 0x13dc2ae43db8d66173a1a1c6b705261844325427f85ae1a0a109c48d0a4a104c2ae4113829a00f4278811284230524169803b022504fe14284890a7e1c8c06d404f809e1adc35a85590aaa00241bf81f115a9038639e817a813b07041e4859c809f1adc35a804f15aa0d0c2ac855506820cf404f88ad013a0034070801511dd027604e804f1251027635a86b7009e37ec56a404f809e0d842ac855506fd013e35a86b7027e22b456d809d009e3a8c35b86b515b61aec51f85c500c62ca2027c6b70d6a2b6c04e813f115a1aec1a185550a8e0cf419780e1028623bc4cb80611652004c2e2804f13bd08263f581858f8e1bfa04ec6b70d6a012435c85550a8e0d04197859f0b5628fc0f08ec3030a002c00788ef15163a2404e413f868615641a0809e825b07cc2078092813b11c404e40cb89e6032c35f409d8d6e1ad457a809d15cd03463e3872081931aec35c857e813b02ec5a4404b8096252449b80f31219012e025897d01d22ad2047cb5117660aac5c140879c86174203bc0490d721ad455e85671375012e07680e713210126047804900960274588404b8d6a1aec043894b1d8e01dc35a86bb11d615641a0834300920284454804b01a1027635a86bb0ab20d041a18049014222a4047808516561ad435d855906820d0c02480a1115202743dc8ea8813b1ad435d80871296155419e86fd1c3d023e35a86bb010e252c35b8af30d722bc42fa85f711d9021e75485590092021c2a783c8810f021c06486bb0d6a023c07186b915e20d041978337067a021c05a8e6711d60a1424485590686012405088a9013a2bac26984d70d6e2bcc16b84f302921aac2aa8547002604444ed871b0daa1ffc44d85630c8619042f985f70c2e297c2f8846d0426228a064c6b50d760d041978337067a02d473388eb0ab20d0c02480a10f8102762508547010e02d41978343011e0434082814300f60eb2047c087016a012435d86b50a8e0d0c197813f1326027457580e90a1e2c0c06488eb0d6a1ae435d8af109121adc57982d709e6052402486ab0ab20d0c1a081110e361b543df853f011e3b32064c6b50d760cbc2a38087016a0d0c09f899301d21adc57982d709e60524355812c813b1adc35a86bb15e60b5c27981490d56027406488eb025b1d7408880cb8e421b6c40c86848193027435a86bb065e151c04380b5068604fc4c986b715e61ae45788555017202dc571828301922b74217863508d90326142848905ae13cc0a486b90d6e1aac19e832f086e17d45ac81110c2a08cc38d82690daa185c3ff863e813b1ad435d832f0a8e021c05a8343027e264c0648ea907121aec35a83a5013a2b5a064c087016a155419e80c91c3e1aec35a8879010e039409080030d921b2c3a680e7021a23ac05580b7043608c41048b1e819302d435d86b506820cf419b832f0012001c73388eb017202dc4558ae30c6a0a0a04ec6b50d760cbc2a38087016a0d0c09f899301ce2ae40728125024201242ac8341067a0cdc064881110261b7c36a879d0f7e027400380a11cce069445480d111d5027635b86b50d762bcc2798149009221e435c8af10d5615641a18341013a22a420280030a7e0f6c368847b090a38aa064c6b50d760cbc2a38087016a0d0c09f8993010e1adc35a86bb15e60b5c27986b915e21aac19e8337081a1a1452f85f3047a08443ae8283016e23aa043c6b50d7601241a083370192021c0e08a06810f1adc35a86bb15e613cc0a480870daa1c6c35f80490ab20d0c1a0803b1d99032604386d50e361adc35a86bb15e613cc0a480490d722bc42ac83430682028445480cb15ba04b42fb8a5f0d7e00ec50381690192029c5dc40c98ab215540648386825b1aec35a80870daa204c35b8af305ae13cc355868481a3004c4ed40cb8d6a1aec40986b715e60b5c27986b915e21aac2fa868481931ad435d855906820d0c02480a11152021c36a88130e361adc57982d709e61ae457886ab0afe022c01d8a0702d2103452f408b8292044a043c6b50d76052435c8af10e1a021c4758489050a036a043c341067a0cdc1978e6700921ad435d855906860d0476686b50d721aec57880cb15c611ec3df87270d6e2bcc27981490d56021c18d8279050603244c985150a7e022c09840878ffe1ad435d808714be1ae457880cb15c611ec06887bf0ed61c9c35b8af305ae13cc0a486ab066e0cbc192875d0c7e187414180c913261454179853f1572084415c80e3011604b2068c6bb0d6a0c840f781eb13b6281c35a86b90d762bc4355875d04fe190a065c6b50d76021c52f87ff0ed61adc57982d70292012435c8af10d5615641a18341019603444c9828304f20be4192875d014e028456e88a9090207bc0f5864313b6281c13fc5630db1021e3b587270e1a1adc35a86bb15e60b5c0a480490d722bc4355855906860d0413f86d711d613ac298847b15c61d5406580d113260a0c17c83250262016c04e88a90df61aec35a8555067a0c7404381311326032c70f46fb8d6a1aec35c8af109d611ec57185310e1a1b5c475827f0ed61c9c35b8af305ae052402486ab1602032c068899305060be41928089026113ae35a86b90d762bc413f86b715e617dc35587ff0c7e185c321870d0dae23ac35b86b50d762bcc35c8af10bee086c19e832f0df62d1430a844509d60a0c2f18ec304c9))) (q (q (ReplayFast.packedGroup 6 0x2e846fd86bb0d6a13ac2d58a250b4e28a2578c5610efe37ec1a64ae795ce0f2c5c58dfb15d52bbe1b68aeb869a2ba629c835895cf1aec35b8ae5875e1652571c6bb0d6a1702570c5bd0d512b7e146864c95bb047417180ae95b7124c245836695b318ec2b74ad786d2160256ac45506b92b3e02386f30f252b0e4d78e8e958311642144abd849605ea55cc25302f51d9e3b38764956b093410741f585c207d41a24aad83aa3972555c63b0ae52a8e1258dd2954306240bc4a8b843605c2544c24b0d8f05ec0c486c6950b1ee439c46c78d8e05c2541c7b90c4d285e22c8a1694db11541ad4a619cee1a5a52fc791074128fe14781aa947b08d40b84a3b801e00246204a399bda3b4251bc28d0c95289e1a6826f9d76058a135c26f065209aa510c19502f51ffe12987fe943f025402848e9822a225c08280ad01620ac415a814f11d1287670d834c8d8f086c6e9439f8d8e0e7a1bbc3771d05046608281510232157250dc24d1341285e12980c494270a143b94a0f831a058a504cde1079e0d72503c075018e050a4fcc2531ba9277e73a80c493bb1ca4192480390061fea4edc7290ec927666f0835a9377123c32549b5894210b23afc75f1d1d26861128dd2933f063431a480b90161a5a4cdc37106b5265e4018560932b0d6c4c9ce210851260636789678e9e374a4a6c2b11299258620e809e929b0ad41a2494b893a02ba4a4c23902e50116042804492770dbc1ad493788aa1164644490d832e058a477c4291c0e374a476c1c30b92170a475c0850d8a1bbc02248e985220d1240fc7f50c49205621e842890171f144114809822a015a401c7a908511fde6ef835a8fe3385421447039ba61c0c06147ef8d1a18823f4c4af08591f8608a80b08fb317343ebca450ee11cae17d8e788d57055c395414982923a6a2d9c5b30d5504fe0a5813e8197052406547d38d5e2a0a069c15b1c21013e069804e8f8f0524723427f8d5e09fa206c6b108191eee35c8ea08f6f0a2470147758d7239a2321c6b10c85190635886408223052408846958d5a1a5234bc6ad0d2d1a4e35686928c7f1ac431f467f8d5e19fa0b1c15702c505960ab816482c3055c0b04093829a024a2e8c6b30ba1036e0a580da8d031abc34046858d5e1a1233ec6af0cf91a0e35786828b9b1acc2e647438eea1d0a3b3c7c70f6d1ca63e3872880071d9c00147518ece1d42384c7670e111bce3b386f28dd31d9c37447078f761c1a378c7bb0de11b9e3dd86e68f3f1fa43cf47978fd21e5a3a2c7e90e891d063f487408eb7200c3ad47b5902a1ed23cac8150f291d7e40a875e805f207c01747b3903e1eca3e4c7e10fe11c663f087188ddf1fdc37747c390161f62371c80b0dc51efe40487ee8f7b20243eb45618fa6158229fc7c90a7d1dc63e1853e8edf1efc29f46eb8f7a14fa192c77106491b463b78324805f1bac01740038da2000a360c6c1000522b635d86b50b7d04be0a3812e9157056c6f8420d82b608320bdc15902f505e60ac81788263051c09844818a3e1202096c14d025922a63598ebe91470a3c74f489b851e3992050c1550141026e0aa809a8133055404c409f82aa027a08ec1510239050e0a781428bb71aec2ed464f8d72193a354c6b50d51193635c864c8c971ae432546498d721922323c6b90c8d05060a781408d4f1ad435346a58d6a1a92351c6b50d451a2e35b868a870705541c14773864a14fc7438772912f045408447698ed20c9243cc3250eea1dca409c13302151ffe0ac8e008fbf11543ff43fd8ac2376c3ef43f787fa15141fb4073805201ca36bc5870dad203e6ef872c8b47056407040498b5a168c024480182b638223ffc4ad1c491fe66ef87488fcf11741ae47d58c7618923e0c4d307591ee63f087f882cf055c0b347ad8fc2203a3b5c76b17b51e76031806b111d15a635c85688eef1ddc5d647218d721c844da456b977e2f5c22a8bcc8ad315ac2b489a10aca266a3c2cb7303922e823bbcb9b08aa2e2a3b6c89900be259a3b5cbc108aa2f3a107c15b041d1cae0b385611d5a1caa3aec6b90d6a0124577856713b11c363868b2e8d931b2435f86b705061b2432b8a848eab1aec35b804915d2195c557474d9c5a3752275c6bb0d6a13aa39ece291ba91b5635b86b50daa1afc556865515551c9e3fb87de8e4b37643bc46d58d6e1ad436a8aa88e47056c6f7456b8d761ae42b5417d82fa1b3600186cd0e751c862b38a928e37158400186cd0fa51c4e3898721178d1c4e38d87128e432ef422c8b3e8e37115422e8b428db71b6c59a8b7b049a2dd2389cbd108ae2d22387c669101a10b22b4c5670ad2289a2b5ca3b133e15ac512470d865e0cf41338b29162a2cb458f868f15111bfe2d586bb0d6a2a842d48aa28dfb0d7437dc0030f0a202c36046f78d761ae435a8a17143e287450d8a0b0c36169c5ed46df8cb2197c02746db96f6092c1298b3a8db3382c0bd46d78d1e16d2242c6b90d6a121436b861b0c32283a36bc6b50d721214141861d14711b5656f865715c11b2e3ea85608d931adc1418a6b0caa29b235fc6610cb6013a355c5a7112e01844b045ab8b6616ac024463582b238da2e7c06100c6257a2cec231016113ae5108ac30b522b02039c12100e6000c6f186f6890b284c51e8a3687071084101809e87030e042a9838289031044748447b8832) (ReplayFast.packedGroup 6 0x32635c86b70d6a296452d80d314b9023e19e8205009e0cdc2f2808f04ae03241a0832f07e605fc3db881303b50fce19e804f066e179412b80771765095e02785e50092153c2a38256866f081419b832f0bca0aea19ec04f06820cf419b832f0bd2397a12bc5e709b1013e02785df04ad0d86707820c84af095c1f984230ac61ae42ac85550a9e2eb45d3863b0b4216245d088ad089610f4564836106f9168635d86b70b2a0ebc5d384230d7215542a7844b087a0d244378eae8ad738c40bc443f9c5e1f72027c04f17650fce0278bb30bd62e6a12bc049172502760c48a8a80ef027403b421781921aec35a8341065e07740ed83f30b7d01de03b86bf0eb9027635d86b90d6e027435f8655156e2aec2b389b8813b1adc3aa809d0ace275c32b89b2813b1ae435b8aed0cae2ac2027c04f01920d041978bad013a2e9c37b85630ab215541be8ea9075e1ad435d85bf079601245c9858b06820cf419b832f07e62c7475585e30f22397c0ad8ddc813b01245c9858b01921aec35c86b70d6a15642a3863b013a1a3c5d085bf0796095c0eb83f5163a0d7c015843f02b621c443d8b830c3e195c42e821710cd10fe0248b930b161aec35b8ae5073d095e1e58341065e076c6eb83f30ac21b545c5409d8c76032435d86b90d6a0d04197887d0ac21e2c04e85bf0796095c0ed83f306b22e2a12bc6b50d7616fc02480c90ab2151c0eb836107e902761a0832f0ded013e027807d9d4a0322027c0490ca2158c0648341067a0cdc197804f175a2e4c5d3858b0bc60aec72f807d02b6023c21f809d037a2c2c1d98af0813b0cdc19782bb0092153c2a3809d0bc2136444b41f19bce0d3a03ec1c30d761ae435a8341067a0cdc197886315262a5c54887cd0c361c846ec8dd514c605fc72d404f975a1ae435a863b15a61a3c02480c90ab2151c5d088ad00fa0fd2024c6b90d6e1ad42ac85550cd21b6c75b837d0dbe01243b68dfb173a2eb431d8ad10ca62b4a024c6df0aaa156436d8eb706fa19a42f9854f0a8e07c40248bd90bd6112c234856b16062b12024c0490bd62eca024c1f10eda1b7c06486db141a05d42aa85591d6e0df433485f30d761ae435a854f0a8e112c2348049158a2b2c5648ac70e26144c31d863d0b42159c05a8693137a20840bf875b14de0bec12b40498a8e1b7c2aa86db08d2153c33485f308963adc0f8876b0eda01241e580c9141a15641be86b9087a2f44027863b159a1c4c30f8a7504be0d645da87891bda25aa3b5c5550ab20df42f986b90a9e2f245df8bc70bd618ec22589b7177907c636d81f0809315542ac837d1bf622b42f985550a9e151c5d985eb089611a40248bcf0ed62362024c5470aaa11a40248777157d1b7e36d8eb71bf61b7c4568a108dbf1b6c2f48337065e179415d876d0aaa156475b837d0d6e1ad451186df152e194c54a4a2387961b6c2f28bc906b21e0c6f38ea9142b0ebc1a64a118eda28442c38ba0942317945d94a0d8d761ad41a0832f03ba076c1f785be936f10f4564496b8a8e155423486b90d6e1ad45de836d17a218ec5688acd15922b4c2fd861f1ba5236621e8ac48edb19a42aa85590db63adc1be86bb0d721adc1a0833d066e0cbc2ca83af1bf62e74578815b10d6397c2f4863b17591be631d86208db7032437c86da8e1b3aec0b346ff87d216aa37cc6bb0d6a0f9c2df46d58f160d62334c669174e03241a0832f0daa22b437bc6f903bd1b6e1a0832f0012003c0f046d581920d0419786d507ce0fa40ef46d58d6e1aec2ca83a50ca20cdc19785e3057617742f085550a8e11a43bb86d48cd32e9c2ef8bb28b671eb433445a9839205e22b4c0290d9d13ae21e8426890b112c0594431935e1dba141c4ad0859032651286bb0d6e165c2ca84eb15c615642aa8547067a0cbc004800d001e26dc0a18e1f019217ac2f385ef04d21b6c38682830b6610c42428a0d07f20e941b28434890b0a0c0068555067a387c0048547065e050c00786bb039229ec2d48b3506ca15a454044318bde0cbc19e82690db60a0c2f586bb086210cc242876d039216a459a856991b202e44b5448585061adc50a8a11090a19545f140c989d6003c00486f7144a1aec35b859515c61ae435a85590aaa153c2a3844b1602032437f8a2f146228cc5158a3507f20e941b08a2d0afa288c32a856517b103262a785550dee112c275800d067a387c0078009144a1aec35b85970ab202bc45180c9070e2c0c37f856896072f3421e8bd49603153c2aa86f7089613ac006833d1c3e003c0048a250d761adc2cb85590a8e0cbc2f285ed04d211b4057889b01921bfc1c384850ad22f5a515c6bb0d6a28d451785a714552bee2c38a0b84921c8a475c73b0efe0d32022c02300891e1601188ea8dff0d0419e8337065e38cc72d46f7944a1aec35b859509d62b8c2ac854f0a8e0cdc19785df0bc617842ee86ff0792136415d8897011e15642a3833d065e0024006800f07f209b437b46ff8bba178c2ef8a2509d62b8c37f800f066e0cbc15d86b71d9e0a0c3c28a0b142a195c5d9478585061aec3c28a7b07d21c3257cc5a10ac11bfe007800d0db51bde37f86f681a7195c0694af58e5a37640bd4af38f8615ca573c6cd02f528a6374878c944b2b8c5d0409d8d761adc2ac854f06820cdc04e45ab87860ea2275ceb715ce15542ac837d15c6)) (q (ReplayFast.packedGroup 6 0x128470c8ba4959b05440a78335065a25aa418c023163100ce0aa814f02a2054c019466988ae092440040338cd200cc4184925913200cc492488f911e05540a88b9709a62d340128e3b16112ade0aa815100a1223e4478a59971e00ac58c4a3982aa0544029488f911e05540a88053161228ce0138b8e911f001c00483af02aa05442ad8551079201440d781bd111e1cc43bf834d06de2e1a447c33b066a0cfc1968b5d141e396a431c0db06c60b5218dc3190636218c04548699472083a246c3790c760d3c246857290a706f40b94851846205c2427c36f01c120d6258842c9063223c05b887e88e70f4437e43db83e6103c1ed446f88e6150c2374289851207dc0bf81aa905f12c4215482b837606d41614829836606e41614001956e003c000482788521716709834e891b1dfc3ed447194ea311220fc3e90751000655b80070001084e11d817081370fbc1d440019466026c000815b1aba2adc109816f033a0e041098ab7146605bc0cc815b033a358c1b8841f08e20d643c18de7142a0152238cab7146606640ad819d1ac60dc420f8831188a018c0c08850883f056c622809f082e2b7c1e885ab1abd084e0ad8c45156e28cc0d98213159a013404f8d63083e105c1b8886907a20ea46af4213946606cc0dc815b156e2b4c72f81d5001632641098187031206740b48d6306e211c437085c50f0620bc418835b1c9a02ec413447182b62adc0058c99003e213c010421382b62adc0058c99141a08fc0c1830d04c612344148d6910560f2c22e8853106a00642388213106120fe370801e8b8b1b9c37087db0f0615c41ac85c9079620fc18a85c4909f056c55b8a3303aa12340ce8d6306e2036455b8183015e29641ac835b00c602ec4274a59886e07c60f887829097115c214448d956e056c0c3800b047e0c341318c99107e35a422e8853126a004c02f884a813728cc55b809915a2026c52c8ad3036a1232421c437015912360ad8d5d188a2fec4218085156e000472f81d5030e002c1868263061e32644148d690b82104c22e85d3070a123441a4ad3956e39645194ad182b635746228bfb14662adc04c8843033a0e0204dc16f1465026604c819903fa05ba000c15b188a35746b283d700022b44569809b15bf107c20b886895a72adc519815b06d20dc46b1819d07061602568cab71466056c5668d6306e228cc041815b188a35941eb83590f061b840de816f0312007a566c19d02de0e0c0d985811597107c04f4ac9882e2b1628f83fa87ef045408140018002056c6ae8ac51ac60dc40ad8d5d188a00045628d6507ae0fdc1c0886887ef000451983f7158f0f0c0de8054958b28cc55b8833833a1e1e0de816e8003056c6228d5d1aca0f5c55b800117f6210c1b483590f061e1c3708e4b010a0074419806f08260fec2928835017224a60058c9890a711744944843810a0dbc418482d886e02ba414c82d108620fc414482d90a620b4035883290a7017c41f8852957f09cc13c8858957706741498170956f056c0ac8d30952b0db41a6485f90e6187442f4a938a520c3c3524a9187660d3241fc06300c220fa543c6e30ef20d3a540c173051e05ba53dc379069929d6042801e94bb28c400f4a5b86de369252cc16f05c205c251ac7410ec528ce0ab815b1a0528c63748780945f0dbc1a64a2d8a522b8243ec85d10e2187c43e4a2b8c7624f42b94a2586da0d3a494c35d1252030a315c62b15bd288e0fd82db058528460ce816e941b055c5ae815b16fe275e0a881531ca126e671c844a936f384c215497d88ae38924b5c2bb0205256e0a881530159255e2cb859905ca140c34541f9882a16ec0fc85da929b0db42b88359127b1e2c3ed4935818a0d74494c7090f1923a62c584b3074523660ac824915cd22ce3158a36915b122c217846c8eeb0a5c3ba48679c9206c221fc1950ae610fc0bd4863950e036a410c49d0c9d204e26883aa8fe7174c3db83130b7d1ede2e985c288e3152c2a0800f08e2179c235477780ae014c0fe809e8edb152c08d876b88861d7605880ad0522387a0fac5d30b31012602481f48eb701244744119809204623aac049129911ee024847a84270124109472180923a4a2aec0491d290d16024855c858701241a242c185820c9c1614713875e1bde1e583a887e70fcc4c746df81d224d236dc0230d9d1b263bf87f28d7f180c21586bb8f521fca35cc34f0d6f3aec0b246b5831205c2349c43d0fe115562aa83508cd3240c05b88b28ca7207434b463d927a260c0738a9a8b431354082455991e6256c07689568aab055c757454f82b21b622a3c19502f103860ac845d04a603821fec2491ba50fce55980e7128d01c637a8070868337d40b2433d895e10aa19bc3fd0dad0cbe21e834e84df37dc12bcded1ba5085e137834e81a7086c3f040c982b2382c702408f89a60eaa03ec97312ca02ec45c40778caa25f2024c07d0091013e0c7817880932e2c027804906e22e72027c04906d224a2024c049173a1aec35c85590aaa15f41bf8ea9075e085c73886bb0d7215fc0c486b70b2e06bc5138b60809301245c9804f067a095c04783370bca177435d86b70bce165c5d9820500ee226c5d38b9b0d721adc25680c9156217dc559408f84ae013c19e83370bca08142ee86bb0d6e2e9c04785e70b2e2ecc35f86c91736081c064889b00ed) (ReplayFast.packedGroup 6 0x12c3568ae1155e07cc09488790a6a120c40d8aa50d0a183c55940cb811603940aa889d02a6237c0a78975020e05140a8832304ee0a1413e892312ca292c317804b0a36048c308861307e62a9427984830d0a032c40c803b007a1f144f8863d081e1644557412382a6237c142896504ee248c2ab88b28117054c46f85570be6022c13b8285124622cc4b2408b82aa227404589f103d603940a988df020e0514091853b0a6a1224108896501a22bc41924123866a15442f982d715661a2c2ab812309da2a942f5844a8247055444e815311be022c4f88015151e07ac2f980e5029e25d40838557028a084438e80d100260d8c4d980db0eea048c4b286b106490b5e0aa889d011627c401d81eb02a6237c0a78975020e13cc16b896509120a143e3812306350b5e2f98155113a022c4f881eb05ae2abc0a988df0aae0cec092cab10c9d022e2f980e502aa22740a988df029e25d40838557067605841f986af09e616ec19081ef03e626cc55787bb0b22259454d8489081600f404581490e3a04941b180da8b7705841f984f302aa22740a789750a92156c16b8aaf0b222a6c205803d0e3e12dc3cb80930772016c02f80610712286454f85bb07f11c7e0aa889d02c20fcc16b8aaf0b222a6c072871f02250b5e27986af01ca055444e815311be053c4ba81070aae0cec0a2815110c6103c4b2864f15e2158c45487ed148a21e400982771366248c3ba862f151e012c243851b0ee105860728155113a163c2c98aaf153600f427881610e3e022a0b0c155113a103c0f985490ab612dc3cb8a45025a0ee42e6805b07aa0e242cf83f9153d0396083814f12ea03940aa889d02a6237c19a855105a60b3c16b89f114962acc0098161136617cc44d860b8bda1a2a0b0c9f11496055444e815311be283400989b30d9e05a439881610c162da2043c1f3081e021a3cac40f0fae22a233fc40b007a1dbc3ca83b88cfb041c33f85df0be6053c0a8815314d6012c576814f02a223e4180850f02aa220c458855706761b7c32a84e50cfa204440b881d148a1a5430b864d0ac622a44988577160119fe2ef85f3020e155c19d8155029e05440a980ed01e622044578a6b0096198428682f51286242c165867f1022205c40e8a450d2a185c32685631152241c2bb8b0a9287054c0a88aec9143053c0a8894301ce262a2bac1070aae0cec32688bb02aa15dc2ba8b1f002600644504b1f829e054448880e712a92b862ee8557067619340aa889d02a6237c558c57715c129ae2a4832d0bba1a924b2c10712ca2ac21f9c107029e05441f9498d9bfa05ea4b2c14f02a22632491c107029e0544535896501d2248a516c6790bca28b2083c14f02a2041c5a64b1d8ba6170258ac3ef07592c4e0f985cc8fb307cc20787d8942712245094b118d1e189a4c8c3c307551916322857c8cb719142bf407780ee196c32b899080ef01dc4ba4b0d802a23ea585c01311e12c160a7835f07ce25b42b28bca960700544b6495180262542580c013121d04a6094840f03e61dcc192810f030a0d2c096812101b504a60f9812890c707cc244828505ae2c04094c129024a218a580c2d709e6103c0f98489050a1dcc091813e95e3053c4ba815106020be4025862f14d524962ab814f050209f44aa89630c261dd2348c5570676053c412881b0d2a185c32585f30c1e2bc2316c5570a920cec196862d124a192a340c14f02a20bbc17a89690c5e012a1edc14f02a2039c317804b02aa224420782c90aae0cec0a283430c9a28dc571898f0cf2158c2f98be10d02205c40c8a450f8a1a441ed462f8aae1524196862f124a28da578c681131d2bb6308860f01652506309894095cf053c0a880f301da196c485494782aa053c44581f312ed24ce0a7815112f203a449946df829e054436f494582aa053c445840f080a25dc2db89709163053c0a88153116203a445c42a382aa05140a88153125e251c4a28887116a250c15182a90d5e0a140f9840f15cb21e43f685cc931b2514073898c95c7039c279898e9177053c0a881531176039c45a4ae1802626ca56fc4b70da1277605b827713ba04c24bdc14f02a2198432b83f28cab053c0a886550dbf1b7c4bd4ad390fe1e341ac40f78e2e03da4ecc36d13b12b465db822516d9296607f89db89f60472492c5df0d4902860fe80a09133125c225488f8052000a43fc159000520c641a84b11cd520361d5841107591d2e3a587a5041a10ac10d86d3886e02c2296c52d0d4919a61a6838b06b1199e2208461086904be215880d0ccd00ce17982ad13b604ba00bc4a10aa215244478423002e136c26c803302a2053c15b8b7f02a2001459c814f02060a74003800916e219a45c3403394b2005e0aa8151002e0e940298033000a1b4c00b83cb111e1284712845716711b4e5c38017074a107c51c8032802f2b442d5801684db035c0068468802f223c0aa814f094200cc00480810386001c00b403390622c2200bc00504da2b4c21185570a9211a4019842d0f46377c0aa815306b6005c00c887e84db0cb419d826d0846155c2a4846902aa05445868bc5167a2ddc22c8253124900ce21185570a9211a40198bc5167a2ddc22c86d302f100ce196833b04da0554569842d0f46377c73a8dd902f22c14599803306b6226400a80c295a7115422b8b4695a30ea41d785dd111e)))) (q (q (q (ReplayFast.packedGroup 6 0x554443805f123a018449f810f125e039c162892101ca259408382c7122a163c450804b024a049c06582f30e161c4440e8a45025217442b38b1e821f0cfc19685bd03bd039e092815100ee053c4828155110e044c02f891d020e049c02d808b125e03bc1798153116a28340a28013002a244449c86cf01ce259435882850ed20b5440e8e85021e0c84094c151067e0cb434a86970c36167c493817f03c104960a88077029e2414083808b125e03bc50683350aa20492089c08b02a201dc4978107029e24140778a0d066a154408981258ca21a2c535804b0cbe1c6a089c15100ee24bc083814f120a03bc0a988b502aa221c506801312221b3c3988113058e0b1448a8163124205a45ae411382a6054403b88b50116055444380131222005449c80e712ca0a14358892f020e053c4828a0d01de1b3c1798145064a1da416a8729103a3a14087866b02a201dc497814f120a0bcc0a988b5020e0cec0a2832d0096179428d85ed0262277405a8269124d043e0a9815100ee22d4488893901ce259414284890fb624bc0a7890505e6041c50683350aa21a2c2f98a6b0c86012c28d869715f215c2073c15302a2155c57687748117054403b892f020e053c48280ef07e6022c277815302a222d40aa888701a3283400a8a1c8117054403b892f07e60b2c35780cb029e24141798153116a05544438107028a034432b804b011624fc030851913ba284c493862f12c9022e3288549065a053c0a8810707e601dc497865700961a94353859f011618a415140d182a201dc49782cb0d5e032c0a7890505e6054c45a81070aae0cec0a286831022206440d881d10f209dc142827d124e2594490862f0096146c34a87c50c2e120c4a0864a8197054403b892f029e24141798153116a055444381070aae051429e85370816103c202863d114224fc2c8858d07e6245c0458683103621e41408277050a244449389650aee18aa045c1070a92053c0a8832d0ca2195c02585b70d4d01de083808b01ce053c0aa8891117601dc06880cb0552043c57183f304fe00544bf8817148a0bc44af82ef12d2004c4aa82890ac615e445488a0821f041c04588bb01ce01dc06880cb0d022594244814f02a20bd402582f112be0bbc4b4815511220b242a481450ab6043c450840f022615642c98983007a13c409287eb030a1e643e2809307720f4c02d8389130a16f41fc412582aa053c448840f067e0cb42e88b130ace167c4aa812382fe0772089c40f007606c472487e30ba2004c2b1828912a9043e0a78155112205442c6858f1306016401e8b0881a305540a781070116039c44881510d661abc450898f0b1a163c4c18059007a2bda03bc155029e041c04580e71122152419681e703e6257c450831b02aa053c083808b01ce22440f988a102a207ac2ac85911306163c57183f3059201dc13f881901a2044a065c14f020e022c07382c9117605140a883350aa2032c298853508fa120c24484871312261c4b2897f0c5a249402588790d2219444bd860f0d15032e0a781070116039c45d8151019609dc142827d12d225944b1862f009603941f98ae312f609fc40c8811103a043c28989890c6215d41ed88a0821f05540a781070116039c44881450f8a103c34a88a10c2e15d2072c557066a15441a186110bca1a2a065c155029e041c04580e711220b2445d8557028a05442ad86d110f23a3c522881b1c8a00544bf80cb00260394087877315c613c431e858d11420e1c2b18086821f041c04580e7029e25544bf815511220b242ad833f0a5e043c2e688a10af2176c09183f30d0601dc2db85b90b9e2612091c155029e041c04580e7112205442c782110ab1043e02d814f020e022c073854902a2156c196859f07b226141fd835f1312144c16b804a81cb051404582c91d1e032c43c881b0da2291425b8155029e041c07388910a920544196810f012614bc01d803d0ab218f42c9859107e622843418b130ca201dc2cf86a6819705540a781070116039c44882c902a2102c207863d114216442ac803b10cd022e083833b02aa053c0a281510ab60cfc196815312ea237c44e80e50116032c09189650d6212240b085df14d6012c180851b02522abc09285630bb6167c1918a9f03f228642ee81e700be178c36889dd0e8a248c0e7817504cd0c8e0a28107029e25d40aa889d02a6237c09189650d62122406580e502a205842ef8a6b00960c040948aaf0a36022c2028061021e07ac4f8858f07e613cc3e288190d09043e3688773096e043c049416182a6237c091896509121ac406580e502aa22740a78975020e05140a883350aa20584557886302522acc180868b064319ac0254161829e25d4083854902a20cb40b0830105fa012c50c831b8b720b5e35385e50d5105860a988df0246259424486b10196022c0728155113a05140a8855b067e04942b185db02c221e42dd881b13e200ec58780590b1a0fcc279868482c3054c46f812312ca1224358808b01ca055444e814f12ea041c0a2815103d6079c4f88a1902c216442dc83f31536012c27986850816146c21841258d621f4c3218ab3100e163c43c81eb13e1048e065808b01ca055444e815311be041c2ab833b028a2bc40918afd0c9e158c0438125155d048e0838af10196022c0728155113a054c46f814f12ea05140a885df14d6) (ReplayFast.packedGroup 6 0x54c07988af0912055444086b10a920cb404487ed011a156416381eb019614dc27284e3121623f42c6890701221732065c81b029e05140a8853f0d06022c485408d82a205540a78881028a023429f840b081e23f42c88906811b053c0a880ca81130184083805f00ee03b40a7815302a203cc457828502aa22043588145011a156404480cb89ca138c485859311f902260838151029e017c03b80f3028a018435880ed02aa22040a988af050a02342ac8087009612242a4832d0112242c2c789070fb202462cf866b0d4d023616381eb10f10226030810700be01dc076814f02a6054407988af050a12240aa88810d620514165868310f220640f981eb0f8a241c2ac840b0b2223f2043c061020e017c03b80ed029e054c0a880f3115e0a14244815511021ac40a286610a1a0bd4043890b09ca0b2c341881910361f1443c840b081e07ac47e89070b221562043c07705ea017c286866100c2041c076814f02a6054407988af050a055444086b10aae05142ad808909c623f42c68593120e15640f982c7010e21e42b18565104a23ec34b86950b4e18641be88ff06be240a044c10700be01dc07680f301160bd4286866100c2053c0a98151115e122407a86b1141a051404488fb0dd620743d986970d2a185c30c8903011a108c25a85890e3502360a78151141a155c2a4846906be23fc2d6871a811705440aa814f1102102c20788fd0b1a241a044c07700be041c076814f02a6054407988af02aa0054440407780be041c0aa814f11620224074888b002a017c0a78151020e01dc2ef808901d229ac025850d02aa222c2738061116212243588145011619fc25984af0bc22f4a045c05f020e02240758a0d14390226083805f116228340aa814f02a2220c47c80f1002a02242718a1c8113017c083814f02a223e45068155110622c407886cf002a004c03b85df14d6012c180850f0be6018414284890d620514044808b100a201c3e288790816103c49689310b22163448b408b8fb60a1424486b1141a0514321857115f21f62044c15102aa220c083805f116200544958013121e053c47c80770bbe29ac02583010a1e018424486b1028a07cc0f581e7012224c448989190dd61f142bc858f0eb2206436f840d011901de0a8805f020e01dc07480cb1226055444180891262143c03088b109121ac42ab81450ab60054495808b0dbe164c49684e30f2a158c1c3408b80be041c03b80e902a222c40aa88830026243c0658913011224c420781f30a1e018414284890d620cec0a2833f09ca1e5429f808b0ac621e40d682d102d2247a065c05f020e01dc07480f11162032c271815102aa034444140cb82aa054402f810700ee03a444180891262103c0f9850f01e20184458828509121ac4506814500261f643ca86eb0f8a243c2b1875901160c94166808d1232169438d408d80be041c078806111620a14506833b067e06ac14486cf02ea248c3a780b7041a0952045c061020e017c458848902aa054403b80e91106022449886b10a1e05143ca85630026243c17e82f912320a24491408982a2017c083807701d222c4044890f02aa054444185570ab600544958579070d0226083805f01d205440aa8883002622c203bc10700be22c40aa814f111601dc4a8407d8ace22a203bc14f02aa222c08381510ab60cfc03b894703d6079c2ac895d0b2225bc205807d011616e42ed407780be053c0a888f909ce05544458061020e22c414284890d62051403b804b0a1a00544b68089011a01f4205840f080a25bc4bb89710b2216340fc85590dbe2574169868305fe2b0a03ec10700be053c0a8804b011a143447c84e700c222c424486b10aae152419d8145066a154419681530f8a206413f86df0d1617942f685eb027e02d4134846d00f9023619a85510ca21a2c32a4089829e055444581450ac615e4046407780be053c0a888f909ce05544458061020e22c424486b1028a01dc0448563011602363ca89768117152419685d305ad02260a781551116155c0a2855b067e02244bb85db0116167c4a285b912e21bac4ae8e3d00c60f7400a8353011902262a48145065a1f642cf82d680ef053c083805f116201842a4832d0952142c284897112e601dc04589770112053c0aa888b0aae156c5828015011b0e144b6408b8ab60cfc2db85da80ef053c28489730a661524196856300ee17444bb85d3011318cc3544077829e12ac0a888f909ce0cd42a887e3135e09fc36f866b0d15018602f81070aae05540a7815300c203a4076888b117225e403b80890eea2c0a044c061020e017c07680e9029e25e403b814f02a622e40aa888b0aae0cec00a896d0af61774326407780be041c03080e9029e03b40a988b902aa2544445406180be041c0308077116205540a88b01110501de02f810702aa053c0a8815301e6220458588ae80c3041c02f80610aae19f43ba807702aa05444588883002a24aa03bc05f020e05540a7815102a603cc4408b0d115d01860a78151126603cc484405f80ee017c0838151125e055444381f3114205440aa888703de24440f3891d03d624540a988b50676156c19f8015011a022449c8579035a06ac2ed81bd03ae2bfa02fc14f02a201dc4828153116a24bc083808b02260484073831f058a248407289650912036c0a880770116044c02d814f120a)) (q (ReplayFast.packedGroup 6 0xcb42a88335057a0782474c4af1aa5237e2c38ca8917722ec2c58587197122ee65f8589199522e657a81629033093440c47958f2a285a45ac0290242224476848b39b36177c6cb48b188b2092c0ab8dff0d9615846fb81450e361c2471787a90f72088450b89f9085a189c28780650cc200ca3b3c4bb0ece0ab2457c4b105561c6601481210e323b42456c9f90547116415148a98f461eac6ec875102f6027455148a1942e27e40328002913b10ec21c877291231c14062488b9bee1ee458847bb887a1eea443c459081e2ad2441c02b187921a635a817a90c7056c425ce0b103920860158c4a903b09240a2881b813a05ea317c1590c5d2066641824919c5205e1558d1282fb09240be481184922602402c24910d10f1e1bc8a1c878b0f141e3480382ae18ba400c4d713210a163bf87a9050a0d42299c53306a11fb60ab871a8fd716242b047e989ae0eaa3f1c0d901651f6608680b2866f161c19b47d78e7605ea3e9c43d1acd132e25584cb098213ba3e3c029143903ee07d80bd041d1c6638c80fa8f77116412688030fa912ae1d684ab07550c2e18581da8f670484735842a8f4f0d440d4842a8f3309247024797855635e23cac0f108591dd61268b108e5f115c349439788ae1c6c2b0878b0f5214f41cb842c8e571e5c3b847299952179465346b38d661ac42b7471f8a86050a38ecdfd041d183e307820e80e70f440394711887a265a386c36d0a5d1bee37d852e8e1710f419e468182421a02381c43d10951bde01280028a6b056c29a46f58a5e16e43c184a11bce28541d546df835204c2364c43d14491ae601286ce8d530a04353cdfd0c2101be37a806e8d2b1d3c106469188ba093449a46858a421372341c1ab02d51a0622e80c48cff036405f467d8e763752337c4d7075919567578a948c87092431ec18d0c672bd40b2463186de2baa317c0290e3518b61d786f706b118ae1b6878d0f020d643898a9485ff1154125817b05fe1cea308c18f0b99183e4ef87488c1326d41d545d187560db450a45cf83122af22e6c24902f516f606c80c285fb1e343d582fc8b77092c2d145b988ae388c29743c1887a0f022d3c379032e289a2d2c7a3100239d407780c486bf115c1af457b86de14c621e85308aeb0dbc1ac4567887a0586257802d02c115961b782de8ab312c42c387d08a7b115c1ae453b87960b7a29cce1b019514de1d683a909420ebc70b45358f4e212a299ca5f0ef514c61a785390a5f115c1ad452d8a82152c23543c7878e0d1228cc02d186113c608a80ac89df079c1a283df075113b6635843d18cd139e364860089cb112c4ad44b783fe080c02a44b5988610f462044ab87ca079a254c05112c2015a171c23d05c602b2244c2930c9d121e2c48a08890709a462444738dce1cc2236c3a90a3e1372234c84b06de1712218c80f06b1103e7038428881b0dbc35c440b8e1a0d4208dc11b00ad10163c6835a87fb318c1dec43d18bd079e1de81e687f30c440a143f382a60544055425782ca095c39743db8206137a1ecc1bf036e0b0a1e9c00b18350f064db834e8723055c1c2c02d0e350df6627858718a90d8e22a8996825704ac0d8436189ea13f41d5435f864a1eac3f4434385921cea192c02d00050c8e0068c1a86430894551431f9bb22ae218ec0d9015d0c6e37487dc86331244057430181b2008217fc78b0f520bf61ae83cb05f326d41d642df95d20d3a16bc34f0a720d6a16ac18d02f50b2e1b7834e85931dfc06542a99bea1d1c45542a38e6e10a2144ce7501850a161c8842a850308941fe427f8bf215ca13bc0d90e0509be43f86ca84d3162c62a4211871e0e4c0b04209875e20220f9c4ad0b161f420f7c2ab096220020f3c3c10689078626e804a83bf08940eec2ab09620d820ebce1f1c9a073e2488366835b1eac41741a98942069e1d783aa82ff10f421487a30f42377c6f383510e260d720b0c7a7085505160ad826e827f1ab4395413182b63a9a094c02b08e5049e0ab8df281cb07ac072412582b6223a091c1570d9d02260f9808880fb184403e4061852e0182089c40f1625043e0d48339034d041e28e88ac81db00b447440eb862a14b2074c2991041039e1d783a881a310f453684551325032e1bc834e8123174c2bf408d87ae07243a6408b89d20ee2044c40f01260824589408788ba0d6a03ec2e505261a2c2a5864e80ef13e43454061892a1eea02fc2df0cde1a2a025c549029e0544196810700be01dc07680f3010e012c04480610a5e14cc28588ff00fa242c1658683102e291416b815102aa053c440859f0b6e2c4c483407d829e05440838087009619ac19a855100f9022619a85510ca22b9c03eca6b0d1501860a78151020e021c025806100be01dc076815301e622bc244815511021ac42a48145065a022418c82f111ea034403e890b0d0620643e2840f080a241c47f85b9145a1a9a03ec0610d62041c02f807701da03cc0a7815302a222bc24480890632021c02582ef11ee0bc447a80d101961d0c18e81551102051419f832d01161dc4522809111fa03942ac858f120e1f6403e808c81cb00fc0d840918116053c0a8858d0122241a068c14f02a20cd42a884e509c2242c480866b0c121a2a048c15102aa053c440833f065a01f42e6808d91e2167c0914089829e054408380870096018402f807701da) (ReplayFast.packedGroup 6 0x3e40778d771b26002462980290f6519fe33f80ae8d4f063c45c44f389e61a9c2f28009187a1b646a047c798661e6468647b3832a2362279c5e509e61a9c3d280290f660f9c1d683a9001212841d78e190bba31423d9c00918aa313c1558afa8f4b201425a88d9013a205a353cd3309e6341436f80250d4d1b7e25a809d11b11a9e07a8bfc89e71794279460f805230f22d2c437043602ba279c0f90b4a13cc6a080f909e61b640048c3c89e7183c6ca818f09e5183e12482ab0db2083c3a480091bb2184462645a581f235e41558d330492083c3538d7081eb092449040f38dbe1f1a078c457049203cc2d280f501e2183a079c24908ae056c768813101e6201207cc0f9063b056c22b846906de10dc1ad85b90df61e3407a80f10e121d4410680c103df086c18e40f983de003c07c456782b636742b38d828db3056c45740f982b603e422c824d116a07bc20fc007188d03e607c8d7683df107c07c86d90f4a177c0778459049a07bc6a040ef88b2056c3ca89190e9e2ad407780f51cea1e8c21647a58f4a1e9e2ef8da08f4b056c25882ab0e320024629471783860f2c3db46d9883e03e46bb8459049a07bc276c5df1af1107e36c84ed087a03e447d841f0f4a2474683890b1a69107e21e815b0e2e1164126888708521fc445a87a3075e39d420f80ef18791e960ad89968e2f34fc21e815b0012314c01481250d821eac6ec81df0f32366236cc4ed087a03e46bb8459110e10a43d18d331cea03be50b80ef123113b607c8d751b3a056c22c824d116a002462840f98bca03e447f85dd09da367a2acce1f0a960472276c4af005a0aac47844b582b6204207cc5e501f111461f583ac87fb1eac3c087a682931dfc3d487a681f3052407c8d850bba35e41fe843d1b3d0ff6004815b03be1eac4478c5483bf0f9c21584a10759052607c81490bba077c1fe845108a710f46c0445188a2001c62443fd8556056c21183fd087a353c124820f0e9e00242b484ec87fb0aac41784510f561d441078249001230fa0efc2ab1b7a12d421e882f03ba1eac10d8751041e05c4124819d1a8905262ee8149001e00240ef843d07fa092469e43fd87ce0aac0f7820f089a1d3c1b3877f06d228541d441df855620bc22887ab0ea2083c1248c3c82930aac258842308a6077c0ce80070ab205241fe4559951607720efc98108a2001c61b81df18c5114e22989810556056c41781dd0f56086c3a88853041e092437b8bf488a70aac2298249041e1d3c3d48981105d12d668f81df1b79114e67e81df1a9103e607c8d9b01f2114c0078d7288a7114c21e85dd1b2d114e155882f0f561d4410782491a75114615584b100521eca07cc0f9087a11442ee8d9e88a303e4228800f08a20aac258843d02b6001c38c85dd18c511461558587141612c42ee843d0846352400484b5029300a447840f9936e052407c858708a103e607c8451801e35e207cc45308a2056c25882ab105e077409787a50f421eac35782d10e2e379c3a8820f017a1bdc07c41498ab205246c2455982b605242ac8d130db2242412489211816009435c8e1d0e760ebc3cc89b48db3056c3658e2f103a35022acc1490ab21b646a045598292250c484818d09e72364014800918a905260ad855881f303e42798351069e101c0a449b782b610a43d48561136e003c4a149b782b610a43d4856111f2056c21487a90ac2161c21487a31bb235043cc87f1075e26d662a841f1af126ce343859a935f174c2be462d8f1618b24cbc1611b05264e06c80d6931f38bc544486988aa21a2491cddf1bb20d6449181788ce70eb433985be8c130ebc304498b88ae26241cc839b12f926260ad86fd072a04c24c3c561050a1c6a4c2cd210b12347a4c1cd470b1235122e8c36d0e1a16e43c184a11bce1742079c70501e603122d2c4570b4a10b20f8c36d03e21c324c0c43d1ae925fe39d8a2092f717946bb4869881e10a43d187ab1bb21d444348aa292f3128458a49778c72160a4bac2490d8d21a610d820710d1103e22a840f1bf125ce0b88173033620a24b8c0cb1ae125be0138bfc92db051c0a580be8ccb1ab4357866491431c2471788a092d3116421686630cba3b4c107496587de1eda4b1c4a11321258663b858918dd257e1a383550739257601684af026125566888853181125462d58bee928f35e44a2c58b1ad9250e6bc85871ae5250639d85a8927f116444547958f2a1b3a49cc58b1b9d24ce2c4858b1b6924c60de8e38925f105c100809e925b0564649492b8b123592493c58b195124962e985809247062456b492190a61e1c105c21b0312082a48fc5891b111e5622c87070f521e5248ec459087a103c50d491988b209340ad8ed102621c146f680c501e62ad2445c5871115245e2c58c9c86e7056c46c88051c3a2874098819103260a9414f8373113b114c44e46cd8d9a381248acc551227177c628491184963812487c02317cd242e22c84291153092445449099a82161c69d49079b1e161c6c44905805a00a463349039af6162c6c7490189f2165247fc43d11f7056c0b048f791ee367a47ccd850b0e35fa47bc58b1b0120160ad880491eb02ec01048f182b61b14768813101f71c5c6f680fa8a3300ac28c46d982b609240c686d88f5f1ebc22f41df887a077a2e2c43d0fa10f0625883c0857b10f42e2870a83c3))) (q (q (ReplayFast.packedGroup 6 0x13a46fa8165059a2b4c01c81e707261f320f3c40903da0ee43cd87430361046e55b834503ce046a07cc6e70efe008407c834e8ad702ac05785010239145622a85ba83a306342b58164833f07440cf818686eb055c1ba893708ae348a287c1211082211c30d88488967143c6ad8cdf0966352a287c50f096212b466e450f91d23392276c4f7074a137a255c87d0c321874430449b90e621d432b8864887717ec2fa8858882f0b1413d876886eb20e442d80b710890be66e987491bbe021a179c19d02e10bc624c864684ef014c20b80790eed08ae2e985990b2a0ba427f868a843b009c1d983a0841f0aec183810483bf10f441341938d6e0d320c2c15900461b32049c1c91ac9017604985d100b903ce21e83fc80bb024c3d98093049201740c280f3188e0fbc1d483af03230de44758a2081e704c402e818501e6092401181911aea10f41fe8e2f0ea21b1a0c8c5dd1aee116413b890a80bb04c4049824900ba06541bc8a210e761b9c3bf80f5003e0d3401b8bfc80bb002407a8093049206440c98e0503921cec39c8e2f0d861b9c3838ded07fa06541bc801f1ba610dc02e867e83272f940ca837914421cec373877f003e00dc1a6419186ea3012098c0930492056409884b500063b4440288d902fa0b14382818f0322064c178896d16be3a3c1fe8e73087a08aa098c093049203cc09881851a0a33a40c786110d4e095c39d8e2f04361dfc1fe84370fc22ff401c8a7a830b024c12483e7075a0ea425083af030a25fa098c09302621aa421e853707fa12ac0a4c3e91a0904c60498159026234146ba86111bb21e9c3e64131812603cc0ac81310012052436581df19a630cc24d876683bf056404986cb0b0e1f743d5824901e60e240c786110d4e0ff412b873b0e720b3421b8439043a1c1c6f6820f0cfe10ec28a82f308b200cc15680230ec21d8c74287410c7e06c42e5856e829338bc30884aa8263024c12480f31a1a33c40c7861104ae38bc10d83fd086e1f8460280230012313a073c3e90cdd024e04980e708ae0bf4717875112e9039e0a480e7026210f429b83ef03bd04c60a480e7012602d40ba856708b222a421689790021039e1f380e701260f9c098845911520be2098c3e701e604c21b9c3ef0a6d077e05a81750021039e21e81df0f42379c0738350826313b41d683a90262128400b84cd075e0dcc226836708f6364c2ee8d9089db33d42ee8cf2876304542544149812605246b983b1087a242c4bd894310c50ec612481590ace35d422c888b09d9052600482490a1e10f41d886df1c0a052439d46df887a024c485809302b2314c2f28c550b0e212a1d8cc4f01262e7c0798cf10762301401186de8a1f024c0ae824901e605641c487c70fe238140e4873b0e723764361817d0e0e1ea46f687cd0046374c2c3821b058a10ec22c882d12a910ee287843b085120b62ee85e51b3d1fc662885dd122a24fc62947c7849205646278d970bba366445988a10f5625a436543b180120ec408a85530f4b0f0c3bb476780462fba287c0c5085a0bcc287876686eb008c627409382ea024c1ba8457049203cc17e87090ea20314107811f053a334c08584a10ecb0dbc2dc44ab9c5e1f1a1bac45704920dbc0c685a2827f144c09f4131875a0ea425083af06e9024e0498d0501de002425583e7075a0ea42508cd316ba342c61984cd08f60d9c226813100462542255c0ef0012056c6698c331a1a1f1c0e48e2f02fa008c5f786cb0937161c4008d1287630ec426684aa81271e940048249031a024c1f383ad075212841d787d7030b1dfc3d4834d030a10b20e7c49b039d0dd60ad8131143a0616226836906cd024e124818d04ae088410d80ef02b623640bd88b90e761ce46ec8e2f0dce1c1c6f687cd07fa083c21b809319e2313c3f080231809024e0778587043619fc05782f301b20ab4010801b0eca0dd402e81eb006a061404947e3804631423d2c0b5002209240c68257044a1f8c1f783ad075212841d787a50acd1f8e0c6824904ae08940778d750ace22c43d3c5df12851e9622c83728acf20746bb447b86f611ea1b9c42d0fe21eac21b837289e70a4411e44ef8942042a1d8c4ab098613ba1b9c2490e121d440f7c0c303de374a13bc437049233a45fe81150fc202b410d8276863b0454055420b89ae225a07cc0d9105903be18e80ee81e703bc2e8820b01de115c07c815b000e31341b7802901e5082e07785d101de03e40788d3881f705cc105816e81df13cc1b9800f076200b43d2888707621e9407d82ab01de1e9c2b347a581f60aac3d285e51a811e9607d82ab005a03e40ad86c11bb21f8c30885e50f491f8e2f28d948f7704343f143b1876234d40778d8287630ec436c85e51b090ec60048c4886e703e41b983b101f60aac6b88d771af21eec408c5df1ae90dce457841f06e50ec62798d6c86e713cc07c815b1ada00b425780fb054a0a7c6998d7117122e1425a88d906e605844ae827b03220ec444e417d82b605f207dc4af005a056c4ae86c501f63b421a1c343144113ce279800f102122d61b48a14902322d44088029123235da408c811188d22d6279800f116919fe10d82070cfd23ee1bc819714e923c601f801e916b204462388af8db217946bc481d8bba35d2408c00709e713cc408881d0012183c443c9191a7d2076699881189e6) (ReplayFast.packedGroup 6 0x782202c003080919fe2a4814f02a2154426c8104887f18ec21f46778f720b4232cc35900061e3226fc549066a154419684de8cab002458c463f829e054419a832d0b4225aa26fc2bf09be012a1edc63f0caa0f6c2f5815687b715240a78151066a154419682bb07b6012a32ac549029e054419a8551065a17bc2f684d90096041415f463f83da0cfc19a8a39038118961e88358885f10bc05641fd84aa1cc2000c00103f9188600086da86c700041b144878002121a30ec0010e21186e00089868c170004450460380021bda2fbc001111517d600087948b97000435c426f800209ba0f9c00103e50e160008384878f00041e345c5800217122ddc0010fd50e5e00083968ae7000432a456980023792039c00100e5158600085688abf0004447453980021bea287c0010a7105860008160864b0004192435f80020d7a280c00113b1084600082108957000438d4129800204a224dc0010fa112160008dea866f000419b447d800237a21cfc001073d10ee00086c087e7000435e437580021b121a5c0011da10bb600086ca85a300046fb42cf80021f2a14dc0011bb909f6000856084bf00043e640038002000a12cc0010df9095600086ce8467000438c422d86de05aa113c0010f0907ee2ab81510aa2054c2f182150bde12120f6c33f066a04bc0e085510ab60f240f683ad02a2054c0ab8433015907b60a78151066a0cb41d2804b020a0afc2f682b882d7000450e4159800238720abc55702a215440a983f3015a08ec225412f825e0f0c5c7412f8ab615441c483c9071204bc2a4814f02a20cd42a8832d02ae05642f582bb07b505662a4814f02a2154426d84d90cee040a0abc5570a92053c19a855b065a012c08c82b8825f155c2a4814f066a156c2a8832d0bda17bc26c804b02320afa07ec6dd0c81030e00087810efa1dfc3a887c90ac2083432c8602802b07ec0d54013833608b40b840018002004c0978015046217d406186470c96068c0b84015802604bc00085cb0846055c0ac8cfb002a05ac194833104b20a642f68219057e02ac07e800b001e3214237837482d7004c00085e3002a04bc32580c3892a252a00ac12f02ae34440ac8cfb0b96000414982331a1e26ec3258495001e341422a843d10d9004e0098015018604be2f4800081870564000815719f608c42fa8d3d0b9628342af8d3f0c7634e40b88173034610f406185ed0432350414e8a2306120acc0f68cd7089a12c4387812f0c3617dc42a40c38b960564000815719f608c42fa8d3d087a34fc211823f02d60974181830f125a395c2f684590b76350424d84290f4639d406180d9015e1404245844a82d705640ab8cfb141a20aa00ac015000208c42f48e5905e6172c506825502d617b410c817102e6089c5118d931b420acc1bc83c119e905ae000823102d605c212ac0010bd217d46ce8227800208c42f48e590b96108c506817102e605ac10c8a230612003c005846f03db12ac305416b833200041188e5904be05ac72b401582ae000400980150bc6343a00ac157002a056e0058c84802b00040ad8015043217b42f481571a22172c22c80b50be6108c003800f186611bc287860b10ae1a942fb854100be217a00ac1570002097c00a415b82ae00041198d0f0016055c00acc850b96003c2bd8d048027004c00a8858820f0dc42b9893d06b50056000823102ae056400a8cfa8027086c009883d059e07b405880ab020e03341458e52820f05640ab8cfb0436172c0008a0d02b617b410c885d0bd2350455f817102e634fc113829514461d4c176830905661d6412a887d19ae02d408384b110ed07b6009821b002a396405880ab092e1f9200ac0010bd207b2009c001002a17a400981ed82ae34442e584230016003c237893710e1004e000821b002a39642fa85bb10f617a400980a510de10ec6ce81ed033205c20f6c5cb08460004506816b04320b741618309001e21f4005846e8027000410d85f50b7621ec168801502ae056c41d80af04fa089c3ab834b08fa004c0f6825903360a6a0f6c001141a05ac10c885d05ba02dc1618307108d05ae000825b03d9004e0cc816b002507b650681ec88fb14042fa85cb0846036c23a844a802b086c00085cb02ae056c0ac85f51a7a16ec43d843b05a221bc052883b04fa089c3a987570eb20d2c00a80db0bd211f469f84290f461fd4312862105f6095200ac1591a7a00040ab8cfb0b7621ec21d886f0a02172c211861d1a66005443584930895005628085cb0846005441b816b0896154c004809e8c3b15ec2e54533876614ca2fcc5f902e1172e00085ef0b95186624c8a368c1721c442d861b10e9004e41d8837002621322fdc00f1a09143e000815706120acc183850f19a5172e00081571a1208c40ac8d3702ae3424305819d1b0e066c2e580010bea17a42fd8d8a8c17055c0b88d088bf73634324863b10b1172e0ab8d09043605c410d81571a1206242fa8d8b02b234dc2e582f31b0e00042f4848d1b1917e651181728beb178c00045cb8002178c0ac8d3702ae342410d82f3086e000405780b11b1616ec07485f90bf621ea2ddc50705d6182a2b7c2e50d1512ee20884098792140c2cb43b98ede1ed425d42e785ce07020f6c1ed058507f636d87d683db0b9c0b9416b83fa08040b541e7831e055c1b68aef129a0d6416f87831bbe)) (q (ReplayFast.packedGroup 6 0x162c1e8832c815702ac59b80c100162dba060c0ab166e052c0a6814717461b945ad818d00361b8c370877908761e0c0608b8506de15d41a683cb075e0e341d48b8c8dcb052c0a682130312006c371843b017e052c0a6801b0dc21e0c373873b02f215d40348005162d051e0a5814d087a03045c2836f150e0072060c0ab001a2cda05fc00d170902ae3728b5b016a03045c280bf0876003c0048b6f162e00ac0148023171a2d2c583805d022a2df41188e5701560a5442840bf829605340a386e31cea006c05f818910a2003c5be824916dd1b960a5814d028e03045c2800f16de063400d86e50e0a02fc50b8249175217a45be40c1829605340a3845706de030400e86e10e0120ae21e81f29053052c0a6801d145215d22dec23110a50b0e3a482c31cea16f22a4c303061a040a188c5490622040a1a4c36d0691209e11c812e85f3093417c480b86da29b23fcc5ab078606f456383ef0fef0e0c2cc47f1834205ba3f5c32b04b606aa3f2c5531cf501be011808500de10ea3ebc58704f91f4628f8411029d1f3624c864a83df1c146f681ee8f971ae421447c78fce1fe455a47b58052048422b88308f6714ac3e047a783ee069419481da8f4707dc0ed832903551e8631d8af304bd1e761ea858907663aaa133c28704ce0c9c11e406380c605e23cdc24b144110c61b88431121911ce239801e8f2b037c36642e385c602ba3c2c3790ec102e608280b902111dbe08a8897001202e40824761849610fa273c4e706a11d662c58d9e8eaf0ccc19c823c83270dbc0c681928dab0f3c36a85ba8eab0de40cb81928ea7063c0b24743875e1fa238dc78b0efe0d64389834c8e3311040a747118c021efc167470f875e11f2366cadd015919fe1d9847c89231244056406380c6007a330c11504ed195603b856f05d602c22fcc69b0b8116ce35682c50cc229822d2c00501750c4e18986a48ab7148426c4557852e04ba28bc51708021f12183c02b09090b96286880a817b0cc417240bb8532127470f40b9860e050a050c41d014102de05d80b7117e02f445e40b7816e02e44d640bb92a622dc05d894e85cb0ccc17282e902e606922a8ccf91902094c670454985b20c14097453d8ba616fa272c1650b4a0d3a26fc63f14d9132e2d982d088f71264209814e87b732c4647822519990f661bc8a5a878b273c27489c8869318fc1ac434584be377c137838d06b10cfe24a80b285bb041416e82ba8677375471a80c48193161c064433586620a3c2b5432d895a1212161c0ab015a086c21b88ee857f0db41a442b9832a123200bc0170bf10ade00b847a83f7005c4b941ed802e0f120f0c0170995055e00b83d882ab005c4144153802e20aa024c0170091054600b8754829f005c1a2412f802e0b0a050c04d0141046e1a880d59bce0b3a025c69b0b8d00f61e88eaa807718fc29e40178076053c0a88017007a1b3415b81fb009500f601d81e1002f00f400b83af02a500f65a680250076005c0f685570a92156c08d8b088077005c2a8855b025e0f2200bc0d5066a0cfc01e833b0062055415f8121007607040ab801713ae0ae215fc017007a1fa45a64155802e00f43f48b4d0676009400b803d10260ea41e58155164e00245dd823380061e342ba41558caa03540aa8457170d055601e83ab09420cec01284d080b3115c12c403d80b200f4519815382a2054c4218158807b0f6c1198017029e05441d98b5713661684272403b807600f2020c1af136500ee0aa814f02a2010447e803b111901060aa814f02a2010401f88808467256c02c86030f0210dc1a883b3171d01660aa815100b22c2200bc01709be08cc00b85ef0cfd005e06a814f02a20afc3668b97020a128400b832d07520f9c5c3870788ae1342196cbaf173e161c25542bf8e0e0cd419682bf00951c1e2f782328dfb12b437dc45909a100f60aa814f02a22564479803d111103de09080f706e9012e0258549029e05442a8810309b908ce19a832d0576053c0a8810304650cee51c8b0884670cd419682bb16fe012c00b84a101aa0cec19a833f065a2ebc5a682ab0466201458c80071cb51bde39982ec8dbf0ecc0ac41e1829e05440f081048dbb000c3c046cd89a61b3206ac0d5167119f612a867c8d9f1b841f944db8e6a05ea217c44d09a10e960bc826d9bb210ea06ac42f01aa012c1968335029e054408285ed057d09863c487b90fa90356002842f0bde054c0a7842f01aa113400680d704c22e5c5d58455170d035621785e9025e0cfc217833501aa275c0e040d582a6155c2a4814f04da0cfc196800b03b6136c0aa814f02a2035458c8b090d9e02143ce88851126229c02083a511491b3e0aa81511236225401d89e089b710bc2a4814f02a2154436784db056e136236dce0d05a11b3e2f7842e8c7f377c12f442f885e2dfa0f0c4d309ae0782097c15502a204bc02944d18d7210b215cc335065a1344025863f05711af612a8966885f1b3c35e814f02a2054c217800b0d7a081419d832d0bce099a02cc3db00b110be21780d68d9f081419a832d00960ae4366c14f02a20412365c7f70e911b1e0c686c583fa0592206c43d08191af635e84e48d871adc45546bd840a155c2a4814f02a6177435e46c1831a05e235ec26d06760cb400582668d73000c3d544e58aae154427246b784aa1d3a0f0cacd0a92) (ReplayFast.packedGroup 6 0x43e6aa8dcb182e31c404289f900461dca05bc00907f20f9c0e785bf0bae0adc2d586cd023a0d9c24c810f0b660c2c3d182b3043205bc10d80b704d50bc60cb8d0884d733043aa8c8c821f0fe42f8826b0c2a086c0878c9718462fac65682f100461af2087ce39021e02de05b8d09032e361a2dfc11d07ce170c2df86d3062516ce35281db0b8d131e26385b28ee71cec3788043021a0f1239ac3bf0e691b363b983e70f8216ac1d683a9098e12f41dd814f039e1b323b9c3e715b60eb41d48361098e1cd61dd814e8dd7094c37589f88e57094c55c86eb950a189a36dc0d5069915b63fa87c30c761be42b6868d0b9216fa08ec3e70b560472275c43d1c2a13aa260c3a70052183c6228c4b00ba306a1d3cce718fe33b402e8cd683af06542b8411d87ce047400681d70cde0e9c1d684c10d99075e14881d68ce71fc40974505831a059208ec3e7023a0cc41d380af039e003470f43a787ce0e9a08ec3e7023a0e9e56d85eb06c2177c225411d87ce19bc05780b1039e078408e89db0a0a0e9a15bc3e70f6e14f42e986d3056e19cc18942b787ce14f436983ad07520adc31489ae8da70f9c29083ac8d7706640cd812e8d6332dc21e8cb48d5f0d84249814e84c309844cd45118b160bb2274c35b0e750ffe1ef83fe88ef10f422c87ca8117022c16741078c7611740cb810687ff0eec1d4435b80560952045c7810f1a0db41ac835b152a19a41a7851107fe022c27484770e551ab601583d10cb110c60f384308d33162c5ff469788aa09f43d488348c030f443ef42fd88aa0bf213cc4d7021503f630082ef04f203f22fec6af0d6217f2343c02b0cfb0f44119466b884a0e720fec1fd141d19561e188088ca71164349464f8052048a19dc3c3013501ae154851680d30de453a406580ca0cec06289350e0a01a41a5406580ca1e341ae806b00ce19f2032ce2f10fe01946ea455b8c7619dc31140eb81d6040c08584fb0ab5193640683ab077e053a1f6c3ed029d191e14e87c68c5b0fac0a746078496181a30fc459049a0312303c98d13411816125863c8bff12b423a45db832a16a22d9c4bd029d145e11285168a4f00a46254525804e0ecc1e34517832e0592286c4f90ca90c46195831081ef00a407b4507816a206227fc3290fd501862bb806089db147c27644e589ee1f4224ec0ab17290cb61968b84892318142ca448f8e6a05e2245c5250a4e171a23ac6db08590c662458318878b122c248433f844a103217dc80f02c50bae28882ea85e3330c1258cac85d711e41aa840105cb1ebc375429987ae161c31f835c851b13240a7424f86da15cc316827c8487009c0f5c3b3073d05b608a805080431b846fa8de700420364272412d832a0dc422b852f0b461e0c12782430dc237d43de801f121a05942b881eb025a0b3456f40e98d0e165a023c6ed1bce011c1a8810d0da5018603086070bba05b2030c0e900c202ba138c63f010d05b60b680ae83f31ab4530416d893a0a64326414b8392306a09fcd09087a343a059c225059e1efc2ff407d827e179409f807d0bba03a4059833105d60cfc32740b381d201f434584ff0a0e02ca09fc13f0c0a192209fc67b0c720ce4198827105320a4c14b828d0bb616342c7859f02da181417886470a9611d424784950d16017c328866b0bd617b43368699027e052c0fc8a4f14a60d1c52a41f985ca07e453b8a79068e29f2172c9cd13a60d1c4e141f983d2057c0fc8aa7152e0d1c54e41f9840e2d94736414b8296236c46888c111c2057c1038b62827f20a417283c5027e07e430f8ad117b907e60a588bd11a6235c0af842516cd04fe166851303f207a409f82f514ca0d1c53342f58d5a0bd4329841683f31ab417d86971046209443c81e303f2143427184e913a114364e584e1138d07e635687c50a2e101c4e281f913390bee17a82fb13510f1628986ad078a1a5c41185b30a1a269c4d284e3080e1f122d9c14b11960d1c466450d83d2144c1e28697104a1ab443c82c70032231a1e2c2f505f62902172c6ad05ca07a42d98a5714a2233c524850d09c6101c0a582f5058e1dca172c6ad135a27241e288bf13aa0bec203814b05c916ce16681e902be1aec5348a7f11aa0bd4286814b0b651aee35682fb0d762aa454c88dd0a1a138c203814b0ee51aee1038d1b1a3210f421486bb0bf920a6356882914e229344728a8d137e052c0f4815f1cd920a635685131052290c52389a311920bec16381e902962982414c82d136226ac4de8829138120b616681e902be20dc4168a6f1062238a41bca7311ce20c60a5813e905b144c2128d2916ce187c53182f50b651a6634c8a0113f60d1c50246998d32279c4f989e313ea27b441489f68d331a64462801913311a663568513105a101c1a38698905b27f44ff89e913de2794414c4250c3e081c6d7469993d6230c50182fb0c3e052c27186988e0318143454633804e11f22ddc18f0c650e8e3c585ba845f0ca4198822f057502fe19680be80ff14ac03f83f8865b1c045a5814b074605341b7801d0dce02ac5ca827d10520e641e5832c8e03052c1d1814d06de00743708783005a2e3438086e5879615d21d1c14b029a1b921abc36f0cd20d5c1d1844d09420d3c21b84348e03052c0a6836f003a1b8c3bc83a9075e28ba372c36f0d9e0072196c7c11719051e2c5832c8183))))) (q (q (q (ReplayFast.packedGroup 6 0x14ea45fc0ef1911193e45f80210c9e30ca389c7130cb1230e0ca80689183341405b8d0c917f22dc07780211a0a22f60068c84916f008445ac5ed1a0522c60028c8491530dbc38d48938bca3442394c0091a09193e01487288b9b177c09f452787ae15d2010c5eb1126149c010864f000a06341b7871b0e76173464f48938bd6008443bc5ed1ac11ca61b7822d0e262b4a293c5eb0c9e0084293889285ff0ce417140218c9e22c4010800501e219440c682ff0e510086458864f115206341b7802107e600a443b48b18c9e22c422b818d06de24ec459c0210f0522c645880050bda3262458c64f11620bf42f68d6901e617746b348b18abe17b462248af823e035a454c18d05fd229e12586bc914b00145f348a18bbe301a44ec43b0dc606341b781fd11e208b244ac18d02462212449c87f04aa10ec3c6873b0dc6312c447c18d00c715d41b78062911b35846c683211b15222e12a874f18a631141908c509113177c6c84887887a244a43bc5e518a5193e3278877001200342ef80b7084605d40718887098317b42604887800603cc62888611b2d221639d8abc910300940148be485530aa40b3487b844a1b1a43bc87710f6193a43ec00301e521ee2ef85ed13220f0c336859b035e35d46ae822502ce1ccc07946b98d7210aa43bc877004a2ff243bc64f10eb000c439c0f3102121c60028c9a90df10f4408486d81de326a435c00918952196014875490bb09b40bd464f90ba17ac6b780091896193c0c6894090c3063413685a890bf35bc05b8d8890bb216c05b85eb1b11216e2f58d6e90b310dc1a1485787320e4c577408d88aa023231fc63f0ae921560138bec909b09340a240898112007a425c5d30b2d212622c8282904b08940a245b380061e341f98de706da19a4255422999d616cc4168229000e20f22d9c8250b6608a46758cd31092001c28c4849905a1fb22d9c5e50b65210e1b687ed071719641c5816a8e4b0f2c1b487248b67210c40c822919ea33ac416800b000e16ca423c3d10ae916ce6748c7f04fa16cc3c587e680bf017c10c481f903e097a422c35b04f9210e007822890831f0c12f46f78dee145a36ac3710da91a5612a8694907b146425547d18b1612aa114c8410fa208a467585dd105a33dc256883c818300ac06042fb831e0db41e7835903ce0bea420c2290bce33b2418c21b1062255a414c5df19e51f462f2822886031b8c18044b3831225da114ccf510521f442118ceb0452339425985ff19b60024617802b0df6003463e45ff8b1617fa142c7b715262c72114ccd310521f446758cf71082162c2888e2f059e37d414285f3031a1f7c2828a0f157a18d41228251059a08a40f18b5516a639ba420c4ad0b16178c41ec5c519e517fe22a85fe8fa31f4467a483b835e249445a81f49073070c3f74837843603e23e8c8290fa2335a418c1af02cd1f4667588310fa120d60e181890fdf2c74048868d0c72188a3e8c82d19a60bb43a887d10fdd20c6675882d19a61f7c12585e319cd20b62c58cf690532064412cceb0bbe33cc411c43d0c37186c10881590736385a40cc5eb19d9203e129854e901b092c112818f04ad0a16679843d0fde1d3c14282548fdf33cc1908ce68fd7089430247df831a153a3e8c5ef19d91f1e12681ef0f111f1622a893a8c33249430c80908d3f1a7c58e45a388ae09242d147bf844a190a3d7c45506e228ac4cd45cf84961af412a821b0e76173c0b842898662395a068c36f01a10066112824d08ba286c17c82570e92006414447a38cbe189a3bdc93b101e14123b9c63f12751d561368e048e4b26bc29e86390fdd1c761e582f08e331c740bd47118496092465e46d38b161b3625686328d470f3c12142dd85ba042a33dc32b06660aea316c2d9057516fe2db86a28b6730c41e88cea8adb0aac61845479936002460d44c7887a1c42231c3e10c590fe633d859487db0aac10643e387c60fb2174c5990b2a0ba403b43e7831229d21c3c3a907560f84263431f882213f438c430b89ee0c2a15bc2b71ab90c2e27e8434856f1e5c674426b816e35ba0e7c751156902de1f385ab039e02dc1f383ad09420da41b3844d09a20de413541cf87ce0ea41d7800f0012073c135834d0ef237643e182b700460bc461e42b785e22fca135c009056e31340118c02839f0f9c1d483af02d506ae21b81ee823b312c2af8cec816f0f9c1d682b7016e0f9c56d83a91cc20d9c28e8734821f003c69b40b787ce0ea41d7800d001e1b3400485ab056e0eec0878735016e118c1b38369023a325c6118beb198206540428a5d14f504761f383a9056e0eec0878735016e118c1b38369039e16ac1d786cd001204741f383a9075e003c3668a7b0ef237643e1826b035628ec178c54711da075a135cbf90bd228841248c0c835729ec3bd86ef00460214021810d0159047660b8c71004602141a6877b015a1bbc0868042821f150c28e838706cd02de1f383a90b7e16442eb82b709ee0ebc006800f0d9a047426e8735039e02dc2e386a5065206ac0b780af043609ac6c38a7b0eaa0bc43bc8d29063e340205bc3e707521cd42df858d0b220adc1d7800d001e1b340e180b7021e325c66085470e4a29ea087c44d07ce0ea42df8591056e16ac1d7800f0d9a0024087837914f61de43718dd90a8e28ec5fc8d5911f615b46808e391aad) (q (ReplayFast.packedGroup 6 0x843bd8d7d0c221cec004878b0e1a35b201ac0350156149401380f110f6222201ac4270156063c0108379008200d42d38163006e11ca01ac039006a29741a64041878e21ec0fe83af00823602055c7cf01e2015c01085ed00b602ac5c08d631abe063c0048d5d1032009c0964819816a095439d88c68f9f17b402b8475800a32621fcc45508e90846257802d04220fe4268477b80420e6c64e470b8c36357a213c0f1004235f21ccc057001221c2078c5eb01e10c064c583968327009c5f340f1873203c402b8021084e1f3c0c680091ade0dbc3858c010ef60ebc0c9834d04361de4180831c8f9f03c402b80090f9e0dbc30d8437087a1c2c450877b0fc20ebc10d81928f9f21bc30d47bb876621bc0ac44279af600242138d6c873321dc07888c907321a7a3bdc18d022a202402981af010611cc50743998bda015c1cc8bfb0e17009c44e43998bda001464c845708d2034c3bd439387320e4c318469f80ae17b434f46bf83da1a8e267813b0209034e21b80d28d3f00246ae466b8b121a8a1afc02517fd03c62f580f083a30dbc0c681d102f2086c07c873a81e317b4010822901e235ec0168d6106be222c192435f923e1fb2192c0030f0215a43e786c481e30c94010822906be03c40b0895d07f300b443f87810f261e34257826f12be19a21cec347073903c61af8325004208a402b80f10bbe12bc0048d75044a10f470c85d30d7e0ebc1fc40f18cd600b4078887b1b2d19ae2f9800910210d7e1af83250042109e2ef8d81044a063420644258bca360a154c22505510d7e0108057001235b2192c0210452015c1cd8425095e00b40048325042210f42ef835f19490c96257802d19360c9437d87ab1aee1c2c40e44259abe32740048d6d0773178c2bd8d808737001402b436b87663862108ce1710fe084424287ab0f02109c1aa834e8643115c09440bb87360e64713408b84aa221202bc08b00ae02ec2f58c4a8177221c30d408b9076015e010832104520dac46580bb01160d6c39888190056233c10d81150fc210dc0ac83af00ae06bc0b1818f0bd6361a045c7bb0ca22e345c88d7d031e022c10d87e1086e0ee4398873b02c6013c55e85a9035e070c6c18d7f02da0e0c2fc408b9afa2e445c68031084a19ac6fa8733011635b205dc36b1196008419082290d3e00ac1f986e100061e341ad873b1032233c447821b0056000c3c0835b0e6204543f0831d086e0d441a783af06d2015c0d781630312216c00680bb0b05233e01586c6903300ac1ad874f0062194440c821b119b1f8421b861a903315a436286bd041a062c12382c7036228d4156469f80421a7c3ddc5eb1af51a7e010832104520dac4658651171a2e443dd821b0fc210dc1dc87310e761a7a1dcc77f0f520d441a78429077210aa34fca0f044a360410d87e1088e11240d7815f101205b40bc85a9157a10740e18d7f1b061a7c0a747bb8cd635b4282872d1bbe1b8c6ec888e8cd700343218c9c89df047c27744258ea635f21dcc50909c611e420383b886d7232c0108321084a0daa270c3d10056186c00186ad02521e4c1a3866a86d72ffc1b585eb18010dae0158651084613845fe86ad0c360d1c1b544e184aa1d3c2ef8c07050200345f344b9801a327a212c0211196206401183f30dda1b841d98159086e063404286c70036010c10d87ba86d7127423f80030f260f44094836b073a142421284e109722e6471f48198046206436348998fc2226418e48cb8bda232c2f58d60919723242f685df1046359a30cce970c31232601088c8864317ac19048c78bca231a464c5ed1abd231e6b48ab9193122e64888ca6911b32741408d808e6f1cdc55c483b804231223e7c18910750c8601083210f9d222e11288b68f9f24142f685df0bca1f3a190c021064231242f685df0bca038c28c888a907f003464e432180420c8240cc2250bbe3602190c5e50bbe17b4014834b1c1a095439d83211032063455e870b1b3920663858d66864300a412a874f1abe360c1908d808f9f09543a7888c8f3b003460e426d84da1e6a375c589095516c63ce85890f221f3a078c5890fd900862f5802101e234222d6c08506e206541f4c83f07e504c60c688b880430084098866f07d21fa42f580f1103235ba260c5ad0b621baa010c5eb01e20084260880119d9130607884c10bda17ac6258d611802327c310874f050222de2ef8d8a898313041d3813090330f2c46244c181e217ac0068d6e826303c4010881881e304c440080f0874f1fa41d7866f079618c2078c0f119a603c41d380f1026213042d583cb1322128471388b6917f33a405b8cf08983108c0ba8ce9186202dc6788861001a1302458c05d116105260a4866e826322fc33787e9079604c4462c3af0c6104c609888bf0cde0fa42f68005193601746ae48bf826203c41d3c5ed084605d400283a6905320fc3c1413190521fa41d7866f079618c409848b78bca33d243ac249030904c641488b7117e04c443a866f09ae0f9405c810d183623145f34875983e21d45f448b7917e20a433784d7116e0f9405c810d0bda2fec62288c58fd20ebc01183750dde0214021482981e22fb40788c310046000c0798828917f003445bcc4717fa21d601188748c9f008c00140f18c9e22dc01088c5001222fc0788c8483af0dc40eb48c5800a193a29dc53706de) (ReplayFast.packedGroup 6 0x32620b85ef0c7a0a042f580c90c4604b42f38d831b0a357c43180f50b5a188434c463d882e17bc09685eb050236146bf845b1abd188e09684270bde0a042f0812d1afa357c3c28d808c2317ac62a4607801e30f22fbccf710ca366a213c5e71b050a060968426819317bc09680c9050202dc6af4281825a032405b8281189113a635b8df885030a04064812d016e20fa164c0351b090a0606480b7025a341c14080c9025a13a412482c90bce02dc6c142c9816e063430286070002086c6c082c917fd13a6064812d016e109e0078d34850304b406480b71a0e032405b8229084e141c01a8029016e04b412a874f050217846e44427819202dc1148427025a003c2df85e71aa1109e06480b7025a003c2f58d52873707242c3863480ff01fc085417d825a3122064c0c91aca032462280c91a060324007817d0bd635ac2748d6b0b0e109c1cd8cd88193003c0be85eb06a603244608c331a2633ec22d88bc8b7f00a415584448193003c0648d3b0bce00342df8cc90c0a08942f08cc68b7f092431e82250bc2365a2b6c00d1945141e01482ab10090b562c3856d1415032600785eb019231542c3800d187a097c6ec82d48737134c04783af0aaa10dc21a836586ca1f0216acc1b04920b52064c00f02fa0e6c064800d0a0e324c274c58709d1141e04783af09a6179c22d85871a7e097c2aa868f049a1fd421b8627089a10d2064c587001a0324274880318f903262f385bb0052141c0648cd68b77161c3f6439b801e05f42f5839b0b76134c2f38da11a82092c0c28991181516ee6a08cf7049221920c5c7cd0afd05f6007812d031616ec6938d1717e230e467f8023039205f40068c8a8b77003c2f5812d0b7604b462485bf025a003c2f585f71afe04b42c3800d09d232522fbc00d197d16fe096818b001e17ac2df8c3f18de31a412485870fbd16fe0968d7f025a16fc2c382ed095638bc011879917ed16fe6a98dc510ea30520c5c12d1a0e003c2f5812d031616ee6a18dad1b56315c2c381c9025a267c6a1451184a603220c5c18b082d13a60e4899e882f04b441f418b8062003c2f5812d09d230fc5928b2318de31a41248587028a1c8c255854f05560a9c017818b082d13a62f5800f025a361469a8d7f08b7092406444458d6e2ad2213c5870abe0bb219ac02918910c8e10084a8838f092c07d412d866a0c8c2f785eb066a09a40e3812d066a12ac62280f50a4900560b8801502e50cd62f585ef06690fc645c8ca287b703541a74335866a21142c5839a866b179c19a812d0056071c1ed87d11b410f6e01584b504360d6c39d86b51571071e2f581c686f716242c58d9a866f162c6d041c78bde071a164c4450fc1071e2f085e7038d07e6164827c838f0cdc09681c7001a07e449982ed1c5e211462d8c59186a1ffc60e41f983f20f6c1c488bb1089071e19b812d038e0dec62d8c5918ba30d40c785111c5e2ae43ce437b866e071c096800d00560dec3e88d1c86f70dec0c788450b1632cc6db84e915710dee01587d11b65071e19b800d038d09ee2c58d12838f04b40e381f9884e0fc42c58c7518f21aa461d41c78056167c0e384ab0b1633446488cc5101a333a0e3c02b049212d4402835b08760b1439d87fb1cea25b425588d902fa162c13d81e5038e0dec6958d2f1a5a18ec3ea862308b607e21bdc611044a373219bc5e7001a04b41bd85bb066e0e241bd85bb117604b44228c2b18521fac60c45bb86f604b42dd8933108a316c61a82530fbd16ee1bd812d07120f6c2dd858b12c116ee1f8812c87b709240158755096a3434112893909550dee1bd8c9906f604b41ed8427985630a460c8c2d049608942c5814487b70dec096802b07b6092c213858b19221fac667442785da097c2a78e2f0fea062441c8dd487b7323c1ed832486f704b41bd85bb18b631742c5851104be38bc3fa84268b770dec096802b0956162c6db835b0b5b1cec3fd842784a627e441a8ab886f704b41c4837b09060fc6124842686f704b4015835b0e76092446c8dd50312070c4928091163a1edc1bd864b07e20ca43524337995e30746598cb107aa072419b4525804e00ac5f24473904e05ca21fc58b1a81109e0a28c51044a30ca1cdc00d19510e662c58d94866b2114188c58b1ad507be12681ee85f706841d8412d8bd604b2070c54b01c10bc601185ac852b0ca41884257852a0cd2108c02d10a9074629485be806b057401a412d801e30f46a0802b0fa103c612685f681c3045c3b540578042341a025cd09006b17ac108839b006a03c40108c9c806b015c002812d006a03c407083710096329c125843f0bc23292025c0f1025a0bec21881d119460f2c0e1804a825b0e6c07880570012326a01ac057000a03c401a8c9e81e3038401080b50c221ce46f680f1025a1784446412d825a03c607082490b76086c35381af031e2364354803500ae00840168027045217ac6c58c010fc2202408a84470d7d03862f6869f0f9e03c46b1818f06da03842f28d68842300d40788d86825b00d40108d7a81571cec3ed82f08083009c6014035825a063c0208035004202ac108836d0c3608a421b843d11421f8410d81650e5a1cc46fa8ddf0efe19a416740ab825a063c0208035015600841cc824901de1aa412b822904362334450412d808203c430d843d1111010605580f100ae))) (q (q (ReplayFast.packedGroup 6 0x268411f83ed1b0a061c00581c300e632a2152c00b19450a7e03f80f7045215843a781250f0200a41a9832d08d2089445589a10ad21b14152829f03d209d42488d7b17320dbc7478a9110cd11a633e8d8081ef03dc2f0846901ee01fc679800b18fe0064279c5e719e911a603f80f70bc20494014822d075e204c3c6852706961c142b0874f0e62002c23482250a2e059c1f681af1b2a07d46cd4469994a1a041a3c5e71b3903de07b8ced01ee01fc0058c7f0af633cc13b85dd19e909de234843708ae1f1c3e24121845a06a438340f780fe002c1a38029193e08b409083af07560ea425083cb01ee01bc086827718010d1e00581250f1a13cc1a380ef0f8a1b9e2ee8ca689e704943c08491887a0b2a1a3c0ef194903b61e880ec80ff17ec007807f1ab906ae27884f30fc101fe007807f188d057e4a384aa80ff06ac007807f1ada251c422407f82be178403f81ab078616ac4c8851f0cc2137427d82768587093422c82c31ba5057e007807f02be0f0c2d5866119d1057e0d5800f0f2e00a43618d7480ff003c5fe815f0046003c0d58d6f00fe17846ba407f82461d3c11286c313421b14005829d056e08fc0c484d3030e01fc1d6415f801e20fc37380230246000c43e8d750fae35cc192821b02be0d1c1fe415f8ba606240af8091044e0ebc2484347886e008c1f986ed08761b8c042881f00360d1c06c87d9008520fe00781ab1af11b9e0078bfd1ae21b3e01186ce806f0de4373877f003e00dc53d483b832e207e011881e9073116431348358fc2125c18e481f810a0fa20d5c1ab001e35723ddc023180106ae00785eb0f76311c6b78bfd0016326c0778ce9022a06ac6b6881d89ae19bc082852b017106ae0058c9b005606ac4bd47bb801e17ac6238d6f0046000c3dd88731ad91eee01187ba903310dc05880af021a0364021834700391b3e36788fa901b002c64d48038056311a3ffc0c91a091fee1b78a908daf0f3c36b46998d3230523eac13302051f3e46f8ca28f971c746b247b19b42161c6cc47ad9b3e161c6cb40d581aa29ea3cec4af06d51e663ed8aaa8cef19dc31341f1887a07c23bdc57b1a1d1dd63e28d988e270dbc389822c8d531aa4678435f805a0d7a3b5ca7b1ae11d561888d5e8e872fec0138d5e8e7f359c2bd8c988e3b161c6b5471580763482363c37b11f11afe09d84d885130aec16c82888d6f00ec682418b8316160235ac36f010d1aa62c38cf68abb054c2cc44ef8216157408244e988b213a427786fa8d4f157c0d6469f8b92255a348c36f0e361f5a323c45d0ee90d5e32383568c3f0bf4384861e8d030934340404b80963402289c54b0a861362038c02300e10d5e4be84ef0d2100ee01d8d0c81e31e343c9878106ad00ee01d85eb0076144c2f78d131a06179c6428d1108ba03c2289c00508be30cc1d1c3d70c7d044e1b7811284b30f5c12c403b9a1a34242898c85074615ec6878d070076178c681403b8af6343c353836f0a5e377c077803b19a60f2c34f46a78bbe117a34fc66f08be097a289c51307470f3c1d185748a270dbc34f8cd3048e144a34fcd0706de1a7c2ba87831bbe379c12f845f0e860d3234fc3d70a2519a60b6807507ed144e0028c3280e30214038843a848309042898d1f19fa00846928587118119960ca87ae8a27340c2f185ef1a12342c09f836d132a11542f48d1089971cd41c3445f9a26161c68644398b3e2302141c3710e3a0d62120c2411a0d091e1eb80290cb10906685824f1a09081e1f1814d8e6a0ea2089c71b04f9036e06983530cd200240068113031a00d406d8c7b19a200ac46c411381a60e24125861b087a06343ef8abd0e760d6c08940db8c3610e40c6858b095a0b3c3ef827d05a218d43708df5048e092412087a90f5a141450782830442081c0f184cb0cca144c22f87b10e2a21e406d814d00351a3e256802b0df519a600780d3001200344418d3f0356324a31ec0270955102601682548227244c24140e5832e0de44868a7b003e15c4072873f022508262e9840903e9034e0648d09019219a431e8d3701920e2401a890301a6300401387ec81a7032406980091041034e0fe80d3035e0822069c6c701a60562334c0c91a120e24114863d019200b469b887b006a362c6c7834b055637b46fc85dd1b1918f60ba80c9021d18be34784590e5506ae1268459069606ac3e54623801e335a0f7c45903dd0276000809d0d79181e3a8898e85eb032469b41e583ca0bd2064c009019117de1558d848b5b162469d45119b06009c604439986d20e62283c02717e513a6448834a89671a6460543e5832a18d21ccc2ed1c5e094c55c84b3103d0d963db83130a790c7e34685c685ab0e646be427b84f6341a064c5ef001a03241b280b7189e0d946228365063e0f9460d85eb18aa0b5461e43e586ca05d4303436589d20d9400683e489d3003c1b285eb001a032405b8c93194632a42c3862e87cb0c7c63f43658bce0c7c1b28cf50bd6003c1b28d690052032405b82550e7634fc28387991ba10d9606480b70bd6003c18f836519ae33dc2888cf086cb003c18f85eb019202dc01482550e760d94698809313f10d9612685bf0bee350218fc0c909a6023c1b287c1086a0f9418f436586ca032203bc5990b2a06ec03b441780462fb2140c15902fb008c5f940c9819205f2096c2ab09d1) (ReplayFast.packedGroup 6 0xec2fd41cd87ae15920bfc7d7195104a62f48d7681fb032464d40b58bce35da02cc0190bde016462580190bd201646c6817f016a1174094805901fa35ea0bfc059064902d60bf805980b202d41e9405984b2073402c80b5003217a46294059872e02ec37d839500b1096605a81ce839b02d407e8c48816b00642f481cd04b20c8405a828484b309642f4801884b302d407e8d82839b02d400c85e9081907060078d6c833f17a46c140b5816a115409480b501fa0064083c3b9053d02d607e844f016a1112078c5e31b0102d605a8617001e03c207ec01901fa041c2f48d8c820f03f4192801901fa073413586170bda096422e85e3020e361c0cf85d306de24ec19b82d70f0610dc6fa8de710620d3410c87e1075e0abc0e081f484b317b411f845d0c2e178c03f8d8b04c2361a0e6c0fd189603f400c81cd0bda059a0e6c0fd02ff003c6b740fd803203f40e683d308ae05fc2f18c50839b03f400c81cd04b20a6400585e9194d0a6622a817e84b3178c17f41cd81fa115c0bf80fd003204840148023039a178c18d8c06839b178c67940fd81fa02dc623844f01fa02dc40680190bd202dc6bb80b708a233a40e6802317fa178c6ba843d0ca614dc1d78660839b11dc23440fd889e121c00c80fd0bd20df40e68c5281fb00642f4844f090e096407e82a484b3121c22780fd04b2008c14c845505090a661eb82991c4a258c6054259890e113c12c845509d103f6293856900463664068836f1b2e03f4138456980061e343ba452787ae115c71284a1118a0eaa243c0190bd2113c0078019101a121c20644e98b763682243c00f08b2250c30e84698bc635d2228c4590052134423b84b1001e178c6e1444f8bda0062222c00f101910360078d7686af003c40843379b1a04743c68086820f041c6c543258016327a0e5c78d0ffa072a180c92719390b1e19b8d82850b002c65341cf801e311a0a1c523028503c66bc8d771ada1a3c64d407f8c320a12033c02317f9006600c8d03003230cc00c81cf00ce01fc0788d06839f01fc03381df00ce179c19280190016334c40b8029039e32442228d2e839f34442df8c8480cf0064033807f06023422033c07f00320c94684815b00ce17743bd4067858e34440e783570c3e093414e806709d10e8e22e86cb15690e0e16f83cb0a6d0b1e05a82c6839f073c17e43258bd60c921adce271a210c9603f8019064a1a1c68343259a12177c19287e90bca0ebc68884550d26343a192ccd301de056a180c4e11a0d0bbe684880b1a150b1e6898d0919a6321415587b4855b2ffc2c48c0485531c343818db084ef00ac6bd4275805233b2134c4ab00462fea100c92b1abd05964408c3080ab360c2ee8d8080330064622807f0d0e01520a2c7d31ac1015603f801900aa05140ef8d5e828b00646af807f0032015418d8bfb1ac2008c0908928803305140b2801900fe177c134827d0efe1e2c255836f0aea0e341a64145803217840b2801900fe312c624836f0bba314c22a814482cb00642f0816482cf241c0b341e9808e1e3a0b2c07f003205941c4835b03d2138429341e98be61bb20e6c36f09bd059603f8165003207346bd8277053d07362ee8d828397115456a872514d906c60118bfe82cb006402a816500fd059e1d18d8882cb1c4c0118165063630020b2c0230bba0c6c604845506de05163e287830f12379c7068609069903f62ee80f70b5626441e584a11c4e1ec207bcc0b0b0e3012059c663156901ae1d8820102d9006600c80fd00d6015403f8c5118920894071835303620b3c09381451bea0bbc11f816702ca06bc0f482c704ea073405986f70956313c62680f70a4902ce1128145059e37d40b28275024e059c16381e905de097c6ef829b0e4e0d4c0ba83cf065a2c6c62a88790da21bdc4038745090e0d640e584790b6a1b5c32086570165073632882ad065a2c6c3af41b18b16184200cc07f003203f4078c3d10056000c078401981fa01ac03f81b10016327400c8426836301ac6c040fd81fa312c07e83d301fa01fc0358301189103f603f806b00aa038c0ba80fd00560f441ad874f0552089442288ab134215a436286eb0b160bbc0f482c7055a1d8c3a087450362073403842a9805611a207ecd811af605d407e406b80aa01fc03581df86de1f0404783cb075e2baa035c07f00d605d462580fd18a103de0cf83b080d701fc02a80f705520c6c0ba80fd044a363c6008691004601ac6c483251b0d03f61b78225081a124421e857b01a2077c0cb87810efa113c3a887c9115603f44d042a980fe0154154831b878619842d542ff80163292154cc0700461c4a07bc055074e01fa041c4cd08a1015602a8ce700aa311402a807f010600a433e8d5e8107020c03f40ed86362aaa041c0290e2501ce36e832e80d70dc441d405580e630c402a85e100e603b202ac07f00e603b4628822506de17ac62a82ab07da1b0c03582a90e921d3c3a38881189a06bc371877f1bea0b2c1a68165086e0ebc0c4805501060e0c00e858101b20bfc56540ed989603bc1e9407380e61784039807f01ee03b2293c90304f903b611481250f261a0429380ed09c2363a340c5f30d021bb627088b68d0308a4293cd7b01de0a7e0058c9c80e701fc07b8229053e049429385eb00e5149e0148d8107a203c2039c029044a1b140c485610e9e)) (q (ReplayFast.packedGroup 6 0x9b400485e510a606f410d81c718a600ac25a845084db023400485e5011a07841c483f50c3610f42ef88a11b3a10e462841e1811a09b405b838300ba002422b81e106860b0a0f0c1e10a86135c3b74343983600a463f42c38bca0fc213ac19506f203e2136c08d070609d4234800906861c446c1826d00da327467581150586086c6be88590fc10d0e13a8c9d049235f42ee8453068511a61fa85e504d90fd600481b084eb0fd42f285df00ba329c13a8ca487eb0fd403280090bca1c44234806d19d6045472b821b0476374c3a780d9087a32ec1618dc688d31c4403282550d7a1cec10d81711cae062408a8abd19d603bc65e43f587ea115e00485e5016e01741f8844f921e306a1f8c2550e760fc460d43f58bca002438881b104aa1af439d881a87070034046426d9b0609b46be43359b26314c2ed8d9881f70ecc013804707e5023604685e50bbe0fd404685e501f50b7e21e836d070504b63fc844e81f7177c09685df08e60db416f821b01f60cd417c85311b390cd66538457194903ee19a81bd01f6092c6ce843d0a76186c234433588e6065419a44398496027219ac47306da145421c833485bf0db40b888530312168c28a8ca71b3a10f430d86c905be11a43c083cb000a21fc337813e88e7364422b8d92889f16ac5638ac913210fd66bb8d710f0a35d2096cd8d1b0e04b46c542779ade017464d408d8bbe02320e5c36f0a29023604681d90395082e6238d7717fa092c011809c8397072c6b7820b0bca072c6ba8d7704eb10f430383fc84170234032817507ea082c3f987e50bca192c4d7841306fd082e0a987f103b5076603281d90d3a054c0b781730342209a0e5c08d0396082c2278d8d0496019407d81d90d3a054a105c08d0396312c2f28d8d04ee092c03280fb0e261eec13a8155056a082a13bc08d039617946c6824b04ee312a1fac5d3163a0dc43db869d07ea10442ae427784ee03ec0de82fd813a30020e5c1cb08e601742f282fc88e711cc2278d9d0496115430387fd0c4e1a340ec4473887a21a4227861b1b05113e34d81d9830a2c720e5c1cb0bca074c0e68d9c83a710f429d41cb83a6360462883d10056174c0ec8d9d0c0e072a0ecc5f90386248c21d41d3887a21a42f28d8309c2314a0c2c06503b2074c0a98472811b06140468d6f1ae6113c6b6805d10e1061604685e5030a36246c6824b000a327c431845d09821f9c3a687890b5e2a0a0c2c47b030a017417ec005194e073630382fc830b11a42c482ed10c6181c0028ca6811b17940468c471ae635dc12580fb037a06145fe408d8bca02346288c4b08ae314a046c08d039a36246c683d70392092c1b7873c839b10f443481cd1b3102366ce8d8b1b2e092c046447b9b2e115c6cc44699b0636046bd8457887a21a2228c00d194d113e2c4886310e1029605280d6888b113400d4439981210a61788d92882f35f41788bfe881b062440f43d582a619ca1e9c17b02f208fc0e183168733218c64d4397805a341a1cac48b0c6d0dd606e80ae86e31edc2948b1c86bf0214414862486b721042b84355836212aa1a7cc99000a311219bc005193d0cd60028c52864b30140e48be4864332a455c8da0863f00140d842fb8566086212ec0650462005c0b9821904ba054a108c35f042233aa0d8c52503623122177c00500ad005e11882b3002d0b5e0028c4a855f002402b42a59b4235ac3cd8d94850735741418d62853f1cec3a789748533357c05b8d6484d70bec0b74165804e14ca09fc13f02c9099e2838d3482ef0164133414780321e9a00bc065002d026604c801881b7057406d413f8052105a036c02d066901960d18a3c80b3001c00c4057986609ac02c80571a0a01b42ef806480db019403685e31a0e340c02e88bc80db01b422f8d13095a05da036c0650bbe02dc0364065828e00846838065027e186a0bbc02b090a0f546864147828e01b613d806d0955051e68780571a0a02dc22f8147132212842e2414780ae341405b845f0ece12aa06cc77f0f520d441a78429075e0da4226806f8cc20d9a02bc0651a12138403280571a0e01bc06c803b0ece000c0e58d1080df01bc06cc9910b5612841e5835a80df1d9c68880030f1a0bba02bc5dd00ca0064037804b003233ec270805700df0194684814700ca04fc29d406d8056341a00ec44d047e0fcc37083751c96021400d8355003e00740bb80d9115e01b200dc23f00460fcc370808500e201bc0bb811f1326006a138c2550e7609c41e5853d0f6e18a40e1828595420242138c43b0ba619641b48923135e070c3148b1c828f341c1e8802b028e344a135c0651a11056e1f585d30122249424c847b0e6a2404326412d86e21d82032c0c91a0a17ac2f38d1102b617bc02c803b1a06344c13d85e104d60194642822b0ece04b466984d30f820fac33384ca8457174c115406584961174032422b87862644115850d0b2909ae68787851a150986014812c82b717bc0ad805884b311741cc827082b7340c688824b0bc2343c12f854f1bb21fd40c48dd5038600ec0ad87ef1a15056e1a4855b07960c7a02cccfb003300642f780591a1200642f4805918660164688815b0032016412c85ed04c20c84683426186a6098212cc0590bf5056e02c815b04b2016400c85e30ef5096602c843904b109860058c8919221804645425980b2) (ReplayFast.packedGroup 6 0x35e46238d77087a0ae43538d7104ba33a20dcc5e90bc602340dc8d9f01a236820dcc5e90bc608c40ae81c50372072c068842912a9072e21e85e904ba1a9c0e541c598a207141b7878300f205c437083e7180d072e0688cf4838b1f146ce41b981a2314a07dcd9701a2366200dc01b1ac200f407d8009011a006c05b8d8f1b12312c22d84b881f7006c6b0801b007a35bc07d8c4b000a327c0c2c8a9053d03ee00d8d6f007a01e400d87bb18020dbc31084050e761d3c4ba809d003a327a038c5d312ae05a4038815281870a646ae4063830a326a00dc01b0426062471c803d011a03ec03187cb037a02dc2ee8bfb1aba35a43e2836f109e1e0c64c86e1000a11c2031c03d00ba084c0c4808d00c632a42c38ca3016e177413b81cb194d018e10981890476023400280c310a6018a061c37d016e177462381cb18a5018e00282130312018c06185cf04aa1cec2d485dd1b3202dc6bb41a7801a250a07dc01b0426062401e80fb034e326440785dd1ad1069e0468d6b0426062411d8389000a311413e839b01f20a641b78d5c81f700f407d82ed00ba181c3734063834e000c12a843b0f1a1cec3718062834f008c0e685dd181103ee002823b04260624429827d0956030c1b780f881b3078403c401b807a006c0a28d67011a35ac06c87cb016e1fe46ae834317f60dbc2b28005065e0f2c6228779010a377c3718dd90f86007c141818900ca1fcc3db8171009205ba06cc2d104fa0f6c706836f105e35746738009188a0364134404786660cc411c81b90d05006e00d803d00ba1274046804701f632a42c387f9194503ee01e800d00f1011e0b2805d011a011c6548ca50b8a128425881ad18fd011e02e800d05a20bb413e87c90c0e1dfc02385c50c3a142421e85fd065e0d44203847909c60dbc1724047822635d200dc01b008e00f402e849d011a03ec65483f10b0e09dc0c2c0b7194503ee02e808d000a03ec061834b08760fcc6f68e0d0f9237646f38185087a20541978351085617f420384790a12138c17286171bf2198c15241858f5a02dc6ba40fb81f6124416f87811806193c62640fb980e31441788d90808f011c01e4077830a2592038c15b0fe5006e01e849d011a01740388bb11816367c654843d000a3154011809d0006056412587ab0f020edc40a832f089a0bac00d4071807a011c02e808d0b0e01c403b8ca3016e074c64d4077887a011c2c3808d000a074c061800302b21e041d78077065d030e006806780ce311a03bc36f001a0eac6b985d300ed01c63d68c07194a02dc0028d750be231440118270808f017413e877f008e10f42e284a1034e0d42023cc07194a18840028c50807b00f42f1803d1c7206f404680c3120601c401e8e39035e08ec0238c0081eb218c5f340c3807a01c406184ad0b1603d45fd80270cfd03d6038803d0186084c0c487d1004e0fd40d88bfd06de168c45240c39c7206bc11d808d01f6302a038cd5f1af600f4109818900e20fd418f8d6d193a0dbc2d140718be6173c02a406b835a2024250870e807b01c42de8071011a071403589031af63584429821b037a03d414d82ed193e1e443a883ed19da202400683af1ade00f416b406b838a01c406184ad0b1601ac2e28d6680d7214c10d8787037a12b42c580f50b8a3294176875107da33cc002806a818707140388d811abe10f4429821b03ba33ac03881bd10120ebc429821b1b02030c1a841c5811a363c6c288231b3d06b608a820f112d059611c81b902e501c6038823102e606bc0468165120630046bd80478766009c023416580e208c40b881890bd202340d681c503d6302c604816517cd07ae1d9802703d212b470c8d9d02ca32920f4cd9f195211dc6d041c5835a01c42f4808d038a302c60485ff001a2ff20e2c23102e606bc1d98027038a162c25681e904390716013823102e206242f4808d1b3e368421e848d0956058416a825d105906b6038823102e206242f48d811b0610f40d68c9d05462ae20d6cd81087a17a46c18bff011a36141188171031212346be825d19d6180c0d641658e6e2122060c4ad02c901c60388d67011a35ac6af882b1ac101c6060808d03d6127404680711206300431e8d7a80e30234411843d1b0a2ffc5c88d6d07ea000c0ac87ab0f020ed41db881508560cbc226850906d211e400680090a7e0d9c64e8c49079612d44028071043e088c15381c510f1030604680c103d723dc6cf8d8b1b02301c1d986cc8183023406081eb1206218c19b41eb887a030430d80050af63272060c08d036203044818c01189635ec1e881ea818306c4046830117ca302c0608bfe860310f404686df04de21fc29a8c490f560c0404e801d102904b62ac8e5680f304b42d58079158d082e1058d5c858706541af41c7837a071a046c5eb0119024e6af8863193902362f68093011a3582023c047059d024e2f682c3011a17942ef8d69028a0024622870b016e024c00688ad19310b0e2f682c287e3328416f8ca487bf04bc0a8838382720fda1a1c73f1ab90b0e04682c285fb24943e68090858735742f28d6901a2177c6b341e18f0e16ac56381a107be027a046c08d05fa07842f282c300122084429821b114e363217ec1e1011a0b0c00481bd1af60f0c3fb8ac68587023400481e1189607842f28d8d04961eec17e426d8f76312a0f0c08d03c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5fa0c9c0051879061669b817f99ae03bc649416787562b141d4415f88da0eaa096c43d013904961a4838d0ae504462ef8d4e81eb10f41b940ed80ea025c146810481c306341b788370a090366001878d0ba6191432d836903120d6438b83a4812712b404940ab895a0daa052cbfd004a33a203cc079158e1e1c2d58009125d027608d81a90935024e2588cea811b302c0118c5481131f8c603407783263272035c3ef162a259429e81c30a420c4c314828480cb0eb42668364803b0dbc17c4017802e17bc00e40438192357200ec0650086007400b80c9011a1d543e580770136358c1d78379069a1de46ef8dd90f860a0a032c0170192010c6ae8043003a016c032878703120bb412f854f0dd2377c1a7836f11ea24ea032c043022609f43bf8bfb0ff6357a021c043013a007400b80c9011a0194035894712860fbc3e082b71936018c0ca8d7080d7019400b85e1011a04b4032808d030a1f3c1f78ca106da1c6c0554065802e03240468065128e01dc4a14065802e179c0468065053e1e2c45486b5058d01964938c9d00ee05fc6514043813a029413e88a9002e00740328031013a010c02d80c901260bb412f88630dd21f0c6508c9b03ae0de40ca86d50111019604e80170086032407a827d10c61dfc6508c9b06f2044c54880928087005c00e806b000a17843b68165011a010c16080650192029406c85e705da097c13e836f1c5e377c3bf83db12760d3421b844d075e3a3421a85450a861484291864b06fe15f42c184b703120f4c09740d9803a001408980a480d7010c04e80a5022601aa052c01701920e6204ec005003901ae108826e8087023400b85e1003a010c0b281ad00ca001408a8e5700b6218c2a3827d0efe0dbc219834d09e20ebc2d28e4d1012226c2c14043802e007400280e10bce097c4318ddf00860bb43a88e2f09562a2428840438192134c3e083cb07c6110421a844d06ba21c200fc0d701be0e1c185814e803b005c00f85e1003a010c064808d19ce31146b18d6707b2065401484ab0eaa01e42f38bfb1ad203b4461401f80ca007400b80c9011a3574622836f00d61d543e585e701b22fec2f0808505fa0624247801f03861b843db87830dc901ae62280170192357431f83d10226357a00ec017003a178402180c9011a01ac6b88ce9056e311c6ba8029024a0de40ca850f0d2a1f7413f406b811a005c00e85e1008601ac04e8111005202941c485b305a904466288c4d0f0a03ee2f38c52814b005c021801d0bc201ac04e85e7014902766778cf30f0a13ca035c043107a01aa00ec0170bc2010c04e8519003a12ac00b808d0b16179c0e38da0813b010c00b80c9003a027403c8d6c813b005c046806b0bce0274052837d0456120a052c08d00521c4c6c28261058d027606c8cea80d712ac035811300d901ae0898cea803b010c00b80c9003a179c105401d827e005c04680470bce00746188be518aa314c2e582ab0e9e37e200ec0170bce023400e8bed18160984604401d802e179c032836f003a103417e401d811a1aa404e8405048e092400e8ca2808f04fc255404381f605d400b808d0086011c0d684d300d6357c3aa84a1019204446ae406b81f6010c00b808d02ea011c0d684d3014a12842f080c9025a0444623802b037a01aa096c8f705aa179c3c282c68223005c2f0808d04be04443e18c4d037a214c34f81d6814b005c2f08d7d1b021e14213404382ea023400b80a501f6038c09681b10192010c4a3848306de12cc16182d480870324021412d802e03246b68417189103ee07d81bd04d504461e8830681f7005c2f080e3011a05d405280fb011a04443aa81b1002e03246af80438372010a088c1b1002e0324046812d02bd010e1968c4717fa2e246bc83b3010a11f41cf82ed04fa128c25383cd0de61dfc022804315220b4c1bb8110825b059c046812d09060f4425983b30c6106e61b7863f04fa0f443bf8a9117c9059e0328017011a04b4241836f0bce0b1c12582fd0312136c0428698825b06c413740fb82ea023400b80a5011a1b1c1aa40a58192134c00886670c9a134c23387b3086a0b7408581050606029207bc23506e9018e1248718807b04b42b5401b846a095c0b84017807a006c031800906a6005c04681cd1b1e312c1cd885e80c7005c00d80631ade327c42885e90312213c6c64063802e006c00285e90bc608c40468d6f1b163634625836f02ce018c6c3819504ea1e62031c36f046201944288173031203e439d817902f6070c11f8153163a0c2410c40178036178c118803d011a03ec1a980b70012005c1be88530bd200343d680f7004607a42c3806308ee366200bc03d003603ec0e581b904fa1ea412f8dd9087a002405b801703922b042f483348393328c650814b07c9005e13e87a904be3764118808d02ea21442f48189064218d42a7882f047e086400b8551039230c20e5c00d01f506e605b800d0bc6365c652808d0bc6367c42885e9031218bc6ce40fb8036178c01e808d0372001407d8d75193610f40e583731285072e2f18d750c3a116409440fb800a178c04685e903a603ec04d8b15075e128403b81cb08aa13aa07dc0fb0af605fe454817e83a7178c6ce8ca5109e07360c488508373006c0dc803c8397364c0f88ca6837305d40dc8010838b10f435341b98bc602342f481b91aea) (ReplayFast.packedGroup 6 0x407b83a90756059c20a851f0a9a13742f082e881ef22a439d836f00d200141d7834d0ef203dc00b800b121103de3718ddf06fa006422f888f121101a6005806881cf07c40b740698002082c66b806917e6009400680838e2634ca034c005041601e402c8001001a011666b8d330c1e1c4a01dc7131add000601d800100d2016400681448003039c01d806900b203dc04180010312065c0c68d390ba624942bf815b09320532000c001035e039c0b18731007603dc05b8005008a22a46234045800206bc07381630e6200ec07b80b700d2016402288a91a65011601d831b007603dc00081af01ce058c3968dd90e621bc43718ddf016e03fc1d78045111e2ff207fc03b01ee00040d780e7026208fc0b1872d1bb205e40e187310efe020c03483a907560f8426184630332037c05682e701fe0cac0ff80d70b8211943524199816e1abc6ec86e31bbe10dc24a89af111e25c207bc00501ce01a402c8001035e0df44848a0f0e5a377c3718dd9001a223c4a140e780d20bba05fc20f0b0e1c5202fc20b01ce066a01dc06905de00ec00081af141e1cb46ec86e31bbe00d402f80050905017e01a800d111e251a01dc06900b200ec2f68220807701a402c822100d2016469a803b00d2016405f403b80d20662000c06900be0164000803b01ee08840a48903040200344a34201831a02ec1b78515067e01520a4c5e7058e181411285e111ed03de034805f0002016406c8d35017f07a406c807f83ca186a01dc27b01b20772000c069000201fc22f80570076052203fc06900fe082c2f587e91002016407b407f80d2017c00081a706a601640a28909031a01fc1b789070a2a14ec3d8843d0bba1eb2000c05f000a01a402b8059040202dc2cf80bf04560ebc1e18001009e02dc000818d11520dbc318873b069a0f2c0bc87790386377c37187b7111e3132000c18d188e2ff40008023049608e643d856684570014034805700b2080405b83a903ea0f2c11582391ae21b3c4048bfc84730014034805700b208041d483cb031a0dbc45985748457311c2188c4c840302dc6998c3d0e2619540be41458416066a03fc0c903be250a02fc06900fe080402f87cb0bde241c2f4800d0f62250c06885e30f5904a62f487b080bf01a403f8201000a015c0a280190bde178c094805f045634e469b8d3d032e1ebc2f48d3e8457017c05f85e30b3e013c6c88d8701a2088e2f48d928253178c05b8d331ade35d4111843d057204a2111c05f1ae10516034807f000a015c02c8d31028a0e242cf80c3031a31146b4822317f616ac1e183cb03ea10c46b142238712167c061808503be0dbc6b0882914d905161c4859f018634c402b818d0bba179c32a8bfb188a02140a2836f14ba0b2a100c20b0bda066203fc07f0d8e17b410041e7855e079a03fc069034217b400680690342001400582210bde240c111805f83ea212c28185d30bd2178c03f895700bd088e4a382d50bd2178c163866511ed087e06885e311ed07ae4418d3483431d546818035033301646984135833205ba034c00b002e01a403c8135016e00146998c3d02fa1c4a0cdc3a71a6504d60348079002e24242f587e901ef0ebc69b83a703ca34cc0738281187901a60348017044203dc09a81bd0f0e06840a881150faa0ec209ac0f7002e08840348267033606d40a98151026a042c08184a1099e13ec26a8d3703d6053c0068223043e0ab2111c7f303b21f920f5c017044201a40cd815301ee154c2ec81eb0fe6104c2be85df0bca192a0f5c0f70bb2005c11080690336054c0da8151026a042c0d782ad03d619b42ca421f930608b410f86b883d70ebc00281a3844e30f20cdc01704ce03dc110806902e605bc0d0815104720f5409a810b0206128426784fb09aa02a40518d3703361764336859683370f240a785990af215dc217849e81ef005c1108005187a00342f582211a6e34d469c8d3303ca07aa065c5ad1a6901a651e8005051e214c0d1819b0312005c07b843717e634e461e80691462032a110c43f1a69087e1d98110843b001c09f421982ba01620b0c36f071500ae1e8802b095e157c0b086ad0f260e72107c03b1a49082e00b802083cf00ec4c240d9806a005c01080d91a0d013e1b6818f0c561c6c3998e2f0fb61d4c0b1804f02f61acc2b8827303ce0b340f182f708062b92048c0b7033a24940488abb09321f341bf862907c214f20f8c6bb02a62522088c43d022107ae1b686250f061e246f38e0d08560e3c15f41e98bd634da0f2c43d0bbe34f20f0c0070361077602c8cfa839b02ec1b783450db5036605d80d9006a005c2f58d0900760d4c196859f0ca2224c1688ded04be376412583f908aa37fc55e8aa31baa12940f2867681b3005c01a80570ca200240dc40bb81b202ec01a80170bd6342206cc0bb084600d400b80d38b9a186a05dc58b039a36541c480d31af20dec0ee89031046367c05d82c70726036205dc0bb08aa26220eec58b0712005c13d85e70bc236843f58758839b0e2400b827b01a6162c6bc88571085036e1b886a51639034e00b80d30b16077406d85dd0399077600b8d1283af02dc0e9c0c91206178c0e6c8230eb1072e04684aa83930a84110820c838f251c01a8d1e8373005c68280351af106a62c58384832b1164305880f0e561eac32e842c8183162c060417f801a)) (q (ReplayFast.packedGroup 6 0x117448185e7058d018e0008c9c809f0164015403f804217ac0008d6d1af60dbc29c8c9c804300ac01f804f0e26250c003801904aa000c3a78781004202446ba876b01e6018a010cd790002326c2f085dd1ade00846bb4063875e023c6b7404f8e2617ac2f287e9075e177c031804f0075018e00086b102b1013e001834b02b203cc21b81ef1b8100fe000803f0bd61fa42ef83af0bca1c4c6558da31b4e194c6d4403f8e3a1c4c061402b807e013c015405f803e34ca027c01f009e032405b8d371212000c0f283fc809f007c041403f803e34d400f8001008a34c401f88010786204c0c2403f808a007c01f4045803e242405b8001192634cc0278cd700be05f461e83ef162a1f0425080451a6d017e00f85ab078626441e5808f094225f469b404f803e0094307833b17e5011600f800119261d94699403f82fa2fcc61e802500be335a015c01f1a69008605986fa803f008400f8035005600fc022858b009e17bc1dc8902809f01142c5803f005600846af801f031a213c0108643044a0152022c021003e00d46c280bb007e00ac010801f006a1d541b783930bde14e4481403f8042007c01a803f01760dec4a381d70ea900fe01f80210592007a01fc02b0042007c0c68035002e05d42c580690192240c01f8d5f00c60924321865f02f6089439c80550f7220e201fc021003e00d42c5818d0bc623dc01f873b1572067a01fc021003e00d40648903087a1dfc3d48123065e0d4440a842b06d20ebc226809300de0fd2015c021003e00d4000802b124e32fa015c0210002245a010c045007e008400f8035009e250c6238b1507de026c1d783bf00ca35dc1298191005635c2032c59f0bba179c6ba80f510bd013e010817500020044022801f031a00d442788a90e7605ec124804f0f6217a43e5404f808a007c0c6802111521cec0bd8249109e0cb401a859f00d6013c1118d62808b0084196803f003e00d400087cf1936306c2cf88a9009e1cec0358ca0807f00840ba800100b60042010c01f006a02dc004837d0042161c43080af011a0ffc08a87a48043007c01a80b700021f3c0648907031a00241be805d0f96366c0ca8128803f005c01f8021003e02dc22f401f802e00fc01080bf0b3e230400b8057007e008405f809b075e007c02282491152064439d806b1a15011601f801700ae008405f838902ea090403588a90e7500fe00b803f017622d413d403f802e341a015c0650261007e00b80011909006e1c98160802b06e46994001803e002c00086c7019600d400b81e68003006c03880150056007c022803509660b540c6800104220de41e3803f07d101c600d81af0056002c00f85d303ea212c10484bb08321edc3f98925135e07dc05e8556808b002c00f8d350016007c110801b035e00ac0008cd717e601142e985eb01d234dc3ce8d3c808b002c0158bf30766007c110801b035e005469c819706f229ec3bc87810f861ccc2b885c901d234f428b85ed1a61006e015800b003e01c400a801b0442011469c8bf30766169a022c01f1a9a0de40cb890d042e1cb408887c30bbe352c6a785e71556354200dc01f000201c400a802b042207f200ac01f002a005c6838015003e002c03f8017017617b40d04015803e002c0158001042233ec00d80150476011469c8cd717e634f41d98379045a0af417a8d3280e3007c005807100e634d400b82ee80ff09ec00b822080e701c4005801f00e609ec00b843e80e701c42f58073002e034c684407380e200ac0058cfb17e607641d981a280e300ac00f800100160574114807100e600d42f58d3717e60ecc25781e51c2d01ce0058073087d01c6005801f000200ac10881fd1a6900ae00580710056007c110807f03d100ae038802b05de01ce05d858b003e000401a8cf7062200b4056894706de17bc48180730bc6367a056c0bb03a60c42038c01f0056002c69a8d07006a3614038800d128901c600f800b1a6a00d46c2818d000233ac1b780711af60f040568d5f0a2a0152056c01f00e235ec0058d35006a17a410f8d8280e3007c0058d35006a05242f78d5e80d3071c699402b8016007c00b8d35003e005c0058853037a38e454080cb04421e1c0008d3d19ae01a469c81d9001a17ac61e8d33005634da034c02d002e032c2b18379147e0af419585d71a6e157406483af045a34ca022c01f001634d200fc0f700d2000407f83a90756026c1f0801f02be152c1b084f909f61ddc02280570b3a006c0588595015a08ec03884890b6e033406786370be1011607b80ff01360ea41f083ab00d2000400f815f09f61ddc09f800b016e12841e58045031a1c4c6b78c4717fa217422284d0815f33dc0148c54803f03fc07b838708c20ea41f083eb013600040a280790bce110406f85e10bde02bc17181770652050400f414581fe0eac25e80f7070e0004220879481ff00141e183af01ee02dc0348001027e03fc0a28d6f000605ac0ac878106d210dc3b589af124a179c14b85e10c9626ec2a1843509da0d920a2c3c3000204fc1d7822c826314f43f9852109ba179c35240ff80d203dc1df83af0002108c07f81310c620f2c1d686850a7904c61e1813f016e0efc1d78c4719d22ff46bc8227038a05ac0d78d7506d2212c4d786890e0103fe07b83c3000204fc1d7822d016e1b743b540f780d2069c1a98069000a) (ReplayFast.packedGroup 6 0x31c06480110bd6110407f8103037e10cc0d640dd80ae06dc0df81af025e037418e810b8436006a081c5eb01fe20241d881ed0656132409b82dc8033006401f81bd06560ec206fc16d083a2022063c7e1043613c414885eb019203fc08a810302da2024063841d07ee041431682d9099212fc2f0832b029e179c0d584a901be005c003801d9a6634c4649801d1a7d040e07f87e105c217840de81aa81ff17bc18d80fe818f031c08a816d00ea12a470f832b0e3d0406048805681ff04542f685e301fe085415987e1063a125c22585410a9a13d427e8119140e014a07fc115112e0fdc29184d90a9613d427880c70eb903ee16c866880cf002403340f79a6e34f407ac43d013503ce08a854904ca0a2c143831c81df03246994001800218f2075c0010259039e0008124813b000404e40d580020352071c00104b1034e00081f881a3000442640cf800219da066c00107b5032e00083908187000440740bf8002131a05ec0010fbd02ee00086968167000431940af8002090a056c0010f41029600084de8137000408d40998002282a049c0010b8902460008554811b000409340878002126a041c00105a101fe000829a80fb00041d0407380021c8a038c0011bfd01be000863e80d70004412406980020bb2033cc3d0046000a031c1090286040a030c0010c69017e00087ec808f00041c2403d839e00f462885dd000600f462880470bc63112023c03d18a20064023819d126200040d8824f1899011e00c878702e2086c005844f06de018a01ec00b0002073c030805f007a00641b7827d0f160d641e5804700d2019a023c0790f82011a034c00100be09f43c581cf010e03ea033cc21184a1b54613406385f2314a030c00b039e00640ce878700be00f40308c4f0bd6018c00085ef0c7e0b4402383cb079e1ee43e08c571842191c63640638002072a030c5e700bf00040e7827d0efe1244625403d803200f401fce5902a6039a01ec00f0032396401f832b03aa00f43c3816f030e084c131825b061e0c3418185c70b8210542c885f1008e040c277808f0fca1c82023c001008d00f60ea832700323964005800f007e06240ce8063037a05a403085e10bce395c01e8c51022e017c34585c90b2a17042e184810612019618a810a80c300640ce81d5001e01842e183cb0002311c1a48c4c80c300640ce800f0016018c0b48065037a075401f85d50b1e018403384ff061e171c1e5806903c208cc623406987d617c430a84470892053a033c0630b22003c00c8e59001605a403281bd064e00fc01e8067061207441d480ea80cf00640ea832700c605a472c800b037a00f472b859100ce0eac0f0800280cf0c9c52c8101062d01960ea82630d42170403083950c6e0c642354063803206740c4800b001e00fc0b98e3912ae31442e485d500be179c13186a100ca018c2cd406580fa15bc296863680bf000412f8ddf0f86019456c805f06de3192032cc61184a1ad46394063875e006401f8e3902e606741188c5104360754007800b0be2098c35085c70796018c22686370c7201946388c610e5e3092032c00106920ef427340638002018c280869318bd018e3498c7080bf00041ad404f80021b6a022c00104bd00fe00785eb188e312c1b78001110e0f6a01dc00106c500ce00082ce8057000413e402180021dca00fc0010225006e00086aa8027005c01a8056800712ac000c00300020e2400980c90bd6251a009c0130006007c6b740138036000c00083890042004c00d800306ad00860078946803f003c00dc0030002007c21f8d330192177c69b8d3d0027208c00040038036000600980030002016400f80210056079429d402b8002016400f803f1a6d008600080590042007c009802b0bde34da009c0030002004c02c80b700bd00ae01580010006016402281208057000402c80328027000400f803b00b22422000c00300f2008400f8001007600fc2f4823102e205cc2f18189037600ac48480130d7600f412d82fa805702dc000804f0056326c65380d11949013e00080b708de01e400f804f1a6e35bc6008d8d000e024404c836f08ba312c1c08085113d013e05b801f009e34cc6bb8d75012210f42468d70809f007c2bd85d11a7a02446c8403f8bde008201dc5ed004100ce00f8001192500ae0008c9e800700842f68003004217bc48140038042000c00f85ed000e0882001c02b0042178c001402b8042007c0d885ed044216f402c40038042007c0008c9d1a6a360402c80030bda08c401587fd1b0a0bcc22c86fb0cba1be46be402b8bda17a416340218042003c0154021804200cc675803b128e1d54031836f0bee0e8c16385e7120616e40498d84807717ac019802119d6000464e8d5f01de35ea019c021005600fc02c803300f200040528c9b1aba33a407785eb007500fe01580210002001c01f8c9b1aba33a46bc8c470db216fc05a8d6e807f00ac0108059006701e410e8712804300ac0108033007e001c00c807900cd00fe02c8079000e0004227836f03be1bd4136403380c635b401f842506de00fc328802101c6021c3c487b90e0a11740278d5f05f209341d1821b018a189c16288530a3606c402d8032807f251c3aa806306de00fc22e8087049a0e8c3c487b90f46361201fc2c70bce240c2bd85dd11ed0086010803f128e0dbc03184050a72))) (q (q (ReplayFast.packedGroup 6 0xc035808f03be087400f408f83c2007a035c0c900d62ff404a8079011d025600f8003019235b40038802811f016400f406b8bd601ac01880c9003635b2035c0c9003e01ac011841e80d703240358d05003e02041f98de7012a179c6bb824d0d7a023c10d83af05e61daa04ac0c904aa1d3c0408205056e2ad405a406b8432007e04080990492007c04a80c90bc201ac6ba4095802e1ffa00fc01f0129026604a801f01dd025604a80c91a6635b400b8d05013225bc44a80b48133032406c8081040a026400882b6812f004411440958102025c04a80030a0e00b404dc01119ad025e0408d35012b092410280bd009902060408c9d003e03f2040c0fd06de01bc001838d009d01f60648cfb009a3412012c025000501ee00b8d3480eb0cb4064849c80cb2b3c03e40639b0600b467a405380b234ca028c3410065013600b8d07039a340a025c02b01ce095201fc1a5028e0cac06d40298052000a01ec3290672076c06d4019809600fc01e83a70032012e01a85ed01b2012600b8d02807f012c26b866f0fd20eec02c800f0092396401f800702a209e4295831507f619e42c68aac8097001c00881b1000501260da8134807b00441338002803300640078011001230f400ec17d0005006669980590032177c00e803d0bd600fc15a85df142239642f2864902e6086c1c0804904f2002c084813d08de028c054849f0c9901266de8dbb1b7e36e431d80be803b006400e403d89aa128426b8dbd012636e200ec03f003a00f426b8d6c807b0ad40328678803b164c3f48d6c8033006402c81bd003725bc00140198002004400c83af00b203545088c10803326cc0088c130bd60164607843d1422034c6084013800e00f2008c0ff002605b406f801b0022006418e801d07ee19ec04f804906523ac2024c019002605b408a801d01be03fc00d83f70cf6027c00282888033004400d801301be20240b680ff003213dc0a7852307ee08bc316832b00923ac404f4049803603fc00c801301be004440484f7029e148c1fb8051045e0b6411e860d09e1004641a80110033006c07f801880230044009801b10120f0c289401b802620241d7801b086e026a00dc05101fe004c06f8809003613dc267814f0bbe012441a80fb03550126009880900a2006c06f84f7099e053c41a80ff0bbe1d5c1d8401b822a041400d801d8026037c404816d0fc20c7441a84fd029e04ec09b809f0672387a00dc01b112e0ad4158801302da014407f801d025e08f410180e8803b004c19c83b080370454082801300ea05b2009c0ff00260c9c00d8897056a06b200dc051002606bc02485230a3e0fdc182801b009a020402b810b00a2012429183f700360ebc00983050a3e013404087e1086e040200dc0130092148c1fb829d0a3a14842a185450636014408a85490652004407f804b00a6006c18e8eb10eed006e21b81af00b2086c73180a70c26035c31b8063003a006c68181cd1a09007602c801c80c734d46af8d7b1ada103c6c140498092152c2a684f509ee014e08a875d000a1dda025c0090eed012618d8013064e012c2ef8329064e014400880ff047a2262009c0ff022a012403d806305b60aec40e807b022a012407f801100a20164031829d05b60aec0098053075e34d40f58095094202e42a18541036e177c225875a80a7014c02481150eed014e024801100a2016407f811500f6018c16d82bb00260a742a280b9094219c426b8d3503d602541d780530842165204ac07d0f2234c43a58d3680f7014402480dc8097004407f84d903590126002811500f6041407f83f70512131435186750022014402c80f3012a086c0048049029e012c1e28157006a0a4c31b801c8093154c04b875d00a6112c208823700920202025c11500f6041407f83f7051212840088051012a0b842ef81ab086e012a03dc11500f6031c076407b827600440288095043600240d7811500f61d740a78437012e112c0298237075e104420d80490b86102c35b407b80f6014402c80ff012a228c170821b022a055c2ef8293035610dc24980a101db01d402940a1801206bc008805101fe0ebc2c885850142128444b829d081600ac034878b0f521d441068d191a2a0aa464340a18036012e02c8087009501ee09d801101fe025417081ad09b201ec2d5409581fe04543f08835012a11240028e570662177c15d83f701da04ec1034095800a004408a8095018e226204ac11500a61f840088835089613d403a810480a303fc08a810300a2225c082813902660a2404a81b302aa1d6c11a831d1caa05c204ac051112e04540818105027203fc0998289056200444048a1f1c72031c0978235113101460818011022a01442a181bd10120014088405182060454028854b09ea00143ae4051814220240818113012a014403c801109b2053c41a823502a20e0c0aa40a18206044c04a8079002213dc05084d902ca2a041ef4113822a393a028c103002204542a68553012e014c00284110eba0144225831d1caa084a028c11500a2040c11a815502720a540404111818e26e43ae4103822a06f43c3832302d903b6008889707ee13d435f40c78a9613f43ae4011822a031c2218441002203b40298103027607b2081c115018e110c220801101da014c00280ff07ee168408284e501020c141444019912e0b640d640118032) (ReplayFast.packedGroup 6 0x26003800b00020dbc00285e9014a3442003c00f000e005c0048c3d003a001c00b802b0012006461e400780020aba002c01f0002342400b8d3700d200ac12a80071896047400887ba800703e40154001801a000c00a815d00b2006c009800117f62ffc02f8525017a092400280768003057402c801b031a000c006805f00d21ccc7178a0f0072000401080f5157a0152006c00d0016057402c801b031a0dbc028883700550036004800d000600542f1805f01d60222006c15d00b2006c05b8015001a016c02f8069004638bc19286c0801b057402c801b00060024622805d00190086001801500261d0a001c01f02ba016400d8021000617a42ee8d610f7e362a010c01f02ba016400d80031b1a094c05e4003803e327c16b801f002a1eec001401582ba005401086170022009c114815d00b2006c01a8029008e3612014c0831c1a20bc21e8003005a015200ac021003e01a4399802b02ba016400d80bd0bd235841248c9f01c20052010c01f0062057402c801b00ea00845cc8d8d00d21ccc71780bd141e14143608251048a0b340f1812a8043057402c801b006a00846d08027002602046b540218042009e0ae805900360044013402182ba016400d80130042360c6af80710556025a010c15d0352025a009c021002610f40784013804200ac009801117fe1884624819f007600a2006c0b7031a01842b6800d029500a6004800a804f00ac01a80290ac2009c62a8005195201742fa8d6b0bd23682014c031008a377c0348e2f0e661ba403a8389169e283c05e86c10a0a078c16682f704e61da4014802f00bd00a60c6888f0b5222fa013c02b0ac212c404980690e6600ac0138c510bc60384622800b00ba00342a3402780120384005401b8006006c013801b005600445f988a90085006e00f8d37003634c4014817f0016335c25880bb012634fc2ee8d3c805335040148d3503ca0272014c15d071208a425781e5010d006e0ae801b1a6a00a402382288053000c00d80279a6a0044283401b8036002c015871b003600961b7800a8037006c0338bf30dfe004461e802919ad006e0198d348033158404d4015801a002e00580591a66006400d8014803300640128389008200941c4800b007e025a012c0150033002c0294015802a35b2005c01f001635b46b780251aea10f40418e0d067a33a400c81f31af1009600f800b1ada35bc01284370bbe35e411d8e39126202c425681af12de2ff408683b300c9009601280d31ae1009600f8d6f002e34cc0058d6d033a177c3c38d7901822ff2005c0171a66002c00380270005002e00f8d6f004a00f4005886d1ab900962f1801f1aea03ac6b74015802e34140c68049188e012c5fe8023002a35740458238802b311c0258037041617a462380171a0a06340ba80150736178c0128d72809700ac2b0801119d1012600b8d05017a01246ae824910e1012600b8d05031a17a46bb80c310e100de00b8d05031a35c40158003006e2ff2020c02b002e347c008840919a9009e623802319d200445fe40218bc600cc01080130022005c4118d0f180e00d41d98026806700840098011006601645f983b300ce012469985ed1a8217fc2ee8d3e8067004411885e30bda00cc1798bf307660122019c5e3046201041d98c03180e17a40b8843d0066062424640418bc601242f4800b006603546ca8ca100821bf2024c01f01ed010e0338d328067368460480ab1b39009e36980f51b3d008600f80131af6004460083b3004234dc02c823105e603546c34021803e35ec00980171a1200d46c7801f0042005c684801118020ecc5cc8075015e02cc048804f0a16128c200847f0ee21e7c013836f1add009e00f80171a1202bc1d9804f080202cc28580690e661ba403f86ef0122009c1a983dd0a0a021410d88188043007c0088c010cd616c44358d6e802700840098d35008e335a009c033008600ac3c588470025010e00f81071af500ce0108033038234d2019c0210066007c0878d6e806700cc67485e3095e024c6ba4033808e188a010c01704520084019803f001201b4001403f819635b2019c72900ad0086034801f002e08a42f4887f072e00b403180351af602ec6c2401f8bde032400f8021006600f600b8d328067007c0108043019234cc6828081016900962e9803d007e062a010c0c9003e012c6ae401f803e012c010401f8042007c012807d00f601ac00b8687187900960358057002e01ac61e80790039008600f8d030042357c03c8bfb00de0f2c3e0802519cd0086037801f009234c41e88012803f008400f85e10bce359c6b480331ac6063c1b680ac8067008400f802b0f1601a471786e90066223c62240338042007c2f38d6901c611d2010c01f004200cc155805f00e6020612580bc80e7179c67a81df00221442019c08d00e217841a340218bd617842f38d9f0fd6368200fc15d00b234c400f85eb1a82020c6f681c900661ef4015877f00d21ccc374859f059600841b780e5086e11341a68d390bc210d41d785d305d1007e0258d3b003e064c1eb806e80d7001400f404b8016007e2f38081003e01ac02c808f0096093422e80d1043607ec0b88183030201a406780730e121a3414e80c5023e0c5a025c01f00b2023c419801f00d6001c04a8c7300960db4015871b18d90256035836f0d0e00ac38d8d82811f)) (q (ReplayFast.packedGroup 1 0x1c0058005001a0dbc004400d800e002c1b78001002e34f4002802b0f1614bc17f4009887a0332000c0090002015c0ee80070016001468188b10099) (ReplayFast.packedGroup 0 0xa0004109823b0312000c0038024800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28475 : (runProg 6 (evenMask 217) (s28475,get4 s28475 0) p28475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28475 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1244 96),Z5480,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z350 u69 69),Z4751,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1430 32),Z5694,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z7303,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3181⟩,⟨⟨Z654,Z5066,Z654,Z654⟩,⟨(R u32 Z1582 32),Z6040,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7494,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3422⟩,⟨⟨(R u67 Z968 67),Z5276,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z6451 u21 21) u85 85),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7664 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3883,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1312,Z5543,Z1312,Z1312⟩,⟨(R u112 Z2076 112),Z7060,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z405 u68 68),Z4863,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1473,Z5728,Z1473,Z1473⟩,⟨Z2295,(R (R Z7337 u21 21) u85 85),Z2295,Z2295⟩,Z3255⟩,⟨⟨Z735,Z5122,Z735,Z735⟩,⟨(R u32 Z1636 32),Z6136,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),Z7535,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩,⟨⟨Z1028,Z5337,Z1028,Z1028⟩,⟨(R Z1896 u33 33),(R (R Z6480 u21 21) u85 85),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2789,(R (R Z7687 u21 21) u85 85),Z2789,Z2789⟩,Z3697⟩⟩,⟨⟨⟨Z267,Z4205,Z267,Z267⟩,⟨Z1362,Z5587,Z1362,Z1362⟩,⟨(R u74 Z2166 74),Z7100,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3077⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4951,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1517 u85 85),Z5764,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2329,Z7377,Z2329,Z2329⟩,Z3319⟩,⟨⟨Z774,Z5173,Z774,Z774⟩,⟨(R u96 Z1656 96),Z6264,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3531⟩,⟨⟨(R Z1142 u85 85),Z5377,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z6588,Z1959,Z1959⟩,⟨(R (R Z2835 u115 115) u117 117),Z7794,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3760⟩⟩,⟨⟨⟨Z309,Z4509,Z309,Z309⟩,⟨Z1402,Z5651,Z1402,Z1402⟩,⟨Z2219,Z7139,Z2219,Z2219⟩,Z3121⟩,⟨⟨(R Z616 u68 68),Z5011,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1556 96),Z5856,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z7419,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3351⟩,⟨⟨(R Z905 u50 50),Z5231,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u67 Z1798 67),(R (R Z6356 u21 21) u85 85),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7636 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3593⟩,⟨⟨Z1199,Z5425,Z1199,Z1199⟩,⟨Z2006,Z6710,Z2006,Z2006⟩,(R u121 (R u113 Z2927 113) 121),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3866,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1275 u9 9),Z5507,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2044 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u4 Z359 4),Z4769,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1444 96),Z5706,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z7311,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3202 118)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5070,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3430⟩,⟨⟨Z989,Z5298,Z989,Z989⟩,⟨Z1871,(R (R Z6459 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u49 Z2693 49),(R (R Z7669 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3981,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1330 u10 10),Z5550,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7065,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u74 Z504 74),Z4900,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1482,Z5738,Z1482,Z1482⟩,⟨Z2310,(R (R Z7342 u21 21) u85 85),Z2310,Z2310⟩,Z3262⟩,⟨⟨Z740,Z5137,Z740,Z740⟩,⟨(R u96 Z1644 96),Z6156,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z7550,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3465⟩,⟨⟨(R Z1039 u68 68),Z5352,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6485 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2796,Z7703,Z2796,Z2796⟩,Z3704⟩⟩,⟨⟨⟨Z287,Z4249,Z287,Z287⟩,⟨Z1374,Z5602,Z1374,Z1374⟩,⟨(R u74 Z2181 74),(R (R Z7110 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3100⟩,⟨⟨Z544,Z4981,Z544,Z544⟩,⟨(R u32 Z1522 32),Z5771,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z7393,Z2334,Z2334⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5186,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6288,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),Z7602,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3555⟩,⟨⟨Z1167,Z5384,Z1167,Z1167⟩,⟨(R Z1972 u98 98),Z6600,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2840,Z7816,Z2840,Z2840⟩,Z3764⟩⟩,⟨⟨⟨Z316,Z4557,Z316,Z316⟩,⟨Z1409,Z5657,Z1409,Z1409⟩,⟨Z2236,Z7148,Z2236,Z2236⟩,(R Z3131 u57 57)⟩,⟨⟨Z622,Z5020,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5864,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3359⟩,⟨⟨Z920,Z5253,Z920,Z920⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨Z2647,(R (R Z7641 u21 21) u85 85),Z2647,Z2647⟩,Z3614⟩,⟨⟨(R u32 Z1212 32),Z5445,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z6923,Z2016,Z2016⟩,(R u121 (R u113 Z2934 113) 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3873,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1281,Z5527,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z7003,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2985⟩,⟨⟨(R u4 Z372 4),Z4779,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u96 Z1451 96),Z5713,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z7319,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3228⟩,⟨⟨(R Z694 u10 10),Z5083,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1606 96),Z6092,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3436⟩,⟨⟨Z996,Z5306,Z996,Z996⟩,⟨Z1880,(R (R Z6463 u21 21) u85 85),Z1880,Z1880⟩,⟨(R u118 Z2776 118),(R (R Z7675 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3665⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,⟨(R u74 Z1341 74),Z5569,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u121 Z2112 121),(R (R Z7070 u21 21) u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3035⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4910,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1502,Z5744,Z1502,Z1502⟩,⟨Z2314,Z7351,Z2314,Z2314⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z749,Z5144,Z749,Z749⟩,⟨(R u96 Z1648 96),Z6236,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z7567 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5363,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u34 Z1925 34),(R (R Z6491 u21 21) u85 85),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2803,Z7720,Z2803,Z2803⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4381,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1378,Z5619,Z1378,Z1378⟩,⟨Z2193,(R (R Z7115 u21 21) u85 85),Z2193,Z2193⟩,Z3105⟩,⟨⟨Z548,Z4990,Z548,Z548⟩,⟨(R u32 Z1532 32),Z5786,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,Z7397,Z2338,Z2338⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R Z6304 u21 21) u85 85),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2480 112),Z7610,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3561⟩,⟨⟨Z1181,Z5398,Z1181,Z1181⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,⟨(R Z2866 u54 54),Z7851,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3771⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4681,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨Z2240,Z7152,Z2240,Z2240⟩,Z3141⟩,⟨⟨Z633,Z5057,Z633,Z633⟩,⟨(R u32 Z1574 32),Z5870,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3378⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5260,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u4 Z1828 4),(R (R Z6402 u21 21) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7654 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3618⟩,⟨⟨(R u32 Z1219 32),Z5459,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2020,Z6951,Z2020,Z2020⟩,(R u121 Z2942 121),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3878,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5537,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z7054,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3005⟩,⟨⟨(R Z400 u68 68),Z4843,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1458 96),Z5719,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3236⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨(R u32 Z1627 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),Z7515,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩,⟨⟨Z1016,Z5321,Z1016,Z1016⟩,⟨Z1887,(R (R Z6467 u21 21) u85 85),Z1887,Z1887⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7683 u21 21) u85 85),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3677⟩⟩,⟨⟨⟨Z257,Z4097,Z257,Z257⟩,⟨(R u74 Z1350 74),Z5576,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u34 Z2138 34),Z7087,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3052⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R Z1513 u85 85),Z5749,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2318,Z7373,Z2318,Z2318⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z764,Z5152,Z764,Z764⟩,⟨(R u96 Z1652 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),(R (R Z7572 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3503⟩,⟨⟨Z1138,Z5371,Z1138,Z1138⟩,⟨(R Z1948 u54 54),Z6528,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2822,Z7769,Z2822,Z2822⟩,Z3741⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4457,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1388,Z5644,Z1388,Z1388⟩,⟨Z2205,Z7122,Z2205,Z2205⟩,Z3114⟩,⟨⟨Z565,Z4998,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5836,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,Z7412,Z2342,Z2342⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5213,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6340,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7616,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3572⟩,⟨⟨Z1194,Z5411,Z1194,Z1194⟩,⟨Z1997,Z6672,Z1997,Z1997⟩,(R u118 Z2878 118),Z3794⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4717,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1420 32),Z5679,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z7171,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z641 u9 9),Z5062,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1578 32),Z5930,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z7484,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3393⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5265,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z6440,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨Z2673,(R (R Z7659 u21 21) u85 85),Z2673,Z2673⟩,Z3633⟩,⟨⟨(R u96 Z1236 96),Z5470,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z6964,Z2027,Z2027⟩,Z2962,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3861,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1247 96),Z5489,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z7305,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5067,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z6044,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨(R u67 Z970 67),Z5280,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z6452 u21 21) u85 85),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7665 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1314,Z5544,Z1314,Z1314⟩,⟨Z2083,Z7061,Z2083,Z2083⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 Z497 74),Z4867,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨Z2303,(R (R Z7339 u21 21) u85 85),Z2303,Z2303⟩,Z3258⟩,⟨⟨Z736,Z5127,Z736,Z736⟩,⟨(R u32 Z1638 32),Z6137,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),Z7537,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3458⟩,⟨⟨Z1030,Z5342,Z1030,Z1030⟩,⟨(R Z1897 u33 33),(R (R Z6481 u21 21) u85 85),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2790,Z7698,Z2790,Z2790⟩,Z3699⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4221,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1368,Z5588,Z1368,Z1368⟩,⟨(R u74 Z2169 74),Z7104,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3078⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4959,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),Z5767,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2330,Z7381,Z2330,Z2330⟩,Z3320⟩,⟨⟨Z775,Z5183,Z775,Z775⟩,⟨(R u96 Z1657 96),Z6268,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z7580,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3534⟩,⟨⟨Z1148,Z5381,Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6592,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7795,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3761⟩⟩,⟨⟨⟨Z310,Z4513,Z310,Z310⟩,⟨Z1404,Z5653,Z1404,Z1404⟩,⟨Z2223,Z7142,Z2223,Z2223⟩,Z3125⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5859,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z7421,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5242,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u67 Z1800 67),Z6357,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2628,(R (R Z7637 u21 21) u85 85),Z2628,Z2628⟩,Z3594⟩,⟨⟨(R u32 Z1203 32),Z5433,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6712,Z2007,Z2007⟩,(R u121 (R u113 Z2928 113) 121),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3868,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5521,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z360 4),Z4773,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1445 96),Z5707,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z7312,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3207⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5071,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3432⟩,⟨⟨Z990,Z5303,Z990,Z990⟩,⟨Z1874,(R (R Z6460 u21 21) u85 85),Z1874,Z1874⟩,⟨(R u49 Z2698 49),(R (R Z7670 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1333 u10 10),Z5559,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7066,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4902,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨Z2311,Z7344,Z2311,Z2311⟩,Z3264⟩,⟨⟨Z741,Z5138,Z741,Z741⟩,⟨(R u96 Z1645 96),Z6160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z7556,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3488⟩,⟨⟨(R Z1040 u68 68),Z5353,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6486 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2797,Z7708,Z2797,Z2797⟩,Z3706⟩⟩,⟨⟨⟨Z288,Z4257,Z288,Z288⟩,⟨Z1375,Z5603,Z1375,Z1375⟩,⟨(R Z2183 u98 98),(R (R Z7111 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3101⟩,⟨⟨Z545,Z4982,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5773,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z7394,Z2335,Z2335⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5189,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z6301 u21 21) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2477 112),Z7605,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3557⟩,⟨⟨(R Z1169 u21 21),Z5385,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,⟨Z2847,Z7821,Z2847,Z2847⟩,Z3765⟩⟩,⟨⟨⟨Z320,Z4577,Z320,Z320⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨Z2237,Z7149,Z2237,Z2237⟩,(R u121 Z3132 121)⟩,⟨⟨Z627,Z5053,Z627,Z627⟩,⟨(R u96 Z1561 96),Z5865,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3361⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5254,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u34 Z1819 34),Z6392,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2648,(R (R Z7642 u21 21) u85 85),Z2648,Z2648⟩,Z3615⟩,⟨⟨(R u32 Z1215 32),Z5447,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,Z6925,Z2017,Z2017⟩,(R u121 (R u113 Z2936 113) 121),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3874,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1284 121),Z5529,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R u112 Z2061 112),Z7006,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2988⟩,⟨⟨Z377,Z4807,Z377,Z377⟩,⟨(R u96 Z1452 96),Z5714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3232⟩,⟨⟨(R Z697 u10 10),Z5091,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1607 96),Z6108,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3437⟩,⟨⟨Z998,Z5309,Z998,Z998⟩,⟨Z1881,(R (R Z6464 u21 21) u85 85),Z1881,Z1881⟩,⟨(R u118 Z2780 118),(R (R Z7676 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3670⟩⟩,⟨⟨⟨Z249,Z4017,Z249,Z249⟩,⟨(R u74 Z1343 74),Z5570,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u121 Z2115 121),(R (R Z7083 u21 21) u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4915,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1504,Z5745,Z1504,Z1504⟩,⟨Z2315,Z7352,Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z761,Z5145,Z761,Z761⟩,⟨(R u96 Z1649 96),Z6242,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3496⟩,⟨⟨Z1133,Z5368,Z1133,Z1133⟩,⟨(R u34 Z1931 34),(R (R Z6492 u21 21) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2807,Z7722,Z2807,Z2807⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4389,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z5624,Z1380,Z1380⟩,⟨Z2202,(R (R Z7116 u21 21) u85 85),Z2202,Z2202⟩,Z3107⟩,⟨⟨(R u67 Z556 67),Z4995,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1533 32),Z5787,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,(R (R Z7399 u21 21) u85 85),Z2339,Z2339⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5202,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6305,Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z7611,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3563⟩,⟨⟨Z1184,Z5402,Z1184,Z1184⟩,⟨Z1992,Z6650,Z1992,Z1992⟩,(R u118 Z2867 118),Z3773⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4685,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1414 32),Z5667,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2241,Z7161,Z2241,Z2241⟩,(R u121 Z3143 121)⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5871,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3380⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5262,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1830 34),(R (R Z6404 u21 21) u85 85),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7656 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3619⟩,⟨⟨(R u32 Z1221 32),Z5466,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,(R (R Z6959 u21 21) u85 85),Z2022,Z2022⟩,Z2946,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3879,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨Z1307,Z5538,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3006⟩,⟨⟨(R Z401 u68 68),Z4848,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1463,Z5720,Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3248⟩,⟨⟨(R u74 Z715 74),Z5109,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7519,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩,⟨⟨Z1017,Z5330,Z1017,Z1017⟩,⟨Z1891,(R (R Z6468 u21 21) u85 85),Z1891,Z1891⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7684 u21 21) u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3679⟩⟩,⟨⟨⟨Z261,Z4109,Z261,Z261⟩,⟨(R u74 Z1353 74),Z5581,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u34 Z2141 34),Z7094,(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3054⟩,⟨⟨Z522,Z4932,Z522,Z522⟩,⟨(R Z1514 u85 85),Z5750,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2319,Z7374,Z2319,Z2319⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z765,Z5156,Z765,Z765⟩,⟨(R u96 Z1653 96),Z6252,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3505⟩,⟨⟨(R u118 Z1139 118),Z5372,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1953 118),Z6574,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2823,Z7770,Z2823,Z2823⟩,Z3756⟩⟩,⟨⟨⟨Z300,Z4489,Z300,Z300⟩,⟨Z1397,Z5645,Z1397,Z1397⟩,⟨Z2208,Z7126,Z2208,Z2208⟩,Z3115⟩,⟨⟨(R Z588 u10 10),Z5001,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),Z5837,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z7414,Z2343,Z2343⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5217,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6353 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7617,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3575⟩,⟨⟨(R Z1195 u85 85),Z5414,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1999,Z6696,Z1999,Z1999⟩,Z2891,Z3799⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4721,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1424 32),Z5683,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),Z7172,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3158⟩,⟨⟨(R Z644 u9 9),Z5063,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5942,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5266,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1852,Z6444,Z1852,Z1852⟩,⟨Z2674,(R (R Z7660 u21 21) u85 85),Z2674,Z2674⟩,Z3635⟩,⟨⟨(R u96 Z1238 96),Z5472,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,(R (R Z6971 u21 21) u85 85),Z2028,Z2028⟩,Z2965,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3863,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1254,Z5493,Z1254,Z1254⟩,⟨(R u48 Z2039 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z354 4),Z4762,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1432 32),Z5700,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5068,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z6050,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨(R u67 Z979 67),Z5287,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1869 u68 68),(R (R Z6457 u21 21) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2680 u114 114),(R (R Z7666 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3886,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1316,Z5547,Z1316,Z1316⟩,⟨Z2084,Z7062,Z2084,Z2084⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 Z498 74),Z4870,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1478,Z5733,Z1478,Z1478⟩,⟨Z2306,(R (R Z7340 u21 21) u85 85),Z2306,Z2306⟩,Z3260⟩,⟨⟨Z737,Z5132,Z737,Z737⟩,⟨(R u32 Z1642 32),Z6139,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z7538,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩,⟨⟨(R Z1036 u68 68),Z5343,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1899,(R (R Z6482 u21 21) u85 85),Z1899,Z1899⟩,⟨Z2791,Z7699,Z2791,Z2791⟩,Z3701⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4229,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1369,Z5597,Z1369,Z1369⟩,⟨(R u74 Z2172 74),(R (R Z7107 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3080⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4960,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5768,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,Z7387,Z2331,Z2331⟩,Z3321⟩,⟨⟨Z777,Z5184,Z777,Z777⟩,⟨(R u96 Z1658 96),Z6284,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7597,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3540⟩,⟨⟨Z1154,Z5382,Z1154,Z1154⟩,⟨(R u118 Z1966 118),Z6594,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2838 u115 115),Z7814,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3762⟩⟩,⟨⟨⟨Z314,Z4529,Z314,Z314⟩,⟨Z1407,Z5654,Z1407,Z1407⟩,⟨Z2225,Z7143,Z2225,Z2225⟩,(R Z3127 u57 57)⟩,⟨⟨Z620,Z5015,Z620,Z620⟩,⟨(R u96 Z1558 96),Z5861,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z7422,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3355⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5247,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u67 Z1809 67),Z6359,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2645,(R (R Z7639 u21 21) u85 85),Z2645,Z2645⟩,Z3595⟩,⟨⟨(R u32 Z1206 32),Z5434,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,(R (R Z6889 u21 21) u85 85),Z2014,Z2014⟩,(R u121 (R u113 Z2930 113) 121),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3869,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5524,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),Z6985,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z365 4),Z4775,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u96 Z1446 96),Z5711,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z7313,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3211⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u96 Z1604 96),Z6066,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3433⟩,⟨⟨(R u4 Z992 4),Z5304,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1875,(R (R Z6461 u21 21) u85 85),Z1875,Z1875⟩,⟨(R u118 Z2774 118),(R (R Z7671 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3993,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7067,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3031⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4903,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5742,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2312,Z7346,Z2312,Z2312⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z746,Z5139,Z746,Z746⟩,⟨(R u96 Z1646 96),Z6164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z7565,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3489⟩,⟨⟨(R Z1041 u68 68),Z5357,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6488 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2801,Z7711,Z2801,Z2801⟩,Z3708⟩⟩,⟨⟨⟨Z289,Z4301,Z289,Z289⟩,⟨Z1376,Z5611,Z1376,Z1376⟩,⟨Z2189,(R (R Z7112 u21 21) u85 85),Z2189,Z2189⟩,Z3103⟩,⟨⟨(R u67 Z546 67),Z4984,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1530 32),Z5776,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2336,Z7395,Z2336,Z2336⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5191,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z6302 u21 21) u85 85),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),Z7606,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3559⟩,⟨⟨(R Z1170 u21 21),Z5389,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1981,Z6632,Z1981,Z1981⟩,⟨(R Z2864 u54 54),Z7841,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3767⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4649,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1411,Z5661,Z1411,Z1411⟩,⟨Z2238,Z7150,Z2238,Z2238⟩,(R u121 Z3137 121)⟩,⟨⟨Z628,Z5055,Z628,Z628⟩,⟨Z1572,Z5866,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3372⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5258,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u34 Z1821 34),Z6393,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7652 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3616⟩,⟨⟨(R u32 Z1216 32),Z5454,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,(R (R Z6934 u21 21) u85 85),Z2018,Z2018⟩,(R u121 (R u113 Z2937 113) 121),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3875,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u121 Z1287 121),Z5530,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R u112 Z2064 112),Z7015,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2998 u114 114)⟩,⟨⟨Z382,Z4820,Z382,Z382⟩,⟨(R u96 Z1456 96),Z5715,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z7324,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3234⟩,⟨⟨(R u74 Z702 74),Z5097,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1608 96),Z6120,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z7513,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3439⟩,⟨⟨(R u4 Z999 4),Z5311,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1885,(R (R Z6465 u21 21) u85 85),Z1885,Z1885⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7677 u21 21) u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3672⟩⟩,⟨⟨⟨Z250,Z4025,Z250,Z250⟩,⟨(R u74 Z1347 74),Z5571,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7084,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u121 Z3041 121)⟩,⟨⟨Z512,Z4916,Z512,Z512⟩,⟨Z1508,Z5746,Z1508,Z1508⟩,⟨Z2316,Z7363,Z2316,Z2316⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z762,Z5146,Z762,Z762⟩,⟨(R u96 Z1650 96),Z6244,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3498⟩,⟨⟨(R u118 Z1134 118),Z5369,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u34 Z1937 34),Z6508,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2813 u51 51),Z7729,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4421,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1381,Z5637,Z1381,Z1381⟩,⟨Z2203,(R (R Z7117 u21 21) u85 85),Z2203,Z2203⟩,Z3108⟩,⟨⟨(R u67 Z558 67),Z4996,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1534 32),Z5788,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,Z7402,Z2340,Z2340⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5203,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z6307,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z7612,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3564⟩,⟨⟨Z1192,Z5403,Z1192,Z1192⟩,⟨Z1993,Z6664,Z1993,Z1993⟩,(R u118 Z2869 118),Z3774⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4689,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1418 32),Z5669,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z7162,Z2242,Z2242⟩,Z3147⟩,⟨⟨Z638,Z5059,Z638,Z638⟩,⟨(R u32 Z1576 32),Z5872,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3384⟩,⟨⟨Z936,Z5263,Z936,Z936⟩,⟨(R u34 (R u4 Z1831 4) 34),Z6408,(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨Z2671,(R (R Z7657 u21 21) u85 85),Z2671,Z2671⟩,Z3620⟩,⟨⟨(R u96 Z1229 96),Z5467,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z6962,Z2025,Z2025⟩,Z2958,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3880,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1309,Z5539,Z1309,Z1309⟩,⟨(R u112 Z2071 112),Z7057,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3009⟩,⟨⟨Z403,Z4854,Z403,Z403⟩,⟨Z1466,Z5724,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3252⟩,⟨⟨Z721,Z5110,Z721,Z721⟩,⟨(R u32 Z1629 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z7521,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3454⟩,⟨⟨Z1019,Z5331,Z1019,Z1019⟩,⟨(R Z1893 u33 33),(R (R Z6472 u21 21) u85 85),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7685 u21 21) u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3680⟩⟩,⟨⟨⟨Z262,Z4177,Z262,Z262⟩,⟨Z1355,Z5585,Z1355,Z1355⟩,⟨(R u34 Z2144 34),(R (R Z7095 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3067⟩,⟨⟨Z531,Z4940,Z531,Z531⟩,⟨Z1515,Z5751,Z1515,Z1515⟩,⟨Z2326,Z7375,Z2326,Z2326⟩,Z3317⟩,⟨⟨Z766,Z5160,Z766,Z766⟩,⟨(R u96 Z1654 96),Z6258,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3506⟩,⟨⟨(R u118 Z1140 118),Z5375,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,⟨Z2833,Z7773,Z2833,Z2833⟩,Z3758⟩⟩,⟨⟨⟨Z302,Z4501,Z302,Z302⟩,⟨Z1398,Z5646,Z1398,Z1398⟩,⟨Z2209,Z7127,Z2209,Z2209⟩,Z3119⟩,⟨⟨(R u74 Z594 74),Z5006,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1548 96),Z5849,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z7415,Z2344,Z2344⟩,Z3339⟩,⟨⟨Z883,Z5224,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6354 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R Z7634 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3579⟩,⟨⟨(R Z1196 u85 85),Z5416,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2002,Z6701,Z2002,Z2002⟩,(R u121 (R u113 Z2921 113) 121),Z3800⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4725,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1425 32),Z5692,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z7294,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3179 u54 54)⟩,⟨⟨Z647,Z5064,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5943,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z7492,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5267,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1865 u98 98),(R (R Z6449 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7661 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3637⟩,⟨⟨(R u96 Z1241 96),Z5474,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,(R (R Z6973 u21 21) u85 85),Z2029,Z2029⟩,(R (R Z2967 u50 50) u57 57),Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3864,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1255,Z5505,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2975 121)⟩,⟨⟨Z356,Z4763,Z356,Z356⟩,⟨(R u96 Z1440 96),Z5704,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z7309,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z668 u69 69),Z5069,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3428⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5293,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6458 u21 21) u85 85),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u49 Z2692 49),(R (R Z7667 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3973,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1328 u10 10),Z5548,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7064,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 Z501 74),Z4877,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1479,Z5737,Z1479,Z1479⟩,⟨Z2309,(R (R Z7341 u21 21) u85 85),Z2309,Z2309⟩,Z3261⟩,⟨⟨Z739,Z5133,Z739,Z739⟩,⟨(R u96 Z1643 96),Z6142,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z7542,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3462⟩,⟨⟨(R Z1038 u68 68),Z5347,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6484 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2795,Z7702,Z2795,Z2795⟩,Z3703⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4241,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1371,Z5598,Z1371,Z1371⟩,⟨(R u74 Z2178 74),(R (R Z7109 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3099⟩,⟨⟨(R u67 Z543 67),Z4980,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1521 32),Z5770,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,Z7392,Z2332,Z2332⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5185,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1723 34),Z6286,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2475 112),Z7601,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3553⟩,⟨⟨Z1165,Z5383,Z1165,Z1165⟩,⟨(R u118 Z1970 118),Z6596,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7815,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3763⟩⟩,⟨⟨⟨Z315,Z4541,Z315,Z315⟩,⟨Z1408,Z5656,Z1408,Z1408⟩,⟨Z2228,Z7145,Z2228,Z2228⟩,(R Z3130 u57 57)⟩,⟨⟨Z621,Z5016,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5862,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3357⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5252,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6373,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2646,(R (R Z7640 u21 21) u85 85),Z2646,Z2646⟩,Z3613⟩,⟨⟨(R u32 Z1209 32),Z5444,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2015,(R (R Z6920 u21 21) u85 85),Z2015,Z2015⟩,(R u121 (R u113 Z2933 113) 121),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3870,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5526,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),Z7002,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2984⟩,⟨⟨(R u4 Z366 4),Z4778,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u96 Z1450 96),Z5712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z7318,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3222⟩,⟨⟨Z680,Z5077,Z680,Z680⟩,⟨(R u96 Z1605 96),Z6090,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3434⟩,⟨⟨Z993,Z5305,Z993,Z993⟩,⟨Z1879,(R (R Z6462 u21 21) u85 85),Z1879,Z1879⟩,⟨(R u118 Z2775 118),(R (R Z7672 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3661⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4001,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u74 Z1336 74),Z5568,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2110,Z7069,Z2110,Z2110⟩,Z3032⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4904,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1498,Z5743,Z1498,Z1498⟩,⟨Z2313,Z7349,Z2313,Z2313⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z748,Z5143,Z748,Z748⟩,⟨(R u96 Z1647 96),Z6168,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z7566,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3493⟩,⟨⟨Z1095,Z5362,Z1095,Z1095⟩,⟨Z1924,(R (R Z6490 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2802,Z7716,Z2802,Z2802⟩,Z3716⟩⟩,⟨⟨⟨Z293,Z4373,Z293,Z293⟩,⟨Z1377,Z5616,Z1377,Z1377⟩,⟨Z2191,(R (R Z7114 u21 21) u85 85),Z2191,Z2191⟩,Z3104⟩,⟨⟨(R u67 Z547 67),Z4985,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1531 32),Z5785,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2337,Z7396,Z2337,Z2337⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5196,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R Z6303 u21 21) u85 85),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2479 112),Z7609,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3560⟩,⟨⟨Z1173,Z5397,Z1173,Z1173⟩,⟨Z1989,Z6640,Z1989,Z1989⟩,⟨Z2865,Z7850,Z2865,Z2865⟩,Z3769⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4661,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1412,Z5665,Z1412,Z1412⟩,⟨Z2239,Z7151,Z2239,Z2239⟩,(R u121 Z3138 121)⟩,⟨⟨Z632,Z5056,Z632,Z632⟩,⟨(R u32 Z1573 32),Z5867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5259,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u34 (R u4 Z1822 4) 34),(R (R Z6401 u21 21) u85 85),(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7653 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R u32 Z1218 32),Z5455,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,(R (R Z6947 u21 21) u85 85),Z2019,Z2019⟩,(R u121 (R u113 Z2939 113) 121),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3877,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u121 Z1293 121),Z5534,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u112 Z2065 112),Z7016,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2999⟩,⟨⟨Z383,Z4822,Z383,Z383⟩,⟨(R u96 Z1457 96),Z5716,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z7325,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3235⟩,⟨⟨(R u74 Z704 74),Z5100,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1624,(R (R Z6121 u21 21) u85 85),Z1624,Z1624⟩,⟨(R u48 Z2409 48),Z7514,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3445⟩,⟨⟨(R u4 Z1005 4),Z5312,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1886,(R (R Z6466 u21 21) u85 85),Z1886,Z1886⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7682 u21 21) u85 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3675⟩⟩,⟨⟨⟨Z251,Z4037,Z251,Z251⟩,⟨(R u74 Z1349 74),Z5574,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z7086,Z2136,Z2136⟩,(R Z3050 u115 115)⟩,⟨⟨Z518,Z4921,Z518,Z518⟩,⟨Z1511,Z5748,Z1511,Z1511⟩,⟨Z2317,Z7367,Z2317,Z2317⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z763,Z5147,Z763,Z763⟩,⟨(R u96 Z1651 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3500⟩,⟨⟨(R u118 Z1137 118),Z5370,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u34 Z1942 34),Z6525,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2821,Z7732,Z2821,Z2821⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4445,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨Z2204,Z7120,Z2204,Z2204⟩,Z3109⟩,⟨⟨(R Z561 u73 73),Z4997,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),Z5834,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R (R Z7411 u21 21) u85 85),Z2341,Z2341⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6318,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),Z7615,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3569⟩,⟨⟨Z1193,Z5410,Z1193,Z1193⟩,⟨Z1996,Z6668,Z1996,Z1996⟩,(R u118 Z2870 118),Z3793⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4697,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1419 32),Z5671,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z7169,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z640 u9 9),Z5061,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5879,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385⟩,⟨⟨Z941,Z5264,Z941,Z941⟩,⟨(R u34 (R u4 Z1833 4) 34),Z6414,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨Z2672,(R (R Z7658 u21 21) u85 85),Z2672,Z2672⟩,Z3632⟩,⟨⟨(R u96 Z1232 96),Z5468,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z6963,Z2026,Z2026⟩,Z2959,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3881,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨Z1311,Z5541,Z1311,Z1311⟩,⟨(R u112 Z2074 112),Z7059,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3018⟩,⟨⟨(R Z404 u68 68),Z4862,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1472,Z5727,Z1472,Z1472⟩,⟨Z2292,(R (R Z7336 u21 21) u85 85),Z2292,Z2292⟩,Z3254⟩,⟨⟨Z724,Z5116,Z724,Z724⟩,⟨(R u32 Z1632 32),Z6128,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),Z7531,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩,⟨⟨Z1022,Z5336,Z1022,Z1022⟩,⟨(R Z1894 u33 33),(R (R Z6478 u21 21) u85 85),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2787,(R (R Z7686 u21 21) u85 85),Z2787,Z2787⟩,Z3684⟩⟩,⟨⟨⟨Z263,Z4197,Z263,Z263⟩,⟨Z1360,Z5586,Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z7099,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3075⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4946,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5762,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2328,Z7376,Z2328,Z2328⟩,Z3318⟩,⟨⟨Z773,Z5167,Z773,Z773⟩,⟨(R u96 Z1655 96),Z6260,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3528⟩,⟨⟨(R u118 Z1141 118),Z5376,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1958 118),Z6580,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7774,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3759⟩⟩,⟨⟨⟨Z308,Z4505,Z308,Z308⟩,⟨Z1400,Z5649,Z1400,Z1400⟩,⟨Z2214,Z7138,Z2214,Z2214⟩,Z3120⟩,⟨⟨(R u74 Z595 74),Z5007,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1549 96),Z5855,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z7416,Z2345,Z2345⟩,Z3341⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨Z1796,(R (R Z6355 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u49 Z2501 49),(R (R Z7635 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3591⟩,⟨⟨(R Z1198 u85 85),Z5417,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,Z6704,Z2004,Z2004⟩,(R u121 (R u113 Z2924 113) 121),Z3821⟩⟩,⟨⟨⟨Z346,Z4745,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5693,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3180 u54 54)⟩,⟨⟨Z648,Z5065,Z648,Z648⟩,⟨(R u32 Z1581 32),Z6030,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z7493,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩,⟨⟨Z967,Z5272,Z967,Z967⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6450 u21 21) u85 85),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7663 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3639⟩,⟨⟨(R u96 Z1242 96),Z5476,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2968 u50 50) u57 57),Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28475 ok28475)
