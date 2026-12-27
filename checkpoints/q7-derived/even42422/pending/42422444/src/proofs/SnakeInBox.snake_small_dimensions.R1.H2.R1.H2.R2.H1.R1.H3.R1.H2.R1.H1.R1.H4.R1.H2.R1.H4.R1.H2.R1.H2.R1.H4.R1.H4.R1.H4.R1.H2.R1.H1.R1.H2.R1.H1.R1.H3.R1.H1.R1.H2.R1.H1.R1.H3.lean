import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900815593925050414) (lf 57349) (lf 57349)) (node (lf 1062952877763625100) (lf 909801898902110216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 693636809342795798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3293443) (lf 9076897078030818508882) (lf 3293443) (lf 3293443))) (node (node (lf 10403045515) (lf 1144024267454660680) (lf 10403045515) (lf 10403045515)) (node (lf 135252279746710) (lf 1125976880844259340) (lf 135252279746710) (lf 135252279746710)) (node (lf 8389369947) (lf 9076536759274302636058) (lf 8389369947) (lf 8389369947)) (lf 3440961)) (node (node (lf 118207768879251) (lf 9298113862040845713436) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 882783596853903374) (lf 4228309039) (lf 4228309039)) (node (lf 62129722466349) (lf 9076743930354720194596) (lf 62129722466349) (lf 62129722466349)) (lf 3449251)) (node (node (lf 270353) (lf 9224011622776840503304) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 11006263332) (lf 13490512009) (lf 13490512009)) (node (lf 1144050661371822294) (lf 1098989367538040882) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 774708756574732316))) (node (node (node (lf 4630585349) (lf 900818892459933748) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 7305550241306580729868) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003847) (lf 891795194289373206) (lf 65426781003847) (lf 65426781003847)) (lf 3293463)) (node (node (lf 6346382602072256233604) (lf 1117005968225271886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622839) (lf 945832894944395276) (lf 16711622839) (lf 16711622839)) (node (lf 2089119) (lf 1107970178647736346) (lf 2089119) (lf 2089119)) (lf 3260747)) (node (node (lf 50029859676187) (lf 9298077849736501100602) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 7453367389375915655182) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69826572574767) (lf 909834881834975270) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)) (node (node (lf 30239724216359) (lf 675614713446580232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 901158) (lf 1679437) (lf 1679437)) (node (lf 68727731871803) (lf 8707755023276515573828) (lf 68727731871803) (lf 68727731871803)) (lf 819744752982736926))) (node (node (node (lf 2617434119) (lf 963870386754863158) (lf 2617434119) (lf 2617434119)) (node (lf 16174686377) (lf 134149814779916) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 8707745990788493377558) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473695)) (node (node (lf 96217938927759) (lf 1135024764781297750) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001394393243) (lf 9530359822) (lf 138001394393243) (lf 138001394393243)) (node (lf 1941733) (lf 1107970178648227866) (lf 1941733) (lf 1941733)) (lf 3424599)) (node (node (lf 8043492070650799079562) (lf 108860308766758) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 8707809036785230168078) (lf 1613893) (lf 1613893)) (node (lf 16846348531) (lf 1107996566926999590) (lf 16846348531) (lf 16846348531)) (lf 900809545336029200)) (node (node (lf 97318121808009) (lf 738665113061720072) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713499443340) (lf 129755526299716) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072701) (lf 8707773038774536716358) (lf 2072701) (lf 2072701)) (lf 1144003926154002462))) (node (node (node (lf 900812294115631236) (lf 981891933633462330) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1098981675520925860) (lf 8707601870102859120652) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694811) (lf 9076743922658138800150) (lf 67626072694811) (lf 67626072694811)) (lf 3260715)) (node (node (lf 96766755192972) (lf 6641539518842936737816) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389107741) (lf 7453178238191565750286) (lf 8389107741) (lf 8389107741)) (node (lf 1612353545167224870) (lf 1125990074983792676) (lf 1612353545167224870) (lf 1612353545167224870)) (lf 3195245)) (node (node (lf 10551681742394114621454) (lf 630578722004631560) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 5839069255) (lf 129752439291926) (lf 5839069255) (lf 5839069255)) (node (lf 9298276040563618513108) (lf 909834881834975282) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 837759151089598488)) (node (node (lf 3020201997) (lf 945830694041829384) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 135253487173706) (lf 5436465225) (lf 5436465225)) (node (lf 14093889002893577404478) (lf 9224471024023693590598) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 783720904101576748)))) (node (node (node (node (lf 1204357) (lf 954858789453594670) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 9224317867551502254088) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369477) (lf 693636813369327638) (lf 48933972369477) (lf 48933972369477)) (node (lf 3449251) (lf 1108019656671527022) (lf 3449251) (lf 3449251))) (node (node (lf 24740957921293) (lf 963882481382768716) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 882782500161093644) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 909811792090546202) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 963857191877664914) (lf 7600878300367170224158) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341871) (lf 1062927584633077774) (lf 8523341871) (lf 8523341871)) (node (lf 1639378441399271468) (lf 1107975676206366756) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3244411)) (node (node (lf 29139809902597) (lf 9127116808) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033081294923) (lf 115459727441956) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 115456103563314) (lf 2039929) (lf 2039929)) (lf 837759151358033948))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 639588120282644492) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788950) (lf 82470754369558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3473689)) (node (node (lf 7527046286980775231620) (lf 963886879429279828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524441) (lf 1107962482066833420) (lf 12416524441) (lf 12416524441)) (node (lf 12987084339227268874272) (lf 7748524308352129875994) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3457357)) (node (node (lf 50031738740763) (lf 78073982926862) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 7453376396575170412558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7449731119) (lf 1126007667169984550) (lf 7449731119) (lf 7449731119)) (lf 3539327)) (node (node (lf 2751782919) (lf 7748308125674411048968) (lf 2751782919) (lf 2751782919)) (node (lf 42336231399437) (lf 13153894450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1702429936633724986) (lf 7748542345840383574084) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 918823944785068062))) (node (node (node (lf 22541666230281) (lf 1116992774085738550) (lf 22541666230281) (lf 22541666230281)) (node (lf 168228903354419) (lf 693631310979350540) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401625) (lf 8707754997987748134934) (lf 5973401625) (lf 5973401625)) (lf 3227941)) (node (node (lf 783713206245908618) (lf 1135039058432458864) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451571470490) (lf 6051207674188580175886) (lf 137451571470490) (lf 137451571470490)) (node (lf 16443613413) (lf 891802890870767652) (lf 16443613413) (lf 16443613413)) (lf 3440987)) (node (node (lf 10478020867438799962124) (lf 1062958370958917665) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 46734412128261) (lf 1062927584767868942) (lf 46734412128261) (lf 46734412128261)) (node (lf 2007157) (lf 1126015363751493670) (lf 2007157) (lf 2007157)) (lf 954852740864573456)) (node (node (lf 11342749833) (lf 882780298319020040) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556295) (lf 137452107808836) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792889672658288700) (lf 9224281872839343685702) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819747502097350696))) (node (node (node (lf 1812045835) (lf 1144016570873266234) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 909804095509151756) (lf 1499191) (lf 1499191)) (node (lf 14698569931) (lf 9076861016248450646038) (lf 14698569931) (lf 14698569931)) (lf 3162419)) (node (node (lf 14161207443) (lf 9371657641756916432920) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 9224065669270903930894) (lf 16980091067) (lf 16980091067)) (node (lf 16174882985) (lf 7453376408669798318116) (lf 16174882985) (lf 16174882985)) (lf 3375473)) (node (node (lf 87421577519247) (lf 5682236760618164142088) (lf 87421577519247) (lf 87421577519247)) (node (lf 5839052807) (lf 90170288537626) (lf 5839052807) (lf 5839052807)) (node (lf 2023543) (lf 1107993268392067122) (lf 2023543) (lf 2023543)) (lf 918823944382414872)) (node (node (lf 90673421238059478307602444) (lf 7748515291257270468616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 134154512400466) (lf 7583965257) (lf 7583965257)) (node (lf 17114816703) (lf 1062960570116702282) (lf 17114816703) (lf 17114816703)) (lf 900814494413422636)))) (node (node (node (node (lf 1335435) (lf 981880387217866798) (lf 1335435) (lf 1335435)) (node (lf 7449468943) (lf 9224470989938833129480) (lf 7449468943) (lf 7449468943)) (node (lf 134704470319301) (lf 738672805616582678) (lf 134704470319301) (lf 134704470319301)) (lf 3293453)) (node (node (lf 81000834017446539126980612) (lf 1144026466477916236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639449) (lf 8707754992490189996044) (lf 3825639449) (lf 3825639449)) (node (lf 1794255) (lf 1107970178647638042) (lf 1794255) (lf 1794255)) (lf 3260741)) (node (node (lf 84628054252200188107210760) (lf 7527109346167288709164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 1125977980355788814) (lf 12819325087) (lf 12819325087)) (node (lf 139104127393965) (lf 108856349179942) (lf 139104127393965) (lf 139104127393965)) (lf 3375485)) (node (node (lf 1315079681179164676) (lf 111059801817096) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 120410416455883) (lf 135250937036836) (lf 120410416455883) (lf 120410416455883)) (node (lf 13872528070710125068344) (lf 1108015258624950322) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 954870333855924252))) (node (node (node (lf 13221601413) (lf 1135006073083625524) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 9395552268) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 891795194289471510) (lf 14430134423) (lf 14430134423)) (lf 3326235)) (node (node (lf 43432789811215) (lf 1117009266760155220) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 90169483231246) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 9076707896060143026202) (lf 1876131) (lf 1876131)) (lf 3162451)) (node (node (lf 10404369013426501148682) (lf 1098956383061966862) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 9002902898769591320590) (lf 1548473) (lf 1548473)) (node (lf 111225898279995991998988336) (lf 108859033698342) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 734173610343907344)) (node (node (lf 3691307015) (lf 693629111956094984) (lf 3691307015) (lf 3691307015)) (node (lf 59928551661581) (lf 15838576690) (lf 59928551661581) (lf 59928551661581)) (node (lf 139105067032763) (lf 9076743947946906239044) (lf 139105067032763) (lf 139105067032763)) (lf 954870333990141982))) (node (node (node (lf 79791760605864921497911300) (lf 900822190994817082) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 7748326142271943819276) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 7748542320551616135190) (lf 8120901657) (lf 8120901657)) (lf 3211559)) (node (node (lf 1187857) (lf 1144052854756982908) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 7305586271203111387150) (lf 4094124077) (lf 4094124077)) (node (lf 16443547813) (lf 1098968476816818212) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 103914386186381) (lf 76974940848136) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857246212) (lf 84672461881366) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68727329169461) (lf 1126029657402867750) (lf 68727329169461) (lf 68727329169461)) (lf 1080953530431176720)) (node (node (lf 3959808045) (lf 1062924286098194440) (lf 3959808045) (lf 3959808045)) (node (lf 12322785372643846045710) (lf 13288456262) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139105067180221) (lf 9224317901636362715206) (lf 139105067180221) (lf 139105067180221)) (lf 927833893154439208))) (node (node (node (lf 122891) (lf 927851487487967304) (lf 122891) (lf 122891)) (node (lf 30239992635415) (lf 1107962482066243596) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698504347) (lf 1125982378402889750) (lf 14698504347) (lf 14698504347)) (lf 3309875)) (node (node (lf 30238650343447) (lf 7379517368183718068248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 7305649321597894688782) (lf 12684992669) (lf 12684992669)) (node (lf 131956697792680) (lf 9076689887159191650340) (lf 131956697792680) (lf 131956697792680)) (lf 3506545)) (node (node (lf 12819095707) (lf 7231763262812585050120) (lf 12819095707) (lf 12819095707)) (node (lf 117661167575234) (lf 108861986488346) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523800663) (lf 1062958370958917682) (lf 8523800663) (lf 8523800663)) (lf 963859940656201752)) (node (node (lf 103915460010125) (lf 7453376393276635529224) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033618231379) (lf 134156257230956) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056893) (lf 1107996566927294538) (lf 1056893) (lf 1056893)) (lf 963864889196724268)))) (node (node (node (node (lf 873787397950750852) (lf 1135014320159031342) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 104465417232526) (lf 6051171644292049518604) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 738672809643114518) (lf 134154714497220) (lf 134154714497220)) (lf 3457297)) (node (node (lf 112710479126669) (lf 963883583041880142) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 9224263826554996965388) (lf 8120639513) (lf 8120639513)) (node (lf 2089175) (lf 909811792090644506) (lf 2089175) (lf 2089175)) (lf 3424585)) (node (node (lf 101165338640520) (lf 7896026217641687826484) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325175) (lf 1062927584633176078) (lf 17114325175) (lf 17114325175)) (node (lf 9298240007368015970476) (lf 7382384678) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506557)) (node (node (lf 8412526040113757855906) (lf 134149546344456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8043708269824413548682) (lf 13288128550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708437688) (lf 137447141654578) (lf 136905708437688) (lf 136905708437688)) (lf 878294296917508126))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 11879686313) (lf 111060070252556) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 82470754467862) (lf 16577650887) (lf 16577650887)) (lf 3522845)) (node (node (lf 43433863667727) (lf 981902377450422358) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840795) (lf 108861181181966) (lf 3959840795) (lf 3959840795)) (node (lf 1990851) (lf 9224317877447106904090) (lf 1990851) (lf 1990851)) (lf 3293523)) (node (node (lf 120407060603027) (lf 90168610832420) (lf 120407060603027) (lf 120407060603027)) (node (lf 1614019) (lf 909805197436993550) (lf 1614019) (lf 1614019)) (node (lf 16175169712) (lf 945866977925742630) (lf 16175169712) (lf 16175169712)) (lf 783715955024183312)) (node (node (lf 22542605918217) (lf 738665109035188232) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 16778215474) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372081034555501002938) (lf 1107993268392411204) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 981891931754414110))) (node (node (node (lf 110512261177481) (lf 954865386523361338) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136868) (lf 738667307253137420) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51133398278171) (lf 9076707893861119770646) (lf 51133398278171) (lf 51133398278171)) (lf 3522857)) (node (node (lf 79724190736521) (lf 7600743184681767469072) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 9076473702282449567758) (lf 4094074909) (lf 4094074909)) (node (lf 909351) (lf 891802890870865956) (lf 909351) (lf 909351)) (lf 3539297)) (node (node (lf 12617752716) (lf 630578717978099720) (lf 12617752716) (lf 12617752716)) (node (lf 8412670170696942895236) (lf 107762206408726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104933028053) (lf 1108019656671526950) (lf 139104933028053) (lf 139104933028053)) (lf 774708756306296856)) (node (node (lf 163831125229578) (lf 1125974681820905480) (lf 163831125229578) (lf 163831125229578)) (node (lf 13893197967) (lf 115462277578826) (lf 13893197967) (lf 13893197967)) (node (lf 2089087) (lf 9224434995226674561094) (lf 2089087) (lf 2089087)) (lf 1080956280485314600))) (node (node (node (lf 614411) (lf 981894683016511560) (lf 614411) (lf 614411)) (node (lf 93696104730989123407757334) (lf 1062926485121548300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 738675004639838234) (lf 138003407790235) (lf 138003407790235)) (lf 3506487)) (node (node (lf 47832447049751) (lf 9371765728147973521432) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 738668411596603406) (lf 4228341815) (lf 4228341815)) (node (lf 16846250187) (lf 9002920925262728740900) (lf 16846250187) (lf 16846250187)) (lf 3309941)) (node (node (lf 855771350710796430) (lf 8707502788712033533960) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453641) (lf 10335666202) (lf 44535120453641) (lf 44535120453641)) (node (lf 140204444672183) (lf 1126008766681628722) (lf 140204444672183) (lf 140204444672183)) (lf 1116982327987077144)) (node (node (lf 846773498580074636) (lf 9002902895471056437256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505596499) (lf 16778215534) (lf 185823505596499) (lf 185823505596499)) (node (lf 3195139) (lf 1062964968163213394) (lf 3195139) (lf 3195139)) (lf 1144008874291871788))))) (node (node (node (node (node (lf 90117) (lf 918829992434565166) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 9002920909869565952008) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 7305604289999667413014) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3318163) (lf 9224480037820018114642) (lf 3318163) (lf 3318163))) (node (node (lf 13624270987) (lf 927853686511222860) (lf 13624270987) (lf 13624270987)) (node (lf 135252682399894) (lf 7305793435686459179020) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241820749) (lf 9224110711864247484442) (lf 6241820749) (lf 6241820749)) (lf 3473729)) (node (node (lf 100615985504407) (lf 6715425577628246376478) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 891790796242862094) (lf 4228309023) (lf 4228309023)) (node (lf 68726792233005) (lf 9224317882944665042980) (lf 68726792233005) (lf 68726792233005)) (lf 3539321)) (node (node (lf 1351843) (lf 82472499068936) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 107763145932836) (lf 13490495625) (lf 13490495625)) (node (lf 1144050661371822262) (lf 1107996566926999602) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 783715955829489692))) (node (node (node (lf 2483134469) (lf 918833290969448500) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 7453124193896525578252) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 909809593067290646) (lf 47834326425623) (lf 47834326425623)) (lf 3375385)) (node (node (lf 7526974222789667537028) (lf 1135020366734786638) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622761) (lf 9076743917160580661260) (lf 12416622761) (lf 12416622761)) (node (lf 1144034166482518174) (lf 9076680874462378754074) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3293515)) (node (node (lf 50031738724379) (lf 8043735281518988918842) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 882783599672721422) (lf 516129) (lf 516129)) (node (lf 62129856700463) (lf 945863679390810150) (lf 62129856700463) (lf 62129856700463)) (lf 3441023)) (node (node (lf 25841275035655) (lf 675614714251886600) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535388921925) (lf 16375513126) (lf 44535388921925) (lf 44535388921925)) (node (lf 69827243499579) (lf 891820485741428804) (lf 69827243499579) (lf 69827243499579)) (lf 837759151492251678))) (node (node (node (lf 4764917767) (lf 963877534855512118) (lf 4764917767) (lf 4764917767)) (node (lf 16174686353) (lf 135249326424076) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 882787997719232534) (lf 5973401685) (lf 5973401685)) (lf 3490079)) (node (node (lf 113810124972175) (lf 1135024766928781398) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001528610971) (lf 134149948997646) (lf 138001528610971) (lf 138001528610971)) (node (lf 2007269) (lf 1125984577426145306) (lf 2007269) (lf 2007269)) (lf 3178841)) (node (node (lf 8043618171440365453450) (lf 7382286369) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 945833994456023054) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577880275) (lf 1126010965704917030) (lf 16577880275) (lf 16577880275)) (lf 918823943845543952)) (node (node (lf 11879653541) (lf 9076536749378697986056) (lf 11879653541) (lf 11879653541)) (node (lf 129756131049612) (lf 13154238532) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727732084845) (lf 909835983762571334) (lf 68727732084845) (lf 68727732084845)) (lf 783718705078321192))) (node (node (node (lf 900812294652502148) (lf 1080966176089964602) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134153036562613) (lf 738667312084975628) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072629275) (lf 9224317875248083648534) (lf 67626072629275) (lf 67626072629275)) (lf 3309867)) (node (node (lf 96766755192968) (lf 7379409281792660979736) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685107381) (lf 7748326143371455447054) (lf 12685107381) (lf 12685107381)) (node (lf 16711983305) (lf 7305793448880598712356) (lf 16711983305) (lf 16711983305)) (lf 3244397)) (node (node (lf 10551816850933027127318) (lf 9076428662987640897544) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4899528711) (lf 10067230742) (lf 4899528711) (lf 4899528711)) (node (lf 9298276040563618513076) (lf 945863679390810162) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878304192119652376)) (node (node (lf 7315234853) (lf 74774173073416) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 137452510462026) (lf 7583965263) (lf 7583965263)) (node (lf 14093889002893308969022) (lf 8707809069770579001418) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 810742501865848876)))) (node (node (node (node (lf 1335429) (lf 954870335063883822) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 1062924286232985608) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 9076491721079005593622) (lf 51132995625029) (lf 51132995625029)) (node (lf 3482023) (lf 1126034055449444462) (lf 3482023) (lf 3482023))) (node (node (lf 42333143965709) (lf 981896882039767116) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 9076680866765797359628) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 945840589646381082) (lf 6241755165) (lf 6241755165)) (lf 3178821)) (node (node (lf 963870386017198226) (lf 9297978755151535980574) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 78072707858446) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091597) (lf 1125990074984284196) (lf 139104396091597) (lf 139104396091597)) (lf 3277179)) (node (node (lf 29140078338053) (lf 9127215112) (lf 29140078338053) (lf 29140078338053)) (node (lf 1486230763086635018) (lf 129753378816036) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 13872528070710259515448) (lf 1108000964973576242) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 900809546141335580))) (node (node (node (lf 11074084997) (lf 963869287243235380) (lf 11074084997) (lf 11074084997)) (node (lf 3288670225) (lf 9076437672385918910476) (lf 3288670225) (lf 3288670225)) (node (lf 12618104419557713690646) (lf 1098960780235423766) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3244315)) (node (node (lf 7527046286980976582788) (lf 963886881576763476) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622825) (lf 9076897039547911536652) (lf 16711622825) (lf 16711622825)) (node (lf 1925349) (lf 891797395997245466) (lf 1925349) (lf 1925349)) (lf 3490125)) (node (node (lf 50031738707979) (lf 78073983025166) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564861) (lf 7748524301755060109326) (lf 1564861) (lf 1564861)) (node (lf 69826438094895) (lf 909835981346619430) (lf 69826438094895) (lf 69826438094895)) (lf 734170311808974864)) (node (node (lf 30239724199943) (lf 675614718278418440) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 13288128562) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204713140459) (lf 909834884250943556) (lf 140204713140459) (lf 140204713140459)) (lf 927831144039825438))) (node (node (node (lf 40133852274697) (lf 1135007172595253302) (lf 40133852274697) (lf 40133852274697)) (node (lf 168229171789875) (lf 693631311784656908) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973385289) (lf 891795196973989910) (lf 5973385289) (lf 5973385289)) (lf 3260709)) (node (node (lf 927828394321764490) (lf 1144046257687216240) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 137451705688218) (lf 675618011981463566) (lf 137451705688218) (lf 137451705688218)) (node (lf 15906676933) (lf 909817289648685092) (lf 15906676933) (lf 15906676933)) (lf 3539291)) (node (node (lf 10478164998020239958042) (lf 1126034055449444385) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857270853) (lf 1098956382189502478) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727597867093) (lf 129749754937382) (lf 68727597867093) (lf 68727597867093)) (lf 963859940119330832)) (node (node (lf 11879653513) (lf 891787497707978760) (lf 11879653513) (lf 11879653513)) (node (lf 43435743043599) (lf 111063962566726) (lf 43435743043599) (lf 43435743043599)) (node (lf 114852675792889672121417788) (lf 8707809067571555745862) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837761900606865448))) (node (node (node (lf 106507) (lf 918844286085726280) (lf 106507) (lf 106507)) (node (lf 31339772796967) (lf 1062926485121449996) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119123) (lf 9224434968838395494422) (lf 16846119123) (lf 16846119123)) (lf 3195187)) (node (node (lf 14161240211) (lf 7600842268271616311320) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 738668406764765198) (lf 12685058221) (lf 12685058221)) (node (lf 16711753897) (lf 8707755005684329529380) (lf 16711753897) (lf 16711753897)) (lf 3441009)) (node (node (lf 10671579287) (lf 6051171642093026263048) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512367419398) (lf 10335076378) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69827109511255) (lf 1126007667169984562) (lf 69827109511255) (lf 69827109511255)) (lf 927831143637172248)) (node (node (lf 97318390243469) (lf 882780301137838088) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 135254024044626) (lf 5436416017) (lf 5436416017)) (node (lf 17114783935) (lf 9076861044835752968266) (lf 17114783935) (lf 17114783935)) (lf 918828892922937388)))) (node (node (node (node (lf 1597579) (lf 1080959579020197934) (lf 1597579) (lf 1597579)) (node (lf 104465417232526) (lf 9224479997138087886856) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 7231862349700968775702) (lf 134154714497220) (lf 134154714497220)) (lf 3211535)) (node (node (lf 95117487743115) (lf 954876381639639118) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639541) (lf 891789699415851020) (lf 8120639541) (lf 8120639541)) (node (lf 2089179) (lf 1125984577425555482) (lf 2089179) (lf 2089179)) (lf 3293509)) (node (node (lf 10330573028833030774792) (lf 7822230230848925761582) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 882783596854001678) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368016167116) (lf 111055640870950) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391869)) (node (node (lf 1315079681447600132) (lf 115457848393736) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 113813212455051) (lf 137449960325156) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712130805) (lf 1126029657402867762) (lf 16712130805) (lf 16712130805)) (lf 963859940924637212))) (node (node (node (lf 13221798021) (lf 1144013272338382900) (lf 13221798021) (lf 13221798021)) (node (lf 11879702697) (lf 9395650572) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164807) (lf 909809593067388950) (lf 135804116164807) (lf 135804116164807)) (lf 3375389)) (node (node (lf 43433863553039) (lf 1117009268907638868) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487963) (lf 9529769998) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990891) (lf 9224281848650087874586) (lf 1990891) (lf 1990891)) (lf 3195219)) (node (node (lf 87421711769747) (lf 1056878) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 9076689875064563744782) (lf 1548465) (lf 1548465)) (node (lf 13577380161132323012656) (lf 1098987168514752550) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 756694357259911184)) (node (node (lf 10846928735012546469894) (lf 7453178234893030866952) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100344827939109294114947140) (lf 901170) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140204578660539) (lf 9224317900536851087428) (lf 140204578660539) (lf 140204578660539)) (lf 963859941058854942))) (node (node (node (lf 79791760605869319544422404) (lf 918836589504331834) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864371) (lf 693631315811188748) (lf 64325255864371) (lf 64325255864371)) (node (lf 103972048106303450790821912) (lf 8707773012386257649686) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3309863)) (node (node (lf 9346855575561) (lf 1144052856904466556) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124061) (lf 7453160223793056235534) (lf 4094124061) (lf 4094124061)) (node (lf 15369543845) (lf 1107975676205776932) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 10537353356) (lf 5534653800828964536328) (lf 10537353356) (lf 10537353356)) (node (lf 117111747322053) (lf 90170020102166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1675407239156768852) (lf 134148204118054) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 1144003925214478352)) (node (node (lf 3959791627) (lf 74774172975112) (lf 3959791627) (lf 3959791627)) (node (lf 12322920481182758518798) (lf 134153707094086) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139105000128700) (lf 1062958371093446726) (lf 139105000128700) (lf 139105000128700)) (lf 954870334661230632))) (node (node (node (lf 5033287691) (lf 954873083104755784) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 882782497342373900) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119067) (lf 9076897045045469675542) (lf 16846119067) (lf 16846119067)) (lf 3326259)) (node (node (lf 47830836387863) (lf 7600878297068635340824) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 7453223274187839537166) (lf 16980091053) (lf 16980091053)) (node (lf 136354744303784) (lf 9224263839749136498724) (lf 136354744303784) (lf 136354744303784)) (lf 3539313)) (node (node (lf 105014031999119) (lf 7305550239107557474312) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661570228418) (lf 111061009776666) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523800631) (lf 108859033698354) (lf 8523800631) (lf 8523800631)) (lf 963877532842246168)) (node (node (lf 130304812884133) (lf 7748524298456525225992) (lf 130304812884133) (lf 130304812884133)) (node (lf 1522266157846528083) (lf 137454792163436) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056889) (lf 9076897073632771997770) (lf 1056889) (lf 1056889)) (lf 981879287706239020)))) (node (node (node (node (lf 1089541) (lf 1144009973803499566) (lf 1089541) (lf 1089541)) (node (lf 12752117902) (lf 639588115450806284) (lf 12752117902) (lf 12752117902)) (node (lf 16376307908) (lf 9076536757075279380502) (lf 16376307908) (lf 16376307908)) (lf 3490065)) (node (node (lf 112711552868493) (lf 981897979403911246) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 7748542315054057996300) (lf 12416639157) (lf 12416639157)) (node (lf 1761439) (lf 945840589646479386) (lf 1761439) (lf 1761439)) (lf 3457353)) (node (node (lf 12349284488) (lf 8043618185729653817398) (lf 12349284488) (lf 12349284488)) (node (lf 12819226783) (lf 78072707956750) (lf 12819226783) (lf 12819226783)) (node (lf 9298226494919463764140) (lf 134148203626534) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539325)) (node (node (lf 8412490009117514285188) (lf 135249057988616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634004080183119200394) (lf 13556596774) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056315) (lf 1108019656671526962) (lf 2056315) (lf 2056315)) (lf 774708756708950046))) (node (node (node (lf 1543626759) (lf 918834390481076278) (lf 1543626759) (lf 1543626759)) (node (lf 11879686289) (lf 115458116829196) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 1098960780235522070) (lf 14430036119) (lf 14430036119)) (lf 3359007)) (node (node (lf 81605370723237347941498886) (lf 981902379597906006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8254873651) (lf 111060204470286) (lf 8254873651) (lf 8254873651)) (node (lf 1990819) (lf 1062934181837635610) (lf 1990819) (lf 1990819)) (lf 3342675)) (node (node (lf 120409073885339) (lf 882795691481792545) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630403) (lf 9002920913168100835342) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 1062960569982205990) (lf 16577896691) (lf 16577896691)) (lf 810737552788455440)) (node (node (lf 89462576903014139050622984) (lf 7231862342004387381256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 130305886871693) (lf 108864805060676) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372081034554964132026) (lf 1126007667170328644) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1080953531370700830))) (node (node (node (lf 110512261243017) (lf 954870335869190202) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025317) (lf 738667308058443788) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398212635) (lf 9224281846451064619030) (lf 51133398212635) (lf 51133398212635)) (lf 3162411)) (node (node (lf 97316511015049) (lf 5829873772398985314328) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 693632410490978318) (lf 8389107765) (lf 8389107765)) (node (lf 974919) (lf 1062939679261081636) (lf 974919) (lf 974919)) (lf 3359079)) (node (node (lf 1302559) (lf 7231754255613330292744) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 108861718052886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104933028021) (lf 1126034055449444390) (lf 139104933028021) (lf 139104933028021)) (lf 783715955561054232)) (node (node (lf 1417261) (lf 882780298319118344) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 129755928952906) (lf 13893165199) (lf 13893165199)) (node (lf 69827243729007) (lf 1098987168515080262) (lf 69827243729007) (lf 69827243729007)) (lf 1116985077504344104))) (node (node (node (lf 9597722763) (lf 1080973872671359048) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322647) (lf 76973196328972) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020317460381850) (lf 7453223280784909303834) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 47832446984199) (lf 6715326497336932417564) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228341807) (lf 9076536752677232869390) (lf 4228341807) (lf 4228341807)) (node (lf 1941613) (lf 9076707901557701165092) (lf 1941613) (lf 1941613)) (lf 3342709)) (node (node (lf 270367) (lf 639585921259388936) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 134150754304026) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136905775308983) (lf 945866977925742642) (lf 136905775308983) (lf 136905775308983)) (lf 1135014318682636312)) (node (node (lf 1062952877965025444) (lf 9076689871766028861448) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410953392339) (lf 135256305746036) (lf 120410953392339) (lf 120410953392339)) (node (lf 3227907) (lf 9224435001823744327762) (lf 3227907) (lf 3227907)) (lf 810743601377476654))))) (node (node (node (node (node (lf 141837671120900) (lf 927837191689322542) (lf 141837671120900) (lf 141837671120900)) (node (lf 3288719399) (lf 8707809033486695284744) (lf 3288719399) (lf 3288719399)) (node (lf 8929206034056095482002) (lf 7453178242589612261398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3326211) (lf 1099008059236008044) (lf 3326211) (lf 3326211))) (node (node (lf 13624369291) (lf 954875282128011340) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 7453367388276404027404) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 84665751093274) (lf 8389369941) (lf 8389369941)) (lf 3506497)) (node (node (lf 118208171548823) (lf 7896017198347805163550) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 909805195020779534) (lf 8523341879) (lf 8523341879)) (node (lf 1639378441600868428) (lf 9224434976534976888868) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3187075)) (node (node (lf 1351717) (lf 84671522357256) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 108862657576996) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117028513516011702) (lf 1126010965704917042) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 810737553593761820))) (node (node (node (lf 4630618117) (lf 927840490224205876) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 7748272099076415275020) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 945838390623125526) (lf 65426781003799) (lf 65426781003799)) (lf 3408153)) (node (node (lf 7527046280383705464964) (lf 1144027565989544014) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416622745) (lf 9224317869750525509644) (lf 12416622745) (lf 12416622745)) (node (lf 761889) (lf 9224254827052323602458) (lf 761889) (lf 761889)) (lf 3342667)) (node (node (lf 32437673615371) (lf 9298113888429124780108) (lf 32437673615371) (lf 32437673615371)) (node (lf 499761) (lf 9076680867865308987406) (lf 499761) (lf 499761)) (node (lf 8523735119) (lf 107759522054182) (lf 8523735119) (lf 8523735119)) (lf 3473791)) (node (node (lf 3154452519) (lf 7231799291609604079624) (lf 3154452519) (lf 3154452519)) (node (lf 51132458688581) (lf 16509747238) (lf 51132458688581) (lf 51132458688581)) (node (lf 13946306041455445753914) (lf 9002902928456405270596) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 878304192522305566))) (node (node (node (lf 4765048839) (lf 981884785264377910) (lf 4765048839) (lf 4765048839)) (node (lf 8855234388183685070992) (lf 137448349712396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401673) (lf 9076680872263355498518) (lf 5973401673) (lf 5973401673)) (lf 3522847)) (node (node (lf 113811198713999) (lf 1144031964036055126) (lf 113811198713999) (lf 113811198713999)) (node (lf 104466222637210) (lf 137448483930126) (lf 104466222637210) (lf 104466222637210)) (node (lf 1876165) (lf 9224480007033692536858) (lf 1876165) (lf 1876165)) (lf 3359067)) (node (node (lf 8043618172539877081226) (lf 108856349179937) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181701) (lf 9076743918260092289038) (lf 42336097181701) (lf 42336097181701)) (node (lf 16846315731) (lf 115456103563302) (lf 16846315731) (lf 16846315731)) (lf 927831143100301328)) (node (node (lf 101716168319113) (lf 9224110701968642834440) (lf 101716168319113) (lf 101716168319113)) (node (lf 129756131000460) (lf 134153572876356) (lf 129756131000460) (lf 129756131000460)) (node (lf 68727732084797) (lf 9002920943954426413126) (lf 68727732084797) (lf 68727732084797)) (lf 878297596123529256))) (node (node (node (lf 1138699) (lf 1116994973108994106) (lf 1138699) (lf 1138699)) (node (lf 134152768102564) (lf 882782497342275596) (lf 134152768102564) (lf 134152768102564)) (node (lf 12765696388745191374874) (lf 1062931982814380054) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326251)) (node (node (lf 96766755176584) (lf 7600770210677578252312) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685107373) (lf 693632415322816526) (lf 12685107373) (lf 12685107373)) (node (lf 16712081609) (lf 882795694300626980) (lf 16712081609) (lf 16712081609)) (lf 3309933)) (node (node (lf 10551816850933027127310) (lf 78074452492296) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5839118407) (lf 134150485868566) (lf 5839118407) (lf 5839118407)) (node (lf 9150688575524852891828) (lf 1062957271447273522) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 900809545872900120)) (node (node (lf 7315234829) (lf 1107960283043086344) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 129756465823826) (lf 5436465169) (lf 5436465169)) (node (lf 17114816759) (lf 945866979804856394) (lf 17114816759) (lf 17114816759)) (lf 819749701120606252)))) (node (node (node (node (lf 1597573) (lf 963865988708352046) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 9076861008551869251592) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158341) (lf 9224065673668950442006) (lf 64327135158341) (lf 64327135158341)) (node (lf 3547567) (lf 1126035154961088622) (lf 3547567) (lf 3547567))) (node (node (lf 42334217707533) (lf 1080976071694614604) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 7453376395475658784780) (lf 8120639543) (lf 8120639543)) (node (lf 8389369885) (lf 1062934181702844442) (lf 8389369885) (lf 8389369885)) (lf 3195205)) (node (node (lf 963870386419851410) (lf 8043618172535514284062) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325111) (lf 1098956382188912654) (lf 12819325111) (lf 12819325111)) (node (lf 139104396091565) (lf 9224480012531250675748) (lf 139104396091565) (lf 139104396091565)) (lf 3309947)) (node (node (lf 1315079681447624741) (lf 107761266884616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360156401674) (lf 11006754852) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 113643749955258445950812216) (lf 1126015363751493682) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918823944650850332))) (node (node (node (lf 13221568645) (lf 1080962877555081268) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 82472767504396) (lf 7583703081) (lf 7583703081)) (node (lf 14430134471) (lf 1107967979624382486) (lf 14430134471) (lf 14430134471)) (lf 3277083)) (node (node (lf 1171471) (lf 981901280086278228) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 82472901722126) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 9076689881661633511450) (lf 1990885) (lf 1990885)) (lf 3359055)) (node (node (lf 10404369013426501156891) (lf 78072707817486) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 8707754993589701623822) (lf 1564857) (lf 1564857)) (node (lf 1974385) (lf 945864778902454310) (lf 1974385) (lf 1974385)) (lf 878285499884830736)) (node (node (lf 3691372583) (lf 9002686722688942260232) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 13556596786) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204713140443) (lf 945863681269973060) (lf 140204713140443) (lf 140204713140443)) (lf 927848736225869854))) (node (node (node (lf 40134926016521) (lf 1135014320695902262) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171806259) (lf 7231817308207136849932) (lf 168229171806259) (lf 168229171806259)) (node (lf 8120901717) (lf 9002902903167637831702) (lf 8120901717) (lf 8120901717)) (lf 3309861)) (node (node (lf 927837190414786698) (lf 1135043456478969976) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548349) (lf 675618012786769934) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1062939679260983332) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 1126034055919255668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299652) (lf 1107963581578461198) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68727597867061) (lf 1099008059235991590) (lf 68727597867061) (lf 68727597867061)) (lf 963877532305375248)) (node (node (lf 12416524425) (lf 909801896485896200) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556239) (lf 115462009143366) (lf 61028197556239) (lf 61028197556239)) (node (lf 114852675792886373586534460) (lf 945864780781600838) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 900812295390167080))) (node (node (node (lf 5033271307) (lf 918844288233209928) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796951) (lf 76973196230668) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569883) (lf 1098960780236013590) (lf 14698569883) (lf 14698569883)) (lf 3227955)) (node (node (lf 115459056910483) (lf 6715425574329711493144) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685058205) (lf 738668407570071566) (lf 12685058205) (lf 12685058205)) (node (lf 136355549839560) (lf 891802893555384356) (lf 136355549839560) (lf 136355549839560)) (lf 3457393)) (node (node (lf 105014032031887) (lf 639585916427550728) (lf 105014032031887) (lf 105014032031887)) (node (lf 963883583378350274) (lf 10335174682) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69827109511223) (lf 909835981346619442) (lf 69827109511223) (lf 69827109511223)) (lf 954852741401444376)) (node (node (lf 130304007577765) (lf 9002893888271801679880) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 137453047332946) (lf 7583965201) (lf 7583965201)) (node (lf 140204511772862) (lf 9224434997425697816650) (lf 140204511772862) (lf 140204511772862)) (lf 927836092177694764)))) (node (node (node (node (lf 1335443) (lf 1116988376039227438) (lf 1335443) (lf 1335443)) (node (lf 12752126127) (lf 78074720927756) (lf 12752126127) (lf 12752126127)) (node (lf 14295908548) (lf 7305649325995941199894) (lf 14295908548) (lf 14295908548)) (lf 3244303)) (node (node (lf 112709673787525) (lf 954876383787122766) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825541145) (lf 9002902897670079692812) (lf 3825541145) (lf 3825541145)) (node (lf 1794207) (lf 882790193923768346) (lf 1794207) (lf 1794207)) (lf 3342661)) (node (node (lf 10268885128) (lf 8043618181331607306286) (lf 10268885128) (lf 10268885128)) (node (lf 12819292335) (lf 891790796242960398) (lf 12819292335) (lf 12819292335)) (node (lf 9298240007368016167084) (lf 115454224252966) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3416479)) (node (node (lf 99517413531813) (lf 129751499767816) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314800843) (lf 409638) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130745) (lf 134148204118066) (lf 16712130745) (lf 16712130745)) (lf 1144003926019784732))) (node (node (node (lf 1006706695) (lf 837769597188259894) (lf 1006706695) (lf 1006706695)) (node (lf 11879702673) (lf 107761535320076) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 945838390623223830) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 25840603750407) (lf 1135023665269669972) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228341811) (lf 9529868302) (lf 4228341811) (lf 4228341811)) (node (lf 1925315) (lf 945840591525789722) (lf 1925315) (lf 1925315)) (lf 3227987)) (node (node (lf 102815008792731) (lf 1107967980363235350) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 7748542316153569624078) (lf 1515697) (lf 1515697)) (node (lf 13577380161132188794928) (lf 1107994367903711270) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878294295977984016)) (node (node (lf 1384489) (lf 9076491713382424199176) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 16375513138) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372081034555501134042) (lf 1062957271581818948) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 963877533244899358))) (node (node (node (lf 92919001391241) (lf 927843788759089210) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 9076491715581447454732) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 909809595483504662) (lf 1794139) (lf 1794139)) (lf 3424553)) (node (node (lf 82209907429036952849072140) (lf 5829855753602429288464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 7748308128972945932302) (lf 8389107771) (lf 8389107771)) (node (lf 974959) (lf 1125990074983694372) (lf 974959) (lf 974959)) (lf 3473761)) (node (node (lf 12617752730) (lf 6051162634893771505672) (lf 12617752730) (lf 12617752730)) (node (lf 8412670172896167502018) (lf 10066640918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1675405039931916340) (lf 135247849963558) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 734173610880778264)) (node (node (lf 163830319906826) (lf 1098953083654029320) (lf 163830319906826) (lf 163830319906826)) (node (lf 13893198023) (lf 135253218738246) (lf 13893198023) (lf 13893198023)) (node (lf 139105000063164) (lf 9003074066341757288518) (lf 139105000063164) (lf 139105000063164)) (lf 963862690173468712))) (node (node (node (lf 221195) (lf 954873085252239432) (lf 221195) (lf 221195)) (node (lf 65424633258007) (lf 891789696731332620) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 9224480004834669281302) (lf 138003407855819) (lf 138003407855819)) (lf 3424565)) (node (node (lf 47832447000599) (lf 7896026202248525037592) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 7748371179367729233934) (lf 16980091037) (lf 16980091037)) (node (lf 16846266603) (lf 7748542328248197529636) (lf 16846266603) (lf 16846266603)) (lf 3178869)) (node (node (lf 10671546511) (lf 7453124191697502322696) (lf 10671546511) (lf 10671546511)) (node (lf 1646665) (lf 115459056353306) (lf 1646665) (lf 1646665)) (node (lf 69826975031351) (lf 1098987168514752562) (lf 69826975031351) (lf 69826975031351)) (lf 981874339165716504)) (node (node (lf 130303739076749) (lf 8707754990291166740488) (lf 130303739076749) (lf 130303739076749)) (node (lf 185823237144659) (lf 16375513198) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056881) (lf 9224471026222716846154) (lf 1056881) (lf 1056881)) (lf 1080958479508570156)))) (node (node (node (node (lf 872488965) (lf 819754099167117364) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 639588116256112652) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 82466727837718) (lf 1761367) (lf 1761367)) (lf 3211543)) (node (node (lf 112710479093893) (lf 981897981551394894) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639145) (lf 909804097925365772) (lf 12416639145) (lf 12416639145)) (node (lf 2089167) (lf 1062934181702942746) (lf 2089167) (lf 2089167)) (lf 3162443)) (node (node (lf 1269787) (lf 7527172402059630149686) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1107963581577969678) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007367613317292) (lf 135247849472038) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359103)) (node (node (lf 8412526037914533249156) (lf 137448081276936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634058123378647646346) (lf 14093533222) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69827377979483) (lf 1126035154961088562) (lf 69827377979483) (lf 69827377979483)) (lf 783715955963707422))) (node (node (node (lf 2617368583) (lf 927841589735833654) (lf 2617368583) (lf 2617368583)) (node (lf 16174686381) (lf 129751768203276) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1107967979624480790) (lf 16577650839) (lf 16577650839)) (lf 3408159)) (node (node (lf 81605370723245044522893318) (lf 1080981569252753494) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 67623924949019) (lf 115458251046926) (lf 67623924949019) (lf 67623924949019)) (node (lf 1597603) (lf 9224434971037418749978) (lf 1597603) (lf 1597603)) (lf 3539285)) (node (node (lf 120409073901723) (lf 1107975676205760545) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 9076707889463073259534) (lf 1663171) (lf 1663171)) (node (lf 16846332147) (lf 111058056986662) (lf 16846332147) (lf 16846332147)) (lf 819744752043212816)) (node (node (lf 10920724719606218145800) (lf 7305649318299359805448) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886822541) (lf 111063828348996) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298289549712696230074) (lf 9224480030123436720196) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116982328389730334))) (node (node (node (lf 756688309946753156) (lf 963872585778118714) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702859460773) (lf 7231862344203410636812) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626072694859) (lf 8707809041183276679190) (lf 67626072694859) (lf 67626072694859)) (lf 3195179)) (node (node (lf 97316510998665) (lf 6715317487938654404632) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094009373) (lf 7231817309306648477710) (lf 4094009373) (lf 4094009373)) (node (lf 974887) (lf 90167335862308) (lf 974887) (lf 974887)) (lf 3424615)) (node (node (lf 17044242358287) (lf 7305541231908302716936) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 111060741341206) (lf 1630279) (lf 1630279)) (node (lf 136905641074869) (lf 1126035154961088550) (lf 136905641074869) (lf 136905641074869)) (lf 810737553325326360)) (node (node (lf 3288703013) (lf 891787497708077064) (lf 3288703013) (lf 3288703013)) (node (lf 113813011087502) (lf 13556891722) (lf 113813011087502) (lf 113813011087502)) (node (lf 115457138711704186634747966) (lf 1107994367904038982) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1135014319756378152))) (node (node (node (lf 10403029131) (lf 1135017068199903304) (lf 10403029131) (lf 10403029131)) (node (lf 104465954168982) (lf 1098955282677383180) (lf 104465954168982) (lf 104465954168982)) (node (lf 6241869909) (lf 7748371185964799000602) (lf 6241869909) (lf 6241869909)) (lf 3375425)) (node (node (lf 10256777044238889312262) (lf 7822338307344378200092) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341791) (lf 9224110705267177717774) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930637) (lf 9224281854147646013476) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)) (node (node (lf 270365) (lf 9002650693891923230728) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 137449289236506) (lf 13490512069) (lf 13490512069)) (node (lf 135805995245751) (lf 1062960569982206002) (lf 135805995245751) (lf 135805995245751)) (lf 1144003925751349272)) (node (node (lf 1062946280693858444) (lf 9224263824355973709832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8929206034056162730178) (lf 137455329034356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3260675) (lf 1108000964973805650) (lf 3260675) (lf 3260675)) (lf 819750800632234030))))) (node (node (node (node (node (lf 1138821) (lf 927848737299611694) (lf 1138821) (lf 1138821)) (node (lf 3288719375) (lf 945830695921139720) (lf 3288719375) (lf 3288719375)) (node (lf 1744981) (lf 7748326147769501958166) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 1108015258624966764) (lf 3350935) (lf 3350935))) (node (node (lf 1155085) (lf 954875284275494988) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 7748515293456293724172) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 882790193923670042) (lf 6241820701) (lf 6241820701)) (lf 3522881)) (node (node (lf 819742003801809042) (lf 7379517371482252951582) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 945833992576614414) (lf 4228243487) (lf 4228243487)) (node (lf 1639371844329504812) (lf 1098968476817408036) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3219847)) (node (node (lf 29140078370853) (lf 90169080578056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 111061680865316) (lf 1663051) (lf 1663051)) (node (lf 1144050111280234678) (lf 1062964968028782642) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 819744752848519196))) (node (node (node (lf 4630814725) (lf 954862087988478004) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 8707502790911056789516) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 1062931982679588886) (lf 65426780905495) (lf 65426780905495)) (lf 3424537)) (node (node (lf 7527046286980976582794) (lf 1144027568137027662) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622837) (lf 1062926485256241164) (lf 16711622837) (lf 16711622837)) (node (lf 663585) (lf 7453376403172240179226) (lf 663585) (lf 663585)) (lf 3391821)) (node (node (lf 50029859659787) (lf 738668412871671822) (lf 50029859659787) (lf 50029859659787)) (node (lf 401441) (lf 9224254820455253835790) (lf 401441) (lf 401441)) (node (lf 8523735087) (lf 1107993268392067110) (lf 8523735087) (lf 8523735087)) (lf 3506559)) (node (node (lf 3691323431) (lf 7305586267904576503816) (lf 3691323431) (lf 3691323431)) (node (lf 59928551710789) (lf 16778215462) (lf 59928551710789) (lf 59928551710789)) (node (lf 1702428837122097210) (lf 9076689904751377694788) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 900809546275553310))) (node (node (node (lf 1122313) (lf 1080963977066709046) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 7231799293808627335180) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 7748524306153106620438) (lf 8120901719) (lf 8120901719)) (lf 3178789)) (node (node (lf 113811198828687) (lf 1144034163059310682) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 5682272792713718054926) (lf 137451705696443) (lf 137451705696443)) (node (lf 1876133) (lf 882795691481808932) (lf 1876133) (lf 1876133)) (lf 3391835)) (node (node (lf 1286173) (lf 135247849472033) (lf 1286173) (lf 1286173)) (node (lf 46734143692805) (lf 9224317870850037137422) (lf 46734143692805) (lf 46734143692805)) (node (lf 1126035163149394130) (lf 1108000964973576230) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 927848735286345744)) (node (node (lf 12416524453) (lf 74770146443272) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 135253084520516) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672658419804) (lf 9076707920249398837318) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 810740302842593320))) (node (node (node (lf 1006739467) (lf 1135009371618508858) (lf 1006739467) (lf 1006739467)) (node (lf 134153036538020) (lf 891789696731234316) (lf 134153036538020) (lf 134153036538020)) (node (lf 12765696388745191309338) (lf 9003074039953478221846) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3506477)) (node (node (lf 10403111059) (lf 9297870665461944008728) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 9076491716680959082510) (lf 12685107357) (lf 12685107357)) (node (lf 16712081577) (lf 9076680879959936892964) (lf 16712081577) (lf 16712081577)) (lf 3285391)) (node (node (lf 10551816850933027094542) (lf 5534662808028219293704) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 47834057990151) (lf 135249997512726) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298262528114529304756) (lf 107759522054194) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900827138058944536)) (node (node (lf 59926403915789) (lf 7305793433487435923464) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 14093762642) (lf 5436448841) (lf 5436448841)) (node (lf 140204578889919) (lf 9076743951245441122378) (lf 140204578889919) (lf 140204578889919)) (lf 837764099630121004)))) (node (node (node (node (lf 1204363) (lf 963877534318641198) (lf 1204363) (lf 1204363)) (node (lf 4228243471) (lf 1107960283043577864) (lf 4228243471) (lf 4228243471)) (node (lf 12544200349672429731908) (lf 738672804811276310) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3211529) (lf 9224480056511715786868) (lf 3211529) (lf 3211529))) (node (node (lf 42334217805837) (lf 1135019267223158860) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 7748524300655548481548) (lf 3825639465) (lf 3825639465)) (node (lf 1794263) (lf 84669777625114) (lf 1794263) (lf 1794263)) (lf 3227973)) (node (node (lf 10330573028833030774806) (lf 9372062974519473537064) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325103) (lf 1107963581577871374) (lf 12819325103) (lf 12819325103)) (node (lf 132507057627309) (lf 107756703334438) (lf 132507057627309) (lf 132507057627309)) (lf 3342715)) (node (node (lf 1315075283132653572) (lf 108860778528776) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486237360290619402) (lf 134151425392676) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13872528070710259286072) (lf 129749754937394) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 927831143905607708))) (node (node (node (lf 11074117765) (lf 1116991674574110772) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 90169349013516) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 1125982378402299926) (lf 16577650899) (lf 16577650899)) (lf 3293467)) (node (node (lf 25840603766799) (lf 1080980469741125716) (lf 25840603766799) (lf 25840603766799)) (node (lf 9150418326558640242840) (lf 84671925010446) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1876163) (lf 9224263834251578359834) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 10404369013426366930954) (lf 78073983516686) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564849) (lf 891790798927478798) (lf 1564849) (lf 1564849)) (node (lf 13577380161132323242032) (lf 1062958370958917670) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 734172510832263184)) (node (node (lf 3154436103) (lf 9076473698983914684424) (lf 3154436103) (lf 3154436103)) (node (lf 59929625468997) (lf 14093533234) (lf 59929625468997) (lf 59929625468997)) (node (lf 140204713140411) (lf 9002956971651933814852) (lf 140204713140411) (lf 140204713140411)) (lf 954852741804097566))) (node (node (node (lf 40134926082057) (lf 1144014371850010678) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 7305604284502109274124) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 9076689879462610255894) (lf 5973385241) (lf 5973385241)) (lf 3326245)) (node (node (lf 927837191354310794) (lf 1144050655733727352) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124085) (lf 7231799294908138962958) (lf 4094124085) (lf 4094124085)) (node (lf 16443547845) (lf 90167335764004) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 10478164998020239958028) (lf 5239505895649074839560) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463588810756) (lf 1125977980356378638) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66528305913909) (lf 1108015258624950310) (lf 66528305913909) (lf 66528305913909)) (lf 981891930814890000)) (node (node (lf 828759099802157192) (lf 945830694041731080) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028197523471) (lf 129755660517446) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105067245805) (lf 9076743949046417866822) (lf 139105067245805) (lf 139105067245805)) (lf 918826693899681832))) (node (node (node (lf 1812062219) (lf 927851485340483656) (lf 1812062219) (lf 1812062219)) (node (lf 34638307680295) (lf 1098955282677284876) (lf 34638307680295) (lf 34638307680295)) (node (lf 16846119115) (lf 1107967979624972310) (lf 16846119115) (lf 16846119115)) (lf 3277107)) (node (node (lf 1237015) (lf 7896017195049270280216) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 7231862345302922264590) (lf 16980091061) (lf 16980091061)) (node (lf 136355549839528) (lf 9002902910864219226148) (lf 136355549839528) (lf 136355549839528)) (lf 3482023)) (node (node (lf 10671579279) (lf 639585917232857096) (lf 10671579279) (lf 10671579279)) (node (lf 113263121064130) (lf 107762474844186) (lf 113263121064130) (lf 113263121064130)) (node (lf 66528440148023) (lf 945864778902454322) (lf 66528440148023) (lf 66528440148023)) (lf 954870333587488792)) (node (node (lf 130304007577741) (lf 9076680864566774104072) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 15838593132) (lf 1728595) (lf 1728595)) (node (lf 1056895) (lf 1098989367538335818) (lf 1056895) (lf 1056895)) (lf 954870334929666092)))) (node (node (node (node (lf 1597587) (lf 1135002774548742190) (lf 1597587) (lf 1597587)) (node (lf 11812593806) (lf 5682236762817187397644) (lf 11812593806) (lf 11812593806)) (node (lf 16376307922) (lf 7453223278585886048278) (lf 16376307922) (lf 16376307922)) (lf 3293455)) (node (node (lf 95118293082253) (lf 963883580894396494) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 9076689873965052117004) (lf 8120639529) (lf 8120639529)) (node (lf 1761487) (lf 891797393312727066) (lf 1761487) (lf 1761487)) (lf 3342663)) (node (node (lf 12349284502) (lf 7822239241346715402292) (lf 12349284502) (lf 12349284502)) (node (lf 12819292319) (lf 909805195020877838) (lf 12819292319) (lf 12819292319)) (node (lf 8855504637150434525356) (lf 129749620244518) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441021)) (node (node (lf 125905692598437) (lf 9127706632) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478226456770) (lf 13153894438) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114361) (lf 135247849963570) (lf 16712114361) (lf 16712114361)) (lf 756694358199435294))) (node (node (node (lf 1543577607) (lf 900819991971561526) (lf 1543577607) (lf 1543577607)) (node (lf 16174686383) (lf 108861046964236) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164759) (lf 1062931982679687190) (lf 135804116164759) (lf 135804116164759)) (lf 3490077)) (node (node (lf 43432789794823) (lf 1144030864524427348) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638576115739) (lf 107761669537806) (lf 34638576115739) (lf 34638576115739)) (node (lf 1925283) (lf 9076743924857162055706) (lf 1925283) (lf 1925283)) (lf 3277139)) (node (node (lf 120407194837147) (lf 90162503909409) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222612656) (lf 8707773007988211138574) (lf 104466222612656) (lf 104466222612656)) (node (lf 16175177905) (lf 1126008766681628710) (lf 16175177905) (lf 16175177905)) (lf 774708755769425936)) (node (node (lf 26940786663461) (lf 738665108229881864) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 16509747250) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372081034555501134010) (lf 1098986069003452484) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 981874339568369694))) (node (node (node (lf 110511187435657) (lf 927848738104918074) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 9224065668171392303116) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 9002920917566147346454) (lf 51133398278219) (lf 51133398278219)) (lf 3457321)) (node (node (lf 82209907429036952849072136) (lf 6420151563962208682000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 675618016813301774) (lf 4094074925) (lf 4094074925)) (node (lf 909383) (lf 882795691481907236) (lf 909383) (lf 909383)) (lf 3514795)) (node (node (lf 103364630364300) (lf 630578717172793352) (lf 103364630364300) (lf 103364630364300)) (node (lf 8412634141899923931268) (lf 10066739222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1675407238955171892) (lf 137447141654566) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 756694357796782104)) (node (node (lf 163831125213194) (lf 1107960283042988040) (lf 163831125213194) (lf 163831125213194)) (node (lf 113813078204559) (lf 137452242026566) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104597409980) (lf 9076861042636729712710) (lf 139104597409980) (lf 139104597409980)) (lf 981877088682983464))) (node (node (node (lf 5033385995) (lf 963880282359513160) (lf 5033385995) (lf 5033385995)) (node (lf 65424633159703) (lf 945832893065084940) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855771) (lf 738675003834531866) (lf 138003407855771) (lf 138003407855771)) (lf 3359031)) (node (node (lf 30238650327047) (lf 9297978751853001097240) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564735) (lf 8707601871202370748430) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 909817292064899108) (lf 15906726091) (lf 15906726091)) (lf 3277173)) (node (node (lf 12819095703) (lf 7748272096877392019464) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 129752707727386) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986667575) (lf 1107994367903711282) (lf 7986667575) (lf 7986667575)) (lf 1080953530968047640)) (node (node (lf 130304812884109) (lf 891787500392595464) (lf 130304812884109) (lf 130304812884109)) (node (lf 185823505580115) (lf 16509747310) (lf 185823505580115) (lf 185823505580115)) (node (lf 3162371) (lf 9224480033421971603530) (lf 3162371) (lf 3162371)) (lf 1135001675037114412)))) (node (node (node (node (lf 2483101701) (lf 837768497676632116) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 7231763265011608305676) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 882787994900414486) (lf 48934106587159) (lf 48934106587159)) (lf 3277079)) (node (node (lf 112711552966797) (lf 1080977171206242382) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 9076707888363561631756) (lf 12416639129) (lf 12416639129)) (node (lf 1695903) (lf 84669777723418) (lf 1695903) (lf 1695903)) (lf 3244363)) (node (node (lf 32437673631771) (lf 8855355991966666555450) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 7305793436785970806798) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574799) (lf 137447141163046) (lf 69826572574799) (lf 69826572574799)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 6051207670890045292552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478159274122) (lf 15838576678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827377979451) (lf 7748524331441874059332) (lf 69827377979451) (lf 69827377979451)) (lf 810737553727979550))) (node (node (node (lf 4764852231) (lf 954863187500105782) (lf 4764852231) (lf 4764852231)) (node (lf 11879653521) (lf 9396142092) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 7305793441184017317910) (lf 135804116066455) (lf 135804116066455)) (lf 3440927)) (node (node (lf 113809185431691) (lf 1117010366271782998) (lf 113809185431691) (lf 113809185431691)) (node (lf 8254873627) (lf 129751902421006) (lf 8254873627) (lf 8254873627)) (node (lf 1089999767986520226) (lf 1098962979259269146) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3359063)) (node (node (lf 6862900449933387776138) (lf 108856349081633) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 9224281842053018107918) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 1098989367538040870) (lf 16443662547) (lf 16443662547)) (lf 837759150552727568)) (node (node (lf 10920724719606218129416) (lf 7453223270889304653832) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129756131049668) (lf 115461874925636) (lf 129756131049668) (lf 129756131049668)) (node (lf 9372076526007534436538) (lf 7748542346939895201862) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 1134996726899245086))) (node (node (node (lf 900803498022609028) (lf 981886984287633466) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103366442524836) (lf 7305649320498383061004) (lf 103366442524836) (lf 103366442524836)) (node (lf 50033349713947) (lf 945838392502534166) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 792713258540826760) (lf 6420178589958019465240) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8389107757) (lf 7305604285601620901902) (lf 8389107757) (lf 8389107757)) (node (lf 581671) (lf 1098968476816916516) (lf 581671) (lf 581671)) (lf 3178861)) (node (node (lf 34636696870935) (lf 7453115184498247565320) (lf 34636696870935) (lf 34636696870935)) (node (lf 47834058006599) (lf 115458787917846) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104664330421) (lf 891820483057057842) (lf 139104664330421) (lf 139104664330421)) (lf 819744752580083736)) (node (node (lf 4094009381) (lf 909801896485994504) (lf 4094009381) (lf 4094009381)) (node (lf 5436465229) (lf 134153975529546) (lf 5436465229) (lf 5436465229)) (node (lf 14093889002893577470014) (lf 9076897071433748742214) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1144006675268616232))) (node (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 135252682408119) (lf 1107962482066341900) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869901) (lf 738675008666370074) (lf 6241869901) (lf 6241869901)) (lf 3408193)) (node (node (lf 10256777044239291965446) (lf 9298077833243826683932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341883) (lf 78068681326606) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930605) (lf 945846089083928612) (lf 68727060930605) (lf 68727060930605)) (lf 3424633)) (node (node (lf 270361) (lf 9076437670186895654920) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 11006165028) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204310192311) (lf 111058056986674) (lf 140204310192311) (lf 140204310192311)) (lf 734173611149213724)) (node (node (lf 1062952877965025420) (lf 8707773004689676255240) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 693636808537489430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3285391) (lf 1126015363751723090) (lf 3285391) (lf 3285391)) (lf 837765199141748782))))))
set_option maxRecDepth 524288 in
private def p28048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53a2efc5ef0bbd17862f785e08bbb17bc2ee458d8be6163206ac18101a914be2fa852e8a6b17d429a411382fe044a087c17f021d04460bf81108b9317c42e445c78be2171a2e5c5f10b9514c62fa85308c731a2431c46438dae190a302c67b0c0919ce33d86728c6319ec318462f8d9a18ba310c6cd0c41184636686108d5f1bbc35746a98dde1aa2367c7010d9d1b0638086c08d331c0434c46c78e2a1b1a353c7150d4d138638f84e08d8b1c7c36246d58dce1bda316c6e70c591b4e37e86e28c1f1c1c30744538e0a114a368c7050de9138636d84e08d9f1b7427044a98daa12a2361c6d309511a1636884a88d071b3c25444538d86114a194c685065117de3418328800b17dc00246058c0a00122fcc5f90009199619c866482c305ec0b0416382f6058a0b2c17b02c9035e0c080d682cf05ec0b345cd85b6173277ac3391de93bae0c08eea9da717d47694e9186723a421abc33906ad0e6e19e839a86b70ce41ad4401867e10021ffc33f07fd0ff619f83fc86ab0ce41aa437186760dc21b7c33b06dd100e19f8402880b0cfc2024397867a0e5a1cfc33d073d0e6619e8398873b0cf41ce419b8306066a0cec183033906660c18198833f060c0cf4ecf86723b3a355c2f10d551a060de83290d02195638086548db3093433781d68d0f0ca425486d90d0d19f633e83289e0f0ca434486869cfb09340ec866f9cfa19ba764c169019538be03d80d90149086e07381691d91085e10b832f04351c360378e2e8d4716a438686a28bfb17f40024f0580523aaa30bc6cd0c2d1c2e373870a9e0701dc231838e9cb301e472c4f018b521c241fc4eff81ce05a40864133814604cc0644e7b80f239ea717c15d0076185605e80051c5e185277ec23b01c13bee12180e29df30bd42ea45338bea14ca2afc55f0ba53bc617085ca894b12940798ef102c63bde31d86229d9f00b42628ece9deb132c1ad4ef389ca139c03043b586860f9c1da4619895218640b34ef1889203cc08745cd8be212142a885cc9ddf095c5d54eed8de2186e36b861a9dd708bc1f680d49db701f476d4ee98a763b9e26184be8e331c6431bc6d70c6d3b661bf8062899f133c25f4645867612fa306c60d0c89195e15e8e408c53020476c41bb837618a437786569dbf05fc76f4eab81ce3aaa313c7010c4d3ae675c83288cef1c7c33b4ee581060062771c2e1029d3b8625480d50c161b5230cc63b0d9d182e30586188c771c7c31d4edf822618d40a74ecb88ba3b2a76ec18309a20672767c38306ad1bb61a88ecf032118d631a87150c49147630586ec8127024c00c45198a3a12ac28c4edb81d6006234dc6ef0d35196630686589db3039c00c4ed786a6106a76ac07f00313b4e11783ed0a691c4e38a87129da3009c1a886950c9e064a767c64d0d271b343494ecd80e60e2a765c2bb1c813b2604081449d8f0b1c0a24ec587f21ade00286b70dce17f2761c16902813b0615d89229d7f10d41b94ebd81d6020400c4ebb88ba0fda75cce9b0d013406680814e9d6f01f405246ff89521bfc2ef4eb58952178c37fc71d0d9d04e6176813902a9182618a85868b1f0ca434086090dfe163a759c2e71d630c3419b4eaf866a3ab6196821291bf02cc05888de9d5701f400c4ea986a60f02475c8e5015e23aa753c4df16e10d6619c83589d2f3a5c1944ea58306073a751c4dd178d3a861388ba49d3f01f40504e9d8a82160236cc60d0db1243e2f785f3121d3a6e30486fe9a0312a431a87150da11aae04f81568ccf33c42118d0083d30b7c244850303d20ed433386d70d553a6614385750652178c74bc67d0e3b1c7c38e461d8e0e1872681cd0308be33f274ac3f71d2704c435a862b8dfa18aa748c4c506b13a3e27a851a9d1b13d428b4e8b84720bac0ca81f88ceb1c0433a4e898a8212fa743c4f5098212fa742c2eb04720cda741c4f5097d3a061088d189cff0c341624e5587f2395430e4e7d8dce198273dc38b1cf3389c0eb4e77899612fa73ac339003139ce1fb8e71871a39be34f86b48e1b1b343864e6d89b228fa33fc2e10cfd39ae37e86149cd3143c733c23d0a710db619d836c8bc717bc2f1467f8be21234194814f0cfe399638a86349cc717d429983290dda1bbc34145ff800604c431685ff0d420e3a384c6b50df31bf438446e989a212fa35fc71f0d7d1ab6374871f0d590dce19d83728d730fdc301c6b90aae180c37c46df8e0a1b7a30fc6e70c3d3986718838e9cbf01d472d8e148bf717ec0024e5d80f20e3c71381d89c7b01c410581d88ccb01ec71e46078c0e199272dc6630c03001430186009cb30e3c7138e148c271c1c3094e57886a043272ac7070d651a7e37e869e9ca7009c0c9464f8c0e193a728c33d00620ee41ad4e4f8c8e196a726c68b0d6138660028e190325392e13984211c8139261258e479c7e0fda722c6cd0d71390e37386b69c830fe41268e3f8d721b343384e3d8062006271dc273049938e633486478e0a191a71bc257049538d6373866e9c670e34718c0050d3e38be37e85fa9c5b01e41c64e2b804e063a714ce210699389e3318e258d9a1a8a711c3a70719388634e868b8e0a1a2a70fc07b01b2033270ec1911c37001470cc6470e0a17da70bc07b0031385603a81d89c2701d433181d88cbf1bf432f46518e0e1942708c075041a07621f9c41d07e5) (q (ReplayFast.packedGroup 6 0x1e47c845bd89ea14f42e785bca0c307f43f54ec38012001c761505f87720e6282ec4971ea1416e2198372a0b300a470b470987ee1c242d3505789220e7282ac4251c81414e0019028a0a3108c1388e40a09f13041e24e39800638e4125504d8b26158a825c14b02c618ec319504986160592823c2e10b91411601781f5033d410e23083f884030e041b741fd83fa0ccc100500d807e0f2c80685faa08308bc1f68532a07f02bc1838166874b0e8c1d286c2a07b0a642c6503b88c20fda0f9c47b092207c6216837283db07cc0f6833683d707ac0f88336a0730fd4726ce4d069d157e177855ea06f0bb4050503581060f5c1cd503389f23a22818c42307e940ae815902fa05e0f341e78d6ca05f35fc1e58d72a05b153461d502b96362c541e48b16a05310348045027891e0dca812c45d1e8d408e0cf82a30335408601581c50335407e01581c5033940760cd82eb0339406e171819ea033015408d50178922125c202501588ea3d42809c3cd071d40461e08516a01f1a3c806c69f1d99402e11c82e5066d40268018350a00f1aec1fa500580e21812801ce4d07ed3d9e1d38fbc8af715ec7b3500181d210dc2a184008e3312340478503029a1c642e54fb3876e3eca7ffc2f30a2217527fec2ad02353fee08d8ecf08353fe621f83728c6b18d40874ff7898e06627fac4b109dd3d4e1de8f52859700ec309861d017a3c3407f42c985760afc5b6426785920cac165426584ce0cc41324ff39f7614ca7f8c67304953fbe0f28fb48dff0c2c37f48fb8616178246ec8fb01e62372490c71d0bc1247e490891e9fdb036402f4feb8066066a7f4c2bf03b13f9e13882489d9302047644fe5886a10127f1c463057e3962717c0291c5d3f8632381909fbf117c1fb4fdd8d3e3f6e03b838e9fb3009c1a64fd7881a0d3a7eace35049139e603c8e791c59195e23086569fa7185c05e4fd180fe0ee41cd49218a0213fc4904f0980ee3c227e7c02706a13ce603c8f389c53009c7144fcd8ce638da7e5c4c9097d3ce679c838a9f930d347108fbc9f8f396c0ec4fc582ba02f2376c257004e1bb27e1c70b0b513f0640d851f10253efe0c184cd097d3bae38986849da73b4c7768eea8deb1bd43314fbd80f20e2a048c06701210e4e1c980189c8f391c12448eb83c2191c4754fbb8a3a1c927dcc4f50dd13ede27b807f07760e6a7dac06b03a93ece27b839a9f6300cc1ab4faf846e14e27d6c05b0552046a7d5c54508ee03ac2014fa9862a3e9e14f827e9e5b0ae47964fa5874e0d441c6840708aa100a7d1ce5b03ad3e8626381c91f02399c0cd4f9f86220b127cec4c7097d3e6e23b80eb1ea13e6613b8acc9f2f0f1c75f4edb867e3b6a75ec33f1d793e5672d81d49f2709cc1244f83881a2e8a7a6cf830d1e1a7c1c583c71e9a0dca7c8c0050d163dda7c7c19d0336093c0ed82490cde07527c6c1db03353d062128f409f1700bc0e483811e313a5e74b85e09f131a7c1c64edd838e096e12d8edc9f0f11541fb4f85805e385a7c1c34b06ea0dc47a6c41d1e993e0626381c9070213c27bfc3f506ea10741b84f399e721a927bec021136d3cd61c18f349ef710d47ba4f79804200dc2fd4f77874e0d427bac46b1ea13dce01b8f4b8bf63d2c34f8eaa9ee30934055ce350bf9029e0558007014d3dbe2a2846b0805086618a82189edb16f424985b69ed700a40314f69857209327b3c2a10b313d9613a824c9ec7075c337824a85070dfc1b8428185060cb41404e3b857238ea7b0c0a304620bc40fd4f5f88d610b47a84f5d898a0df41ab4f219e420d427adc6630d2638947acc34d1d573aac1c54f5784e6268a799c4dd1e653d5627884ed055616627a9c03106ad3d462a284049e9f1a2c1a64f4d87ea1ad4358869f0d160e2c755834a94b7079452d4f4b9e420d327a4c24f04913d1e1c78f459cde0fda773c53d1dcd185e30b86629e4709d47914f43880e0fda7a0c277008203fa79fc4dd1e7b13545d04f3b86e60dc41e383751c520e2a79cc60703a916ee1be836e8b7316ec25985b89e2306e47884f378422075279ac02d1d213cce26d84d51a613cc620e8f289e5f187407f4f2d84e639f2795c64306513ca61be83709e4f0ce426284be9e4b009c00f89c89e47095c1244f218d16001278fc27f053e042278ec1e303253c6e10581d49e33036403040fd81fa187c2fe4f178c0219c41244f1585823c5234dc4a90d360dea78ac2c3066d3c4e17a81588cd31b44334409181a60242609c99f0042304a788c01f031d3c3e1c78f0d883a3c2e1e383729e13117c1b78371078e10741c78e6f0ded3bc622f86f71cde38b2771c0370c013b6617985d69d570dd41e3836e9d33095c742c2491c7338e40c9470580f21c1273ac2b90db1340634786d30a1123ae011818e91bf01f40188e74899f0ce429e84ce8e3f0ae412581d7049e076c0cf452d881a0fd2282c5c10a5a141237ec33b03061bf238ac3f51c9a0d42374c1830a7a1ba2383c33b1d551c1622f82b9071e0934380c6730d491bf60178eaa8def117c1fc46f59c4a0e3a377c5310a3a12a2373c05701c51b8e1828e988dbb05f468046db91be23aa33fc17d0cfd1b5e0168ed8876b120c1da46cd8be23bc2344c17d1dc519ee1518e848b2317cc2c8458b8be6162a0a6c17d0299052e0be814a829305f40a4414f82fa) (ReplayFast.packedGroup 6 0x455c5aa51a3898a13045e051a188461bda8cfcb9d01d62daa8cec1e30cdf0ae489f866f1c6d38660f180791c31466e25085bea333131c8cbc4c1171546562638b52a3270aec0ec4cf9898e33e28c8c4c722f9463e2638b86a27f01d489f518d89822d828c5cbd901d22d728c4cb7301d62f628c3c1d304952d4e5a980e917112d865f280e916c146160758b8896ef2f940758b7696eb46145ba80e916a1461608e80eb16e9460e2608b7697e313042618bf0a3032dcc0738b5c9ce301dc22f8e711fbf10347ef46118c2219328bfc06d1e4133e62618cf8a2fb130c5c74b7b89862dea8bdc40d06c545e62618bdea2ef2e0c52e5175804a28ba8b9c1e503ad45c60748b56a2df2fa407484c316c92dd65af80e716e928b651d80e9145945b62628a86a2d713045d8516981d629da5f4c4c317d1459e2618bb49707008c5c15165881a2ed28b1c40d206145861d88f2086d301a4302436386d20d8c81c515f847e03828aec40d17e129062068a40a28b05748a2515b898e2d4a8acc45507393e1e790860507421aec7c3839ca2af039c5b551558326454e12b8ba280cf019c300418d8c8e06328a8c1310c5e19c2876c075057243b28a7c4c7170145360138b80a297009c5bf514988f20e7a324c5c10c91451e0f18e18928f198c4a34ff185723fc2652cca5057235aa797c271049919ae797866aa28b0af474946258d8e18928a1c0d9014145065ab80e716d944fe15c81d6a27b2d4c89dc0e716d144e65b280e716f544de5bb80e716c144d60738b78a22b103488a513389ae137c5d04603881a180a334c40d0cd11ace3598e410c3a049407f513199da1364664512f9c6a3f9a896c4d717e91c3e339870ea25303640049128a257117c03b900ca2533fb4893d0a100c13d8606c8009001e3d847175125822e0172891c235066d44865e884d517a94476020911ca23f007c4c6511d841a3e5288dc40d17a5446626b8bc2a22f10348035115801e12ac1cf839b08aa0e84804511389ae2e3235bc0430d6e40c27c4cf890d1d44460aa80a09d571a4c7128eab1fb1443e0f181930c9a44363498e4522173dfc1a75109886a0dc2883c41d2179441626c8b4ca20713645a45101847a090c05250ff891e0e7a87ecb0d081a2c1a87dc4d5161543e6004838100c543de19982ed05d643d607180a0a1e7010c30046d385c60982324c1930a121b4c3244e3f9c7e0fd2878c4df165504e609c80a8a1df0ae4339906b01f60932785cf0b1fb543b6055824a9c730ae471c50eb877e02a20f8c3d503e142a68548abc92330b9c0aa4905892e0e7a481c695069d23b648c890301e623b2477cae115ca0f2456f48e191c2241407888ee959b2b3415c8ac691c303e407a88e0a007106c2004fd59636095c5a5464ba0062b0a0fbc1911faa192a0f7c1f703de0cda874c5d90b05439e22f8f0907ee0dd4726500384ae2ad2334d003069d155e3348556a1cb117c15c8e48a1c7117c1c6460384ae009c1fa86030d62191c34581930a063f3a1b0c6bb0d2a0fd41b0834ea1bf437c58650e189ba2d3286fc4d91695437658584df165d436e86b8ab2a1b313645a150d789b22b0286ac4df21a7136459750d19566433e26c8af8a19b135458750cba1961aec37b50cb80ee1812864c45f1fb5431e26e8b329f27095c7c9508b88aa422a862c3c70401430e23a905d073d42fe03c80050c02191c33190bea1830dd48484f5b9eb606bc0ea50b7a16e092285fc07903c607540d2818ea17b0e041b84e3388be01dc7194fe784ae3f9a85dc2bb1c7141a603a82b9015638da71cc1e320d238e285cc2690b0d42de1348584a16b0ae471b50b38ce21154349839d21630e847e750af84ae42b615e84611c9142ae11b8212a153103456150a788aa429a813d027073d401e021842320d6401a853c3a10739403635b83f68e3f01d438f4f2b82fe3caa371c5ef0dc51bbe0c086ee8b1f05fc2c74fd380e6403237fc0711fa517de0bd86fe85f30be42fb4677851219da796c0751e593f4603f8fd0a12b088c84a4f1b80463c6a830c18320c1024600e80908e330b7c38c4fed80523fb2298c3ed0a61411e2469046a0db13dc836503d88a240f2852c0e91fc9417e03f905e8d9b12343664689891a1a2284cc4cd213141c61789070a08b13348224f5389963d4a851c2ad022d3ec62698fb0a1430aa408b509f85e6175284ec32f066a09f284dc2310425426601781f50335425e11185328bef0b3c14385f6a12b148c29950938466086233bc309089203d42ba81a1022209e433b8622a12310fc1b8508f804a3c822c8c5490b2142362a284be8c07095c30183f4a11701fc1ce508980763982843c54308661012298c22f0a611bbe11783ed0ddd421627b807f07760e72362c6c50c65420e72d8fb48b4312042d08466a10307240cd507f8986164c276507d8986164c277458f853211442c7507b8d8641e636084289e5703c41458f2b02cd3cb61068f2c9fa30ee482b8fd0a0ef137c575507586de0dcc1ba841d207141ce8398b8e9fbb3f7435a5073881a2e0a78dc1e1031d251e0388f1a927b251c12b893c9ed703847b580e2a0e3027c0ac506f80de1812836c3b7073938e60f18e3903ad41ae03a8604a0d3393c0c9506785d6097a7e5c53b1f9541962a084f50b7d3f4e7e981d89d27410c2308e92a0c7))) (q (q (ReplayFast.packedGroup 6 0x2d6c0748bcc988f311c07380e91951311e60180eb188d2eb623085c3057e1c225bdc4d91b992ad626391be87e71364625434b82660d2c8a0834b22d60d2c099917109862ed48b291b3175a2ad403783f3007a2e521f9cb7b004e12ac007860507e5251e01e894696f7453c1a5c34b1f7e039c8c18fbf0696131c89d802701ce04cc5ba90e516f53efe099834b1f7e130489b4fbf9f7e009c099834b16ea130c5b290e5881a095c8874fbf8266456a604cc0901ce03a465a4c09981203ac62f434b86963efc8b7825722fa1034872517d826646348b78fbf026646a28b7c34b1f7e45bc8d99198a2df04cc8ca4fbf869646440138fbf0d3a2fc27dfc13322dd384615c80750c0e38448cb4cf989aa2e421a5ccf922fa46142068fbf069619cc15c8e3723313efe8be9185081a33e425684ab002e2f6c7df8b87004e47be12b8ff123ad461667c8bf0a2fb33e4099918c99f333e48c284c722f90d2e255800f0d761a541fb834b07e945f6900917d004e01d415c91bd233a078c33186d90c0206c48f7517d971a01d415c84d922fa10348cb86bb23ae0fd4010841d217a261a8cbc60703b208445755185826646140c29194a30b04cc5a991a922dd396e72d8e3c99f333e4013918e99f304cc8c580750572461467c840d23ae486c303867303b209340d58b9aa30b0ae403a81e3237a1b645cd866320df06c43004f6781d22d8a5b4c4c319a11af601e906e8cbb09c478b42cb89b233fa099c6bd2266485435e84c7232e488c35e8133098e461432e8b69057201d48fc827109ba0b2c5c88ab1086648041b98b87078e2e347b38e271c21197626386bd02662e22165c20b02ba38f4165865ca4471af48a7522180ea0ae490bc2711ee11c36105870ca42b131c5c251f98d7a131c5bf4e138c0208447095167880e0d3a8a3c15d05721bfa78ed18518f93a660f181d4955f13645f346bda28e010478e8e99155e1af40138ab500ee3d2c1d3916aa28f1af45ca4ab5956a48045d64f1d804e2abc03786bd176647c48b54e998d7a47e25b6cf671c423dda557c6bd02662db235ec6bd004e3a648a38aaf1e3945460139068a28f01048344fe1836a3f8278ec4c1173d3a66557813309822dda557c6bd004e3a6435e915101d646748a3916704ae009c78e921500f204cc5575215a42a487c6445215a4022b6a8a8c6bd233a04cc35e914722ce454486d920100f246228a8c0270d7a095c78e916722a2487c0999188a2a31af48a3916702660e1c900915115c53a6613881e31d31451e01d8257004e01c48a351e597ce03ac5bc5167a33a04cc8998b71226603ac5e64be984221c3235ed16717d21af403a804117e2009c90a46bd97e22fa48f292170d7945e619881168d7b2acc900917900ee0e9c75586bca43f0e9c755521d8422076290bcbf100de009c01d92158c021af633191bc8c7318e435e520d89b23622905c43907b60dca8ecc47921092fa65bd813301d62fa2557d18924022aba8a8c0eb17b2480455e4133898204ca7eec3751e113e268a8824c9ec30cbc0fd4f0b9f120d42099c4c70266009c90b4133898e04ca70ccfdd1fbd32ee22f86bb0d4a1bdc20e8f0a932b136465d4133a41647649068e1907de03bc076921523ae01e47a6860507420ea401b8009001e2afc51e89951ec20364099521b8c0a475a8ecd1d924154836263920ca43311e41ce520da41a009c90c520da41a486c90e84c11c322f6a90ed2011c32130455f521ba41a476690a803b23b1486626092179c322e2a90ac40d1c322fc2909c4c1179d48461388d2ea41f13046e0520d8982482e70c9133179d48260348a22a40f136469f52059a3e13646cc43f38d761a54790834f07420dd41ce837108aa0fca4a3c601128d480e26c8a929c33131c70c5201895647fe00791b48697107422a8371073a0dd41d0834a8d3b0e9c34e51f183c63e5288ac46f23b93e5601d82111f29386688a83a71c3247e48f89166a3fb13645bc51fb89b22eca88ace19229a38648fc8bad22ce445420683d723ae46e455a51f9a2662eaa0c7c4c317a6103489984ab170a2f2c5b880272396078c03a864d0cc6063c0ea81a5173147de26c8b94a3eb13646bf51f389b22dfa8dbc4d91ae542fe6b984d91a2138662638e19236e0e9c85f91f1881a01e47a650bfa36e464401391ef008242fa8f7c4c3174538668db91331c3247b60208b989c3344cc5c291e3004e095c70c51eb826203e41264f4f8c5a04c234ed0e31e121a741ba8f4ea3d33c2401b838113a9479e26c8bf4a3cb44cc8f1c4c317a547861c08f08a36f131c8db51df857238428eec3d5073d47360ae8e94a14f429c1a851b7a39a46da8edc0ef238d476680291d78d761a5488551d589b233b28e6d1cd23a1474e26c8c7ea3a32dfc8e7c4d91719473620691330956009c301841d239a1a4c8e5834f06ea0dc45e551cd84ae3c763268f1ca397003c3498e4523933f3c853d0a707ed471e08e80eca38b00ec83751c3824e0fe28e0c4c31b8946fe2618ceea37b078c89f51bb8986354a8dcc03b200946de2618bf509b22e8a8dac3d7204d388e03b845f1c45438e03b90e2a3670e9c7385171a2e22eba8d8c02314692db65d780eb16d946ae8d58d7aa35f130c69f51ad898637ba8d5c0eb193146a68ce8b74a34f2d640748bbea34b2d540748b9ca2af) (ReplayFast.packedGroup 6 0x494e7ee9248a4a349346a8524f807a0aec0388e5aa49b136489a41ab8ce601e415d8605049a06ac0ec524b89b23192921c41d049e42da6a8d2432496455c8d2909106ea10fc7fc80e7069604cc00b80151c320e5425f853b122b2e9c5d1866988c219a21cac3d709ee0e546a88d4b1612099c10b82b90422118448a4e19878e04cc00b8015249a12fc29d8e18a49b0f1c2598e190b264852925d1c722ad49262068e4d1fbd491e0ec85a90a560e3a922c45f1a8538665d38b9b1746118470c4f4788ba0f1c7a35243869604cc00b80150a8212fc27a8b9ea48308340f1807503a93fa603a8fe8a47f135468c5207a40e37ba91ec4dd247713646fe4f598d2a1a947ac523989b23792887c275221d302626c8c08a46b09c413a8d46a43f105490951cb83c601d47ca434b86963d6e8fd8b94976f13545db4cf99eb62f82284ccf923c90d2e8e58509069648d490f827521ee13548f2523797da03ac5be52358a120d2c013906f09b2479290fd1cb0a120d2c013919f023a46f403a86630c02487c01d8b9b15660f5c5d280ed06e548ce1eb83729ecf3d9c5f3523189aa2d8a8e5c50916ea0d2c013906f2349470e8e18f409ee701bc01d815d1ee617f287bc1e300ea39d2284c50909ba43da8aac4d517e943de79e85089eb713545ee4509a1ee14247ad9228a1ef14245d28f5b8696078c00a8133002e12fc29d8541004e003c87b84d9128e3d6c91891b5158143de1a581e3002a04cc00b84bf0a76150401390f7246248cc8e5864d22a948ce00a8133002e12fc29d8f82a4632f8c5ef8257217543de1d380791f063d32284c509245243da917c4d91be148a626c8bf6a1ef2e94284c34b004e142487b906f83c646f403a82b90cc641bc36c50f78696009c0f1922909b248bc83a894721ee2f724a3c071128d48be1a5802703c613640998407081a12cc89a82711d0a093c9098bf4a457093c909522986963d6e0f18027074e01e47ad8f4a8a1348a42844f4f80de00ec0ae8f4f0bf948a61a58027026638e48ce91bd049e198c3498e452452101c88552298966484c5d149858966164c74e85ab0ac514261a580270a1241d41e38b6d17360f5c4c291d6a42b12742c050f787ae2b02284c4b30696009c0998407081a14245d18b9b09f2164c2b2824f21762e9a324c24f0c9143962c9907f1d5713cc5d6c2410a711b962b082ef04bd14261a581e30966009c09983a700f23aac5d1864d0dca064c872850886972eb41a58b7e9ee7187c07f4e13857e11848218f010d6a197c2938e1486970d2c5d68f7309f600247d0921521ee2e8403a8b9505722acc4c480211c25456e010915aa42b43dc1eb8ba124523fe490a515b806e04cc004915a9c2700d470951958cc6465287bd22b17422e548ab84fb0266005c00a8009001e2acc03882111f4226240108f791f2a197c0ed81e509aa07640cf902314622e9415d90f704c62e9c27c8ee8a45b465c4c4522b9742482c90ac4d5174926168ab91b91565260e4c180e713093dce1a58bad242a2e6c7b991570266002471186a10d4a38d4303871f17293dce5cd83a701de04cc8cb8f73131148a61f791c6a44f109471f8f64a42b2eb45bf4f7380f200847b94f8f8a76484a79dd1e1136d2eb61a58f3b1f1e136489a84d9023a489c5d684f9042e2d8c1338bb317f22b0415c84dd08c2082c5fb8915072a3fe25d6c4d90266005c00a84bf24522fe45d68bf50a7648525d6c40d175948a62a09214a44f0f5c5b18ff9242948962f191cf82ce4646306872887330d3422a83a1073144d689a8b629f1f04cc8e784d909ba010427d8009176646445fb82710042482c5608071041618047c78653244706d40d9521589ba2fda909c5930ac944ee35a913b0d75480626e8bb69e7747e41d384fb09b201e479d9190a3f313645ee49c1883a42f44e051e38a7646fe2c98580869746fc1a58b9ca2b701d48ad51bf86962aba8cbc1c90702465c87c51a9a17a03b45f5509f8b26067c84f8562a3330e048945197a14613ca1a5c0e906962d8c26c91a4869703ac1a58b7919f313648cf434b99f213ec8cb8ba12322008426e834b17ed465e00484fb23a23e8426c89890042262403a8b95026600dc004915aa32b19c438f4cf999f2467c07591fc99f303a427d800919f22d4c5ae83a700ee469479d8fa113053cee01080391e9533e627d8cf91e7600848c8c009171a3e844cb4f3b99f23cea8c6c4dd17c13cee27d8009171a2f747d083a700ee3dcc4cb4cf999f2008427d800923e63e8426c898899f313ec0049185074e01dc79d8f4b086600dc0208cf91f4226228c2c4d917350d2e00a8017026600242a18433097e0dc41b9834b06ea0f5c1ca83fd080e0d3c34786950cbe19cc8e2871f15f13d661d380771eb11c063808f64a3070aec649517d87ae08028b8c0791e9503de09880f7049945be18c827ca2d716048b2c49d06e5456e7bc85fd0cbe38d438f514f84ba067a8a0c3cd1d99445627c9114869712cc1a5513b8cbe19cc38f4f3b874e01dc79d510f981609c464850e58b824392846c4f921194396127856686970dc41b9837507ae0e5458d83fd2372101c481418f879a2fa2076c43f086603b2099d1330696484c899813306963efc87280e7098e063c89990e5069604cc7df80e716e246cc8f150e5a2660d2c0998b5a9f7f)) (q (ReplayFast.packedGroup 6 0x8451650afa15e46228ccc53b0b2615828cbcac51a65462e9088c48a3132f4426c8b98a0ab41546ed518581f2410a82ac4d91a653a4e13a905485bb376c7748ddc82bf01d423082bf20863a4c78086b50d76057c315865f20d6178c09781d7004a1c8416e8e65029d46060e49098a2b7370c26c8d2aa2af11846e4513d89ae2fda89cc4dd09be2f5289bc4db184142be1f790aea26b173c2894621808218843004dff89b234725c8cb9109aa33721ddc40d1bfd04e684283bb03ea04e4822510b847e038a6fdc53b1bf543e668c84d51a393f867f086b0a15f06ac5d981ab23ed41d60d5834b176140de26c8d8ea04f1c3c2d4502380e61802310c4250c413f6e14e827e8c43188472291c29f970af45ba4f7985722dd20d5cf7909ba3de40d592289e4713646844e3f884a103471f8f229f873c241c089d68c3f109413a85fd1d8a187c71a80ff02523d927bcc1ab1e1d3dc610880711f8d3d9e00b80151e9b14f47434f478b9e159a7a2c49b1e7b0f541b94f1d807a4012786c4d91c0d390626e92288e0b117c15c87051e1a3902080d197217a072408090f89e1f3cf45d24ee38a76487a5bbc4d91415094e03b806f166906ae0d580ef238e094a284c0211dc5094e2848b771e8a13dc8ff8015002e04cc8198253035648dc55e8f1d057600ec03880270c024794331921c8a13094c0d585690a1204748ad8f0e9e8b094c1a58be49e1f46a44e78ec189b2281a72cc15d02612f8e1d48f4a96ef2f8c12981ab01de04cc5bb802700423c748cb899296ef094c099834b16ee3a0c91b918903560aec03c8b75233d393622f8f4521c53866020803b16112f8e8ed81aa96eb010490b4ac580824882516c0371ef217f4762862b1c6a47aa48bd22b0495245622f899484a706ac48a82528afb0aa408c4253802a04cc00b8253097e14ec1a0841903562dd45f18ac5002a04cc00b84bf0a7603bc516807913222e6c5ef90bd232e09c4206857d04ca2e1c12b8916945b28b40208b9b1f0637fe7a3907496eb094c5f18b749aa310e41b94be3801e0f548134b7596ea46145ee4b75802a04cc00b8253097e14ec0d58ac5006e01e4516ca2d0c0a2f7c5b0c40d23ad2b1600a8133002e12fc29d854101de2ff4206907507aa2f8c8eb80791e9a18141d4803b006e2914562919913392d4e1d48f4c945b11744cac605132926a60388ac084a706ac1298915804e008448a49959d8a1a94787425384a606ac09983951d0613dc4d48279057613644ca8b9a9353265c5fc8bdd217a117403c8ba1083a0104762499588ba01e4292841d06e60f1c1c78e5d0d42149c7e1468787461a1a48ac0ef0266245426c922d16fd24565c69197132d19e6206910a84a70d2c12981ab006e0e5427b867904e213645ee868980f20aec7b8467997362e8415d845d00f23de432f869f0df2491a334c52b0b510e561a5899484a7094c5fc827989b22e9a129c4f517e62e7a0d5c34b0266005c00a8009001e06ac01280270042094c5a98a2d16c207d484c904520460e547e582792122264c1318059206d0e5609981ab0696094c5b08e8316ea009c5a9802109ee09e47fc8bed078e37fc8d242798266465c4d4425384f206ac1ca80150266005c25f85410a76000c0128253212200844c142798356000c01280150266005c1ca84bf0a8214ec1298021004e13645c68669132d094e2b49157174610345d382bd08c242b481d8e9504a61ad435d862b0ce604bc126830304f219e431b86890e110e560d58021004e24541ca91c72122260e26c8381132d24561a58133227a44dc4c18e8309ee460489a9157041a19a40738ff916fa0f1c35ec45d05763972334c133232d06ae0d591a509b23d9a0d5c6690266005c00a81ab097e150429d8d511c9a42441ba86bd16e6479c48a46bd86ea386472c91ff0d7938661ba891498131afc2154b73881a42ba0d5c34b096630246a88e4d1ff2424421f8375072a06ac27b92150b262dca0d5c3c71aa2302470c81ab23f1386626c8bf8872b39347fc843f1aa20474604834b072a3862726d1c71aa137ee2c9916a9aa349348ab452588ba0fe478086b50d3e14941c74c09869613d44cac99517e713645f7499586962e7a334cd510266005c00a92511ff20f1c3348995097e15045ba8bed17e647fc9278abc97e706ac8c549958cd249447fc8d51069626545f984f707ae37ec9278b4097e735449288ff9078e19a44ca8c091bfe2fca0d5cf030d4a181c0d54dffa3163d9c1068fe297e713646ff49958cd235441a584f5124713646fc4669a4a242441ba8ff9078e35440998017002a265425f85410a76248c8ff924d0d7a19a4481d24f15851af65fe8ac5081a1af44814b73a2ba2fcc726903a92470d0420c80e708f62dcc72c8461057a3b045ef840d04ce248a760c133001249247818b8f0d421a9471a86070e3d39665f1924917f92dce0738b7d01ce2dcc89c845d081a099c7604995a4a23fe46a8834b132a396427b83d717e6493c55f4e599aa249444ca8ff9078e039c72c91f90266002422f8fdb0d4a181c0d586a50c0e1a8471a871f172539661e38b7d16e6396422e86a524af01e41c74e598c0e2df40d58b72932b3fe41e380e7069604cc00b8015206613d44ca834b05722f6c5f7845f041a396292ac1ad04993a0e00b80150a823a0a928d1c724a1) (ReplayFast.packedGroup 6 0x3ec1a490e30d4218b471a8e430262461412640fb81f642b47268657049e0e9c1388a6e883f117c03b925308a6130c29d841f080e484c387824f0cba2e9a229c45317f90d1622f8077004e14941a284c30a76164c20f840724261c3c127865d0d0e276401b8509139a432a343d0bd070210742798fe10ded107e261841f2256010401b91e113b114960139252868b009c03b834508161024229894d1296356c020827116ea19748658601056e0acc128841d0c9a194c85e8a1103723c440d9821f0d0e38ca229c45f00ee0af45ba8a2d074b47844ea434588be01dc1fb912b0d6a1aec020862b0ce645246ad406981ee1b64034427988be0af403b840d1fbe39c438480fb215a3a5435883450be2153432b852502f603c422986cf074901a622f827900d2130c5eb866f883e101c3874069804a01a455a866e80d310348d98fdf0d7619cc034824d04920af41278cf31bb2411454c406981de09c48c58d3700d23322337c021004a006c6778a951bc227e415e81c9033642640ed91a51ba909e622f80770cde09e42068fdf22561ad435d80410c5619cc8a48d368db31b6407b470f89861c3a4e6c41d0ce242da36cc02700ee1b6413c866f898614ec22f80770cde101c909824f0cba34dc387c2bd0e1d1976020865c8cdf107c33746d9804e10345b9866fa256010469b42799bc23f2c69940f784f203dc33786d9231e1b6469d801b0042273426c8d3f080e103490391990b9e334450049cd8676150466589cd03063a1c7d04d3f857209c426c824d0ce239141fa841d217a280269dcac5173533a60e4802b033933461c090e48db3009c66884c30db210348f74cd1804e15041f78cd123ae101c20686d92426466412785cf158a38e469d4cd1804e19cc66890b50db1334633983410572092c127921e8db301d47bc8d3e8cdf09e407b866f098e4704907919d19d119be13c80f70cde33a4695827100ea0ae4562801b00421b644f8466f84f203dc0138ac51a5518c626c8dc289c719cc7b440f789c618c433780f68d731aec34a90a681ef130c26384b109f2479435c840d01ee01fc8ba8cd09a0f136453140f7867a3e3400c801b01ed19be01384e30c62130426184f923ca19bc0328d0723ae103456291bb161a47c46a64d07a38a18140208e19233a2c32337c4f923ca009c337840d158a2c346a691cb237518c627184f9067a341c74440f789f2475c318867300ea0ae438a906b0742456407b4d0780224452668d1d7158a384466746b999a21364683466f804e13e48eb866f0d71372600891b48d73471427c8ac50e2a0e8481c44e3867a13e427186e92262138c2618541004e1ae420392132332093c2e78ac51c7234ba35cc027067a13e42718ee70022164c2a086b9158a1c5469783a121ee0e6c13484970b091ae62c984c30a82173c826824f0d7209a42f285828d73009c1248e850ce2076c34990b10a3516962e086b889c7169426384e299fb125c2c3471586a21c5487786948cdf0ae412b8e49216638da301c6bb0d2a47222d2c4f9067a3a240c184e3a0aa10342718cc904ae0ae48ce8e490cde34bc22a81e1210a299a271c04122a244c220fc5930a760af4230903b215a1ad435d824f0df219cc826824d0b8209a487485a480d30af4230903b215a1ad435d824f0c5619cc822824d04e2299c03480f706d109e620f8bf9083e09e426084c3098e43f46e48df519fa37b4301841d09c543f626184c7095643f2271c4ad06e2138c8b550fda3d6384c8f3802723ca476c01d9068883f09e4263841f21fa46b45b98cf6a1fb130c2b49189081a102c8fb8dda883f09e426384d9083e43f25efc40d17bd43f68d78b731995107e26084c3098e12ac20f50df8cda093220fc4d9239a479415e84d908c20fbc86f841f21fa10740379144a1bf0af423086dd0e12437c2e18b08a39b33245b98d3284f309e45fc827917ba0af423085692312101c206840b239a1c3c8fbc2bd1aa6010413880751cfa057c105841d24662d2a8e6c70f1bb5462615e846120761aec339824d04e234c436e8b0b07ae08044e9807523111b7615e846100de473213cc6dd04f1476e26c8b109c2713646ad46dd8dba10342038461057a384c5ef870f8a76484c8cc824f0b82092c38785a69dcb0cf47724e13857a1364230840701de384c20e841f0a7645be2c992130b0a160414d916e883f10341f78d33217a48cc4ea90fd004201bc516412d96220f5c69b40fb883e118415e903b215a1c2435a86b10d7617c416d862b0d1619cc12680fb01f20da409646dd8dba476a38fc01b0e3d47ae26c8d36a3cf136466a46dd883a136436e8d37217a276401090ef23ad1b7623082bd20761ad432f86f90b52149c7f4412d9d2a04b4001848d06a20d3c1f386dc99e734dc6798fe71bc1479604191b4a3b713647098ba6a2930af407b504d8a76413281ccd33206a2c32747c5cf1d1d04e6004800f0271364601390388d6713e490c466b89f24522093c043084609d430f86b30256049c3358f648d67010c21186b307f129fe6c18d911f6e29fa8e3c4d91ba5470e26b8d96a35313546b94a6f94de33448228d4ca27b136c89e51a588ba0e9c73c519f89b22f42857c4d71a313e367c690af09ae2e827c6c4df215d0da601283688aef05d406545718aee15c4813824c8db31b640e48f8ca313)))) (q (q (q (ReplayFast.packedGroup 6 0x10c76280fd07ea102c20484670c4a044a05ecf8d008604b40af80ff19922bac63b89b7007601c48dc8201217a333c2fc85fb0d760f1c20e82110c26197c1fc81d9017a115413cc2b102b6051207fc15f025a44c413c84d9138203fa13cc07104f225aa07fc0431f1a03fa0afc12d067a3e3400c815f074a0e4c19e8f8d003212dc20f803b00e23b1422a91dc883f09e44b6439387260e9620e8f3c87273e3402180ff068b01c486b40ff84e201045ba85f909b23b14158861d08aa03fc0ad814516f10ade26c8a2884f30f54100415f973212dc020839304f2107421282b70c06101c077815e856f401455c427980863e3413c8071157109e6138804116ea17e476282b10c3a115407f815b028a2dc20afcbd317aa12ec258916e825b0cf47c68019096e47948cf91e51731049e238839e824b0cec70b40fb841639f207bc2e5058901a62e785b4808701a426f804301ee03ec263802109be04940e484db13ad049600d819d0336093c0ed812481f7009c26d8cd281ef010c03484df024e2e92021c06901ee006c26f804301f6131c5cd913b2341049615c824b0cda197c89f404380d203dc26f801b08460cf402184c301f6060c81984d71aae44ec82140fb89be009c07d404380d203dc26f8021004e006c02189d5136e138c8b14043867a01a407b84df003615a402184232296060c26381c9206606741278125081a102c6ad84d702bd04968188ff10d7503ee26b8cce81ef01a407b84c30a7601d480382b921e6101c338891681ef01a488b912c80d301a4077828101f6130c07b801b004e0084890833b024a109413a865709ba09e409682b71f723e8426a89d2856f1c14665427986762e9c29e84f90dd212fc6e48f45056e2baa092c0ef05022e9419d8021004e006c1388125083e0ae426c82791f723e845074279823a0fbc133847b12361184095c45f1bed04961388021004e006c7c683451e460d241a3818304f2136450740f781f601a407b83a502560ae40928e9308be135469e412d823a0fbc133847b1a860ae422f891a8257049421282751ee60cec09584f91dce372487d412b824a109413a8f730cae04b403a82010c3e00dc4ec4125884a0104310861f0ce23d94092812b1ca90e96562807505720e946a0845f145a3f0a1d2c2b900ea0cec1d2845508c2357427c8ee7002237241cf8b0f078e2fa46aa43a59e9e28b4587917d13ad0ade0ae87a08327386c78840fb80d20adc206819301f60084229840d0749138e263913a883f1c1467d43a5974a0d1613882b909b209343388e4507ea441c50740fb83260adc20680fb00d2439c1a28453158a35021a2c40d08a6103427c8ac500ea0ae438a83a1206a2c3c01d815d068a3a548458a708727095c2068fe70cba19cc0328602868b0da48eb4193856e103403483450006006c013802108a634d467889fb04e2131c0c94345856e10340348453158a34d2092c0411e82049430f42b780d245545fd4279867608041c08393123903ee03480f704f2006c0128027004203ec20682b7074a0d1426384531bee44ec7ef43a5804a009c01082b700360cec1f78547068a060c26384bf09ee3e845fc84d514250d1615c92271a190ade23082bd0dba40ec74986bb0ce609341388b0f19a629c47c589d681f701a45fd842504ea195c07d427981ee0cec1f780690a8e0adc13c840d24a60d140c184c7097e33e4206806909ee0e9420f84538572489a20fce0d09b235721d2c40d00d2118415e91890e12489c26c85c31a9d0d1615c9227158a334a15bc06904f22dcc71f8ac51ab909e60348279084a09d432b8ac51ab509e65628d5881f7384c70540f7a24201a6034854101ee03ec013802104f2130c2c983a5056e0d141d38e231c9a1a842038e351c86484c92186f6868b130c1a28cd113a10d1619d8fb91e750ade261854104e20d1422f8271056e173c2618cd116ed0e961d2827117310e96261854108be0adc2e78bcf068b0e9c7118e4d0d42101c71a8f4924250ade2619199209a101c1278e4684f303ec0108027003603dc13c82b7068a131c2608b69236633321a2c45f00ee0e947ef86b51c8a1a7c8ca838f218a26da15bc2710e0909e607d8021004e009407b82b704f234cc5338cc9139646cc0e490991a5d0ade26384c1156a46cc675427984e20084013801b01ee09e47ef84e30d7509e603b8cef13f2064e0e4819b03b639d207dc06901ee03bc07d84c3032609e487384072332173c34e8037008238644e882b387b6080213cc0ef01ee01a407d91ed0327164c2618541219644ac20e84071d3a161490985e7053609f207dc0f701f6494c22f80770326432c20e90bd04f20ae4516429783063a1a13ccac513a9064e02091e881f703dc07d9197081a46cc7ef912b0d62010401b868b199234bc4e5835103920ea484c8a6681f7117c03b80fb081a3f7c12b912b0d62392432e80370c8e1b4415b82b3127e25040c881930aaa0a5c112868081f734cc020911b225501a603480f7068a107c010827901f6130c29284530a4a1bdc20e90bd1339114e35a86bb0cbe1a7c339845f08a51496261845f0cdd09e607b8069083e0d1422f856923663f7c35a86bb0cbe1a7c339827908a6131c2608d0488a7008403b838f078e080438f89c484f33f7c35d8673057a3cbc13c40fb97fa009422f8077057a) (ReplayFast.packedGroup 6 0x3c2e00a81091f52043277ec4df189d3bde26f8c2c8d3b12ec00a869c9dcb12ec00a842d1d8b37641b94eb1985a13646374e9583c2008c8414e938096012441084eb0f8d22d646688b50a9e20c2372c4bb0962060c13282a50dc93a4600a800b0022217c09087a49d1f08e47524e7b802a00440b78141019e04fc239830f19c30ba41634c8390d214ac3ff4b6983062da46414b89a0e62e22641c18319c20ae46414e75801600440c181fd05ca39d273cc463057e217a73bc0271eed39d6051823b03f539ce26c8d669ce3198c317812e9cb3060c17281f89cab095c7ad450d85e6060c286823d03f5391e5e0915d17c91ace00a80110d652df615c82bb16f938fe1c090909c73005400882e30d65295e6b283a91af9292e5258a810572295a525c2bf0576292a70dc2430a71385e0c189ca9c27016c752408b8112022c3f54e11896213c2705c4b1096e060c0fe8513047a07e2253c3df094d37d626c8a889bdb2d945d18271176908be11780d694d30ccc19a82629407050417382c693ff01e40358a6893bf0bd40aa49bf9bc2261a4d9c9b313fe26fc501919d13bd37864c582571331376624884049b93104434e4d03867e340a049c33b0052060c55a84c7039204040498d918702018265cc4dd1945247e65c82bb1935244648f891090db13e48f2469d8d3a100225fc86b10da12fa6adc2e3066d35362568d49a14a10d469f4d43a0a610347854d41a0a610347394d3f89220dca69dc109053e046a308c37f2211024630880909a73134c7f54d3788663e6a679c6050d4a33cc1c74d338a8a0ff2697c73d03421ce2682c4331e51340e2a28e8697d30cfc5f44cfb89923a3a55ac02b156933d62318f4e99e702e47e34cf184223f1a674c4071e15334610587e0999707840ea4cc989ea0ce473b4cbf879a4322653c1e11cf5322e2038fce9913009c0c84c7f803e06e470e40ab9c6e007c0554c7d86fa3a4263dc37d212131e62a0829698ef0e8473c4be98a8a0a5a37ac6f503a92f5e01c8192970705041624b7780f238c47de4b73898a13ca5b8c3a91e152c0e5828b0b07922c0a0cbc195032e159a5b4c2bf057631e255ac4c721012a66196832b04bd29be15281168d0b1a1465391571b7d1a163428dd108c632a2342c45f08ba32ba253c38908fe1a14363846686f70d7c1bd4327862a0852191c4a7064e0c8c28f85338a663eec2f04a678416250a3b1c7610ec60062524c315224528b611d81f8942707443ce47b18666085233ac7b10f5e006212cc7170cea09623d2c7a30f4a0062508c2e70589276604b8efc93a302641e149cd830e252a4e5c2ed04bd019e01e8066938b131c67449c185da05624d4c30702c9261614d8eb091db38ec03a80aa91c32384476498380de39624a6cae3166a118c5a3494b9296320c63e845d18f5252e681846308c233d24a0cd57191e118c69e493f927e352464584631a7124fe49f846108ba322249fd245192524765cb891b9f062e7248bc0c9093e033238fc2cf0e2b0a3c33e470f84860382384c315046e0cda382c88f20c213fc44646ef80da0ea41c646e989e61b7627682411d491b6618b827e8da312741cf46cf85360a842b146b384ce0b1c18881408d630b8c12f46a1893216fa34ec48f0805138e2068d90896712c415182a709e5114e410882506be20aa1fcc4b11ea90e960c18264873304fc24a814287270ee41ab4345841608446a242dd90261f8427f881683a707844a340079f1a001c0e984b709b2006c012833d05b9074e0e98007004a006c7c68183067a136416eced5147d074e26f8007004e47540218007004a009c26c8a63074a31fa05ec40d0d71001e26f800709b202f45e8840d0082074c90d40bd817a13e425984ab000e0fbc16e84d909ba0d0432e8b75049e0aec705921f1c190b7626c81d383063e3419e806500d600640178a3e8333082c4a381b303b606d40cc40bda33e010405e840d243647941a240bd800e060c138804105ba01c410589470cba18040ed824f0ca606cc0da8ff6800f137c00380bd23aa13e426e84d909c6482c68440bd800e114c8ea4007817a13645e884d9025a001c138869d0726074c35d8695158248cc1eb841d06de0fe41ba83988d3b136456083d713060dba16ec33d09ba136416e91e50d3904b6138804102591a765a58ee916991a1e77b8164817b137c05e468186063caa1d2c07d074919be2618cd08cd701fc8ee46578bea1bba2fbc5ef0bed189619e908c8c430cf4819461f89f2430a30ec4c32099184e26191988c0700945c1454787c64252292c0850d651426042866a883f00a478c40bd9f1a02f420f8453096e13e477284e389b243449278d0a88a73e348f2804304e2137426c90d11a1231fc1058071249e39f468582b108f202142a0919b0289107e05e9130874b11c48ee40bd817a467c19e8f8d074a12dc20f8018874b0e9420fc06507250e9619e8f8d0032372426c89a9072706e413880370a122dd432686531e2207440d941d38c9e19cc78881d30499057e26c897a825b01c42fc865d0ca2082c0d98187128d03fe26c89f681fb0a9413040bd808602f40088065010a01fc04180fd18ee2b6c52481e11f2a323a07ec04323a619741278b75070e0cf4021825104ae136415d80fd083a10946608cbf19863ba4261898481fb010430286bb04e2)) (q (ReplayFast.packedGroup 6 0x12ec00a849b09421254202821513ab104c48e876d116e202433b88a8935b0054083849b0215268e00a80e3138e275c4d08175020d15de2ca867f08b6165c005801103060aac15382a1055a01744d689c70c4620744d189d71d5e15dc4d049ad93aa26b24e6c9d704ee27924d6c45b05423abc69782a108b63abc3bb82ad0556002c02e867f0b2e060c15389ad103a1ff4059897d12d6095c4b749ad830626fc4d14777907a068440247659f161d7a33fc45b05560a84156867f135a1d7c3b5872b009a1d94272877713aa3abc7c589cc93ab004419a832d042a03324e6ceaf0d86148c0598b0a935b19fc4ea845b0b2e005415082ad009240cc39e87450b2a13943a889cd0932126c4d68753020e1cc4757851f01e21b0c0d08c28939b012439e84bb002a00440c1837302161d2c07a90430aea1d4c24984a1080a032c7d08eaf03421b0a33fc335008e038c00882ab05420ab4198832d0cfe1d7c7dd84a1187119fe19a804701c630444d6845b045a03944ea85970976005400884b703060aac150828506620cb40bf8c57094205bc24a80c1058a0e7c20285bf0ba6305c33f89cd113622e440888c70a461b8a4e6c93f0372252a33fc087109e1ff442589cd061219fa62bc011066a0cb47dd4c17859e0b6c4334c11866a011c071801105560a841568331065a30443af8c171f7630e625d8015002212dc24d816f092a0304162839f080a1dd47c585bf127d30462ca8335008e038c4ea845b0b2e0aac15082ad009e30442728ff1187203d4078887709361e9a61cc36f097600540088fa7019e200424d8175092a068443b84051f41305e0088335065a12847dd4c11897600540c18847135a0dcc08588bd01ea410c2ba88cb092610147d081b904e630424eac04708b60a9c15082ad066a1d74749804f0e76208407189d509ca20b24eac8250eba207400a8335065a26b4085882b01ea08543fd81a10a4630a24d6c011066a0cb47e149a38e76209400887fb019a0684059896c8d871d6c02487388c47271c4ea8257136d116e15589ad0fa216542cb9055055a1d5c0bf82a70f8e0a843e48015002212dc0c18285182e13943ec85f507c630e408587d51fd6112482181110aea188c31387df0c761b0c24984a1073e1f5c3cb89a308b60c0c0b14c398fb21f443ab87c9002a060c24c849b0fbe041c3cb851f01e230e461482732085305e005818300c626fa4d6c2a705561f1c2cb82a1055a414a4d1cc57182e095c619499f933e268c12b89ac9fab1f6439987d10022060c3ef851f042a1f0c06680b31faa2be282ac2a705561f1c156875705421f242cb84bb002a060c829859520aa0dcc08587d51fd6410c2ba87df092610147d08c3584e630c66188421186941562cb859505560ab415082a70f8e414c3e887570f92005419a832d0936126408387970fbe03c482a87cd09ca1f6428f8c6f187241861398c28a0ab011c258801106ea012c27887331f763bea829c4bb093a33f43ab87c9002a060c24e849f092e1f7c0838fe10faa41362ba9043987a306c12b8c72a073012c3e649d784ea09c44eb5035809a1d92530c3a1001612c400884b70306076c0c3808d0a06029428d8a60a06701240278740a06312642da5007823e3002802c7c3030e1f827fbc27104e62d9a7f8c7c9009e20da7f5c7c901ea1f527f3c7ed06be1fc27f0cfe1108203c43d94769802a041c1b784b100160d5c3af87650ed21db43b8876b0eaa0d0c1af80f9187d3f8607980f50f413f2e3c5879306be1e3a7e1c49b1f7708540674fa9818a3aba4e6c1830f921e1c4e688449f4f0cd419682149f433084616842118493e2e3ab81a10eb51e1e3f280970f0d3e0e24d810708813da615a82b905763d3e0b191910bbd3d262fa822d0cf93d062a782930b193cee0c1825e998b3d047a78f410922127424f84971e923cec00a8f69198a04347584cc58976005400884b705020424785829f04fe0c343ff81450b7e0ae415d8cc49e77005479d8c3d1ef304347b9c1091eab0c347d34f499e82125c24f849d09220f1c077804105023d547b48f49163a3cec15882170dfe203407c87fc9ed3082c1068b4c9eab3d047a7c3db22713d0625d801516663d041b98f4f1eaa12540ba816f080a0a047b48271108220f44228f73195a117c6e74f7388460f246fe4f6996663d540ba8f4106e63bf27aacf4106e62ccc00880cf1e163bdc7a080111666033c78582810406032c11a8f4f015a01e413887a11cfa0bf415c82bb02ca190c39385df109e0c7410a4f4f9e820dcc7a24f4196660044247849b0932032c067823504063d047a48f2f1e7712ec00a8011096e16fc0a28f3a9e9303bc14080790976005400884b704e221143d0884f1cfa0ac42d181290b7e05146624f4180222ccc24d80cf019608d424c848f097612dc7a08f2f0b7d3bde77b8c4e9e8b137c6bb4f418936123c00a8011140605147a08f3b18ea331421882b91c06117c42f4a03802a0044133830f14053d0624d848f002a00440a28e791e76302c15d843110be117465b4b33842e2cca79dcd9d1cf23282599cf3b09be3d145998b1d169a10ec1068f409e8b3cec26f820b100a0f346ee8d9708763d0675882811e7b09c43fe4f3b89be0dcc599820b042e20141e68ddc9e5f0c3c10a4f2ba322178a791c84106be20da78cc2330425) (ReplayFast.packedGroup 6 0x14f42b08f47054e139c29b819b11b2124c35885b691b301a42de85e91ab5235e21282771081235656d8aff1596010c58046db8db6236446a80b911ad116e5698ad71596116c56848e796c62d545ad845b16b9239627a84c90b9e145429e85611e8e0a9c47280690b7a0c4c1718e3691cb132429e84f50b9e15847a382a709263ee2471cd471666379a46ed0a3092a043246dcc4f18b20f2c56c47998f3203e407a88e511c6236c81388e68f33237448380f30f3223c447988f70bde0f8461c49079212241c485902787c217c461c4fb98b6e0b8c7b2cfb904bd38de29b83369a8713d42e7853d1a8611cc24985b705c639fa6a1c2a700d22d9618c86978bca09fa282c6130a0a41fa1b5c6050d2e1a941b5836096bf00a40924af7a04e3d9254aca1903ca2bda2abc2b904ae155c71b4925949e2a5453a8a91233a297a48bc543080904e603f802f030604e400c49018676308426b8c2891ff0ea46a148fda2962e5a47cc07b01b2245a193c233064d23a6238905e8f8b01c474c479991f203e447446bd96ca1af45af472d8e461b0421546bd881a2d62244c3cb0d79120e2418489090a121c47f4489890623f424689248907120c244848b12010136026804f0e591cd63cc8735015e1f1275ac5ef1d69156e177855a9fef142c1df4ec3906620943cf87fb1d2f0c1c76146a99fee2d5a254c5ef1d2d0ed6241844b09521aa41da5083975e2ed42068ba8a103061c5c449218bde0bfc490871e8ab70a9c2ad8260a0f70c2c2ef506d88de0f0a7a3c53d09923d1a255c491092a033a120c593095641fc2798241039d01a629e84f500d141562a18d48a0a7161424c85828c3f020c30f4e29874e38a41c6400f801e00248754b618c0a2d827cec1831f3925a64bb896712de010c4b4504d80060aec7b14eb7814e146c75b89dea08700844c4901389b2265a76ac33d1da926364c68025004225424c6c98d003a28d24c9cbbf0042264a1c7c07320250dae1b583f1071d4106004903588663b12801c5430866400a194c22505ae0ca24c2c28b01ea043a36ac07f22291736171898484b3154412c85cc8d2342f424b82008aab103401384e304ae0d3c8eb86910ce61b54124856f0aa940ce03f861ea04b0c340cf819d053a402a267c4f9099d3fae1de8ece8b4b133400d819f0a36093c2d24fc386560ccc1094fbb80e248727d4c34b02493e2e0a2814105ce0562742c257004607847424ead84663ab40e74f83841a3ed2766c3cd07523b327abc29b04fe0cac1304c898c9a3222674c40108aa33a27a0c333066a0982256c4ad1d893bb6120829d066d18d6243863502950a5e0ff829703f13bae02b81189d8702e429592248d5b0aa40e743d387c6148c2a386ad07a53a862dd84971e513a4e1e68073211115de7fb857716a9397626f8c929c6b0c348054d2f85d20cda117d0411dda08ba62bc02522fd30e60be848d1dd61b321aac4c506a9275620a83531d9d274617e8164939b142c29c49bf8ad6177a4d1c5590b3111362268f40933f0fc483d42ad855a04624aacec30c5123861ab806107263d4c4e8477d855a1662385c5f505fe147c2cf8e96845f0fb411746eb8dd633ac0f28a5e8dd7078c0f08a908d6b03cc088467f8a8610bc2024669868a2c1a31bc2e3061e0cda311ce351c861c2c12583f70aa2169a2cbcfb3092241b222dc3c9041a3972155c021004a2552060c45d057640941fb86b50cbe1be433481d880930aac15382a1055a005425d859708b60304248849f093a125c4d684050c4601243af8ff109ca18da024c4bb0b0e01247f0875501f21dc2024c1830cfe1bac024875d0efa41343b846eb83061d4c3a5904d0e7519fe0238183066a3ea407183db0cfe06e40d08c1b103615d4406467f83063e846078c1d185619d612b882a8c6f011c25d858703060cd43af884f1082211c7f080490e7a3ea407187fd07b614847d081b91831188e2cb82a10182127425d84970b0e00542488405055a26b424f845b00160aac153862300ba018c1c18fa909ca104c31b875f108a213c42087fd108e20fc7f0852107e2317a31bc4bb0b0e060c4ea81a10eca1fec40d880d1fc24132311c1830c6e0fe431188e1134118de0c1875f103a3f844cf4595a06640d4395457784ea3a820dfcd5304ae3462060c67f0b2e002c0c182ab054e0a841568595135a19d406084e500c60fe44df881c818319d415682a1135a15dc2ca867f08b6165c15582a7037e03041fcc9cd1eae26ba060c3350aee0ab415082a70556165c22d867f0b2a19d40df80e3050a0cc441e86370182315a0dfc3f9135a0a141988335065a0e040df4655845a08943fa41bf830608543bb86370342204c11683e3134606fc32a86eb0a6a13ec2eb81fb05b9268e0d087fb030640140fd81f91f6e03647fb902a8c6f060c40e88470ffa08b42a386f10de618dc32c81bf030e1f940fc809b010e1e1c41d82d90916053a33ac67f08b6165c005818305560a9c15082ad050a0cd41968675103a20f4311806309ca211c11681bd0caa1bac2a382150ff919d62bb85950cfe116c2cb801500160aac15082ad066a0cb44d1806307060e0433a8f8308361a72608c805113e14844524675842a304425d80150cea124c80189d48ceb004406784bb002a002c25b839f080a104c48e8893101219d405c8b029823))) (q (q (ReplayFast.packedGroup 6 0x190c0b380ad2126044417a83371dda087411f84bf0b26175c27d852f0ea202c444f414983063a7407b855b009215a400a800b0022166c3d287c10efe1eac3cf82ff05ea177c19b871d02921e5c11c823314261e6a0a4c21d0bde0bfc38f818106461cc412187ba8277005425d85871d3a012413e810901de03dc2d88569001600442cd813b029208ac0be85690b360c2c83d811f0e4e21543218e9702ce1ffc05682168457166c2b480ef027600540848e9d00160044281817d8f4a0bfc2ef87250c161eac0088ffd1f5a011c02b87970e62032c1f2822b042e035c059879c829315a407b85b10976161c74e804904fa03bc2cd813b0f8222942d88869023e0bf416984bb0b0e3a74024827d01de058c31e86410a3a39940a488910916412a0a4ce9d009212ec0a48337043a46fc2eb84e509f614d446541498b6221a416985d120da021c0a4413b827623143e08869114a220417e811f06be11140b1842b0d8218fa09dc259027621440be87a684b31ecc42e817d823e140a09dc01500160044222813b0f4a1eac17f835f0e5a177a09dc4450a0641ec08f872310aa1b041af842a81ef3a7402484bb0b0e15a425b859b0b6e16d4186827d01de0c7c24882590276104c0be80f710fa23043df88a3088a0d7c396907a82fb1dfc3c98fcb0f1641ec222872c827704ec50840f79d3a12dc25d85b70b6a161c1868015009209f4084831f0922051c209848d05c205f412c85ef01de15a42cd83270a060c2c83d87210e4e1c4c32185cb02ce047416280f7066602b427d84b10306086429c82dd09e23a5c05781cf00aa1d12193c7b30f560c9c3d34413892211cc23782c501ee0ccc00584b1002212dc2728515042a0f0c1df80cf06a63cd487a4259896e12ec2da8e9d002a161c02485b7061a09f4084831f092203bc2b488c50f822344452817b0be211cc16280f706660b3417182e70ff220cc3ca848d064e2204709846b0fbe0a3c0c384ff04b222dc1a991bf082513fe27f84e511950c9e222835f07c23024341431f8976161c74e8049096e16dc186827d01de16d42b4859b0c6e0c7c19982c5023a04ec29183270a061fe43ca871911a1148e3d488910a070c2c7a7431f863e12c425b8e9d009212ec2db85b50b0e0c3431b851b042a14e424884be8a03140428188c8890f121c40144bf98220ebe7e0852b0a46232a18fc4b71d3a012425d85b70b0e0c3400a827d02120c7c80083af1ff5121e3e187fb0fc21ce453088168907060c369431f8962002c18f835b082e0ebe25d91be863f12ec8df859b1d3a12dc25d85b70b0e0c34024827d01de16d431b831f075e12c428d8015021215a4209867b0cee0ccc16682e305ce08547fe848709e2015c24884831d861e6c3df879714c21cc2243c04909d64064243448382f63ff420985690962166c278865700ae0c2c2488ec31faa0a3c32a84a8875f012425d84b1096e060c25f87a90fd6223c16f85c70a9213ac3698530863f12ec8df831e864f1e6c3df87190efd0c7e1ba800b09620d5c20d8e9d002a12ec2c38049096e16dc186827d0212002c258837506ae16d431b851b04d215a4008859b0cf613c419387171d663a94054848300aa1cd41d7888d07d20c7a39ac1831ace33946db8e8515110ebe1a183af116e0c24404471783963ff233dc539066619de23982c48caf060c3ef88b70ff24204419463781ee0b9409d8e0b03de39d22e3c891111e0c2c47d87210e4e1c4c321904702c61e3408e8a108a631ea444887cf10461fac0bd830b051e0894254431f910a1ea418f889087cf3a44091811f0f6d0ebe1f3834311521d243d788af116e11140c0907b1d6a1c941d7851d0a61121e43587e910e61d043c5887710f6121c22185010cad14de00884b720ae0f72264c8d5160d00362e784c90a7a15840068f470b8e14da2fbc1a10a462c2a29ac3e30a69171e17582a71ec9143e1af83d288b70c3413f444b959a116a18fc44b0bed065e0ad841d1fc203e43af41118f2a1e0c74b878e809b473c2ee400d9e8e14dc29e85cf0992158415390670a7a173c27a8f6d0a6e003428785cf063e3d1c175853d09921584273909902ae120c153823d066e139400b84fb0a92166c158831306221734187806908aa123c248810d11ba18dc7b5804d0b8e1c4438b863b0c4e04443da880f10861d343b980f1207d0446088887510721d9c221898482230cec19e84450f32116c36d8735009e0a54088404d90fe234c40c87dd109a230c3bd804d0ced003629e85cf099214dc19c833d09ea144c006819721320f02006c5cf09ea1324289853d0ac20ce419e85371e8e0a9c47b853d0992173c2b084f50a263d1c15385370cf623cc4788017001a0bac19781f90136017446c85e90b6e173446e48f38a6e173c27a84c90a2614f42b08017001a3d1c15384eb04723a2c04d88f100be23646a188dc8cf719ec2788239039d19ee19c833b07090c7e19c833d1e8e14dc175853d0992173c2b082a709ea23cc28989070cf60c7c48488f68cf70bac33d819512110c7e00b801303da42640ac8313063e04fa484c01700260cbc189831f03f2027c09f490786720cf427a85cf0a7a16dc16188f783de0f02479c4f50b9e14f411e8f15066e17a42db48f1891e239624c80688c6f004c06780cb046a18da29bc8e5001a13d426485cf0a2a) (ReplayFast.packedGroup 6 0x29bc40e82cf061617bc0bd82b9209202b408b828505523abc783820702f9062e25b84bb02c216fc22a85b70292101c07b809f002a166c14080ef1e16042414f827f13460bdc195832f031606dc026c2b910d21ffc106820b009906de2e0818319a60ae42ab8d590b9e353c0fd81e30fcd062e0bd81830a06058c462881b10d2233c31f863b0be6111c74d86c108520fdc35d867304920b3c149867d0b1a081412b8cd282c3027c00a8f790562052407b817b013e166c140884f108217bc185907b0e4e1ca43218111032e29bc40e81612092062c07dc07101f5062e056818319a63244128825505863c1c10e820704261ff20b0c149013e0a0407b8841032e29bc40e8ba501ee057404f82811082065c427830b02f6166c03a84d91cfa080c10281608313094412a84a882c30a040088183049a2dd4336865f02c21f24154811903ae01540c580c915f505860088183051e06242548afb059a0b6416b80c90fca1e1c51641118502213c83d87270c860c2c616850302ce0474056820b02221ff20a4c09f002a09a4086857682230c3c7e182c481ef027c3e080f702220a042bb87a082231ecc14087a10aea005461e810f1aee108c7ba8110821f34741b98cc507aa360a07bc0f70f5e1f042f787b3013e12ec00a800b002212dc2cd80ef1e160434084879d04d20a7c184845b0b6e16fc3d289a308aa1ef42b58447137e1c8c3948e9b0d8210a40878d1d041a365a087c18307ee1aec339824905260b3c2c6893d04ae3c1c1028cd281ef1f043d9809f0976005425b84070802043c07b85bf0f6e0fc40888f73050104463d98015021a1e842ba8d8b1a8e09c4630410f8f821ecc04f84bb002a12dc2db87bf021e012422d810d0f4215d408885490aa2120c3cf4111880e12ec258818302221ac42b3410f8f7e101c3d984bb002a12c42b087bd0a9615ac08781111eaa0432088cd9b1ab20a0463982710f41043e00a81090eaa0a047f08c7281ef00543d984430f82027c00580110b3616c43d282ff01ee1ef42b589bf0e463a6c313844d0f3e0444084875505023f8414c810e8223101c37240f78f820054008800b0b621e943d9809f03060124088857501ee1e82088c1830ab61e7c00a8011001616c43d284bb080e10043d9809f022204343d08247187a362c7f084230eaa35dc85e82ac82230054008800b0b621e940c18049013e03de140827f1e160424195832f0f3a1df42e781fb03a21e6a04fc4bb0ad2161c74e804901ee044404f87b302921ebc2488443097612dc2cd85bf0f6e0ba418682c508fa0fc413e811d08ca03bc83c86c88293044407b8e9d002a15642488917082d027e08884910ad212ec2c38e9d009203dc088809f002a0c5413e81b702c203bc25b859b0b7e245c17482c5023a140c0a441b7862a09f407784bb096e166c24885bf05d20b145248709023a140c46583ed0ea5058625d85871d3a012404f831504fa03bc0bd80f70ad212dc2cd81610b7e0ba41628709023a140c46288c71196110c23e85f5133d05862488110813f044407b84bb096e027c1748160813f03dc74e80490976161c2b480150022166c04f81b70b620c34162827d066e04740a080ef043a140c40d87df060e3bb411f816311961d4c32080af07da182c06a80871e2506de08884bb096e058204fc1111d3a012425d8587096e027c077827d061a058624885be813f12ec8df8111002206dc74e80f7013e032405681830ab6012425d85870ad2166c2eb822d045605ec18682c5066e047411d850302c220cc40d88cb0ff2190c14783070bea0ca2116c243066e0c34115c49120c906de08880f71d3a12ec2c38569096e166c1ae8ee5092216fc18682c5023a140c462881b060e058c31f86c10856110c0a4c8b70ab2105a04fce9d01ee04440a48011096e0f7404f846f0739027e0bd811103063a7407b855b0976161c2b48015002212dc2cd83910b7e0c34162811d0282140c419881b11960a3c18385f502c6190c19487f90a22027c0fe41498b2613942eb83710a1614da088c111094504ee0dc8b0a8223060c74e80f70ab612ec2c38569002a002c008859b0b62044417b832f062a033c09d87a50f821eac3cf879d0bbe14ac392851d02921e5c110892114ce24b20a4c4e70a8e1eea09dc04902763a9402384eb09ce12fc0db907b0e461c9439386990a3a190c0a4880510de227c1f49096829305244068801088a0f841bd41498292151c43141b7918a229440d8881119602e4287413b82f6060c2ad813b10d2229441987df1036088405c81b70e3e18ec4e8811d023e277c3ca41b792521364497413b82f6060c2f7907b0e4e1c74321813b02fa02e4295814915f22c2c58d881f0f9609540db82510cf905f63fd87c304b208b411288130a1a1f820a4c0b90a56274415c8b1a8277215441287d1100a088438f411181ee16c40c18e9d0ab6012425d85870ad2166c13e80ef027605240bd817d045617bc185907b0e4e1c743218167015a085c0888ec305ea0cdc10e82591d2e215438f87d084b31ffc38f87c2845721a441987950fbe0bf416782f5051e0964286870904550966452817b11963d2431d8167015a02e410b881a82fb052407b8e9d0092166c0be88690f2a0bd419b8239046608ae3fc81d1103505f625d8587009209f40778569061641ec39287270a3a)) (q (ReplayFast.packedGroup 6 0x444462856d10810ca618b8fda863f1f6c39987570f9e1f5c228831e864f29ac26f8a9085ff3f9c3f4408b811a022c3c0408d811a022417f408d8e5e02343c643238e7a091c39f431f8302129a183c3dd113e211c431882d048e40aa17cc7d90f921f2c3e385f505f10bfe045874285b7140416d42fd87121fca045c08b011e1cda16fc1d10e6e012c3ac42dd830608fc02a81ce846f08dc10a42db8fea13f43fb428d81ea0a32117c1b9045d0b666bb84231b150b4e3fe80f90f39095612a8aca85a30b443ce80b30e610b4605c80b10e710b360c18c29183206e44d542c380163bca149c4b109d909663e480f90f2d08b6372856484573e841158d350846351a115c425084e34b208fc27304ee30c2026c0150456043408f804d002212dc1169165093a179424985e90da2093406782930f4220f43fe80b91606096414c88d7084e2caa14cccc516790a4e14680f90f5640ac1388275246a108c69a428d9f4230d47584259893a20f43d080110bd209343fe80cf017209561068ad6849b004410a8217046a032a116c0151ee9065e0cb8fe10ea908ae026801504560a7c08485e5050108ae5b2804c823f013400a811f021a042418c829f0d2d06de26f8972824306dc0908afe836f082c7404161815a084410b880c823f01342f2811e8243083458d411f8456048442e80150022060c1408841023e22fc0b081b7048e20ac15c8251139604fa0dbc11f117e058461e84dd18390586140824c823f0a04420812110ba1ecc02680150022047c0db85ad117205140b08129221d06de2c482811082217425d84b1118208b44158563048e15340db422d8f660a0442080f114de1dc208fc22b024221743d9804d002a004412a85ad023e08b470b813f200e1e4a116c8c10b1212ec258822d1055047e140884110ba1ecc00a8011048e20ac70b813f0f26047c12842558502210442e87b3002a004445c814502c204a4128cbff04e6302a115c7b30242217417e817b09620cb419a8285009222fc115877104a220ac15187d504b2095416882d50fe2230428684ee84b3088410a880c84ab11442f981831e0e1c0c2c8826484a308ac3b88049117e17cc19a832d0f66048442e82fd059e0944140829d0ad21f5410a880d0442163a128c24f04561dc402488bf0242217402684bb096221047f08585048e05842d688c1045b158c816422b809222fc090885d009a12ec258829f054a21042c2882b048e05842d688c10ac6153461d81b79a3609dc6cd416190ba1ecc00a8011117205140948ca1180209dc6424121809a16bc4608161024208b47f087710456012415281b68457058402685af118204841168fe1022e1dc2090c7b3009a0c4c2d988b9024216bc46084810b36094445f804904fa2104181825510560b6c143822a84ab0b8c79d425182c21ecc02683130b6622e409085af118212042cd825110823f84181828d0ee2095411582cd05b63cec415422b8be205ec2e487110e3618ec7838165043a02b4103822a84ab17c40bd82a5055220ac3ea82db0b921c4438d863b1e0e05941108225015a203484d87f084a316bc46085f1062605ec140909d04fa0a742b485cd042a0a1414f87d5105620343b882db060e088475c903c849b3f848518770845b0a0484e85790b9a06de45f854d1055048608e8121058a0b9c3c94161809a1ecc0db884102c22d5a0dbc5b3117216bc4608481062605ec25d84b10b360a0484e827d0af2173410a8285117e20ac2b1880d0a9a0b6c183824d1855058618182690b6622e42d788c109020c4c0bd81830b3605840db826b045a0e9441582db049a095c26c8c18849b17c42e48c6d0e360834783880d043a0852116c8c109020ac42a4822d10560b8c162811d02c6092c31e866d0e261b1c32f85c908ce0b7c03c81d6845b152446085f102f612ec258824f05b6158c2e480490e221c6c31d8f0702ce087410280ad04570cdc7e1880c836f12ec61685850092164c0c18c0f1856120c33a416184e6459489b414f90d215ac4324149970a095c5e9404d9e7e0132088c56b0ade213a087c8cf0aea212204fcf9915fd013604f804d1a3a043c7a240f79a7e470c6bb404d81ee027c00a8161009a05247bc82b1002a12ec200859b05020444427883f108241ec3938643029e41240db842307e2211469f80fb1a6906de07d8d46829f166c140884f20f61c847328713108220fc00a84bb0802053c91d8d46829f01d4158859b07e2093442286710cda16c4317865f109604bc24282e10d9a45cc0a7418b998a31620bec0f905722172026c09f002a058407b804d04d204340be885d01f23ac20bec2471d6203c407c87711056428c372404d809a027c5f0809f198a2e92026c4b7097616fc0b080f7013e166c23c817d03160ae441a886905020c2c0778f0b009a2e920c5c4b103063204011802714aa3944651417d896e12ec2df847901ee027c0c1859b02fa3204648818b025a082c2818c0b1e16206a0c5c4b7097616fc23c809f002a05842008cb71922115407b859b15ce21b4656818b13a2190c393907b109e0a04785881b041a33020c5c86920a2140a0bec2b900ea20d4434824d05020c2c83d867101de3c2c39386010ffe190c05a816682c303dc25d8015096e166c0a481610b6e062c086884f108241ec39387290e3a190c41a8f69032e) (ReplayFast.packedGroup 6 0x8ec3cd821f06f61e5c0d082891286333c0ef84a904790dee09b84ff0f360b44026859b047e3c54142804905520a8c3de875501be17cc0bf82d70cfa1c741bd823d89321f0211dc21109fe0d5c168808d0022033c09b80b90fda08ec11e8f1500923fd40e680e2847b08441688183047e3d043e880df0342061c667423b89fe00542588efb04863c5402481cd09e61f4402b81a1020e1dac0788c28846f08dc3d1408d811a029a11bc0b910a9029e02684bb096e123c350408d8476023411b84ff026e013424c8297097e0abc17482c5065a0cbc11e84e50b32139c21e90a30022033c1b78293001611bc0318f6b04e20554053808b089a254a11ec4bf055e12ec2c18919047911be237821109ae1e743ad80f1184111be00880cf16060fa600880cf100a1eac3b580f104a908f600880cf001602a438782d1011611ba11dc08d009a126414b84bf05d2142c2eb4237802212dc1f4408d802212dc1f4808d074208f427f82970022033c1b7829321ba0b440c1823b05d2175c162832d065e120c06f82371ea6038211dcccf09be33b211bc2571b6e376c6f780271fa5037e3fd882501721e7a046c23d002213fc0678137001612c425b80df011a175c28b891901521c3c11d408d802213fc067823d096e037c162832d09620ac409b851b1232002c2588015002202a411b808d020e022c16e870f09e1037e158813709fe005400584b1002212dc19982e905ce146c054808d01161c3c06f8237020e0154278423d847a0ba414b423d809a0ac427f8137058a0cbc11e42f39e6611ca11ec011019e107400a84b702aa08f41d0848f1dae241434e82f305a2038c02b8107046d0bce5728b391de22d0a11ec011019e002c05480e104770b440458a28846f2ecc5d08b63158208be13880fa826f13fc026841d0976005400584b1002212dc0c1823d045e08ec04d8097046e0dd424b848f09320a5c2df81410a1a0bcc73a82c51cfe04dc18780cf097e038c02b80590a220d6c34e8be717862fd42718b8c8a2300540838011019e12dc1cd841b082e1b5c33f829308e614441ab853584e609d461443578f4220f405c87fc846f08f4117823701b2002c04d84b106ae025c27f804d0976005400884b70a6a13c402a81cd092e123c24c8297042e16fc0a084bf1c6a39d408385cf08361a7427ecbc317662de45b1804317cd0a4e8158121100908de14985471d1e13f419682368a8f12c427885358a1a0a5a149c22f052613fc02685318022125c067429389623bec14944fd896213f47474523841a25b2246c20d15d50e461068b0c847301e437a422f809a125c14b82f30a1a13fc00881830196085c1688523097e2be45858b1b091a0e440fd8ed9066a08e483e827f169a09cc39e8847045e1f22246c4ff0022032c10b82d1052e143429184bf1636060c57c823d010e13ec2e78b4b04ae0994246452389320132288d0e1161512f6013894686f723ec2ee87bd0ada1e8211ec23d030607f4288829685270dec1494297809a12ec25b848f206108f625d84b7052e143411e8e591ed90a5e0c181fd09fe013425e84bb002a12c400884b70a260bcc14b832f091e12642df82c51e260502168c2d10f561d1405788048a1f2d2c5918af909c62d0a281c015020e00440648183059a140c09d8af88a070b4436d87ab01e220f2280c211100904ee09d897a89ff126c02644fd809213b2259c2710d7a209c1238858891b1cec769882c88fb12c425986e888df286c50e82731455119600580110a1a142c052437b80920dea209c183136e07844ab408d830607f4514808d19a229b218fc7d1121e0c7a1d2c1491aea3bbc66c42d989621b72157c83d0ffa14ac4274213830205fc395416184e20b62088c21702222284402854f17ea08445614111830640ac0a4811117ea095c5c6411183060f3c1e4864b15e5042e2b2810a809b044402684bb002212dc24f8495094211941b9839f0b6a0c4417482c5026a0cdc0b7816b04fa161c7998161042e12fc239416180160044121850d01420584045850b078505865388b33153d044602684bb00160044196833500920abc14f858508263e6c237849f094205bc0b583730a120e94088810f04263ac44718473097e14e4286850b08fa43d4071808b152e28ac211816088fb002c00880570142022c52144739aaa2ccc6f8446f855e0aa4237444d8b2a1ccc81c8756855f0abc209c04d066211f2157c413009a0abc2e7848c855f060c13284730092013422682ae894f142c7fa44739f36104c024804d053a0a8c23983a5021e173c20b810b802a042c25d858509fa13fc3bc875d0eda129c3af44ff89fe212440e883f0a9e2fea27fc0f50d5230b227ec015021622fc42088a91056129e2a78dec851b0dcc146448d89420e9223ecf9f08c911ce250804c88df0124233c4b109e5119625d84b7092a466a226c4bb0942111e0b584438b020a02209c41300920cd429c8ff48827013424f8331066a013414e8049065a12ec25b8495094216fc162816f042614e4209442b90562074213c11f0455104e25d8585021e12fc5fb43e988de0e7a1d2c331065a12ec25b85b70b6a04f416240fd830603f21c8c18306563d82046c18314c6078c553408b811a022c3f5437b9d1e13c209bc4b1096e44d2088c4bb096e04dc09a85be821f044408788be8223))))) (q (q (q (ReplayFast.packedGroup 6 0x134c16243af8616059a09cc33d02710e4e0388f368557009c15541d580f207521a7c027069d0e4601883928203131c080437b89863e3a18fc0e91ef50c0e2a1904085df164c29d84c30ac20bbc7c7430181ce042217ec0791cc10b167a983bd03ea426482284e91d1a0b1202cc05922150b1669c80331dea3ec42af84e90a310a6e0359160852f41fc2c98bad16e508a624d8586826f136c693411183ce3c4204ac3c3077e02541ac40d59d5613b2053c075057239c470a408d842e0b42044c79b0fda02c439b404d811204dc0268cfb022208a406a80ad09fe029c0da8e1b05a10136088822901aa02b4046808909fe01342588011096e123c4828297014e3fdc09d8efb036a0b4209dcf3507060a6a088c22901aa02b409d808d026e13fc026859b0932085c3e1879d100a204c25f881b0caa0f8c7f988fa81ab013424b813b011204dc27f804d002203542478499014e01a408880cf05830c3c12641118306085c3f084bf15f2078c5a440d58276022409b84ff009a00440c1848f0932029c08880691f5e14e43f0879d019e201440d832f043a090c18582c50e7204741f281650c82182c06a8087031106d618790aa83132a540f081e3144d04ee00884ff040608a406781b5011a022409b804d096e0a242478499052e029c088890500d2062409d84bf16722d240f187ed05fa1faa09dc04d0932022424780690222002c0088539065e44040ac813a83130ac40448069002213fc10180cf026e12ec25881830b360efc1608353031212fc29c833509ca097c2b24189961606940c442c1801612c41ac829b8ab213ca114c497009906d610880ad011204dc0268011096e125c2478499120a01a40c684391e7e11ca046c089026e13fc0268011096e166c0da808d0406125c2478499014e033c482806905622eb425f818905a208fc071805906de063607e820b1a9634f469881e307961fb20c4c12105122ce45a48b0b125a01e40f18209040a075c3fc865b0312063207ec211030603f2046c4ff011a1e7409b87e1011201342cd8497091e1264402806910360c2c5d68813097e08a41f18532811b08cc0468214850f0ae47e3423d82f605fc3aa421f843e22d42a5882e844b0c3c78c421f8aa222d20efc7e5030e207209dc4ff009a0054008822482230a5c17480a681130a5c10f8335065a0854044829d0662013424c81df0af604dc27f841d0962004425b813b047a13cc1ba8497019e0e6c0718ecf0402106c34e8657050e037c08888090f5e02e444942878526060c28782850c9641dc0a44285904a14ac3fd423d842a13fc02680150022125c06780e1013208962478b83014d04ee10f83310bae022414e804d0af6129c27f821f066a0cb410a80110192022414e829f00160174198804d0932077c2bd859b092e0b4424780a7058a047418f82250d860a2411e813b0a4e20ca112c97b09b225b210fc04d01120894197821f213908961128089066e0c34053422786021fea112c089009a0cac13e821f887a09fa0efc04d097612dc0c18f4105363d5c2e682610afe0bbc2db4089809a125c04441cd802a041c3cf881d104e1d7407886bc81fb082c667408989fe0224126808d861e029a044c13709fe00440c180cf011a047411281cd01fa1f843ce88050ffa1ce40bd830307ca089c0b286410c76182c06a80890f06077c14287fb05ae0a1c33e89311256095c49341df802a041c0f0837a81fb0734112808d023a004427f80cf026e0a2411e83910582077c07e88250f3e1f8c39d821f07ca26a4320860b03c203520efc011019e0a2411e80150016041c0ef883d103a120c151852900ba04ec3e443918022033c144823d002a04fc11b8301050a041c0ef4301903e07443f1428585da03f20e6c1cd014d08ee1068b22846f1f940e88834839b004427f80cf011a089408e8015058208dc1428049060208ec07e82a3020e07340ef87c9107a14a40d28b0a83bf0044067812104aa0fa413885291615073600884ff019e0054083837b026e1f843ce87fd039a20543ad85f303be1a021bdc18315d62bb41448f3d15910c0600884ff019e08940c190d1046e0124112808d002213fc0678137047a1f843ce87fd039a205480282d70be60aa4340875a847b048412b823c8477004427f80cf026e1fec3cf881d0fc620bc144817b0606087c2f989a90c76077c33e4237844a023408e801109fe033c09b84831e2a08fc1218237047608f41448257105a209440e85f70f8d0a260c1848d15f108f61c88b4a84771f843ce87fd0ff61f0c409817b06060a1c16b8f490c76059211bc18315da048480287fa844b0234284801109fe033c09b804d05a20d5c112812105261e74402830309320a5c0538d5105d2175c0e6828909f608dc2418f1501be090c14383af047508de00884ff019e048402682d10932206c3ce8303100a0cd4142804901c208ec40a8087079a15b453f422589fe0d5c0c18225048e08f2112c4ff06ae0b440468011019e04dc11b879d0ffe0c0c18081cd051208ec14282870906037a0e6c1370fc2087411282291e2a1f0c40981cd1df50c0640287ff079e0a5c27f82d10022033c0c185af097e3bec10082650292037a144c7e103060b5c11ec26501bd08ee27f879d02f601342cd84a90932206a11bc4ff06ae023409b804d0306166c1088301046e) (q (ReplayFast.packedGroup 6 0x139c5d6847d05b213b42cb829d0ac613241578415096502360268b2f169e2d0c56b8b0b05764142044c00b0962018c0448efb09e102260058063002212dc1b390ff002a0e7c24a810906e6124c22a84b10306113427984f10092023420083e1072207f4044818905fe25ca044c18303fa0dcc25d82d101123f0c38486eb0826161c1fc827688030dcc05b804d04ce12ec4b4861705a23f0c384858707f220d413b82e0811b004425b90ff06e60e7c24a84550b2e0f84046896887c302dc026863513ce27244d2905113d10d9e25b801108d20e7a1a3c2d1054312fc56042779e4620f20a7c011095502de05b8b95041a2eca05bc2a1091e02da07bc4df1abd02de1508491009a099c36e859f10d203dc42e8277002212dc0c1839b10aa02dc0a78367068e1394431851f1ace327c66e80271cbd0d1e0c183b9076e07f43f3834714b6336a1a3c1e303c229e20a7c0b706ea004413b84b707360e841508d3f0dba1b2402682670962060c64b8cd91fd2198c3498e451fb21b1c6af8e51076e053a05bc6dd009a099c42a801104ee21742cf88690bde0a8469f86c90976005400584b110a211141af83e1128a325c6888fe90cc639143638359080221646af84951ade0d1c20587a51cbe0c2c05b80410c311b1e203903b08d235ba2cfc4930541053e37581fd0fcd03de1508493009a099c36e885d054212ec2c0814f01ed15ae462835f110113b625884ed0a16035221cc80310120d0c4004365900a20341af88008543013413382a10dba217a150c6c904ee15ac1b282a108721b4a2bfc04d03c2078c52590850d8d15ae25b801123b910e623084df1a290d9613b82a10d9201341338c9705c235bc230885e854312ec00a8011096e2414202427784ee12441b282a10d92013413384bb002a125c20286db10be0b841ed8121042e20421b2c2a11ada3b941b242a184ee12ec00a9017009a11ec2cf836484ef013413b847b06ca1ba426f82a086cb013423d8267193215ac2bf885e85431b2402682670dd21b6c42f82e106e610e426e8cc484ef1b24026826705420d9413b870b10be118c7728c968e170134381cee505c11ba6364804d04ce39e46424277809a099c25d80151a2635b42b590a5210e30cc1408d8304ee20d21b2c2a106ca15ac2cfc6c9009a099c73c86d28ad71b2415f8c9886cb0a84026826710be137c3648d1308c63212150c493092a123c772869d0542344c26f8d6c85431b2402682670542231442e82e10b3e23042b591e309b61ba2150c2a123c615ac02682670d921bd41b290be8deb2154452859f114515ae02680110ba60cac1998215019e0a4a150c6c9009a099c37486f510aa22942cf85750ad6228c41e88a10542268a37ac36523511ba66628d1c8dbb0b2436446db88ba118c64d46d389be3212368c4df17551b3618a824c8d93013490246818a861a02363c6c705760ae465e46c79b260afc64e438d98fa0e84203838d1cde3aea0ecc07903b11b1621a80e90d411b0e01880a88d8308441068b048d6b083433446b181d2395a1a2c34516851aa62a1916a86db10b46ec836c8d4334ec08645db88d634ca240c5db15ed0bae2ed82bd15ed0b8617082b9057e35e2170cc97057632ba0ffca6905d607fa0a6c40507fe14fc20d412385c2120409185a10d8a0532335c02f1da90e5e24784970cd60e5a34fc04d1dcd1a660268d028c7318e40a5469788220032341c54508d610c420245cb8d4a172a340c43319d2421a114c4a1045119ee00f8bd68cef008c00e89868ceb13745924655804a00844a7464989ba2d1231bc4dd1b1518d665282bf057632521e2c2bb045d0e5e1e2848f072d18be3178023003a26ea317ca5d003e256a313cb130416343a30bc9a1139e010c4d84193803e064a309c8eb0cb5097612e833686f70dec32486128ae3117415d85710576117476585731e01182e33184550d26322c20145f7a2f60d8630283608beb105c1ac45f38056066a2f8ca8b09aa2a221a7c6931c8a3dfc1a745e984e60ae407d45e59cee0e9c68044e38a86138c20244ad826612b22eec0270c9e19cc30291871ca5155e12b8556895b10cc25645538be217cc2a9436b86d60d0c1b045d780523b520c9c1e1032517462fd86050d3e172e34a8fa48b930c3c69745c78552015408c45b780aa041a2dac081019d16ce038865c8b63028405181db18ed16be2508493028904ce26281328b5b01d40358a4e8b37082c2cac7c50c2e01bc01d8fc48b23007c01189588b1f2b6c03b8b048af315e42afc0410abd15e62bc8acb0072259a2bcc03d007615e22c6c041007a2b4a2c4c49b093e0dca2bfc57f1b1a118c6bd457f88be11846c2454f8422153a2bcc0351341157e01d803712d9155e0f1904d2175153e01d91468a970ae44c145479b7613546de453389b236b2293c023143d04ce0998bc3026613645cb451989b22f0a288c4d919c9143e1d08e4c8a0b01e48c9423b8a0a08ec58045058416084469244ff874e3ddc1a6840706ea1412271c49323c5134e51281e115e908d61188235222112a68b28586818301e406044a780d63a5216ac2d50e15123601888e08907130c77143e980e23e5214dc025053504ee262813a85270f74149425187d20942237c44f0c690fa6077910e843f101c10f43e580f23a621f1c06d19950f0e22486b4858b) (ReplayFast.packedGroup 6 0x93418a8835065a126443480150022002c3d2830b091e217c25b8905008602b405b812b12821c9c1388643075d080e1018043093614c20c4c04d02fa08347068463198105f61068df082f312ec00a8dc881e70054005801101e61d8a0a9cfe1032e1dc2079c85d01e61e92091c76310a2012c39f40f589b21002021c043093e085c0bc80f5008602dc026817d031204140a9879d016e0ad40268b69020a0e1c00884b709220e742bf88110fc23ffc35588170f06168409186cb0046183409681628313013413387ff04160844647417d81ea02dc026826715d22b6c15d817d0ffd05e607a804d04ce085c0c487ff02f22b6c0bec20d15c905e610b804d04ce06243ff8043041602e404441538576082c5744105816e01348c140f5816e0ae4021804d04ce004425b84970922127c05c885d10be0f9c3c480f5073a085c3ff80fb07e2216420a83b902a503ee35a834481eb013413380b70572010c248885f0172127424b84bb011203d473c8461166a17a407d90b91bcd03d602180b901120054008804d04ce02dc15c800b093e1e94248885f092e0bfc086826901f62cfc22f894c817312ec00a9016808702dc05c82b90172013402182e1016e0aec72e404380863b941b9849b087608ba021c043096e00441cf80b9016e01342348493092a123c45287ab06e6225c1708217100a100435a842308423da2021c4b700220e7c1cd80b90086013425d84b1091e0dcc2348493092a0b8407a829f042e100425f83cf1cd2041427484e50b0209fc1978539139a165c31a84150dca158432b90a90a562022082c56b0a560d9207ac0b7009a099c25d80150b0e04341f080f5108209440be87b281eb02dc02684230572247a05cc04d04ce215407a8011096e0e7c10b87ff091e21741b98455016e00540058469092612544348c830f4a02e4597808d168603bc2108e9681eb085c082804d0926123c69f80150022099c00580f50f4a21543ff8c8301724372082c1050932013413380150022002c07a87a5042e0b62095c04d04ce217c05b84bb002a17842f1859d0ad209cc2b68867127e21944d18402820b085c0268267002a12ec20280890ffe083410c40f5809a099c42a80b709760d9c04480f50b12126c0bc885d062e20d41148271023e236a07ac04d04ce125442f804306ce1284434885509760414081837310ba161c41a86850aea102c07a812b1c05102e57383cb196103d673c84611bcd010e0268267002a002c008804301ea104c2258217081621543d287ff1906125442f894104330134133820b0431102e021840a8897005425084990211104e07a8043002a056c084848f0932085c16c840b880202dc02682b9057632cc6498ae9041a0f344024401816e013415c82bb19850b66026826710aa1ffc64180b904332b9459c8e79169d03d6021804d04ce0054005801101ea0d9c16c876310aa1e9410c885f091e3b9442e80f3042e1ffc05c844a843301341338855002a00441b3800b0f4a08643ff80b908aa1004209883501e2102c73c8ad2882701341338855002a00441b3800b0f4a1ffc05c84bb080a0a0424c9087190623bc73c8b38880321543ff80b9009a2c441068b4e8433115400a8011009a099c1b3800b0f4a3f0c10c883501e21004205c0b7002a30141288ac70796421c601440187ce05543c442d981ea010c16c83e10802086405b804d05720aec6598ae9192609c441e83cb0e0510061f0845506ce02dc026801505720aec6598ae9192609c41058357100a0a0484383cb05c10f8605b82b9016e013415d8c0c85b303d41b382d9159a0f84247889b0f6e085c05c881087c32b3405b804d06e60b8410b83e1079e14021f0c04d057631c216cc0f5009a0f84772848f05c203d41b38043016e013415c82bb19662ba4649820b07960b644028219a13a08621f0c0f506ce010c05b801511361dd43db80f1108a0a0484e90870432204405c82b911dd0d9e25d8015092a126c20240f5808608bc24d8179062e0c6c0c48089009a099c00a800b00221d8c42e88350ffe03d41058254845f0224026847b016e099c00a800b0022062442f87a5045e0bfc231846118a20f1459a42ff85fe117c5a3815d18c50bfe59f815d18b508be026826708f6217c04480b705fe30341178ae885ff0bfc57183c5180d0bfe22e8c05045e2b820c4c0b7009a2df2044c04d08f602dc133893f10be0ae48c14043816e013413384bb002a004425b839f06ce43fc249849506e604240218587011208ac42e884105720942044c043002212dc1b390ff002a0e7c24a8109016e0b6404440438086004425b836721fe00541cf849502120dcc2498455073602dc25d8281213a160410c84e5097e023416880e1077213f2044c011096e43fc1b9839f08aa085c02682670112083440287ff05c20f3c5664089816e0134133808d18e20aec10587fe8087004425b836721fe0e7c249839b001602240c4805f047e03841dc8043042e12fc00a8495021213f2021c011096e0e6c005818900be0e7c1b38089047e03841dc90ff002a12540848373092602dc25d84e70b020a0408782ff1a4e351c616804319210bfe00a8109050202dc77e82d99fc209c40cb88f4831302240268011096e0d9c87f8015073e12540848373092611541cd80b704ce12ec25881831d5a442c168808d097e))) (q (q (ReplayFast.packedGroup 6 0x139c747832f1d3e145c16383c108e2050a051c00b096200442788efb0a1a142c051808b02c505d60218015002205d20bec043009a005400885d302eb0bd4174839882c711344a8405b892e05d40b182e700b5059e0c181fd02ce0c9a02dc05b00860054008816b092205020b1c05b0086013400a816b02ea04340a7c30d058d02e610f80b9104d03ee1978333058d030e02682e3058d02e610f88b50a9a22c2047c04d1b360aec707405b8432125c25d814f011e058c0618497009a004424e810f0922127c05c81750092280c02d8425032e0b4c08c8057019203ea02dc0c3093a125c047810f09ca05d424f804d0922280c05c805b02c605f4423884f0ffa14841668c5f217a1084625417d82ea127c0268491140602e42ba881b118e06841158c2f184a30a41ea83db08ba1b02047c175011e042e05b8116818b010c02684bb096204f409a8e390215023e24b849f0189016e0618497011e1f24275849d021e3ac424f817502a602dc02d8118811f127c047416182c208aa047c1630186125c021804d002a0044248849d02ea050417382c7065e023c758810f0aea13ac3ef408f82a6023c12c4163892e058c24e88c482c7030c24b8841009a1764248817d0faa058c08784e5093e05d445e8a03101a06842908c2904ea34620b1c0c3092e05f43ea8491097617642c38841009a00440c5816302ea127c05b8a030f663bac406874b019206840578b0e831722e4021804d002a00440c181431c721acc41582e505d21fc446081870b3a34320bec4910186125c2ec817d09d6043c0b1805b0af9058e45c84bb0bb2161c420804d02c621742d18d9d1aba09c463a4163897617642c38841060a010c08e804d026a054c50187b3185a058c406820d1e5505f602180150022127c0a040c3818642840be41898502428c2c0417d88ce428c0614157998a360c0be8f3c818705d40c180c30312055c11f81cf008600540088491093e0504173818b1fda05620c5c497093e12440088043002a05040ab80c306e2457c04c853682f7062c61641578312030c026800b00be05ec75241238016017c00a8011041204140ab81230016017c0828213059e0b7c440887710f61484371420984261ff441b875f106a213c39e884707d60a4417d82cf0a42398a0c4c0b702e9012e005805f103a20843ae873b00960412062c15316cd030e10c8497031208840618153047a0314056800b00c60dc4021811d030608bc104812b0172013c1158765023e0a2c2248935189e30f460d826f03721f343cb8379094a1862027c7d50ee2013c43b420982a626841048764845f12ec0a742099342010c08e81050f921ff442087a1052a082434383c2844306240058063092e12ec226822102a612742c389ab09aa26ba110c16f0085062600580630312113424b83710432127c0a989a709be268210cc0f302e9062602680e302f70cbc19982c702eb010c00a80110922127c0a24167896e12c428b82db0e09055e400875b00961ce2095cff10ebd04161fc89c707f2275c4d040f5972a013415d8ba681e702dc186827c816f01341968331058d023e1548e1281130a144194043811203d40214089808602dc15c81048087055c044808f009a099c095885d008602dc25d801501e620d40b388690aea05ec24a8175080a217c1288c7508c231820bdc04d04ce04ac42e808901e620d4021815702ce21a42ba8373011e00540868ef682cf013400884a10bda0c740674157811204ac02184bb002203cc2c384a10bd6093406740f38086080c0ba8218811304ac25d80f30112053e24e85868113013413380f3106a023c095885d0086005424e88690aea0f6424f80b9011204340c540f3893e023c02682670256010c05684bb002a002c00887a501e61274434830b075e190c39380f90ad2178c1ec8dd909b2022207cc0151e3e0a02079c04d04ce04ac42e80150022002c3d2808f008602b425d82f706560cb418c831502ce21a43ff863b0c861c9c0798491080a217c021804d07b20f6c04486850312083421085e1196a118c6f240f390d217bc0bd804d0976060c2b492150bc6148443184e723c61f2c13085d30442207c60b8714811f0134133812b10ba010c05b84bb002a00440c180ef01f209c441a8281213a053c10c80f304060a7c1e384911bb2485413e885f055a0cac18a894b07b61ffc0648685041a036421181f902ae2a846f287e70f12023c6534219850212ec25083170b02012413e420380221b34067414f809a099c05b80f904e220d40218011096e080c1cf84950d9a053a101c3d9008503e6077804d04ce04ac42e804301f212dc8f284bb00220f641cf8469092a124c0a7822b0c12093207cc04d04ce04ac42e8043097600540058011011237642028495029e1e9412680f9062a20d2095c04d04ce0054005801104061ffc24b849b0f4a09341968315106a04ac07780f1022e1d82095c04d04ce123c42f84b700222414095808908622ffc6178463184504ae0268267093221a402180ad002a0044005849b0f4a0ebc32187270c821abc31f8e9b0c7a1a9c24b82030ffe093419788550256147c431853909f60c5441a85ef06560c2c0bd848f10be02dc139826b0bbe167443385d3139a1524429858b07be0e2423f886507a20ecc30c84e506ee2142095c04d04ce080c3ff84970936) (ReplayFast.packedGroup 6 0x3f604f8549018a03f2093c043097605ac0b8827d045103f62a4809f0096010c08e804d03061a74132817510621d74413817f089e12140938bed173a2ebc2e185c505762f9440f813b026a1e140a586330d7e053c07e828b04e211ba0a7c0490af603cc22d882b01de15a4214413583060994021804d026a0b9c0a781cc8277060c1328831104e1214021811d068204ec20786390f09049e2a4804900b6049c5ca85991aa21b42093c1830a92099402588310d3a0604413840d024e060c132804d001612c45e48ba706b213ac3e38f3503722672093c1830a920994413804b1062121402d88250086004425b82bb049619c43368e250cbe1be40c581270092016c5cd84df0b3235445e5418b857611742b881d91c5a16a4184852907be3ad20c0c1830a920994413805b009a002c258801116fe2e4c5c08b890576170c1ac824b171613ac3368fb30f8e197c5c381a503b105d672a818323a104ee00584b1096e0d641ad907109ca145207ec81d1096154441f40c58092005406284170cfe1662062c04308da105a04fc09f018a03f414084bb093612842c04121809a060c5da899917462e3c00f890317f903f60ba809e818b027c021816b0189035e5e984db17f5031604f84950189023e415854d011d031604f80c5008612ec0b884a120a6030c06b40c5813e012c25d80150962158c250849b20a6101408780d7082e031206ec18305e2025c516409f8096010c02684bb002a12c400880dd0282051450180b705ce385c163856306260c342c1810701ca016c00880cf027604840ab809f04e6037c07e8211037d0376247849301b9035e1408015008600440a284b700b60e7c24d810f037a05ea051c043002a00441cc404b8096028c250849301ad05d60b5804280970604021816b0316012c0c0849b021e12ec2c18eb10316012c0c0849b021e12ec2c180a302ea06f6021804d097600540fe849502de10140de8299198a360c1e28df6837b016c1b9804d045634746ae82bb10b906866278d3504e235da0c5c1810096010c25d849b088d06060268011002a010c0518175027e0bd42e98ef901ae012c25d84b1091e11b42c080dd01f204340878a6f0aca04547898117082a3d4c02b81971d5e03920bac04d19c1035e021804d002a00440a0814505ea0b1a051c04b0146035c0be8174813f04ec04f827504a9037602184bb0602160414080dc82fb010c00a801109260c4c0a24175865e0cb402184bb002a00440ba830d028a123c180844282eb016c02184bb002a00444d6905301ba123c0a285c9019e039409d812102c715dc0abc05b0022033c1578357158104ee40d88150ada1ff2072c1fd02f6055c5d240dd8976414c4d681fd02a6043c0bd40d782e2010a051c04302e2013419585d50096010c00a80110146035c06e813f028a05642368feb0829037619680d7022e013419585d500860054008830d021a10c4247841502823fac0ac40d7809a0cac2e984bb096208b2051c32d0235012e051804b009a05d42ea817d0ab2016c0218015001612c400880d7092a126c0b88373058e0e140a1835b077a056206bc175009a175402584eb09ca012402d8043002a004406b82c7066e04fc0ac824d03de062c12240d7809606840fe84e500b60cbc10480d7032e085c16884bf1616137423940d78146012c272804d02ea175402d804301c603940c58e7a8147012c02481a10306156c0be855902ea01342ea84eb03fa13940218015001600441c0813b0146017406e80d7065e07e40c5816281af010c026801500220b1c19b80d7027d0376021804d002a004424a8171058e0cdc0a180d781ba0562051c0490702011c27581fd0d3a13ec02d8043009a015c0cb80a30936128436c816b02e20b1c19b8217060e087414984bf0a5e11cc37886f30a3a10ac30d8659064606041f680d705f20a3c0de82730eee02cc3fe40a3832e0124021804d002a004485180a3058e09fc0a2848f0219028e02d8209042e0d1a025c17d0b26012c0be8559001612c402d804d02ea175427d81830ab6012402180a30426018427882430a1a142c19b820904321c3c0ac8e7a843307f402d836f010e107c10b821905e5087e02d80df043e40141058ba0843f01340c18cf701fa33b4685848919fd086600584b106b2016c0c180890432084440d88010872200c4049005100a17bc49d83df0769086600584b106b2060c10c828908722bba10cd005041a2aca104c043002a004410442138092016c02180150022015427381cb032e0cdc0b8821705a22b0425f8209862616ba0fcc4b1096e060c0fc901083fb016c0218011096e049a051cffd0097016c1b7804d02ea17540be85590306156c0248043002a002c051815903421a7402580990316139c1218063066e038c0b88203020e11040a987690246013c146812a8247016c1b7810504ee269a025c05b06de01342ea800b0962060c02f8465032e13c47568ea51d1e0cbc10e82c704fe17b44d684410246012a0d0c59302f9065e02d8043002205bc065418b896212dc04c80970a2d028e0be8593002a002c02d836f009a05d42ea80490086004473d80a300c6017c0e580e1066e3edc0b88163827e05041588455091e010c180828102a6239a051c04300b605f42ac8e7b0092005400584b106b201340ba85d5002212dc0518ea5047e)) (q (ReplayFast.packedGroup 6 0x23e024829f00860054008831904fa040c24981450282018c759408d80c201240218015022a05ac35040618092012c02184bb002a12c400881830936123c0a28141016e018c1738f3b011a02642b380610d5a046421e859909e50186005808d0132023c0248061012a10f48504099809e016c04680490932123c24d804d002a010c00881451406023c168814105ce018c05b811702b210c420a8f530a720a8204ac04f00b602341b7848f0936013400a80430022051450181fd011e0b4404a8134811f01240fe804f091e126c0268015008600440a28a0300b612dc24c808d06de0a4c05b814105ce3cec031804b0962060c07180e101ba0b742468099022e146c21e84310a72105425f821f012a2be2046c049091e126c0268015008600440a28a0300c6013c02d808d0dce0b42046c049091e126c00a80430022051405b811b009e023c21d848f0936013400a80430022051450181fd026a10c404689d5012b00540218049093600442478145016e05041738f3b00b612640268a03009e012c25d84b10ace1df432580b901122d2a047c049002a010c24d8011091e042c0a2408d802a010c024849b0022123c0a280b7087a045a027c05b0086013400a8011009e126c24785b514060512027c04900860054027816f032e015c3508114809f012402d8043002a004406d804f02de05142da8493011a3c2c851408d80b612ec1018586809f036c02480430976013c2c28581053e0c6413e84930435013e02d804300220234027816d019d013e0468315063a013a046c0db00920234027829f0db203e2027c10f009d02360218015002216ba027c04b00863bfc02780db0092023442e8a6f117e12ec2588563011d02360218eff01b6016c1b98049002a00440c181fd014605bc0cb817b01ba29bc0a285c708da09640b081df0ccd013e02d83731146230443e884b119a0d7c2b781a08093030406d8183013e012402780c100c6073c02d820109ce03f40218015002212dc112808d091e0e7c24d84990526050425f8eb3135a03d2046c04f013e13ac04a805b06e6027c02784e701820c3404640958182018c0058183013e012402781cf00be038402d837309ce12dc112804b008601342588011058e402c1738515015202cc09e839f012a03142c9816b06523ccc07240b380b60dcc02184bb002a0044180814101e6124c0a98587097e3ccc6374063809a03ea027c00b0186018c02d80c1013e012425880cd08b626b4278804f036a3bec2268105107a1cf43fe80b30a4625ea027c0c1013e0124066845b135a07f400580c300c6016c1b78043009a05bc2da8a03091e11b40a9812302f6013c213812a819b030406d809f0092049c00580c300c6030407e805b019a06d477d844d05a2164c4be40cd9c22030e060809f019a036c061859301fa048206dc05b008605bc16085b48187047c04f80c10092116c4d680cd070a16640bc844109ca07f4025805b009a12ec00584b1002212dc04682c70186036c7e182e705ca159c05085151d5217b424384bf031a2b02046c0c100b60c4c188830f097e0234251411f813e033427280c100b6010c026801500220dcc6a8843b0936123c24c82811406050425f80cf05ce0b1c19780e305a2140c56b87970f9203c43ab40cd8016033402e40db809a12ec2588011058e030c19982e705ca159c07083530d850336060805b008608041c180cd02de16d406d8f2e819b027c27281fd018203f402d804d019a0b1c1898311061a0c3c25f89ad052603d60ab853508e6164c5fa408d83fa0a4c4d6805b008612ec22a848f08da02342c3815306ae418423940cd8096002c2588011096e0ccc17382e501c2145487540c1813e0124025805b008600540058011096e03041cf8145019a047c0b8816f0942126c093827d06e604ec03184e501e904ee04f80c1019a012400a8043002205140b781710286002c27581cb00be0cdc0a880e0823f00540218011018205ac0a240cd802a010c00880c1028a016c04f8049027613ac2738ea51d1e08cc11f80cd02d6016c25b8011073e0dbc14980150086051484e84a1097e049c2398535023d04ee00a8043002203040a284b700b60e7c04f8049009601340b5817102de128424d812704fa0dcc07a84e51df61134082884f108a20d413b85a313f903d602d8217052612fc2398535107a1d7c425884f106a1f2442387fd02fe0a5411182d481831254060848f03fa124c07a411f846e1ff207ac0430602027c024827d0976161c02d824d06e60044067816305250306021809f091e0c040088015027e016c1b98049009612ec25884b706560cbc09d80cb0b6a037418a831d0b0e054c0fe846d0b3205ec0a5840702b2026428d853901820b6c48888891076047c07a40c1809a31ac6328c53186e030462e414b813e012402584bb0962060c12f85668277124c247805b06e6085c1978011002a010c09f80fd013e012c02d84b1096e0c8409d82d113b2038404c851b0a7212fc5fa848f0602164c140413b808604ec23882928277010c2388321065e0bdc22a8043023a013400a800b002204ec5858b4f165e0aec3d2886902ca190c39385e30ad2392c1408b4306020fec34e413b80b6027c025804d001612fc27384e500c63dac226898112e625d41e486f4826b016c0c18af905122bcc57883c91009) (ReplayFast.packedGroup 6 0x198c0f083931955089e1ea8508832f01c401e812d0c02291c6218663032d088e1118df5044b05f40c542238412088c04291fc8447087c2848479078e3e347c5815b004e435c110c071007a082c30a421f841247f210ec4d914a5086e8ba9176843321b4898421395de009450c420989b203745c64203807200f4024896a83fb03ec68441f98cee28ba0fbc07f09f20cf47e8869f19ae337c7c6840d009226e40108f8683bf040c70041d997ea03345fb41cf820635a206ec4df01b9069e50392411409068e3008663034623b426c8b1a83472c748ef8b4c834313745154191804e0fbc32590a9034e06420c4c1e30cf5037606e86d501ba062400f80230d2225420c4c0dd10da06840c48193807200f40af418981ba21b403a8601034213e419e869f09b206245a59069163506260c4906914f6064c4f141a18d2203720c5c4d91645062619e84f90d3e198c10587c517e203ec26c8e090bd2365208fc20b0f89037606e8027023e13e47e8816a823f037400f8023004e0474541895d023e3b3c1db8924830700e44b9416b89b2368a06ec18900fe0cf427c869f02d644e42a080dd01f603cc099818b01f2068c0c18075007204ac3028257017a357a0c1c18313b9062e03a81cb031606820e5cdd503c607620decd7103c607320c5c07f1f1a02f40c58604834737544fc81e300ea19ea0d0cda103c6072a0c5c0390315062626c833d09f21a7c0b581a1037a150406e80f30dd6068c0e781891abd068e0d086eb0cf604740ec81cb034624920ecc947166106f626c81bc839f020c6ed80bd0c9e18140d48e2a839b251c58a41cb928e2c7a0d1c40d03461aec34a86fb0a5a0fdc7e78fd70aa611641d683b1088a252434d41a38c9e181c1b48e2b007a068c7f78b2c837b0cf427c869f1526376c6ee8d73036b09cc74241a78c9e1ae20d0c11d0b59065e0f08f82831b13746ef418b807a01244b94189a0de36820c1d06f13e906068378b2c82fb008c0e9417b804e2ea20bccdb11e5a36b20bacd731bba17a45974171885e106c1fe416b89b205aa0b6c42d202905ae0b58dcd10da2d0c0b680fb1bfa17a46c4416d898a13046d6816d1bf105be26e8dce82db078c25e416b867a13e434f85450d3203f406e8133202a0e5c6e98ddb233a35ca0b3c0e90d0500b6016801882cb150406e41638d4a1bba0b0c541067603ca0acc54101e5055e014801882a700ec2e8414f89aa2de20a5c2750d11050e3519256827b47f45b540ab857602aa09dc4331bf504d60f3867a825700e463f412783c219ea02fc69106fa017a091c5930a76048a092c257081a3922091cff9087e4852032c0651e95048620685f68017002c335411f8016133a08dc00b16bd04660058fa8822b002c322410f80162552085c00b1f09041600581248207002c74440fd8016189207dc00b0c4103e6005905881eb002c78240f380163a1a072c00b1db5037e0058ebc81bb002c79340db8016237a06bc00b0c51033e0058706819b002c77440c58016199200cc00b0031030e0d481b103ed03060138e1d034e3c5a05fc4d91969028e0f1820b01461f1205cc68d0dc213fa05bc3a7004e0dec20385e51da21704059c24f0c39028e7278f10813f10dc07484e28133002c261833f1d12164c2a0831f0866478c2c285e70b561b3c13e409580163322049c1ab1935023e26f8ca8811b00f4811408b8752423a044c4070019018e0058f4c80c310340138257221a3222026c2570099017e00583390a76164c774824116e60a74829405b83c6251a027c02b039208040498f811b2202fc387404d803e06e413881f68097150c81a40498016175a021c0790036265200ad12700bd004621a80e907fd002e021801500c2002c008816b02190046024804b094245e4008404b8096018425d800b0092428c2c2810f01c9012e024804f1d5e045a008c043009a0054008817d09263b1a005c061009212ec047818900b6023c027821700920a7c046806106e6012c02184bb002a12c400881830206128c236800b06560cbc186827b04be04fc0ac8063097e14e47f584150ace1df405c80d680c7004400a80490206010c005830d027e0a7c0c1832b04be016c027808f042e01841b981fd0526128c236809505a2037416e821e8017016c027808f042e01841b9804903fa0a4c0218103094611b414f804b097600542588011030609fc2c0800b027e018c0458e170ace0264113808902920b441b282dd0422087a04ac04f1581022e0318011002a01240818043001604fc03084bb011e0a7c13f858100b6013c10b8373011a07f414984b700960134258818320e2419c4ec856705a20b0c09a84bf0a260252031c0490206010c03084bb011e0a7c13f858100b6128c236808a8017018425d808f00920a7c13f858100b6010c08184a308da01340318eb30b9a0b1c172800b0117164c20b400b80c212ec047858100b6013c10b8373011a01240fe82930086040c251846d053e012c25881830ace3cd404c800b05ba022406f821f029208441b2408983fa016c047804f042e01841b981350c96114c0448b2e801702340fe805b00c20dcc025800b0962004425b8ef3014214541e0808b02cd026602d804f011e085c0308373011a01240fe8293020612dc025804d0962060c2728057097e14541688af9012b2d3c5a585571691)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c0818b1702da2cec59e8b21081a3e4c1a786708063019c04180490062023c05f41579afa04b462940bf809202fa069c33b02ad02fe037803d0c02198c06940918e1a314a018c06f007a18040488031098a02fc09ad12b080e0d6c1d08e3281af047c6e940bf8cc6047c6e0409180de00f430286a50c6232fc6e98e231b45021615c8e5a81070124037803d0bfa390c3008671010602140b180fc810b13d4260833b02061a7c042808f80de035a042c06f007a17f472180050d16180433880851c7641a46f940859ac219e46c040838c62117c037803d0c0a1a941059257050e40ba033c049011e019c041808516562d0404880bd8d2225da048c13514490216041806700922dec3488923010a48e41d580911d81020e0338083017a2ae4024869106fa02fc01c8f0912e902fe04785fd1c8602fc0b18a22817f17f47218165017e063626c8b3882cb058c59b41118d2200e42bc8c7b1e7e25fa05ec0670106012404780bd007a17f472186010c9a136408881631539044634881631bd2044450040bd80ce012401e84d91526370c05f8dd280cf019c041810f2479019e0418049011e019c05e810f034102f601e85fd0c0a390c352816502c602f20b2ca8d197e2a4a033c0830092019c0b2816d02df0df4784416d821e02720b2c067010613d40b290c681bb101c287406781060124047803d0bfa390c06e806702c73cc437b406780ce19c407e410f8a82025207ec4cb09ea0ce434f810309b235fc6f88f931bdd03760478631007a18143528cbf00ce19c426584f50672040c89584071e6a00340c68d731f26095c09589fa810701240418bbf011e08945428a83143e035e01e8914817f0eac71940bd89b22a7204ec4dd1679024e19d869e8107020c049803d157a00f4024808f142a00f404e83a908be40a45619009080e003455f8fdd1c51027601e8aba8127024c0428093013a012404786050d4a2af47668be6813b01245ec40938092023c04980bd013a39b205ec08f157617f472186010cc602fc05e80d3823e2f6a05fcbdf07ed02f67a1800c814713d408a409d8c0a058a049c45f011301248fc40838106012404786050d4a17f47218bcb179a28dc7ef8e2307522f4c5e7808918ad023e03b806f2411020e01e8ab88093137c024808f01064752047c54509f20454099816c8093012404182ca810b13645504083810a11e428480a301060f5c02484df16f5021604180850126187a042c08301ba012427c91e5011d020e0418085012640ca042c04921b2012406e8083017e14941dc8bbf0092037404180bf23b2009c36a84df00b6372a041c049010a142423c80a3010643c4113808481070124041808508f2142405184f9067a05f426e916d02062a8a048c1e701220442042c08301ba021456e8a17045e0114116408581ba020c0428a4d09be08b2042c03d045d020e26f80490106027405e802708f21424051808509a6289456a806b223a2d0a042c50908f2028c1e38085004e01c40e98a8f0356088a05ec4790a124834051c0eb20b9027604180dd004e027450b8ac703c201ac88e8ae4813b074c10e4093826603f2041c4df010614241ea80490106039c23c850920ba0d0411b816e810703740248093010608a40b6809c81072b8c0418ade813b009c0e98a50812703bc0748093188d020e23a85451fc9012626f80a30106087c29283b908f2142419e804907ae02746718cd9000e3052024c0a30106087c29283b90a22028c10f80bd010614941dc8509078e11e403f8f8d01a6001c564804900e2304c11140d38146020c7c6820315da01c40fb40bd8106087c0518525077202f436a8ce2817b028c041821f067a03d403f84f901a6137426c8af903fa3c7426186d5017a33ba069c01b0042033c4de40a389be020c10f85250772142405183d702d60cf42928479013a14241eb91b7000e0fca04ec0d7013a043a051c083043e14941dc80a301a61b545dd40d38a4a0ee48ec807f09f20cf47c680490d3e009c06981b9032201c478e84d90cf602f40f18e0481a715e401383ef1bc2262c00385dd0d7a1ae2051c083043e0cf407a852507720e848ec86d501a62c7c4f380a31b41034e36a84f9067a009c34f80d30372009c0de81cb081a1bb2069c97300b627d2041c4df0106086404182090a12034c1ea8a5e81a7020c867808301a6082411e8b850d2207e211ec20b0a4a0edc03386631fde089c67540d38106341c10b80830412142423c823d078e0904035808507de086c132907308322ac401e820b1e3a08842fd89130d76056c73583a507ea3e2c05d841d0356034c85e89ba847b01ac1e3808515da335c0128f8d0447082c01e8fc704f20882104c20923a6020e041822310da13e40b291388107137c11e82230a120f5c9018023044608f428483d708f2020c1218da303c201ac88e8c3f01ce05a47c54243847a14941d082230a120f5c0f08241074a446c768424189f20cf434f423d8412088c27c91e51d4d08de29284f9067a413c081422389be088a117c02303c201ac0e986010cc63e0c57242238412088c116850907aa088c104822d045e008c51b422f8a4a0edc11782270dd6251c510422f8a4a0edc2848085067a0f54375822f046e01ac0e98ad1223a2cba11bc0e7005908be03581d30cf625ca116cea10453293c56f802300ce) (ReplayFast.packedGroup 6 0x31451c404d80722452018c05b006204f402680eb157a016c0268f8d156e3a8486a405b810600c409e805b003e009c0438085011a3a8426f84dd131e136406b408d804e1462042cba91d421b4202dc049006204f402680eb00b6021426e808d1d42137c07b408da3f2023429940d381d636a426f8164810b00f407581332356408c331811f09ba361c7418d8a80b701c40248031027a013402d8f8d007a039c09986010cc6137408f80d3025a31047418c4480b701c47c6803d0266005c3008663023e021475084dd1e8a3a0c02d40859aca137427a81ce8107020c75080850046137c51b4085809200c409e8083010a034e26f80fc810b3a8426f817d14e9020e01e8049006204f402680eb01060214069802700462a1a069c0eb0106074c54d808d150d021609e80eb235645a46b1817b00e618143528ecd1b11020e0738f8d010646c47c68196810705f4539404d806204f40268083010a036c03e801f004e25c406981a0810b020c0c5804c8107137c026801f00460214018813d0106137426c80d701eb3a844fb40d786720e0c34881891fd603d45ea80d7052e312c330912f1bb5020e026801f0046009c018813d09b227ac02fca890106368a026c4df031a04ac04284dd21a6013403c81110d2218043269105021e440c0f18f1102bd01363488049167a25d463d805f15a6013459d412b89be06340428031009203f409e40f7841601c401e81d30c02251c7e384d90ca6078c07b85b30256055a07ec20b00e200f409681d30c02194c33184dd023e03f40ea8e3d01ee04ac26c81570d220df40d4810f18f6492a0d4ca0d1ea6258a0abc33902ae150404a8dd282af313c54b80f513f503f601e86010ce2131419c819101fa37ac63d81568323371c0c88dc0831b063486b41a5894e069478d41a3835e06a430983e28343137c58f418d89be01248fc818d128e078c26e81a0825701c409541a1a3462f1c5dd8bc101471504051419189ea040a0c6c085011b082c038803d011a251c7e38653018203de0c3824703650216018813d010a03dc06d859100461a4426f8a7481ef007c011802713b629cc03e80d301ed062e01182b6831325843488a9282eb136426f8da2810b137c042405b80b640da042c08500de05d458d8b15163208340f183e50cb6191c788869112dd05d60378085037a01cc34884d91b1e06244f14115822a18da094cfbd1c420d42042c4df010900b619c802c822b130427a8541022a1a646b74085898213d49008541022a46da041c07d01a501be02491f48063137c03780310106009c0ba4083a1ae021403b803d0c0a13646b98ea10d32359c7ac8d8e80df0124041803109be03a42c6818d00de009c5e58ea1177901be03786010cc6136434c8128830347844f54175a33e05b6750851882cb3e346df81ab1af5023e26e897e8107137c01880490106023c869801f007215140b38699157601dc55b85d1157d023e041808f12ca020c01880271572059c85e84330ce9023e04180310092023c4b9897500ee25d42a281670d3235244b889790af21742047c0830d222ae2041c4df0062020c0478027003e447c0b3898e8253047c6f4408f89be00c40248129011e05940b3c54506fa0db20b2c03109ba00f403785fb0cbe1a640b284d9023e36d20b2c06f007a15142e886991e1a0264801408f811e00c2094c6310a8a1374762843317c102462a28d4916b90216037803d0109020e26f8083012200c42a28ea11a921a6410083c7004e2d642cd8bc08123020c0118027006201240b38bbb146e2f2c5ad820b1fd62f3c5e883cd0b29023e037803d0bf6197c34c84d901ad020e02480310106467c10083c700de00f410582211f8e04a4730408380de00f42a285fb0cbe18c46a4869904020f1c08f8090806300c400f8083011e25dc34890f0811f020c018801f009205944ba81b7004e007c047897082cb137c01880830092009c0b280bf0d222ca20b2cb2123c22c7a0b1c4df1b3d020e26f80310106007c76084d90d22373206ec0270a65020e26f8082811f006c04740bf9d9e037479a408f9eba037463e40838062023c2a0801f004e01240b184d9017e020c27a84c1012a04546d14163803e008c013801b023a02f40b186310d22017c4d9408f8062007c011801b0092463422f816509b205d40478f5d0d22020c1de896082cb009c0b291e1003e009c4f785e91ce505960ba8da71e5a357a0b1c1631eba1a441de895e82c72a347f589f0817f117c00f80270036082c08f81e30cc608e471283c721c60e8405f82011eba27aa05fcda31d9e27da05ec4d91b55023e10581e304720f1c79f8ddd0402283a041ca0b0d22374a018c4df0061019e6bf90691bdd00c6033803100922cac0418b4104a6078c33d80bc81070cec07985410c91019e024803100ce023c041409d8c0e3d62047c03d2046198c08f89228107016c6f14067809200c427a803d04a613045bd833b0206082c14386368063019c01880490106023c0b7818b013a00e478484d9070225ea04ece3309b20e9c5a4408f965a078c0c081cc81072ca459b807503c619ec4ba90bd01061804331913f162d020e2c6843f0139019e0248031098213d403390d306761a7c081816f010600e47848375070225c44b7897f0aaa25f2041c4c109ea040c03c81a280cf130427a8b290676)) (q (ReplayFast.packedGroup 6 0x2262a18088813b2c4c5918b2505d62b3a04ac34b0ba102468e2808d8696172a044d05b027612440b8408389aa349a02fc611093e1b12026c06f009a020c09e82b900be2bac66a8cf5181d017e15c807900be15e485e820108660f1c0448c2f159630b42318fe3028602d42b98f88811300ec5888b0f0e023c0a02fc2b900f217ec315805f185e2b2c2318cf30261017e834805f031e023409d8b0c80bf355c02f8b0a81070134041807906ba2bac66a8c0f127224dc15d803b1f8e18046788689041e081c331867104da09d40eb824b05ae138433e4083809a020c0758089217a3b142bc8543011902262198089011a00ec866408d8112021426a8d5c811313546164085857601e4678868904ea2c3a041c04d01d601e404190bd1d8a15e429f8d5713a602ac6a94083886630a46ab8b0b1aaa00ec0a5404d809a01be75f80e9086a3ca4248814c809b013409e806795fe307468f805f857e33d2026c0eb1766012c5db404995fe00ec60e4031885a3ca2016c33f00c5002626f8081005a002409e80eb00be00c45e681ab0a6500c60168f8d0a31002602f8049005a00c4004804d01d201bc75080850046007c0338083146d021603b80a3010a00e402089a7189a104479a40858c020a1c331820d237a0272037c08d01d201dc051806f0d32021402091a70696022404c8c6681130d2c26e8c68810b1a6430088ed050e198c10691bd1c0e0264702406f80de01047df406f8c020a1c331820d237a376c7b38dd2809b00b4024805f001201347508b7a809b002406e8b7b002e028c0d58daf00c6013401c81790cde27a2026c0770c02198c47680a323be0212004c04d1d42002400f80bf131d00267508133001204d401c906f014602fc4fc8f6713e901367c6804d003e13640c0817480bf137c037805e81070e0c894405f975200b402f8083236e0d2c34c8bb0810735bc08a907480bf137c02f40819d42467a02fc02d00be01be7508baa80bf3e345d440498092022402f802d009201bc069813c80df137c08e8049012a137402f806f005a04cc00b8083013e48bc07690bd01020ae403a8b750121027e6e2919d0321025626f8049012a3a845e5409580be00b402480830c62026467c40899d42014a041c1651b51020600f899080bf137c024805f1d4218c202fc049005a3e3405e405b89be467a028ce6720f900b626f802d1ebe467a021c4dd16cd00b602184df00b600c4016805109b2036c51f402d810200b402f40679d42263a02fc4d901e9014e26f915a808700c4021805f004e007c029405f89be016c0218023004e017a029c4df01290146035812680872abc28c84df00ce022403c803100b602040568083233e0cec00c9013007206e433d86050bf2010c7a581dd09b2475c3078457074610241a1805300a205fc4998ee080bf136402f406789be0224041809f0062019c05380c280cf019c03c80c1014f136426e824f147e046c0a4848317a9027e01880d71465020e03681a30c0219340d240679776046c51a405b80ce008c013803100b63a84041405b8062016c033809f003e008c01384df067e025407c8a34813f007c011809f06723a8426f89f301f22a3a04fc023004e006c543810502c5019e26f8066813b376c34b8dd280cf019c04e8167233d027626f8049027a016c91c809d09b2027c01c8a06813f362405180770c02198c4768085810a029c6e6409d8d222f32033c4df00cd02166c491bd1bf1019e04f8f5f013e021409e806700ee016c04e89e90072358c143820d1b59027602d813d0676027401c80b309ea1304081923c816701dc30086050cc63d646fc91df1b0d02764f0809d01461374053409d940a02740d3409f810a04f40338077236e13644fb803901e5021601882b302ea00c403380850566027a053c33b09ea130403181de813f04f403b805b00622dec19f854501f2028c26e86990dd644fc33186070c02172c0208c491bae027c6ea408580ce012401880850402046c1e380a70d323dbc2038b6d0252295c53c40a784020f1c018811b00b6362453b820d0752078479c40858062019c053833f0a8a03e46b98a75041a0ea40f080850c163ed2053c05b16f5019e024805b0c6213646f28545206a33e202dc13d0062019c02d80a709be3a8400f8023017e03144ae40a789be04f402d845f00ce007c01180270036000c8fd8031012a0ae48f08a8300f603642d88147025e029c31581ad21bd025600d862f020a279a02dc0670046009c024805b0061019e8fd813d0166019c03b80950146137c05f80f3007205bc4fc4095827a019c03b80b323f614f483784df017e03cc01c816f012a27d2079c2b90c020a1c33892548167137c03391fb009a04f2051d06904ae030a026d06f0572117c05980a302d6478465d8fcd0099028e09284d909ba2fc46ed8e0501463822059d06f016605d419d8cbb00c6181c8ef8db4816714f483784d909ba02cc19d91e1197603cc505803920d502ce07b8dd31bba030c2e780b2809b01dc6d2804d13d903de03b912b0c0a101c352800d1c46471a033c4df23f6012409e906f01ee1364318833b1bd22804031803900cd03de024813d23f641bc562803109b218c41c0811b153a0cec26c8de918aa018c8488def036a37c206bc11b175502160f086ef1c4e3e0a041c4df1776031451b405b977a) (ReplayFast.packedGroup 6 0x10e03e8ff880630cec63c402783c2075a010c0011739006e0d881af1cf900060378000801f009c0128a58800301d400d8001001d006e26e923f00033c3c02180711e1e07c4000804f0042037c00d8cf904e2010426c86891c19008601884d9198236e45628027004234240268a0e809f07c467c8ea10d321514020807909b200046dc804f1c0e006c0128119155101c626e8f0e809700945b8401f838217ca008c4f723c900060f88000801f37fc6cb4001800201d467c40018022003c0008ea113190006007801f086600042a28011003612b4038837308d6176c24e808d017e106c254855d0ab240942dc400f870e000400f800f1d42004482185190005003e69b84330a8a0a0c0258373014e11ac2ed849d017e106c25485590b7239fc17382e5001d020e4c5801d1465007e750801e80ef28fc00e899680e30c7c008801b06fe005418f80e1066a08fc08b86d680bf454c5bf401f8022007c02f8071009a4532038cba900bf007c008805f009a023202fc0010022006c072805f063e2d9c5568b550bd22d4202fc0110036039486d805f17ee13645d2405f829e17a45d083cd0a9d008e663802314c9007e00890431e7e2f1a000c0750001000e8218b96800301dc21a90bd00ee017c0008011003601dc6a680c501a6035c37e9043164e01c456e400180ee000c02f804d0006004403b801f01321bf40418001192a189c6b58f971fc500060008cb88107004403b8003003e026437e80c30042000426e89b4803f000c008801b00ee35340488083003e1bf4042802100e2321a042cd4d136201c68ca8e2500e1007e82180891391000e042801e8003082c0018001057239f413486b102b63e5c37f408d8c0602b451a408580ee10d485e401f80ee017c008801b00ee02ac067813d010a007c0468027004226e200fc08f0bd2339c00f89ee811f009c01085e91385023666b801f13b50216792808c80ef02140268077011e00444b380211d422b3a042c077011e00440428ac9004e027c567408f9d42027402680770022023c06840d7962600844b7408f8cea008404740d38caa287c00e897081a325b40108b00813b021404e809f86fe10b41b8409d8022006c03b80d101ca04f404e809f15d9027603b8011004e2c9c231809c81a3084c0138526810b01dc0428010818b03144b5802712e1031600f802115dd02164b2801f156101de042804d00ee00440628ea109ba311401089ae818b2d5403bc085009a01da061c4dd1ad200844f2407780ee3a8400880bba0862ea2048c9c70042343a03bc085009a01dc00880310176137404840bb80423a8a04cc4dd013227bc0128962813300740108a8a80ef3a8403b4095933600745214077810a01dc02680838022410c6944077810a0134042801100ee020c048d04313dd020e0088021178d01de008800304ea020c03b80112086272203bc0110042024403b8b6e812300440108089803a2992042c08524622d9a042c089172202245dc838700220224042801b01ca04f40ae846303e6162413382c912190226008803101122e4c00d80030436039409e815d057a118c04185ff04ea0f34684408d9efa331a044c0270a8e009c00d80030112039409e815d057a118c04185ff04ea0f346dc4089804e008c2f84085804628ca041c15d057a118c7c4407d878e0dd47e4401180ea0042033c03d033100460088067245101d6682808880bf017c75f406789ba0042027cdb9012a381a024d00f0699004600880491d42013c6874049809200440378c1c809303bc008804915fe019c64280eb1a32421c22a8e92809343e4008c049009a004418f8ea10af2013c11d8d2500ea321c69b8082809f0124026831f0af21a642a280790c0a17ec04a86a51cd6309c5848d4b013208441f483cd22823b3464680bb03b60e8453580d100fa00bc0524011809e00440378ea1183d00460248011009a0232008c04f002241546178acb05763dc461440118092013c04286050d2a02448848ebf06ea0f1c17e845522ce0042048cc2f159630b415d86891ee214d2046c06f0af102161c3806d00e6286c56586fd0b1d01c675f83c71e05013e024804d0abe01e430084c700e2013c1818085232a2b6a042c0790bfa18b430286a5070e02144a0818f23063dc2042c54b071e323a03bc02f01c90136080804c80e30124075804d0096013e0778579009e09d407785790d122e9a027cd5d010a3552026c33b0056013c00c4049809a0c7c03b8c1d009a1a64750854500f202340268ea1063e1a6403b8091027a151404c8049160201c4692404980f20d2c02485d08133352c0c78b0881233eac20380491a1e418c68b4077809a1a64750831f00f201dc60f8c27074e0d2c3408f3f185901de03c804d0d323a842a28077011b33346638aeb0696054a03bc04d0d323a842a28091027a023404c8f3f00ed023615c80790d323a8418f8545011a01dc21990bd0af217ec834865f1aa63eec5864091809a1a6469b8f3f1a9e2c3c0388d5480ef01dc6938d4f01222c3a046c27501863c5c124803b1c3219cc0468b00818713540df40a38a76028a060c341210502fe21986a8817b0ccc11a40b580020d8a059d043156d02b6013917481570aac31740a782663a0a004c1850011028e263909e80e301c48f8407580ea0a1a04fcafd15f62be415e84630901))) (q (q (ReplayFast.packedGroup 6 0x4c029403f81020ce447e833b067a00c45598217007e022a018c0130052036470f80cb0636085405e8ec9006100fe03b8041100e023401f808f842234c2046c6c11a7901de04680771a5502361e783cb1a79022e10b833b067a0f7455983391a4208ec06d880680b30cfc19c84b9067612bc2b28058810b20a43e981870fdd020e00b80130196125c08640818676016a00ac01509d6449203fc30f0f620b1a03ec2ed010501ee0098315062e032203bc3cd1a61010619f833b067a0f743348806807700ec0208ab280730a5476f8113064a06ea00fc039003d006e00d91fa80e7101c006891c80e311dc042406b854a0aa40ce40698a8a106c201406790861dcc07887b480b3110448e822b11550076004801c809f00dc5aa404d809e0132029c49f0191013e1188215065607ec026c3bf1c5d00c619a8233011d00be039803b0159008e5d084d71731007600591d080230ac4011400ba3f603e4017801100160072017d139005e007401884d1002204e41a080e10b260e1406a402fa27200c4008804f0656007409c802f067a1344066805109f2028c0ca8175009a01fc1dc839100b20292026c07f077202a41ec88e902a900ce017804509a207ac8a780e88017030c0054011803a0044019403980d20c4c2de401f80560114268801e806747ec00e805b067a00c42a484dd09b22fbc0ec8a3f009a01ac0f284f901ea01dc0468fa2803b47e40338031003a0b14822824f00b60cec000806323f600e426c803317f100e604381851792035c5df4033818a2f9a00ec05b067600c403380630d2200041ae807909b203d45f3801d00722ecc0298be3147d00760198071015600744ce4067a3f22fcc040806723f6016c348802f0a320464821819309ba13645fb83a70062010c05c865115822d8c028820b04e2488a033cbf300b60d7404080390d22136451f80f5075601b47a58bc280a7006c6dd405189a201440cd404f805e3b7426881eb01a2067c0e1825c803f07b48a7801e808b071412d403d80da2d4a01cc98d0d22039a018c03d0072004609c805b09ba13640088bb317ee0134560803100ee493c5fc4039898e011404f804f09b2137401e805b01862f9c5fa8bf717de0134003840d01f6410c4cb8b6317f200e47fc924f05360f5c0058a14808b131c04f84d900b62f0c0198044809f00f4029804f0da20e54005405389b2137c06e804f018213649008a7b1b1e039414d803913c5013e26f84d901ba13646b38033098e137c26c8d671ae601161be85f4807b13645ee808100a613640278079013e01ec01e869123f6064c5e19043098e00bc3008653232a2de40678b6304e219741278067158100f601784c7007a072455a89c52132407413182a7013100f636884c709be1364017803d008a411484c81f509ea093c53481c701c6098c75b82ed07423a7c0458caa80f7027c26c805b0d2201ec5fc801b132602cc821845d014e01f45e2407b8d2202ec03c84d91ace36246ca83bb1b31014e26c804f005e020403d80df00a6041404e80951b5502766b08f8d1af501ee04084d9009e00bc03d805b012a2f0a022c4df00f201145e98bcf179a2eec1d3840d20863c8203dc07900f6137c26c802f01a603dc822909903ea0a8c13182ed010602a405d83a1236e041404e80391e96359a07bc4d9005e1b4408283951acd034e26f84d901b902560618104811746548768e2521c6264a041c07b2285013e8fc80ff00f2016c000869109ba136402780311d42020c4cd8bc717f6022c5f54083812a00045518a8912c62aac01c8b60809f1a44000807901063a844c680d3003629145fe804f1791020e348800100f2020c75080fd17722ed45d480f7175d04062a08f9c81ff13645ee809f00f2016c3488ea1131a03fc0808bc117ca391c5a9410183ca1a4426f84d9128e001401c8996800b07941d58079000a17ec5bb86df0cbe141c1e98fee81ff263451d8951146a28f401c8a411f21034e26f80ff0036034c6d940ff80362a9207eca77150229f41dd8a7281a300bc06840f989b2016c7508bc281ef117447f40f58072404a022c045007203fa079c09f155d020626f8080803f133419b81ed003d03b618780e9866e07ac00f409f89be136404f40e7946e00945dd40e5956a27140ff80e18392014455a401d803a291206fc00100a503760008d7281b70f2c1e68da2818b117415d824b1c9219c471280c50692006a06bc45d00f20aec1258f630ce219b4712865f0df2031492b85050b4e0f7c10281e881a7009403c80d3003701e415d801b057601e434481ad1f8d034e1d480251ba21a447a580391411022e2068039011503460f5819a8133399c277403d807a0262062c45d1c5902660228182809701b4025402381ce0262007c00f0045030e00081aa817f47cc667409389f2024a056ce31228102ae22e838d1eb901f615d807c814f082c282409f80022f4201fc073079600fc302836b1fa502764f08f8d13b502660b4813e812307443f7407580d601d2047c0d900524492013c06b004d023615d8bf8811305147598140806b00d47b8405f84ca106402f8912810b15147a8840311ca106a03ec6230cc101c630286bb0d4a0df479485bb083a0f1c038407583c23d8a038c3f50716101c1d0835480df3904787404f881a2d4a021c043212100860008aaf0041) (ReplayFast.packedGroup 5 0x5845cc402b882a003200bc10f00dd00561a088fd002e2d547878b7f00020d0400a8a3103ce02dc0184015874e0d0447e834b002a262401b83a7068223f48b840158236005401d8064800b0d0478780050d22000a00bc3a7008601ba002c00b00020e9c0028ab3002e2e82002c33b074e002c5ce8f8d0682042c518806d000a00ac4c48043009e3d2a00bc02f079a2d548608048800b002c5cb8b9d0062002c0368ba1004a135c5cc869113122d4c203853b074e13ec76e82ef00a2070c19b8017087e2d5401b802f000900c65cb802500da2e745d1891d024200f45cc402989ae351200cc4d714d9005e2c985850632478a00ac029003200a40438047095e0ce419f8015030a002c00b81c500d64084022901f00ba025c04d8419123a0a9c3c8876f110e1f4c459848b08a200e200bc01500160cfc19d833d007e0134220822b002e2acc1ee833b067a01dc44c4017867600fc19f80150016013411584410066005c25c8013096a0cf4020831d06360c3c0188491010622ea020c0411c3d013602688f9009a0364019807b09720c7467e8030809b085c00a800b009a2acc19d833d07ba0cec19e8077100d013600a800b156608445d04033895e0054005833f067200cc0f580e900ce01f47e18419123a202c048885a807f12bc00a803f0392034201fc177002e013401f8059002a002c19f807f156612bc00b833906760cf401480530b6e041c0cd805701361054045807710e2220c1a1889480a70cf4559832b01de0cec524830d00ee014c40387ad114e215c04784db1ed100fe02c832f096a0054005833f002e0ce425c8013067a125c086810909221274186805500ae105401f85bf0106426443c8861115a0efc31a83431115016600a800b00fe2acc00b833b067a0164086831507ba0cec19e808480b3125c00a800b067e2acc00b84b90676004c25a833d0932123c040808300b2021603b88070e8e02bc3d640838b7e051449f4081913a1ee4058874e80ff03640b9807b010501f600a84af005207ac074807d033d019e00a84af005207ac80d80e880b312bc00a8fc301d9014e19d833d1a2634441e58d190422201a026c3190932043201fc33f002e12e419d8013011204342c38901022e08ac033401581020cfc00b833909720cec009833d005200fc1ee80d900823e9c063804d017a085424e807b1532125c0868587082a005402c404d86760cf401f83dd0082031c19c833f009a3e9c06c8081017e005c009802900a602840a8825f092210540a2807f1e2a01cc119808480a70cec19e803f07ba0ce4020804d018e3e9c00b801303de0c3c248814480830cec19e83dd01b2)) (q (ReplayFast.packedGroup 4 0x410a000c0230676004c0008b9b0d22000c00a800f000a018c0068ba324a62daa007c013172d0016002800e802b008401140018002004c0118b97002a024c48d4015804621b410b8ab309f2005400080230676004c5d084d504222e94066805e802b008c27c833b174213540808ba4802744cc7508b988003027c000401180c22fd2007c015173d00160028b9e80030004011400d803a004400684f509820cf4081913d001d004600e90af001f0074017400d805e005c5cd800f0062004c008800d080e006405a8027003e23f40124027805e00440068407003202d400b8003004b01e41b04019802200b45ce4011802e00bc0098019002200a200ccba300f2048447e91812085004e017801709ea115423b807300262e8c0148d41074202d400c80792019006647e81f50b49004e00b84770055003e0078030802303ac034400f802e0044009800f13fe00bc5f48b9d024200ac5d14013804a2e5a008c019005d003e01780191736005c017803300222e8c88c8b9b00da003c09084d70d323512008c017001e009c01b800d080e173c036802f002e348c35b8c1f0072056430e8013049e2704045801100e900e600b8137005d00de00b80eb00e1009e006840707523f3c025868f08aa197c2de82b1004d00ce889802e8063005c5cb402f80de) (ReplayFast.packedGroup 2 0xf5b0002016c000800b23a20004001800500121a4482184d900362fe2002c4d901e62f7400591d1000e001426e84d916c638fc5fb4005800e137426c8b63132e2fdc09181b90021000e0b6800180262e5c0008ba700460aec0018ba109aa2e943488989006a482c55940038d22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28048 : (runProg 6 (evenMask 217) (s28048,get4 s28048 0) p28048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s28048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1146 u85 85),(R Z6859 u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2133,(R Z7296 u89 89),Z2133,Z2133⟩,⟨Z3325,Z7830,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z231 65),Z4586,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6991 u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2351 48),Z7409,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3616⟩,⟨⟨Z542,Z5176,Z542,Z542⟩,⟨(R u32 Z1577 32),(R Z7097 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2750,Z7550,Z2750,Z2750⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6747,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1854 116),(R (R (R Z7204 u10 10) u74 74) u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3046 u115 115),(R Z7709 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z6892,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2203,(R Z7323 u83 83),Z2203,Z2203⟩,Z3428⟩,⟨⟨Z294,Z4638,Z294,Z294⟩,⟨(R u96 Z1446 96),(R Z7018 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7442 u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3666⟩,⟨⟨Z622,Z5723,Z622,Z622⟩,⟨Z1624,Z7129,Z1624,Z1624⟩,⟨Z2796,(R Z7589 u83 83),Z2796,Z2796⟩,Z3882⟩,⟨⟨Z941,(R Z6766 u83 83),Z941,Z941⟩,⟨Z1924,(R (R (R (R Z7223 u10 10) u74 74) u83 83) u119 119),Z1924,Z1924⟩,⟨Z3115,Z7736,Z3115,Z3115⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4490,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1245 96),(R (R Z6914 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u108 108),Z7357,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3464⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨Z1502,(R (R (R Z7049 u10 10) u74 74) u119 119),Z1502,Z1502⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7484 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3719⟩,⟨⟨Z666,(R Z6415 u83 83),Z666,Z666⟩,⟨Z1712,Z7153,Z1712,Z1712⟩,⟨(R u113 Z2930 113),(R Z7610 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4010⟩,⟨⟨Z1027,(R Z6802 u119 119),Z1027,Z1027⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7252 u10 10) u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩,Z4250⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4536,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1355 u89 89),Z6954,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2314,Z7381,Z2314,Z2314⟩,Z3522⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4924,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1535 32),Z7074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R u51 Z2600 51) u52 52),(R Z7521 u89 89),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,Z3811⟩,⟨⟨(R Z746 u47 47),(R Z6727 u119 119),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u51 Z1773 51),(R (R Z7183 u10 10) u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2993,(R Z7689 u89 89),Z2993,Z2993⟩,Z4078⟩,⟨⟨(R u21 Z1101 21),(R Z6832 u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2035 48),(R (R Z7270 u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3235 u47 47),Z7795,(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1159 21),Z6868,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2138,(R Z7303 u119 119),Z2138,Z2138⟩,⟨Z3333,(R Z7849 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z261,Z4598,Z261,Z261⟩,⟨(R u32 Z1418 32),(R Z6997 u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2362 48),(R Z7415 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3620⟩,⟨⟨(R Z560 u67 67),Z5250,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),(R Z7102 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7562 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3869⟩,⟨⟨Z897,(R (R (R Z6751 u10 10) u74 74) u83 83),Z897,Z897⟩,⟨Z1873,(R (R Z7208 u10 10) u74 74),Z1873,Z1873⟩,⟨Z3052,(R (R Z7714 u89 89) u119 119),Z3052,Z3052⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4444,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1216 32),(R Z6897 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2212 u47 47),(R (R Z7328 u83 83) u119 119),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3436⟩,⟨⟨Z298,Z4650,Z298,Z298⟩,⟨(R u96 Z1456 96),(R Z7032 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7454,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3675⟩,⟨⟨Z634,(R Z6119 u83 83),Z634,Z634⟩,⟨(R u32 Z1642 32),Z7137,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 Z2806 51),(R Z7596 u83 83),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3886⟩,⟨⟨(R u51 Z946 51),Z6772,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1931,(R (R (R Z7238 u10 10) u74 74) u89 89),Z1931,Z1931⟩,⟨(R (R Z3131 u53 53) u57 57),Z7741,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4218⟩⟩,⟨⟨⟨Z158,Z4502,Z158,Z158⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6933 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),Z7365,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3491⟩,⟨⟨(R Z347 u67 67),Z4714,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7054,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2553 113),(R Z7492 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3737⟩,⟨⟨(R Z692 u10 10),Z6581,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1730,(R Z7163 u119 119),Z1730,Z1730⟩,⟨Z2946,(R Z7617 u83 83),Z2946,Z2946⟩,Z4022⟩,⟨⟨(R u116 Z1031 116),(R Z6808 u83 83),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1989,(R (R Z7256 u10 10) u74 74),Z1989,Z1989⟩,⟨Z3181,Z7775,Z3181,Z3181⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4550,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R Z6963 u83 83),Z1360,Z1360⟩,⟨(R u111 Z2332 111),Z7390,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3553⟩,⟨⟨(R u65 Z447 65),Z4936,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1549 96),Z7081,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 Z2673 116),Z7531,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3826⟩,⟨⟨Z761,Z6733,Z761,Z761⟩,⟨(R u51 Z1785 51),(R (R Z7188 u10 10) u74 74),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2999,(R Z7695 u89 89),Z2999,Z2999⟩,Z4086⟩,⟨⟨Z1121,Z6841,Z1121,Z1121⟩,⟨(R u48 Z2047 48),(R (R Z7275 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u111 Z3253 111),(R Z7808 u119 119),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4402,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1164 21),Z6882,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2170,(R Z7309 u89 89),Z2170,Z2170⟩,Z3378⟩,⟨⟨Z270,Z4618,Z270,Z270⟩,⟨(R u32 Z1425 32),Z7004,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7421 u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3637⟩,⟨⟨Z590,Z5455,Z590,Z590⟩,⟨(R u96 Z1601 96),(R Z7106 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2780,(R (R Z7579 u83 83) u89 89),Z2780,Z2780⟩,Z3873⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6756 u10 10) u74 74),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1899,(R (R Z7213 u10 10) u74 74),Z1899,Z1899⟩,⟨(R Z3078 u52 52),(R Z7725 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),(R (R (R Z6904 u10 10) u74 74) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2228 111),(R Z7344 u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3449⟩,⟨⟨Z309,Z4662,Z309,Z309⟩,⟨Z1466,(R (R Z7039 u10 10) u74 74),Z1466,Z1466⟩,⟨(R u113 Z2510 113),Z7466,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3697⟩,⟨⟨(R Z644 u9 9),Z6159,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),Z7142,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2864,(R (R Z7601 u83 83) u119 119),Z2864,Z2864⟩,Z3982⟩,⟨⟨(R u51 Z956 51),(R Z6780 u83 83),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1943,(R (R (R Z7243 u10 10) u74 74) u89 89),Z1943,Z1943⟩,⟨Z3141,Z7752,Z3141,Z3141⟩,Z4228⟩⟩,⟨⟨⟨Z164,Z4514,Z164,Z164⟩,⟨Z1309,Z6939,Z1309,Z1309⟩,⟨(R u48 Z2261 48),Z7370,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3500⟩,⟨⟨Z353,Z4730,Z353,Z353⟩,⟨(R u32 Z1521 32),Z7059,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2557 113),(R Z7498 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩,⟨⟨Z705,(R (R Z6714 u10 10) u74 74),Z705,Z705⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7173 u10 10) u74 74),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2965,(R Z7626 u83 83),Z2965,Z2965⟩,Z4034⟩,⟨⟨(R u21 Z1044 21),(R Z6813 u83 83),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1999 u47 47),(R (R (R Z7261 u10 10) u74 74) u119 119),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3193,Z7781,Z3193,Z3193⟩,Z4282⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4560,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1374,(R Z6969 u83 83),Z1374,Z1374⟩,⟨(R u111 Z2336 111),(R Z7394 u119 119),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3560⟩,⟨⟨Z518,Z4992,Z518,Z518⟩,⟨(R u96 Z1559 96),Z7086,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7537,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3831⟩,⟨⟨(R u111 Z766 111),Z6738,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7193 u10 10) u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 Z3016 51),(R Z7700 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4098⟩,⟨⟨Z1138,Z6848,Z1138,Z1138⟩,⟨Z2084,(R (R Z7284 u10 10) u74 74),Z2084,Z2084⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7813 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4416,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6887,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7316 u119 119),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3395⟩,⟨⟨Z288,Z4628,Z288,Z288⟩,⟨(R u32 Z1432 32),Z7008,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7436 u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3654⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5592,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1605 96),(R Z7123 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2784,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2784,Z2784⟩,Z3878⟩,⟨⟨Z931,(R (R Z6761 u10 10) u74 74),Z931,Z931⟩,⟨Z1919,(R (R (R Z7218 u10 10) u74 74) u83 83),Z1919,Z1919⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7729 u89 89) u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1238 96),(R (R Z6909 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2232 111),(R (R Z7349 u89 89) u119 119),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3458⟩,⟨⟨Z320,Z4674,Z320,Z320⟩,⟨(R u21 Z1483 21),(R (R Z7044 u10 10) u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u113 Z2518 113),Z7473,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3704⟩,⟨⟨Z651,(R Z6351 u83 83),Z651,Z651⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7148 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R Z7605 u83 83),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z3994⟩,⟨⟨Z992,(R Z6795 u89 89),Z992,Z992⟩,⟨Z1957,(R (R (R Z7247 u10 10) u74 74) u89 89),Z1957,Z1957⟩,⟨Z3154,(R Z7764 u119 119),Z3154,Z3154⟩,Z4236⟩⟩,⟨⟨⟨Z186,Z4526,Z186,Z186⟩,⟨(R Z1333 u10 10),(R Z6946 u83 83),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2302,Z7375,Z2302,Z2302⟩,Z3515⟩,⟨⟨Z380,Z4743,Z380,Z380⟩,⟨(R u32 Z1531 32),Z7066,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7513 u89 89),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3764⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6720 u89 89),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1762,(R (R Z7178 u10 10) u74 74),Z1762,Z1762⟩,⟨Z2984,(R Z7630 u83 83),Z2984,Z2984⟩,Z4062⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6817 u83 83),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u111 Z2018 111),(R (R Z7265 u10 10) u74 74),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3211,Z7790,Z3211,Z3211⟩,Z4298⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4572,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1385,(R Z6987 u89 89),Z1385,Z1385⟩,⟨Z2341,(R Z7400 u89 89),Z2341,Z2341⟩,Z3578⟩,⟨⟨Z531,Z5001,Z531,Z531⟩,⟨(R u32 Z1573 32),(R Z7091 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2724 113),Z7543,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3848⟩,⟨⟨(R Z771 u80 80),Z6743,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1825,(R (R (R Z7198 u10 10) u74 74) u119 119),Z1825,Z1825⟩,⟨Z3032,(R Z7704 u89 89),Z3032,Z3032⟩,Z4110⟩,⟨⟨(R Z1142 u85 85),Z6853,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7289 u10 10) u74 74) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3319,(R Z7823 u119 119),Z3319,Z3319⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,Z6860,Z1148,Z1148⟩,⟨Z2134,Z7298,Z2134,Z2134⟩,⟨Z3326,Z7832,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z233 65),Z4592,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6992,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2359 48),Z7410,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3617⟩,⟨⟨Z544,Z5235,Z544,Z544⟩,⟨(R u32 Z1578 32),(R Z7098 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2754,Z7551,Z2754,Z2754⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6748 u10 10) u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1860 116),(R (R Z7205 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z3047 u115 115),(R Z7710 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z6893,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,(R Z7324 u83 83),Z2204,Z2204⟩,Z3432⟩,⟨⟨Z295,Z4642,Z295,Z295⟩,⟨(R u96 Z1450 96),Z7020,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u111 Z2453 111),Z7451,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3668⟩,⟨⟨Z628,Z5733,Z628,Z628⟩,⟨(R u32 Z1630 32),(R Z7133 u119 119),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2797,(R Z7590 u83 83),Z2797,Z2797⟩,Z3883⟩,⟨⟨Z942,(R Z6768 u89 89),Z942,Z942⟩,⟨Z1925,(R (R (R Z7224 u10 10) u74 74) u83 83),Z1925,Z1925⟩,⟨Z3121,(R Z7737 u119 119),Z3121,Z3121⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4492,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1247 96),(R (R Z6915 u10 10) u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2243 48),(R Z7358 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3465⟩,⟨⟨Z335,Z4688,Z335,Z335⟩,⟨Z1508,(R (R Z7050 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7485 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3725⟩,⟨⟨Z669,(R (R Z6433 u83 83) u119 119),Z669,Z669⟩,⟨Z1723,(R Z7154 u119 119),Z1723,Z1723⟩,⟨(R u113 Z2933 113),(R Z7611 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4014⟩,⟨⟨(R u116 Z1028 116),Z6804,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z7253 u10 10) u74 74) u119 119),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3163,(R Z7772 u119 119),Z3163,Z3163⟩,Z4258⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4538,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6955 u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2315,Z7382,Z2315,Z2315⟩,Z3524⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4927,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1546 96),Z7075,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 Z2668 116),Z7522,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3813⟩,⟨⟨(R Z747 u47 47),Z6729,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u51 Z1775 51),(R (R (R Z7184 u10 10) u74 74) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2994,(R Z7690 u89 89),Z2994,Z2994⟩,Z4080⟩,⟨⟨(R u21 Z1102 21),(R (R Z6835 u89 89) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),(R (R Z7271 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3236 u47 47),Z7798,(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1160 21),(R Z6874 u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2141,Z7305,Z2141,Z2141⟩,⟨Z3335,(R Z7850 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z262,Z4604,Z262,Z262⟩,⟨(R u32 Z1419 32),Z6999,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2363 48),(R Z7416 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3632⟩,⟨⟨(R Z562 u67 67),Z5256,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z7103 u83 83) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2774,(R Z7563 u119 119),Z2774,Z2774⟩,Z3870⟩,⟨⟨Z900,(R (R (R Z6753 u10 10) u74 74) u89 89),Z900,Z900⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7210 u10 10) u74 74),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z3074 u52 52),(R Z7716 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1218 32),Z6899,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2214 u47 47),(R Z7329 u83 83),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3445⟩,⟨⟨Z299,Z4652,Z299,Z299⟩,⟨(R u96 Z1457 96),Z7034,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2507 113),(R Z7457 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3677⟩,⟨⟨Z638,(R Z6127 u89 89),Z638,Z638⟩,⟨(R u96 Z1643 96),Z7138,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2807,(R Z7597 u83 83),Z2807,Z2807⟩,Z3974⟩,⟨⟨Z953,(R Z6775 u119 119),Z953,Z953⟩,⟨Z1934,(R (R (R Z7239 u10 10) u74 74) u89 89),Z1934,Z1934⟩,⟨Z3133,(R Z7744 u119 119),Z3133,Z3133⟩,Z4222⟩⟩,⟨⟨⟨Z159,Z4506,Z159,Z159⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6935 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),(R Z7366 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3493⟩,⟨⟨(R Z348 u67 67),Z4718,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7055 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2554 113),(R Z7493 u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3741⟩,⟨⟨(R Z694 u10 10),Z6705,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7167 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2958,(R (R Z7623 u83 83) u119 119),Z2958,Z2958⟩,Z4026⟩,⟨⟨(R u116 Z1034 116),(R Z6809 u83 83),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1990,(R (R Z7257 u10 10) u74 74),Z1990,Z1990⟩,⟨Z3182,Z7777,Z3182,Z3182⟩,Z4270⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4554,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1362,(R Z6966 u83 83),Z1362,Z1362⟩,⟨(R u111 Z2333 111),Z7391,(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3555⟩,⟨⟨(R u65 Z450 65),Z4971,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1556 96),(R Z7082 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 Z2674 116),Z7534,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3828⟩,⟨⟨(R u111 Z763 111),Z6734,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1787 u33 33),(R (R (R Z7189 u10 10) u74 74) u83 83),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z3005,(R Z7696 u89 89),Z3005,Z3005⟩,Z4090⟩,⟨⟨Z1133,(R Z6844 u119 119),Z1133,Z1133⟩,⟨(R u48 Z2048 48),(R (R Z7276 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u111 Z3256 111),Z7810,(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z6883,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7310,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3384⟩,⟨⟨Z276,Z4622,Z276,Z276⟩,⟨(R u32 Z1426 32),(R Z7005 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7422 u83 83),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3639⟩,⟨⟨(R Z591 u10 10),Z5514,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1602 96),(R Z7118 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2781,(R (R Z7580 u83 83) u89 89),Z2781,Z2781⟩,Z3874⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6757 u10 10) u74 74),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1901,(R (R Z7214 u10 10) u74 74),Z1901,Z1901⟩,⟨(R u116 Z3080 116),(R Z7726 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4466,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1232 96),(R (R (R Z6906 u10 10) u74 74) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2229,(R Z7345 u89 89),Z2229,Z2229⟩,Z3451⟩,⟨⟨Z310,Z4664,Z310,Z310⟩,⟨Z1472,(R (R (R Z7040 u10 10) u74 74) u83 83),Z1472,Z1472⟩,⟨(R u113 Z2515 113),Z7467,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3699⟩,⟨⟨Z645,(R (R (R Z6219 u10 10) u74 74) u119 119),Z645,Z645⟩,⟨(R u96 Z1649 96),Z7143,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2865 u52 52),(R Z7602 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3986⟩,⟨⟨(R Z957 u17 17),Z6785,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1945,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z1945,Z1945⟩,⟨Z3147,Z7753,Z3147,Z3147⟩,Z4230⟩⟩,⟨⟨⟨Z165,Z4518,Z165,Z165⟩,⟨Z1311,(R Z6942 u119 119),Z1311,Z1311⟩,⟨Z2266,Z7372,Z2266,Z2266⟩,Z3505⟩,⟨⟨Z354,Z4732,Z354,Z354⟩,⟨(R u32 Z1522 32),Z7060,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2558 113),(R Z7499 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z6715,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1749,(R (R Z7174 u10 10) u74 74),Z1749,Z1749⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7627 u83 83) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4046⟩,⟨⟨(R u21 Z1050 21),(R (R Z6814 u83 83) u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z2002 u47 47),(R (R Z7262 u10 10) u74 74),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7787 u119 119),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4562,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1375,(R Z6982 u89 89),Z1375,Z1375⟩,⟨(R u111 Z2337 111),Z7395,(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3561⟩,⟨⟨Z519,Z4994,Z519,Z519⟩,⟨(R u96 Z1560 96),Z7087,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7538,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3832⟩,⟨⟨Z767,Z6739,Z767,Z767⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7194 u10 10) u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 Z3017 51),(R (R Z7701 u89 89) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4100⟩,⟨⟨Z1139,Z6849,Z1139,Z1139⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7286 u10 10) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7815,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨Z35,Z4418,Z35,Z35⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6888 u83 83),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z7318,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3397⟩,⟨⟨Z289,Z4630,Z289,Z289⟩,⟨(R u96 Z1440 96),Z7009,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7437 u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3656⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5658,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1606 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2785,(R (R Z7585 u83 83) u89 89),Z2785,Z2785⟩,Z3879⟩,⟨⟨Z932,(R (R Z6762 u10 10) u74 74),Z932,Z932⟩,⟨Z1920,(R (R (R Z7219 u10 10) u74 74) u83 83),Z1920,Z1920⟩,⟨Z3105,(R Z7730 u89 89),Z3105,Z3105⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4478,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1241 96),(R (R Z6910 u10 10) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2233 111),(R Z7350 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3460⟩,⟨⟨Z323,Z4676,Z323,Z323⟩,⟨(R u21 Z1484 21),(R (R Z7045 u10 10) u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u113 Z2519 113),(R Z7479 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3706⟩,⟨⟨Z654,Z6361,Z654,Z654⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7149,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2921 113),(R Z7607 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3998⟩,⟨⟨Z1010,Z6796,Z1010,Z1010⟩,⟨Z1960,(R (R Z7248 u10 10) u74 74),Z1960,Z1960⟩,⟨Z3155,(R Z7765 u119 119),Z3155,Z3155⟩,Z4238⟩⟩,⟨⟨⟨Z187,Z4528,Z187,Z187⟩,⟨Z1348,(R Z6948 u89 89),Z1348,Z1348⟩,⟨Z2304,Z7376,Z2304,Z2304⟩,Z3517⟩,⟨⟨Z385,Z4904,Z385,Z385⟩,⟨(R u32 Z1532 32),(R Z7069 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7517 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3784⟩,⟨⟨Z724,Z6721,Z724,Z724⟩,⟨Z1763,(R (R Z7179 u10 10) u74 74),Z1763,Z1763⟩,⟨Z2985,(R Z7631 u83 83),Z2985,Z2985⟩,Z4066⟩,⟨⟨Z1095,(R Z6829 u89 89),Z1095,Z1095⟩,⟨(R u111 Z2021 111),(R (R Z7267 u10 10) u74 74),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3222,(R Z7791 u119 119),Z3222,Z3222⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4574,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1405,(R (R Z6988 u89 89) u119 119),Z1405,Z1405⟩,⟨(R Z2346 u110 110),Z7403,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3613⟩,⟨⟨Z532,Z5061,Z532,Z532⟩,⟨(R u32 Z1574 32),Z7093,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2734,Z7544,Z2734,Z2734⟩,Z3849⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6744 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u52 52),(R (R Z7199 u10 10) u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3035,(R Z7705 u89 89),Z3035,Z3035⟩,Z4116⟩,⟨⟨(R Z1143 u85 85),Z6854,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2110,(R (R Z7290 u10 10) u74 74),Z2110,Z2110⟩,⟨Z3321,Z7826,Z3321,Z3321⟩,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4390,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1149 21),Z6864,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2135,Z7299,Z2135,Z2135⟩,⟨Z3327,(R Z7843 u119 119),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z238 65),Z4594,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1413,Z6993,Z1413,Z1413⟩,⟨(R u48 Z2360 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3618⟩,⟨⟨Z545,Z5241,Z545,Z545⟩,⟨(R u32 Z1579 32),(R Z7099 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7560,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3866⟩,⟨⟨Z883,(R (R Z6749 u10 10) u74 74),Z883,Z883⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7206 u10 10) u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z3049 u115 115),(R Z7711 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4438,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z6894,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R Z7325 u83 83),Z2205,Z2205⟩,Z3433⟩,⟨⟨Z296,Z4646,Z296,Z296⟩,⟨(R u96 Z1451 96),Z7021,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2464 48),Z7452,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3670⟩,⟨⟨Z632,Z5800,Z632,Z632⟩,⟨(R u32 Z1633 32),Z7135,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u51 Z2804 51),(R (R Z7593 u83 83) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3884⟩,⟨⟨(R u51 Z943 51),Z6769,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1929,(R (R (R Z7225 u10 10) u74 74) u83 83),Z1929,Z1929⟩,⟨(R Z3128 u57 57),Z7738,(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1250,(R (R Z6916 u10 10) u74 74),Z1250,Z1250⟩,⟨(R u48 Z2247 48),Z7360,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3467⟩,⟨⟨Z336,Z4690,Z336,Z336⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7052 u10 10) u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7488,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3733⟩,⟨⟨Z670,(R Z6497 u89 89),Z670,Z670⟩,⟨Z1725,Z7156,Z1725,Z1725⟩,⟨(R u113 Z2936 113),(R (R Z7614 u83 83) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4018⟩,⟨⟨Z1029,Z6805,Z1029,Z1029⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7254 u10 10) u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3165,Z7773,Z3165,Z3165⟩,Z4260⟩⟩,⟨⟨⟨Z194,Z4542,Z194,Z194⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6961 u83 83),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2318 u47 47),(R Z7388 u119 119),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3525⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4929,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1547 96),(R Z7078 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 Z2671 116),(R Z7527 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3816⟩,⟨⟨(R Z748 u47 47),(R (R Z6731 u10 10) u74 74),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u51 Z1782 51),(R (R Z7185 u10 10) u74 74),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2996,(R Z7692 u89 89),Z2996,Z2996⟩,Z4082⟩,⟨⟨(R u21 Z1105 21),(R Z6837 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2039 48),(R (R Z7273 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u111 Z3249 111),(R Z7799 u119 119),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4398,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1161 21),Z6876,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2144,Z7306,Z2144,Z2144⟩,⟨Z3339,(R Z7851 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z263,Z4606,Z263,Z263⟩,⟨(R u32 Z1420 32),Z7001,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2364 48),(R Z7418 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3633⟩,⟨⟨(R Z564 u67 67),Z5263,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7104 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2775,Z7566,Z2775,Z2775⟩,Z3871⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6754 u10 10) u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7211 u10 10) u74 74) u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3075,(R Z7717 u89 89),Z3075,Z3075⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1219 32),(R (R Z6901 u10 10) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2226 111),(R Z7330 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3446⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨(R u96 Z1458 96),(R (R Z7037 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2508 113),Z7459,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩,⟨⟨(R Z641 u9 9),(R Z6153 u119 119),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1644 96),Z7140,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2840,(R Z7598 u83 83),Z2840,Z2840⟩,Z3976⟩,⟨⟨(R u51 Z954 51),Z6776,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1937,(R (R (R Z7240 u10 10) u74 74) u89 89),Z1937,Z1937⟩,⟨Z3134,(R Z7750 u119 119),Z3134,Z3134⟩,Z4224⟩⟩,⟨⟨⟨Z160,Z4508,Z160,Z160⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6936,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),Z7367,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3495⟩,⟨⟨(R Z349 u67 67),Z4722,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1519,(R Z7057 u89 89),Z1519,Z1519⟩,⟨(R u113 Z2555 113),(R Z7496 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩,⟨⟨Z695,Z6707,Z695,Z695⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7168 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2959,(R Z7624 u83 83),Z2959,Z2959⟩,Z4028⟩,⟨⟨(R u116 Z1035 116),(R Z6810 u83 83),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1993,(R (R Z7258 u10 10) u74 74),Z1993,Z1993⟩,⟨Z3184,(R Z7778 u119 119),Z3184,Z3184⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4556,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1363,(R (R Z6967 u83 83) u119 119),Z1363,Z1363⟩,⟨(R u111 Z2334 111),(R Z7392 u119 119),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3557⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4979,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1557 96),(R Z7084 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7535 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3829⟩,⟨⟨Z764,(R Z6735 u83 83),Z764,Z764⟩,⟨(R Z1812 u115 115),(R (R (R Z7191 u10 10) u74 74) u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3006,(R Z7697 u89 89),Z3006,Z3006⟩,Z4094⟩,⟨⟨Z1134,Z6845,Z1134,Z1134⟩,⟨(R u48 Z2050 48),(R (R Z7277 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7811,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4410,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z6884 u10 10) u74 74),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z7311,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3385⟩,⟨⟨Z286,Z4624,Z286,Z286⟩,⟨(R u32 Z1430 32),Z7006,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7434 u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3641⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5537,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1603 96),(R Z7119 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2782,(R (R Z7581 u83 83) u89 89),Z2782,Z2782⟩,Z3875⟩,⟨⟨Z920,(R (R Z6759 u10 10) u74 74),Z920,Z920⟩,⟨Z1911,(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),Z1911,Z1911⟩,⟨(R u116 Z3087 116),(R (R Z7727 u89 89) u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1235 96),(R (R Z6907 u10 10) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2230,(R Z7346 u89 89),Z2230,Z2230⟩,Z3452⟩,⟨⟨Z317,Z4666,Z317,Z317⟩,⟨(R u21 Z1477 21),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u113 Z2516 113),(R Z7470 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3701⟩,⟨⟨Z647,Z6287,Z647,Z647⟩,⟨(R u96 Z1652 96),Z7145,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2866 u52 52),(R Z7603 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3988⟩,⟨⟨Z989,Z6791,Z989,Z989⟩,⟨Z1950,(R (R (R Z7245 u10 10) u74 74) u89 89),Z1950,Z1950⟩,⟨Z3152,(R Z7759 u119 119),Z3152,Z3152⟩,Z4232⟩⟩,⟨⟨⟨Z184,Z4522,Z184,Z184⟩,⟨Z1312,Z6944,Z1312,Z1312⟩,⟨Z2295,(R Z7373 u119 119),Z2295,Z2295⟩,Z3510⟩,⟨⟨Z377,Z4734,Z377,Z377⟩,⟨(R u32 Z1523 32),Z7061,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7500 u83 83),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3761⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z6717,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1759,(R (R (R Z7175 u10 10) u74 74) u83 83),Z1759,Z1759⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7628 u83 83) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4054⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z6815 u83 83),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u111 Z2014 111),(R (R Z7263 u10 10) u74 74),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7788,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4290⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4564,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1376,(R Z6983 u89 89),Z1376,Z1376⟩,⟨Z2338,Z7397,Z2338,Z2338⟩,Z3566⟩,⟨⟨Z522,Z4996,Z522,Z522⟩,⟨(R u96 Z1561 96),Z7088,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2712 113),Z7539,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3842⟩,⟨⟨(R u111 Z768 111),Z6740,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1818,(R (R Z7195 u10 10) u74 74),Z1818,Z1818⟩,⟨Z3018,(R Z7702 u89 89),Z3018,Z3018⟩,Z4102⟩,⟨⟨Z1140,Z6851,Z1140,Z1140⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7287 u10 10) u74 74) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7816,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R Z6890 u89 89),Z1201,Z1201⟩,⟨Z2189,(R (R Z7321 u83 83) u89 89),Z2189,Z2189⟩,Z3424⟩,⟨⟨Z291,Z4632,Z291,Z291⟩,⟨(R u96 Z1444 96),(R Z7012 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7439 u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3661⟩,⟨⟨Z618,Z5663,Z618,Z618⟩,⟨(R u96 Z1607 96),(R Z7126 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2786,(R (R Z7586 u83 83) u89 89),Z2786,Z2786⟩,Z3880⟩,⟨⟨Z933,(R (R Z6763 u10 10) u74 74),Z933,Z933⟩,⟨Z1922,(R (R (R Z7220 u10 10) u74 74) u83 83),Z1922,Z1922⟩,⟨Z3108,(R Z7732 u89 89),Z3108,Z3108⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4482,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1242 96),(R (R Z6912 u10 10) u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u111 Z2234 111),(R Z7351 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3462⟩,⟨⟨Z326,Z4678,Z326,Z326⟩,⟨Z1485,(R (R Z7046 u10 10) u74 74),Z1485,Z1485⟩,⟨(R u113 Z2520 113),Z7482,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3715⟩,⟨⟨Z660,Z6393,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7150,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2924 113),(R (R Z7608 u83 83) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4002⟩,⟨⟨(R Z1014 u52 52),Z6797,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1969,(R (R Z7249 u10 10) u74 74),Z1969,Z1969⟩,⟨Z3156,Z7768,Z3156,Z3156⟩,Z4242⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4530,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1351,Z6949,Z1351,Z1351⟩,⟨Z2312,Z7378,Z2312,Z2312⟩,Z3519⟩,⟨⟨Z391,Z4909,Z391,Z391⟩,⟨(R u32 Z1533 32),Z7072,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7518 u89 89) u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3787⟩,⟨⟨Z735,Z6722,Z735,Z735⟩,⟨Z1765,(R (R Z7180 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2988,(R Z7632 u83 83),Z2988,Z2988⟩,Z4070⟩,⟨⟨(R u21 Z1096 21),(R Z6830 u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R (R Z7268 u10 10) u74 74) u119 119),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z3233,(R Z7792 u119 119),Z3233,Z3233⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4582,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6989 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),Z7404,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3614⟩,⟨⟨(R Z536 u9 9),Z5158,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1575 32),Z7094,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2748,Z7545,Z2748,Z2748⟩,Z3854⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6745,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1847 116),(R (R Z7201 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3041,(R Z7707 u89 89),Z3041,Z3041⟩,Z4118⟩,⟨⟨(R Z1144 u85 85),Z6855,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2130,(R (R Z7291 u10 10) u74 74),Z2130,Z2130⟩,⟨Z3323,(R Z7828 u119 119),Z3323,Z3323⟩,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1151 21),(R Z6865 u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2136,Z7300,Z2136,Z2136⟩,⟨Z3328,(R Z7844 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨(R u32 Z1414 32),Z6994,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2361 48),(R Z7413 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3619⟩,⟨⟨(R Z559 u67 67),Z5248,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),(R Z7100 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7561 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3868⟩,⟨⟨Z894,(R (R Z6750 u10 10) u74 74),Z894,Z894⟩,⟨Z1871,(R (R Z7207 u10 10) u74 74),Z1871,Z1871⟩,⟨(R Z3051 u115 115),(R Z7713 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4442,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),Z6896,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2209,(R Z7327 u83 83),Z2209,Z2209⟩,Z3434⟩,⟨⟨Z297,Z4648,Z297,Z297⟩,⟨(R u96 Z1452 96),(R Z7027 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2469 48),Z7453,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3672⟩,⟨⟨Z633,Z6115,Z633,Z633⟩,⟨(R u32 Z1639 32),Z7136,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u51 Z2805 51),(R Z7595 u83 83),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3885⟩,⟨⟨(R u51 Z945 51),Z6770,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1930,(R (R (R Z7226 u10 10) u74 74) u83 83),Z1930,Z1930⟩,⟨(R (R Z3130 u53 53) u57 57),Z7739,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4214⟩⟩,⟨⟨⟨Z141,Z4498,Z141,Z141⟩,⟨Z1255,Z6922,Z1255,Z1255⟩,⟨(R u48 Z2248 48),Z7363,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3488⟩,⟨⟨Z346,Z4706,Z346,Z346⟩,⟨(R (R Z1514 u85 85) u89 89),Z7053,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7491 u83 83),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3735⟩,⟨⟨Z671,(R Z6525 u89 89),Z671,Z671⟩,⟨Z1727,Z7157,Z1727,Z1727⟩,⟨(R Z2942 u89 89),(R Z7616 u83 83),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4020⟩,⟨⟨(R u116 Z1030 116),(R (R Z6807 u83 83) u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1977,(R (R Z7255 u10 10) u74 74),Z1977,Z1977⟩,⟨Z3179,Z7774,Z3179,Z3179⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4546,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6962 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2319 u47 47),Z7389,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3533⟩,⟨⟨(R u65 Z443 65),Z4935,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1548 96),Z7080,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 Z2672 116),Z7529,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3823⟩,⟨⟨(R Z749 u47 47),Z6732,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1783,(R (R Z7186 u10 10) u74 74),Z1783,Z1783⟩,⟨Z2997,(R (R Z7693 u89 89) u119 119),Z2997,Z2997⟩,Z4084⟩,⟨⟨Z1114,Z6839,Z1114,Z1114⟩,⟨(R u48 Z2041 48),(R (R (R Z7274 u10 10) u74 74) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3250,Z7801,Z3250,Z3250⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1162 21),(R Z6879 u119 119),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2158 u10 10),(R Z7307 u83 83),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3352,Z7852,Z3352,Z3352⟩⟩,⟨⟨Z267,Z4614,Z267,Z267⟩,⟨(R u32 Z1424 32),Z7002,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7419 u83 83) u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3635⟩,⟨⟨(R Z588 u10 10),Z5416,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1600 96),(R Z7105 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2776,(R (R Z7578 u83 83) u89 89),Z2776,Z2776⟩,Z3872⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6755 u10 10) u74 74),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7212 u10 10) u74 74),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z3077 u52 52),(R (R Z7723 u89 89) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4458,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),(R (R Z6903 u10 10) u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2227 111),(R Z7331 u83 83),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3447⟩,⟨⟨Z308,Z4658,Z308,Z308⟩,⟨Z1463,(R (R Z7038 u10 10) u74 74),Z1463,Z1463⟩,⟨(R u113 Z2509 113),Z7460,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨(R Z643 u9 9),(R Z6155 u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),(R Z7141 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2862 u52 52),(R Z7600 u83 83),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3978⟩,⟨⟨(R u51 Z955 51),Z6777,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1941,(R (R (R Z7241 u10 10) u74 74) u89 89),Z1941,Z1941⟩,⟨Z3135,Z7751,Z3135,Z3135⟩,Z4226⟩⟩,⟨⟨⟨Z161,Z4510,Z161,Z161⟩,⟨Z1307,Z6937,Z1307,Z1307⟩,⟨(R u48 Z2255 48),Z7368,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3496⟩,⟨⟨(R Z352 u67 67),Z4726,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1520 32),Z7058,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2556 113),(R (R Z7497 u83 83) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩,⟨⟨(R Z697 u10 10),Z6713,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7169 u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2962,(R Z7625 u83 83),Z2962,Z2962⟩,Z4032⟩,⟨⟨(R Z1036 u83 83),(R Z6811 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1996,(R (R Z7260 u10 10) u74 74),Z1996,Z1996⟩,⟨Z3189,Z7780,Z3189,Z3189⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4558,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1371,(R Z6968 u83 83),Z1371,Z1371⟩,⟨(R u111 Z2335 111),(R Z7393 u119 119),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3559⟩,⟨⟨Z512,Z4985,Z512,Z512⟩,⟨(R u96 Z1558 96),Z7085,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7536,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3830⟩,⟨⟨(R u111 Z765 111),(R Z6737 u89 89),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7192 u10 10) u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3009,(R Z7698 u89 89),Z3009,Z3009⟩,Z4096⟩,⟨⟨Z1137,Z6846,Z1137,Z1137⟩,⟨Z2083,(R (R (R Z7283 u10 10) u74 74) u119 119),Z2083,Z2083⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7812 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z6886,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z7312,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3388⟩,⟨⟨Z287,Z4626,Z287,Z287⟩,⟨(R u32 Z1431 32),Z7007,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7435 u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3651⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5591,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1604 96),(R Z7120 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2783,(R (R Z7583 u83 83) u89 89),Z2783,Z2783⟩,Z3876⟩,⟨⟨Z922,(R (R (R Z6760 u10 10) u74 74) u119 119),Z922,Z922⟩,⟨Z1918,(R (R (R Z7217 u10 10) u74 74) u83 83),Z1918,Z1918⟩,⟨(R u116 Z3093 116),(R (R Z7728 u89 89) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4474,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1236 96),(R (R Z6908 u10 10) u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2231,(R Z7348 u89 89),Z2231,Z2231⟩,Z3456⟩,⟨⟨Z318,Z4670,Z318,Z318⟩,⟨Z1478,(R (R Z7043 u10 10) u74 74),Z1478,Z1478⟩,⟨(R u113 Z2517 113),Z7472,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3703⟩,⟨⟨Z648,(R Z6349 u83 83),Z648,Z648⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7147,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u116 Z2879 116),(R Z7604 u83 83),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3990⟩,⟨⟨Z990,(R Z6793 u83 83),Z990,Z990⟩,⟨Z1956,(R (R (R Z7246 u10 10) u74 74) u89 89),Z1956,Z1956⟩,⟨Z3153,(R Z7763 u119 119),Z3153,Z3153⟩,Z4234⟩⟩,⟨⟨⟨Z185,Z4524,Z185,Z185⟩,⟨Z1316,Z6945,Z1316,Z1316⟩,⟨Z2300,Z7374,Z2300,Z2300⟩,Z3512⟩,⟨⟨Z378,Z4737,Z378,Z378⟩,⟨(R u32 Z1530 32),(R Z7064 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7512 u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3763⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6718 u83 83),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1761,(R (R (R Z7177 u10 10) u74 74) u89 89),Z1761,Z1761⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7629 u83 83) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4058⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6816 u83 83),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2016,(R (R Z7264 u10 10) u74 74),Z2016,Z2016⟩,⟨(R (R Z3210 u110 110) u128 128),Z7789,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4566,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1380,(R Z6985 u89 89),Z1380,Z1380⟩,⟨Z2340,(R Z7398 u83 83),Z2340,Z2340⟩,Z3572⟩,⟨⟨Z529,Z5000,Z529,Z529⟩,⟨Z1572,Z7090,Z1572,Z1572⟩,⟨(R u113 Z2713 113),(R Z7542 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3847⟩,⟨⟨(R u111 Z769 111),Z6741,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨Z1820,(R (R Z7197 u10 10) u74 74),Z1820,Z1820⟩,⟨(R u51 Z3019 51),(R Z7703 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4106⟩,⟨⟨Z1141,(R Z6852 u119 119),Z1141,Z1141⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7288 u10 10) u74 74) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3317,Z7817,Z3317,Z3317⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z6891,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2193,(R Z7322 u83 83),Z2193,Z2193⟩,Z3427⟩,⟨⟨Z293,Z4634,Z293,Z293⟩,⟨(R u96 Z1445 96),Z7014,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7440 u89 89) u119 119),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3665⟩,⟨⟨Z621,Z5721,Z621,Z621⟩,⟨(R u96 Z1608 96),Z7128,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2795,(R (R Z7587 u83 83) u89 89),Z2795,Z2795⟩,Z3881⟩,⟨⟨Z934,Z6765,Z934,Z934⟩,⟨Z1923,(R (R (R Z7222 u10 10) u74 74) u83 83),Z1923,Z1923⟩,⟨Z3109,Z7734,Z3109,Z3109⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4486,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1244 96),(R (R (R Z6913 u10 10) u74 74) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2235,Z7353,Z2235,Z2235⟩,Z3463⟩,⟨⟨Z330,Z4682,Z330,Z330⟩,⟨(R u21 Z1486 21),(R (R Z7048 u10 10) u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7483 u119 119),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3716⟩,⟨⟨Z665,(R Z6413 u83 83),Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7151,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2927 113),(R Z7609 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4006⟩,⟨⟨(R Z1015 u52 52),Z6798,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7250 u10 10) u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3157,Z7769,Z3157,Z3157⟩,Z4246⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4534,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6950,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2313,(R Z7379 u119 119),Z2313,Z2313⟩,Z3521⟩,⟨⟨(R Z400 u80 80),Z4923,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1534 32),Z7073,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7519 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3810⟩,⟨⟨Z736,Z6723,Z736,Z736⟩,⟨Z1770,(R (R Z7181 u10 10) u74 74),Z1770,Z1770⟩,⟨Z2991,(R Z7688 u89 89),Z2991,Z2991⟩,Z4074⟩,⟨⟨(R u21 Z1100 21),(R Z6831 u89 89),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2032 48),(R (R Z7269 u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3234 u47 47),Z7794,(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6990 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7407 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3615⟩,⟨⟨(R Z538 u9 9),Z5163,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2749,(R Z7548 u119 119),Z2749,Z2749⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6746,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,(R (R (R Z7202 u10 10) u74 74) u83 83),Z1848,Z1848⟩,⟨Z3044,(R (R Z7708 u89 89) u119 119),Z3044,Z3044⟩,Z4122⟩,⟨⟨(R Z1145 u85 85),Z6858,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2131,(R Z7294 u83 83),Z2131,Z2131⟩,⟨Z3324,(R Z7829 u119 119),Z3324,Z3324⟩,Z4378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28048 ok28048)
