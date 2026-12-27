import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 693632412504244238) (lf 90117)) (node (lf 97318121824421) (lf 1135024762163740739) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 918836590108311596) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1157509776696098838) (lf 16040911015) (lf 16040911015))) (node (node (lf 112160656195725) (lf 3547567) (lf 801723204292198422) (lf 112160656195725)) (node (lf 7583703081) (lf 6715398552731947221016) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 8855419035764380090414) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762365821102) (lf 141299190104114) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671562903) (lf 3342703) (lf 115459727441956) (lf 10671562903)) (node (lf 135802505322675) (lf 918836589034569756) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 1080980471284629588) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 1157560360137310318) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 52231030431767) (lf 102265185132574) (lf 16509747268) (lf 52231030431767)) (node (lf 8523341879) (lf 9372080983420424912926) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 9372081032898448162936) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609204125884) (lf 5534662810227242549260) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 91269532598408) (lf 3375389) (lf 801718803561332750) (lf 91269532598408)) (node (lf 8560118009301034123400) (lf 7896026197850478526480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 8855419034664868462636) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1125988427595989014) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745239183) (lf 3391821) (lf 909809595349286934) (lf 11745239183)) (node (lf 20535754803) (lf 7600878297068635340824) (lf 20535754803) (lf 20535754803)) (node (lf 133605361361107) (lf 9371864822732938641460) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 141300800766020) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 3408249) (lf 11140628518) (lf 12416393367)) (node (lf 8120639543) (lf 9372080982320913285148) (lf 8120639543) (lf 8120639543)) (node (lf 9150562459341049888920) (lf 8855365006862502707272) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528440295513) (lf 6567680476157833232392) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 270367) (lf 981879282807103532) (lf 137447141638212) (lf 270367)) (node (lf 516153) (lf 9150395800859894513704) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 1157552656710696968) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 693631312992616460) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11342651529) (lf 3227943) (lf 115458251046926) (lf 11342651529)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 9150404811357684154414) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930637) (lf 1157516374705487908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 3359063) (lf 909811792090791962) (lf 44533509398537)) (node (lf 12416622771) (lf 7896134288639582126104) (lf 12416622771) (lf 12416622771)) (node (lf 14564368595) (lf 9150485880549023481910) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768852) (lf 15973228654) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073885339) (lf 3506557) (lf 945853783786160178) (lf 120409073885339)) (node (lf 103916399648923) (lf 9297942726354516951070) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 8855401037858544992332) (lf 138003542139091) (lf 138003542139091)) (node (lf 207816154382459) (lf 84671522357256) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 99517413531813) (lf 963870381587324982) (lf 15570141288) (lf 99517413531813)) (node (lf 2105533) (lf 7527172394363048755240) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1044923633632083980) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3219847) (lf 9395798028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033385995) (lf 3162419) (lf 1071934784022609934) (lf 5033385995)) (node (lf 131403519221903) (lf 6641584554839210524696) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 9150485876150976970798) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140203907735787) (lf 1157522971909570598) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670937) (lf 3228003) (lf 91270471270436) (lf 14295670937)) (node (lf 65424767508519) (lf 6420223628153316507676) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 9372080996614564446262) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150688575524852891828) (lf 1157555960211685458) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12684861595) (lf 963849490866397200) (lf 909824988512075826) (lf 12684861595)) (node (lf 4094009373) (lf 1144016570537721886) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 9372081009808703979598) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372076526007534436538) (lf 9127362568) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 11745435815) (lf 1117002666804314179) (lf 9224317903835385970762) (lf 11745435815)) (node (lf 11953832472922519257092) (lf 9150548923247225389096) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2900034) (lf 10805690382) (lf 2900034) (lf 2900034)) (node (lf 3293449) (lf 9002920912068589207564) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 872488965) (lf 3326231) (lf 9002704740385986658318) (lf 872488965)) (node (lf 128104984289447) (lf 1117024657037197379) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175202411205714526218) (lf 1144016571477245996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642313) (lf 17248206870) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3342661) (lf 1098960780235669526) (lf 1171471)) (node (lf 11879702673) (lf 7600842268271616311320) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 9298239972726016966702) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 97867340283954) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3457393) (lf 134151425392676) (lf 14429659287)) (node (lf 135802505322663) (lf 981886983817871388) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 1117012566838542426) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 1157562559563251828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550765582) (lf 1134993975838007326) (lf 1071967769371164740) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 6641611585233067819048) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 141303216980001) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728959) (lf 7453124193896525578252) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 40133315338245) (lf 3490077) (lf 801718806245687310) (lf 40133315338245)) (node (lf 19998818348) (lf 9298077826646756917264) (lf 19998818348) (lf 19998818348)) (node (lf 59928551661581) (lf 9298239971626505338924) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 141297579491354) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745353871) (lf 3457359) (lf 9224317875248083648534) (lf 11745353871)) (node (lf 102266796671155) (lf 9150404799263056248856) (lf 102266796671155) (lf 102266796671155)) (node (lf 133055269994707) (lf 9150666023434607001652) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846348531) (lf 141303216980036) (lf 16846348531) (lf 16846348531))) (node (node (lf 14564139161) (lf 3506553) (lf 111061815083046) (lf 14564139161)) (node (lf 8120639529) (lf 837761900271173662) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 9150548940839411433544) (lf 52232909905995) (lf 52232909905995)) (node (lf 113643749955258445145505848) (lf 7748272096877392019464) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319071) (lf 819750794189783086) (lf 127556905664586) (lf 1319071)) (node (lf 499761) (lf 7896026211044618059816) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1157560353292206088) (lf 14967070927) (lf 14967070927)) (node (lf 9445881518900173848766) (lf 738667309266403340) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187435657) (lf 3424553) (lf 134149948997646) (lf 110511187435657)) (node (lf 846773498580074636) (lf 837756402310299672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929465358) (lf 927843789497286702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868428) (lf 11006148641) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 79724190736521) (lf 3359067) (lf 111061009776666) (lf 79724190736521)) (node (lf 134702322573477) (lf 7896161310237346398232) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443449557) (lf 8855364996966898057270) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320629) (lf 16510099574) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 981886983952629915) (lf 3441023) (lf 1107983372787417138) (lf 981886983952629915)) (node (lf 138001528610995) (lf 7527091324072197799966) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139035) (lf 9298239989218691383372) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067229371) (lf 6567779555349635563528) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 109963645616195) (lf 15972810860) (lf 98967590600869)) (node (lf 1450145) (lf 8043681228427855724584) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 1107974028415385612) (lf 2105567) (lf 2105567)) (node (lf 3285391) (lf 1107962482066489356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 15944059559941) (lf 3309875) (lf 693636813235109910) (lf 15944059559941)) (node (lf 855780697969049742) (lf 7527028270378879615000) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 9371864819434403758126) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 11141128230) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14228553880) (lf 3178857) (lf 7453286336677250744356) (lf 14228553880)) (node (lf 30239992635415) (lf 7379454319987958022172) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 981894682412531784) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511255) (lf 141302814310504) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861581) (lf 1134986279256612880) (lf 9002956961756329164850) (lf 12684861581)) (node (lf 12685107373) (lf 7896107270340352737310) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9372062998708729348180) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019293) (lf 1125974681821151240) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282355879) (lf 1080976068271767619) (lf 9076897073632771997770) (lf 12282355879)) (node (lf 57729796874309) (lf 9372080988917983051816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 1157540562485264398) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 9076743917160580661260) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 4630618117) (lf 3473689) (lf 7453223274187839537166) (lf 4630618117)) (node (lf 128104984289445) (lf 1144052852273938499) (lf 128104984289445) (lf 128104984289445)) (node (lf 129206509478091) (lf 9150503889449974857772) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098120) (lf 88520753250326) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 25840603750411) (lf 3490121) (lf 115458787917846) (lf 25840603750411)) (node (lf 16174686381) (lf 9150368770466037219352) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 9372080992216517935150) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 1157559256599134258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782210711) (lf 3178869) (lf 9002920925262728740900) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1144016570403504156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 1135039059975962736) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968232630) (lf 6051162634893771505672) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 105014032031887) (lf 1080956277062393896) (lf 115455969345604) (lf 105014032031887)) (node (lf 12819292335) (lf 7600842277067709333544) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1157509775756574728) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186097745982) (lf 9002650696090946486284) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 9530015758) (lf 40133852274697)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 7379508373079091216430) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 945844442769276954) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927837191354318991) (lf 3195219) (lf 9076536759274302636058) (lf 927837191354318991)) (node (lf 133053390700723) (lf 927843788020891672) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610195) (lf 927843790034157622) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 141304022384708) (lf 16846315699) (lf 16846315699))) (node (node (lf 50029859676187) (lf 3244411) (lf 130853024677926) (lf 50029859676187)) (node (lf 12416639129) (lf 9150341752166807830558) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 9372026963314640552008) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456441) (lf 5682272789415183171592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 963865983540813870) (lf 135253487173706) (lf 1351717)) (node (lf 1564861) (lf 900822191330361384) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 725164211797442572) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 6567788564747913576460) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006739467) (lf 3260715) (lf 909805197302775822) (lf 1006739467)) (node (lf 3154436111) (lf 7822131139562495524888) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 1135009372356706350) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1157540563961659428) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3408225) (lf 130852219371546) (lf 114908697043081)) (node (lf 16443187381) (lf 8855419023669752184856) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587159) (lf 9150548930943806783542) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 1157552661139882058) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025421) (lf 684626312694005776) (lf 127555295051826) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 918836589168787486) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003676356811) (lf 9372081008709192351820) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578857147) (lf 747672309497905160) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 125356406571173) (lf 119859250413635) (lf 135255903092846) (lf 125356406571173)) (node (lf 565315) (lf 7600977385056530694184) (lf 565315) (lf 565315)) (node (lf 2105565) (lf 1157509776159227918) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3506487) (lf 90170020102166) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 8043537104443686584344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 9298086850338686091310) (lf 5436465169) (lf 5436465169)) (node (lf 131407411798191) (lf 1157552658723962918) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 30238650343447) (lf 3178861) (lf 945846087204765732) (lf 30238650343447)) (node (lf 65425170161687) (lf 9371702679952213475356) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108004270019068054) (lf 1144024268998164552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1684415537923154006) (lf 1126027460996972648) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 17044242358287) (lf 927825091357073432) (lf 1098976173398786098) (lf 17044242358287)) (node (lf 12685058205) (lf 8855355976573503766558) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9372026971011221946454) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 9127690248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 22542605918217) (lf 981897974504865859) (lf 9224416987425234813010) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 9297942734051098345516) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443580645) (lf 141296774512654) (lf 16443580645) (lf 16443580645)) (node (lf 3260687) (lf 5682272792713718054926) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1368201) (lf 3244315) (lf 9224110705267177717774) (lf 1368201)) (node (lf 6789194545579406164104) (lf 7600815242275805528080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524939) (lf 9298086849239174463532) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789404873) (lf 1157555956185153558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593097067841052682) (lf 3244363) (lf 134150485868566) (lf 9961593097067841052682)) (node (lf 1466419) (lf 7600869289869380583448) (lf 1466419) (lf 1466419)) (node (lf 1522263958689046594) (lf 1135009372759359540) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011731804336) (lf 557089) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10330573028833030774806) (lf 3252619) (lf 801731997700866086) (lf 10330573028833030774806)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8855355999663247949896) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 783720897659125804) (lf 1108013059601662020) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 9127862280) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889919) (lf 7748308127873434304524) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740205152083657170948) (lf 3309861) (lf 1071934784022282254) (lf 9740205152083657170948)) (node (lf 7315365933) (lf 837755302798655512) (lf 7315365933) (lf 7315365933)) (node (lf 990906280989769868) (lf 837769597926424622) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846282987) (lf 1157555956453589018) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 3342675) (lf 801725400631099418) (lf 44531361898509)) (node (lf 11363464596172608782372) (lf 9150485864056349065240) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429731908) (lf 1116994974384062518) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727597867093) (lf 15570575464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270064574820999178) (lf 3391869) (lf 945847188461338662) (lf 1270064574820999178)) (node (lf 16711622837) (lf 9297933719155262193694) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 8855365009061525962828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302006923448) (lf 7748308125674411048968) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681447624741) (lf 1135002771931029550) (lf 130855977467986) (lf 1315079681447624741)) (node (lf 2105535) (lf 981886984623177768) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 141296639967244) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 801717704049704972) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812062219) (lf 3457325) (lf 945833994321805326) (lf 1812062219)) (node (lf 7449468943) (lf 9150296712871999160344) (lf 7449468943) (lf 7449468943)) (node (lf 131405532717199) (lf 7822320302841473335342) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 1157559255659610148) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850312) (lf 3514795) (lf 8781596019677272358938) (lf 7674638256168252850312)) (node (lf 9002857885867424759972) (lf 9372080980121890029592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907479) (lf 9298239977124063477814) (lf 65427317907479) (lf 65427317907479)) (node (lf 134705544077493) (lf 1157560357721391178) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020239958042) (lf 819734301515366416) (lf 135251876560946) (lf 10478164998020239958042)) (node (lf 1548349) (lf 981886983952089118) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 9150666037728258162766) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034555501134010) (lf 7453286321284087955464) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 161631296618535) (lf 139650460008515) (lf 8560235117180634153034) (lf 161631296618535)) (node (lf 42336097181701) (lf 7822347321140702724136) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777825) (lf 1157516373229092878) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 135249326424076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 91269531746326) (lf 112710479126669)) (node (lf 7583703087) (lf 9371702677753190219800) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9298113871936450363438) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 1157559255793827878) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252030385236410391) (lf 3211631) (lf 1098968476817063972) (lf 1252030385236410391)) (node (lf 101717107957911) (lf 837769596718465052) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 1080977172749746254) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672215) (lf 141303753916524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882915343) (lf 927827290380328988) (lf 15570108484) (lf 52228882915343)) (node (lf 16980091037) (lf 9371909846634584522782) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 9372026973210245202010) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606975708) (lf 137448081276936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 57727112241161) (lf 1144027563506122819) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557309112456) (lf 7896026213243641315372) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040927463) (lf 1107974028549603342) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 7748308128972945932302) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 84671925010446) (lf 548869)) (node (lf 101716168335525) (lf 1144031961552699459) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 981886984891613228) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 1157516373765963798) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729937549) (lf 3178821) (lf 10066886678) (lf 112161729937549)) (node (lf 7583703057) (lf 837765198403452952) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9298140893534214635566) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 17248436274) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985504407) (lf 3375473) (lf 127554355527716) (lf 100615985504407)) (node (lf 100617327796375) (lf 927843788289327132) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 981902378993926230) (lf 8120901717) (lf 8120901717)) (node (lf 135805995245751) (lf 1126030759531855982) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664234464075638292494) (lf 900806791725080606) (lf 16778215492) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 7379472340983537303592) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 17247535137) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 5682236762817187397644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3391773) (lf 97866064740366) (lf 1122313)) (node (lf 8560118009301034107016) (lf 9371765723749927010320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710789) (lf 9298140892434703007788) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 1157515274522755098) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892722831) (lf 3490125) (lf 9002920917566147346454) (lf 13892722831)) (node (lf 102816619602099) (lf 7822239225953552613400) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 8855392017465150701620) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 141301337702468) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563877015) (lf 3424633) (lf 1044926379994939430) (lf 14563877015)) (node (lf 3825639449) (lf 6346436652957855711262) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 9150512912042392404040) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 639585918440816648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270365) (lf 1080958476085649452) (lf 1126030756914511940) (lf 270365)) (node (lf 516145) (lf 9371756729744811786280) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 1157555955245629448) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106302) (lf 84671790792716) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13490135177) (lf 3260711) (lf 127552879132686) (lf 13490135177)) (node (lf 846773498580074636) (lf 6420178589958019465240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 9371765740242601426990) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 1157522971775352868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 3424599) (lf 945840589646626842) (lf 82209907429036952849072140)) (node (lf 103915996995749) (lf 9150512885654113337368) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 9371846809433940754486) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407239156768820) (lf 17248927854) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120409073901723) (lf 3359103) (lf 1044932977064706098) (lf 120409073901723)) (node (lf 138001394393267) (lf 837768497341038622) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 8855419052257054507084) (lf 121510733439131) (lf 121510733439131)) (node (lf 207816020156506) (lf 7748326140072920563720) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 125905692598437) (lf 1116992771199623222) (lf 130857453863016) (lf 125905692598437)) (node (lf 1515697) (lf 7600959370658021179432) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 141296640294924) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 909804095509397516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 614411) (lf 3195187) (lf 9076870019049658892302) (lf 614411)) (node (lf 131404458746023) (lf 6715371531134182948888) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 9371846805035894243374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 91270270189606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295670941) (lf 3260771) (lf 747687705345048612) (lf 14295670941)) (node (lf 34638307680295) (lf 6641584557038233780252) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 918844287629230152) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 1157559258746617938) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345243) (lf 981863889644314640) (lf 9002920932959310135346) (lf 14832345243)) (node (lf 8389107757) (lf 7527172388865490616350) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 9150666041026793046100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 909801896486141960) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 1135017065582231619) (lf 1044946171472969802) (lf 127005338443943)) (node (lf 11953868501719538221060) (lf 9298239969427482083368) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892581) (lf 17248141326) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 9076707888363561631756) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 2483101701) (lf 3375385) (lf 9224065669270903930894) (lf 2483101701)) (node (lf 128105521160359) (lf 1135039055815114819) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175256454401242972170) (lf 7527172396562072010796) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642281) (lf 1157536164975558678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3375433) (lf 1107967979624628246) (lf 25840603766799)) (node (lf 16174686383) (lf 7822203197156533583896) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 9372026949020989390894) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 141299190431794) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782161559) (lf 3482023) (lf 135250937036836) (lf 118209782161559)) (node (lf 135802505322647) (lf 1080966175620202524) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901657) (lf 1135026965348057178) (lf 8120901657) (lf 8120901657)) (node (lf 135805189939383) (lf 1157562559697469558) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421577519247) (lf 1144001175226966046) (lf 1098989367538040900) (lf 87421577519247)) (node (lf 12819325103) (lf 6715398561528040243240) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 137449759055994) (lf 16980353229) (lf 16980353229)) (node (lf 69827243663455) (lf 7748272099076415275020) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 22541666164741) (lf 3359007) (lf 8781451897892126474254) (lf 22541666164741)) (node (lf 163830319906826) (lf 9371864802941729341456) (lf 163830319906826) (lf 163830319906826)) (node (lf 100344237589254090412032012) (lf 9372026947921477763116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 10805788698) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892837519) (lf 3490127) (lf 738675005847797786) (lf 13892837519)) (node (lf 1089973376620331187) (lf 9297978751853001097240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133055538430163) (lf 9298239976024551850036) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880275) (lf 141303619682372) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 115459861659686) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 7379454321087469649950) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195859) (lf 9371909869724328706120) (lf 67626341195859) (lf 67626341195859)) (node (lf 113643749955257345633878072) (lf 639585921125171208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 102266258874414) (lf 13556875338) (lf 1319069)) (node (lf 1056829) (lf 8855256902879259574312) (lf 1056829) (lf 1056829)) (node (lf 17114587355) (lf 1125988426656464904) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 90169349013516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261177481) (lf 3162411) (lf 135249460641806) (lf 110512261177481)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095822) (lf 981886985025830958) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1639378441600868396) (lf 11006910500) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316511015053) (lf 3490139) (lf 115459056353306) (lf 97316511015053)) (node (lf 16443154611) (lf 8855401009271242670104) (lf 16443154611) (lf 16443154611)) (node (lf 1098999269854716114) (lf 9150512902146787754038) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664576213) (lf 17248993398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119859250954395) (lf 3473791) (lf 1125997771565334578) (lf 119859250954395)) (node (lf 138001528610971) (lf 7896026205547059920926) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245066955) (lf 9372026965513663807564) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067163867) (lf 738665110243147784) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1026919682631073957) (lf 112162668904515) (lf 16375513196) (lf 1026919682631073957)) (node (lf 2105521) (lf 9150485872852442087464) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 1157560353560641548) (lf 1826977) (lf 1826977)) (node (lf 3293443) (lf 1125976880844406796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740957921293) (lf 3326259) (lf 9002704744784033169430) (lf 24740957921293)) (node (lf 1071961176731410598) (lf 7600815246673852039192) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 7896134300734210031662) (lf 5436465229) (lf 5436465229)) (node (lf 132507191861423) (lf 17248337958) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14228553884) (lf 3211625) (lf 801730900873592868) (lf 14228553884)) (node (lf 65424633258023) (lf 7600815248872875294748) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101266) (lf 1080973874214862920) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511223) (lf 1157555961688080488) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14832345229) (lf 711652308504789016) (lf 9224317890641246437426) (lf 14832345229)) (node (lf 12685107357) (lf 8043681222930297585694) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 8855419057754612645974) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 111059801817096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1035927981531660455) (lf 1135019264605519939) (lf 9224471026222716846154) (lf 1035927981531660455)) (node (lf 57730333745221) (lf 7527055302971760164908) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1044923633766301710) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 9076897039547911536652) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 4630814725) (lf 3490073) (lf 7748371179367729233934) (lf 4630814725)) (node (lf 101716168319113) (lf 7379382255796850196496) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314784459) (lf 9298077842039919706156) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098088) (lf 141297311383574) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43432789794827) (lf 3539273) (lf 127553416003606) (lf 43432789794827)) (node (lf 11879653521) (lf 9371729699350954491928) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1157560356110778418) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 3228021) (lf 9224317882944665042980) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9371846795140289593372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1144046259230720112) (lf 14564384921) (lf 14564384921)) (node (lf 9150697582724241866934) (lf 6567671468958578475016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 122606218076303) (lf 1116985074618228776) (lf 1098993765584617540) (lf 122606218076303)) (node (lf 12819292319) (lf 8855220874082240544808) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 747686057956655112) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711701987074490430) (lf 675616914483101708) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 909805195021025294) (lf 40134926016521)) (node (lf 7315267629) (lf 5829873772398985314328) (lf 7315267629) (lf 7315267629)) (node (lf 120960239378634) (lf 7600869301964008489006) (lf 120960239378634) (lf 120960239378634)) (node (lf 9150634525732254580904) (lf 1157540563290570778) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 3227987) (lf 6567788572444494970906) (lf 1187857)) (node (lf 1482805) (lf 963872585039921176) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 963872587053187126) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 13557309514) (lf 16309182643) (lf 16309182643))) (node (node (lf 50029725442059) (lf 3277179) (lf 134151559610406) (lf 50029725442059)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 9298276015816687157320) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 6051207670890045292552) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 24741763391493) (lf 981880382318731310) (lf 137452510462026) (lf 24741763391493)) (node (lf 1564857) (lf 927843789094633512) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1157509776025010188) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 747674508521160716) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1812045835) (lf 3309867) (lf 8781559984283183562766) (lf 1812045835)) (node (lf 7449468967) (lf 7895918115857467949080) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 1144016571611463726) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1157552658589745188) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559501) (lf 3440993) (lf 134150754304026) (lf 114910844559501)) (node (lf 12685058213) (lf 9298239960631389061144) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907539) (lf 9298122883533751631926) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641205941) (lf 141300801044554) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51129237069837) (lf 702640711203520528) (lf 11946262578) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 927843788423544862) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 9150548944137946316878) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578791643) (lf 91268592222216) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1368103) (lf 131953878499395) (lf 137454926381166) (lf 1368103)) (node (lf 614467) (lf 8855355982071061905448) (lf 614467) (lf 614467)) (node (lf 1810593) (lf 1157515273717448718) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 9396125708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 7453223278585886048278) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 8855193843688383250456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 9371873826633658515502) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 141298385125414) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47830836387863) (lf 3244397) (lf 1044925280483311652) (lf 47830836387863)) (node (lf 65424633159703) (lf 837764099160244252) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101206) (lf 1080976073238118476) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1684412239320891446) (lf 1157562558757945448) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696870935) (lf 1143997876692082712) (lf 9224471013028577312818) (lf 34636696870935)) (node (lf 16980091061) (lf 9298077834343338311710) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9298276023513268551766) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 130851011411976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241189) (lf 1080977167783411779) (lf 1126015363751706706) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 9371729710346070769708) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15638241445) (lf 1157555955648282638) (lf 15638241445) (lf 15638241445)) (node (lf 3293455) (lf 6567716508253387145230) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1237135) (lf 3277083) (lf 91268994875406) (lf 1237135)) (node (lf 8560118009301034123428) (lf 9150341744470226436112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128656686547147) (lf 9371873825534146887724) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835915945) (lf 1098966829831716886) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105863934074890) (lf 3260747) (lf 135249997512726) (lf 9961593105863934074890)) (node (lf 168228903354419) (lf 7896017195049270280216) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157712302146) (lf 1144016572014116916) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011731607728) (lf 1318980) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107210760) (lf 3277175) (lf 97867675353126) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 8855419025868775440412) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 9150503904843137646664) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 7748263089678137262088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 102266124656684) (lf 1126027458379579460) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 7600869298665473605672) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 17248092168) (lf 6376054863) (lf 6376054863)) (node (lf 140204578824383) (lf 9002686724887965515788) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10268844169) (lf 3326245) (lf 1098956382189158414) (lf 10268844169)) (node (lf 7315234829) (lf 7379400274593406222360) (lf 7315234829) (lf 7315234829)) (node (lf 120960038027404) (lf 7600878309163263246382) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943819) (lf 1157559254988521498) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3391829) (lf 97866870046746) (lf 26939175854089)) (node (lf 11363716799950966136882) (lf 9371846792941266337816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230546) (lf 1135009372893577270) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867061) (lf 17248878696) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1270064574955216906) (lf 3416479) (lf 8781596026274342125606) (lf 1270064574955216906)) (node (lf 12416524441) (lf 9371720695450234617886) (lf 12416524441) (lf 12416524441)) (node (lf 104575551798932480008470554) (lf 9150512914241415659596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854496202495295672) (lf 675614718144200712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315075283132653572) (lf 1144009971319988270) (lf 134154512400466) (lf 1315075283132653572)) (node (lf 1548473) (lf 1080966176425508904) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 10805673996) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 97865930522636) (lf 2105585) (lf 2105585)))) (node (node (node (lf 122891) (lf 3506477) (lf 9224317870850037137422) (lf 122891)) (node (lf 61026049777679) (lf 9297870665461944008728) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491791) (lf 7896107279136445759534) (lf 131406606491791) (lf 131406606491791)) (node (lf 1648386740367253550) (lf 1157560355171254308) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252833928) (lf 3539297) (lf 9224317877447106904090) (lf 7674638256168252833928)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 12617996333166656897046) (lf 9372026953419035902006) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298276040563618513108) (lf 1157562556744679498) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 102264245608464) (lf 137450899849266) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 1080966175754420254) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855771) (lf 9298239990318203011150) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372081034555501002938) (lf 801715507710803976) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 161631833489447) (lf 927851479636181059) (lf 945866979670638666) (lf 161631833489447)) (node (lf 46734412128261) (lf 8855364989270316662824) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105553) (lf 1157522970298957838) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 137448349712396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 801723201607843862) (lf 112711552868493)) (node (lf 3288702993) (lf 6420241640352802766872) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 9371900848231422787630) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017742) (lf 1157560355305472038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1252047977422454807) (lf 3244399) (lf 1107975676206022692) (lf 1252047977422454807)) (node (lf 135802102669491) (lf 7896026204447548293148) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 1135020368278290510) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672183) (lf 137449758998636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431771) (lf 1144000075715338268) (lf 884804) (lf 52231030431771)) (node (lf 1564735) (lf 8855419026968287068190) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 9298276037806919712880) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975676) (lf 8781559980984648679432) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 57727112224777) (lf 1080980466318344259) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983368) (lf 9150404810258172526636) (lf 127557845983368) (lf 127557845983368)) (node (lf 16577798375) (lf 1157560353694859278) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 6051225688587089690638) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548875) (lf 3277079) (lf 7748326143371455447054) (lf 548875)) (node (lf 92919941079177) (lf 1080983764853276739) (lf 92919941079177) (lf 92919941079177)) (node (lf 50032947060747) (lf 1080966176693944364) (lf 50032947060747) (lf 50032947060747)) (node (lf 1108016365787996326) (lf 1157522970835828758) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112161730035853) (lf 3227973) (lf 945838390623371286) (lf 112161730035853)) (node (lf 11879702701) (lf 7379481339386699038744) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 9371927869829187059758) (lf 14027448465) (lf 14027448465)) (node (lf 9372022478413690945710) (lf 1157540564901183538) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118208171548823) (lf 3408241) (lf 11006738468) (lf 118208171548823)) (node (lf 135801968418983) (lf 954865386053599260) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 1080981570796257366) (lf 5973385241) (lf 5973385241)) (node (lf 140204310323415) (lf 1157562559160598638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86441664369572614550798358) (lf 927828389891956766) (lf 945866977925742660) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 7600833269868454576168) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 141300800765985) (lf 14832804045) (lf 14832804045)) (node (lf 69827243729007) (lf 639588117464072204) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13745036271621) (lf 3440925) (lf 7453286324582622838798) (lf 13745036271621)) (node (lf 3154485259) (lf 981886983012565008) (lf 3154485259) (lf 3154485259)) (node (lf 42336231399437) (lf 9371927868729675431980) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 1157516374034399258) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3359055) (lf 9076707893861119770646) (lf 96217938927759)) (node (lf 133602945179827) (lf 7896026202248525037592) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954121427) (lf 9150548929844295155764) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 141302814277700) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393353) (lf 3449251) (lf 91266713419814) (lf 12416393353)) (node (lf 8120639541) (lf 6641584558137745408030) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 9371873840927309676616) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 78074452492296) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270361) (lf 1135001672419401772) (lf 1126035154961088580) (lf 270361)) (node (lf 1056831) (lf 7379517376979811090472) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 1157559253780561928) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 7748326142271943819276) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13490266249) (lf 3309863) (lf 9530343438) (lf 13490266249)) (node (lf 103365905588388) (lf 6641539518842936737816) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322920488879407095882) (lf 900822191733014574) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 62129722466349) (lf 90170758561828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 3473751) (lf 1107970178647883802) (lf 82209907429036952849072136)) (node (lf 12685058227) (lf 9298086838244058185752) (lf 12685058227) (lf 12685058227)) (node (lf 14832804051) (lf 9371864823832450269238) (lf 14832804051) (lf 14832804051)) (node (lf 1675405039931916340) (lf 16375881844) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102265185861787) (lf 3383707) (lf 97863783186482) (lf 102265185861787)) (node (lf 138001394393243) (lf 7379508364282998194206) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 9298140910026889052236) (lf 138003542139083) (lf 138003542139083)) (node (lf 207816154374234) (lf 9002704737087451774984) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 125906229469349) (lf 1135007169977540662) (lf 134155988795496) (lf 125906229469349)) (node (lf 1515681) (lf 7822320299542938452008) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 1157555955514064908) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 945832893065232396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 3227955) (lf 693636810550755350) (lf 1155085)) (node (lf 131403384938639) (lf 837761899868520472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065200782) (lf 8855355985369596788782) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507192058031) (lf 11140382753) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12080873624) (lf 3309923) (lf 801730898189238308) (lf 12080873624)) (node (lf 34638307680279) (lf 6715371533333206204444) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068499) (lf 954873084648259656) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298276040562678857908) (lf 1157560358258262098) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386186381) (lf 1080943082922860560) (lf 9224281861844227407922) (lf 103914386186381)) (node (lf 8389107741) (lf 7600959365160463040542) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 9298239993616737894484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 1044909887320522760) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282306727) (lf 1144024264971190339) (lf 9003056054142271029322) (lf 12282306727)) (node (lf 11953868503918561476612) (lf 9372026945722454507560) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925349) (lf 1157536164438687758) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8560235083095773691916) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 4630585349) (lf 3408153) (lf 6125057700878335901710) (lf 4630585349)) (node (lf 128104447402121) (lf 1144046255204073539) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175256455500754599946) (lf 7600977387255553949740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129453998121) (lf 1044923634303172630) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3424585) (lf 1125982378402545686) (lf 43432789811215)) (node (lf 11879686313) (lf 7895990173451506008088) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 9298276001523035996206) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 1157555958064201778) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282224791) (lf 3506545) (lf 137449960325156) (lf 12282224791)) (node (lf 135801968320663) (lf 1116994972639232028) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1144034164602814554) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968363734) (lf 5239505895649074839560) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 105014032031895) (lf 102265856221224) (lf 1107996566926999620) (lf 105014032031895)) (node (lf 12819325087) (lf 837765199477194792) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1157502079175065608) (lf 14832738461) (lf 14832738461)) (node (lf 69827243663423) (lf 8559928838321111941132) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40134925950981) (lf 3408159) (lf 9002812826777043746830) (lf 40134925950981)) (node (lf 19998801930) (lf 9372026932528314974224) (lf 19998801930) (lf 19998801930)) (node (lf 100344827939109294114897932) (lf 9372062976718496792620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 17248239642) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892968591) (lf 3539279) (lf 90170288537626) (lf 13892968591)) (node (lf 133053122248883) (lf 9371765728147973521432) (lf 133053122248883) (lf 133053122248883)) (node (lf 133055538446547) (lf 9372026952319524274228) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880243) (lf 141303753916484) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 3187075) (lf 127554489745446) (lf 1269787)) (node (lf 12416639157) (lf 7527028273677414498334) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 9150566955237920948296) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775554793) (lf 9002650693891923230728) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319065) (lf 900815587818102830) (lf 130855440597066) (lf 1319065)) (node (lf 466993) (lf 9150404808059149271080) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1157503178955145228) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 9002749775282748817420) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3195179) (lf 137448483930126) (lf 110512261243017)) (node (lf 3288719399) (lf 7526983234382605828120) (lf 3288719399) (lf 3288719399)) (node (lf 12322920488879339945998) (lf 1080966176828162094) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1639371844329504812) (lf 17248321572) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059469) (lf 3318163) (lf 127553684439066) (lf 114908697059469)) (node (lf 12416622757) (lf 9150548914451132366872) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 9371900852629469298742) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 17249026170) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119859250970779) (lf 3506559) (lf 111062620389426) (lf 119859250970779)) (node (lf 138001260109979) (lf 9371765731446508404766) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356819) (lf 9298276018015710412876) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067032763) (lf 90169080578056) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125355869667493) (lf 113262180548675) (lf 16509747308) (lf 125355869667493)) (node (lf 2105505) (lf 9298059825442386935848) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 1157507577135939598) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 111060070252556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3391797) (lf 9224065673668950442006) (lf 42333143965709)) (node (lf 1071953480082833550) (lf 7822176175558769311768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 8855364992568851546158) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 1157536166049300518) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116560313417880) (lf 3309929) (lf 11006410788) (lf 116560313417880)) (node (lf 65424633258007) (lf 7895963154052764991516) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176150) (lf 1117002671233892424) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 66528440148023) (lf 1157559260223012968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939724) (lf 783709902542848024) (lf 1044932977333436466) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 9150485867354883948574) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 9150666042126304673878) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 115457848393736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1384489) (lf 1144026463994478659) (lf 9224480033421971603530) (lf 1384489)) (node (lf 57729259970569) (lf 7600842279266732589100) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1157552657113350158) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 9224470992137856385036) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1171593) (lf 3522841) (lf 738668411462385678) (lf 1171593)) (node (lf 128105521160357) (lf 837755302261784592) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314800843) (lf 9371864818334892130348) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551554600) (lf 1071939182068506646) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3162443) (lf 10067214358) (lf 43433863667727)) (node (lf 16174686377) (lf 6715425574329711493144) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 981886985428484148) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191877809) (lf 1125997774183022642) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386419859607) (lf 3277173) (lf 1071946878650515492) (lf 963870386419859607)) (node (lf 9076626847213796245654) (lf 8855355975473992138780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 1135043458022473848) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957162926262) (lf 630578719186059272) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7010483411371519295630) (lf 1134999473396146216) (lf 1108000964973576260) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 9150368779262130241576) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 1157516372826439688) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889967) (lf 82472767504396) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 945833992576860174) (lf 40134926082057)) (node (lf 3020201997) (lf 6198808653873847435288) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 7822230230848925761582) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579047833768) (lf 1157552657918656538) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9346855575561) (lf 3277139) (lf 747682205102555162) (lf 9346855575561)) (node (lf 64325524299827) (lf 981886983549435928) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 981886985562701878) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 17248632906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 50029859659787) (lf 3309947) (lf 135251071254566) (lf 50029859659787)) (node (lf 12416622761) (lf 837764099294461982) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 9372062992111659581512) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360888) (lf 675614715459846152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139809902597) (lf 1080959575597277230) (lf 127557442535506) (lf 29139809902597)) (node (lf 1564849) (lf 954865386858905640) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 1157515273583230988) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 91268860657676) (lf 2105599) (lf 2105599)))) (node (node (node (lf 106507) (lf 3326251) (lf 9002920913168100835342) (lf 106507)) (node (lf 4228243471) (lf 8043492068447412797464) (lf 4228243471) (lf 4228243471)) (node (lf 131406606491851) (lf 7527172397661583638574) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 141298250907684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674566190327676371080) (lf 3473761) (lf 135250265948186) (lf 7674566190327676371080)) (node (lf 134702859460773) (lf 9372026936926361485336) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470487) (lf 9371909859828724056118) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641074869) (lf 1157555959674814538) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478020867438799962124) (lf 711647910458277904) (lf 130853829984306) (lf 10478020867438799962124)) (node (lf 1126003273486450842) (lf 954865386187816990) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003676356763) (lf 9371909873022863589454) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578660539) (lf 801715505026449416) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30239724216359) (lf 136351925076035) (lf 135256305746036) (lf 30239724216359)) (node (lf 680003) (lf 9298077839840896450600) (lf 680003) (lf 680003)) (node (lf 1777873) (lf 747675606019481614) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 130851279847436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000834017453136196747268) (lf 3375425) (lf 9076536757075279380502) (lf 81000834017453136196747268)) (node (lf 3288719405) (lf 9150341748868272947224) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 8855392014166615818286) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452463) (lf 1071947981584711718) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 3309933) (lf 90167201792036) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 837765198671888412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1135019268766662732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1684415537855774774) (lf 141303216980076) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882915351) (lf 102265050914844) (lf 13556596804) (lf 52228882915351)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9372081014206750490710) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 134149546344456) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727649128487) (lf 1117005965339246659) (lf 1099009158747635820) (lf 57727649128487)) (node (lf 127557846040777) (lf 8855247897879028072492) (lf 127557846040777) (lf 127557846040777)) (node (lf 16443547813) (lf 1098966829294845966) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 675618013994729486) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1368207) (lf 3293467) (lf 7748380186566983991310) (lf 1368207)) (node (lf 8560081976655523119240) (lf 837764098354937872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128657491853515) (lf 8855392013067104190508) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108608430249) (lf 1157559254720086038) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105864873598986) (lf 3293515) (lf 7748542320551616135190) (lf 9961593105864873598986)) (node (lf 168228903354419) (lf 837769596450029592) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846519874) (lf 7527172400960118521908) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818464106941382832) (lf 1056836) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573028833030774792) (lf 3309943) (lf 801732000385220646) (lf 10330573028833030774792)) (node (lf 3825655861) (lf 9298239962830412316700) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 9298077857433082495048) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393817) (lf 9224002615577585745928) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191210140627843072142) (lf 918828887084392492) (lf 130849266565188) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 7896017203845363302440) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 1157536164036034568) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388959) (lf 9224047653772882788364) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11342585993) (lf 3162407) (lf 1125977980356034574) (lf 11342585993)) (node (lf 90673421238059478307602444) (lf 7600761203478323494936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960239378572) (lf 7896026214343152943150) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846250187) (lf 1157560354500165658) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898505) (lf 3424597) (lf 7748434236359582302234) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 9371864807339775852568) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230532) (lf 7896107283534492270646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528305913909) (lf 1319020) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 3441021) (lf 11945934898) (lf 102815008792731)) (node (lf 16711622825) (lf 837765198806106142) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 9298086866831360507980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 9002686722688942260232) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681179164676) (lf 1144013269854871604) (lf 135254024044626) (lf 1315079681179164676)) (node (lf 1548465) (lf 1116994973444538408) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 945844441829752844) (lf 778321) (lf 778321)) (node (lf 3162371) (lf 7748434228663000907788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033287691) (lf 3457327) (lf 1044913186124136462) (lf 5033287691)) (node (lf 91277957943850287122137102) (lf 9371657641756916432920) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200842) (lf 8043681231726390607918) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1648379043718479918) (lf 1125990077601628196) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 12147990681) (lf 3162467) (lf 9224470999834437779482) (lf 12147990681)) (node (lf 31339772796967) (lf 837756402578735132) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 9298276005921082507318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 1157552661676752978) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020239958028) (lf 900799095143686160) (lf 7748542335944778924082) (lf 10478164998020239958028)) (node (lf 4094074909) (lf 1116994972773449758) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 9372026966613175435342) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 9002812823478508863496) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 161631833538599) (lf 963880277192015939) (lf 9002956974950468698186) (lf 161631833538599)) (node (lf 11953868503918762827842) (lf 9150512894450206359592) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1712289) (lf 88520216051726) (lf 1712289) (lf 1712289)) (node (lf 3383707) (lf 7748542315054057996300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552966797) (lf 3506497) (lf 97866601611286) (lf 112711552966797)) (node (lf 7583703085) (lf 7600833261072361553944) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 9150548926545760272430) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017710) (lf 1125991177113255974) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047979033067543) (lf 3285391) (lf 1125990074983940132) (lf 1252047979033067543)) (node (lf 135802102669479) (lf 9371765730346996776988) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1144027567533047886) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 141304022384748) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 756691603313459230) (lf 15972810820) (lf 34636696838159)) (node (lf 4228309039) (lf 9298239963929923944478) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 9372063014101892137072) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 9224317867551502254088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 89464347826477860678582280) (lf 1144030862041055299) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045320) (lf 9371765739143089799212) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257831) (lf 1125988427059118094) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 6125012664882062114830) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 141841429250052) (lf 3293463) (lf 693632415188598798) (lf 141841429250052)) (node (lf 128104447402149) (lf 1144034160575987779) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175256455500821782594) (lf 1135009372222488620) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1908841) (lf 10805755926) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453732493) (lf 3293509) (lf 1044917583901917206) (lf 918828892453732493)) (node (lf 11879702697) (lf 7527055291976643887128) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 9150666020136072118318) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1157552659529269298) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 3441009) (lf 130852890460196) (lf 12282175639)) (node (lf 135801968418967) (lf 963872585308356636) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 1080983769819512922) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323383) (lf 1157560360539963508) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86441664369572614550798350) (lf 963857187447791646) (lf 111057922768964) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 8855211866882985787432) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 141302814277665) (lf 16980353237) (lf 16980353237)) (node (lf 69827243728991) (lf 78074720927756) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 22541129293829) (lf 3473693) (lf 8560090969007209201678) (lf 22541129293829)) (node (lf 163830319906826) (lf 1144016569598197776) (lf 163830319906826) (lf 163830319906826)) (node (lf 59928551710733) (lf 9150666019036560490540) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 1157522971104264218) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3440975) (lf 9224281846451064619030) (lf 113810124972175)) (node (lf 133603213615283) (lf 8043600154838469885976) (lf 133603213615283) (lf 133603213615283)) (node (lf 119861130461395) (lf 8855419039062914973748) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443662515) (lf 17247862852) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 3473785) (lf 1125991174495567910) (lf 14563877001)) (node (lf 3825541145) (lf 6715371534432717832222) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 8855401035659521736776) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445950812216) (lf 7453124191697502322696) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270353) (lf 1144008871808360492) (lf 115462277578826) (lf 270353)) (node (lf 499769) (lf 7600878305864728363048) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1107974028146950152) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099197104318) (lf 6125057699778824273932) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92919001391241) (lf 3326247) (lf 130851414065166) (lf 92919001391241)) (node (lf 103365905588364) (lf 6715326495137909162008) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322920481182758551566) (lf 918836590242529326) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68726792233005) (lf 141298250580004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 3539287) (lf 1125984577425801242) (lf 82209907429036952849055752)) (node (lf 12148170917) (lf 9371873814539030609944) (lf 12148170917) (lf 12148170917)) (node (lf 16443416787) (lf 7896134305132256542774) (lf 16443416787) (lf 16443416787)) (node (lf 1675407238955171892) (lf 17248977012) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 119857371906203) (lf 3408255) (lf 1098976173398458418) (lf 119857371906203)) (node (lf 105015911276699) (lf 837769596852682782) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 9150666036628746534988) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140459) (lf 6125057697579801018376) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 125906229502117) (lf 1144014369366499382) (lf 135255500439656) (lf 125906229502117)) (node (lf 2105529) (lf 7896107275837910876200) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 1157559254048997388) (lf 1827025) (lf 1827025)) (node (lf 3260675) (lf 1098955282677530636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 15944059559947) (lf 3277107) (lf 84672461881366) (lf 15944059559947)) (node (lf 131404458745999) (lf 7379454317788934766616) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998050958) (lf 9298077843139431333934) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140203907735759) (lf 11141390374) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14228357272) (lf 3342691) (lf 97867541135396) (lf 14228357272)) (node (lf 65425170161715) (lf 837761900136955932) (lf 65425170161715) (lf 65425170161715)) (node (lf 122609976631447) (lf 963880283903017032) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 1157562557281550418) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 1116971880478695440) (lf 945853785531105330) (lf 121506572230797)) (node (lf 12685107381) (lf 7822320294045380313118) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 9372026969911710318676) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1107960283043233800) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15503532199) (lf 981896874993221699) (lf 9224416983027188301898) (lf 15503532199)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 945844441963970574) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 9002956940865608237068) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2483134469) (lf 3424537) (lf 90169483231246) (lf 2483134469)) (node (lf 97318121808009) (lf 1135043453861691459) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 8043699245025388494892) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1157552657650221078) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3457353) (lf 111060741341206) (lf 43433863553039)) (node (lf 11879686289) (lf 8043564126041450856472) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 9372062977818008420398) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 1098976176418750514) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429708439) (lf 3539313) (lf 8560199067492894195748) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 1135009371148746780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 1117024661466447984) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363702) (lf 5534653800828964536328) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 122606218076311) (lf 900812289283219496) (lf 1126010965704917060) (lf 122606218076311)) (node (lf 17114325179) (lf 7379481348182792060968) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 1157503178686709768) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 8781289767206029213708) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 9076599803072016171022) (lf 22541666230281)) (node (lf 19998818314) (lf 9372062961325334003728) (lf 19998818314) (lf 19998818314)) (node (lf 114912724082829) (lf 9372080991117006307372) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 1157536165243994138) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198828687) (lf 3162451) (lf 8560027925209495666714) (lf 113811198828687)) (node (lf 133053390684339) (lf 900822190256619544) (lf 133053390684339) (lf 133053390684339)) (node (lf 1744981) (lf 900822192269885494) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 137449758998596) (lf 16846315731) (lf 16846315731))) (node (node (lf 17044376608779) (lf 3219847) (lf 11140956198) (lf 17044376608779)) (node (lf 12416639145) (lf 7822176178857304195102) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195803) (lf 9298239987019668127816) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775554777) (lf 9224011622776840503304) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319057) (lf 927837185984978990) (lf 134153975529546) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9371765736944066543656) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1157507577001721868) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 9076536751577721241612) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294652559497) (lf 3244331) (lf 7748542316153569624078) (lf 900812294652559497)) (node (lf 4228243495) (lf 7600770210677578252312) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967755) (lf 1116994973847191598) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399271468) (lf 1157536165915082788) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316510998665) (lf 3375457) (lf 10335649818) (lf 97316510998665)) (node (lf 134702591025317) (lf 9371909843336049639448) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254355) (lf 8855401025763917086774) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 1157540566511796298) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 3539327) (lf 115460666966066) (lf 1286173)) (node (lf 855787295844221082) (lf 900822190659272734) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 9372062994310682837068) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578857179) (lf 6567788562548890320904) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 125356406538405) (lf 117660227125315) (lf 134156391448686) (lf 125356406538405)) (node (lf 9445588753034933305504) (lf 9371846801737359360040) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 725164211931660302) (lf 1810641) (lf 1810641)) (node (lf 3326211) (lf 115458116829196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42334217707533) (lf 3424565) (lf 738672806824542230) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 7895963151853741735960) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 9150512897748741242926) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485231) (lf 1157540564095877158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 3342697) (lf 909817289648930852) (lf 1237015)) (node (lf 65425170161703) (lf 9150341751067296202780) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 1135017069743407176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 1157560359734657128) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 102264782479384) (lf 9003056040948131495986) (lf 1302559)) (node (lf 12685058221) (lf 9298059819944828796958) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 9298239994716249522262) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 127552476479496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940786663461) (lf 963883575726948419) (lf 8781695129655400267858) (lf 26940786663461)) (node (lf 12101532535098593321028) (lf 8855220876281263800364) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 133056612319460) (lf 88520216379406) (lf 133056612319460) (lf 133056612319460)) (node (lf 3244303) (lf 9224479999337111142412) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1237129) (lf 3195163) (lf 9002749776382260445198) (lf 1237129)) (node (lf 128104447385737) (lf 837756401773428752) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398221003) (lf 8855364991469339918380) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361843598065704) (lf 1071945232067444758) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9961448981879765196810) (lf 3195211) (lf 130851950936086) (lf 9961448981879765196810)) (node (lf 16174686353) (lf 7379508360984463310872) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078758056002) (lf 1080966177230815284) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731804368) (lf 1157562555134066738) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 3211639) (lf 9224480012531250675748) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371864809538799108124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1144050657277231224) (lf 16711885013) (lf 16711885013)) (node (lf 9372058511608756486326) (lf 76974940848136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191075032088930599054) (lf 1144006672785104936) (lf 1126015363751493700) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 6715425583125804515368) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 10805641224) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889951) (lf 7453160222693544607756) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9740205152083120300036) (lf 3260709) (lf 78072573886478) (lf 9740205152083120300036)) (node (lf 7315234853) (lf 6420169582758764707864) (lf 7315234853) (lf 7315234853)) (node (lf 114362968260748) (lf 9297969756748374245422) (lf 114362968260748) (lf 114362968260748)) (node (lf 9150666052578913616040) (lf 141297579819034) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 26939175854093) (lf 3293523) (lf 91269800181786) (lf 26939175854093)) (node (lf 64324987412517) (lf 7600959361861928157208) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 1080966177365033014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 17248698450) (lf 2007157) (lf 2007157))) (node (node (lf 1270031589472165898) (lf 3342715) (lf 137450094542886) (lf 1270031589472165898)) (node (lf 12416622745) (lf 7379472335485979164702) (lf 12416622745) (lf 12416622745)) (node (lf 67626072629275) (lf 9372081006510169096264) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812229816) (lf 82472499068936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29140078338053) (lf 1116988373153112110) (lf 14093746258) (lf 29140078338053)) (node (lf 1564833) (lf 963872586113663016) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 88520081833996) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 747674511205515276) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033271307) (lf 3440941) (lf 9224281842053018107918) (lf 5033271307)) (node (lf 7449600047) (lf 8855148807692109463576) (lf 7449600047) (lf 7449600047)) (node (lf 122609439694991) (lf 7600959373956556062766) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 1157555957124677668) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850316) (lf 3490145) (lf 137449289236506) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 9372062965723380514840) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 9150666024534118629430) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 1157559258209747018) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164982626875817996) (lf 783705504496336912) (lf 134152364916786) (lf 10478164982626875817996)) (node (lf 1126004372998078618) (lf 963872585442574366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855819) (lf 9371927887421373104206) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134042) (lf 97865662087176) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1324087980348211239) (lf 138550948364355) (lf 137455329034356) (lf 1324087980348211239)) (node (lf 46734412161093) (lf 9371864816135868874792) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 747675612126429198) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 134149814779916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 747680006079299606) (lf 95118293082253)) (node (lf 3288719377) (lf 9297915701458217795608) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9150539919346505515054) (lf 5436448785) (lf 5436448785)) (node (lf 131407143362735) (lf 1157555957258895398) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 47832447049751) (lf 3342701) (lf 1071946878650187812) (lf 47832447049751)) (node (lf 101717107957927) (lf 837768497206820892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 981897980947415118) (lf 1777753) (lf 1777753)) (node (lf 136905775538359) (lf 141303619682412) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870927) (lf 900805692213452828) (lf 14093533252) (lf 34636696870927)) (node (lf 16980091053) (lf 8855401012569777553438) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9298239996915272777818) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 135249057988616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999399) (lf 1135020364117164099) (lf 1126034055449444460) (lf 57728185999399)) (node (lf 118761216090248) (lf 9150395803058917769260) (lf 118761216090248) (lf 118761216090248)) (node (lf 134155989721252) (lf 1157559254183215118) (lf 134155989721252) (lf 134155989721252)) (node (lf 3408145) (lf 82472901722126) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1368215) (lf 3326235) (lf 9002758783581515202574) (lf 1368215)) (node (lf 8560118005452542083208) (lf 7822194185559232315408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128657491869899) (lf 9298113870836938735660) (lf 128657491869899) (lf 128657491869899)) (node (lf 132506789388457) (lf 1157560354231730198) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671497359) (lf 3342667) (lf 8560199059796312801302) (lf 10671497359)) (node (lf 20535738419) (lf 7527091320773662916632) (lf 20535738419) (lf 20535738419)) (node (lf 120410953392339) (lf 8855355988668131672116) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011328954544) (lf 2105412) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10268893321) (lf 3375481) (lf 9224173768856100552742) (lf 10268893321)) (node (lf 3825655833) (lf 9372026939125384740892) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 9371864833728054919240) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 6051171642093026263048) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1318945) (lf 927836086473351212) (lf 134148204101700) (lf 1318945)) (node (lf 516157) (lf 8043591156435308150824) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1157540562082611208) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388927) (lf 6125012663782550487052) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13490069641) (lf 3211559) (lf 111060204470286) (lf 13490069641)) (node (lf 97318390243469) (lf 6198817661073102192664) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8855256906177794457646) (lf 1695823) (lf 1695823)) (node (lf 137454927306954) (lf 1157562553523453978) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 44531361882121) (lf 3473749) (lf 10335322138) (lf 44531361882121)) (node (lf 101716973740197) (lf 7822347312344609701912) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 8855337975369133785142) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 2105452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194837147) (lf 3473789) (lf 909824986230325298) (lf 120407194837147)) (node (lf 16711622809) (lf 7379481342685233922078) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 9371900864724097204300) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979483) (lf 9224047651573859532808) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447600132) (lf 102266795745334) (lf 137453047332946) (lf 1315079681447600132)) (node (lf 1548449) (lf 1144016571208810536) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1157540562351046668) (lf 761937) (lf 761937)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 3506479) (lf 9003056021156922195982) (lf 221195)) (node (lf 131403519221927) (lf 6420223625954293252120) (lf 131403519221927) (lf 131403519221927)) (node (lf 999913480378728590) (lf 8855337970971087274030) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1648386740299874350) (lf 1157562554194542628) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14295474329) (lf 3195235) (lf 747687702660694052) (lf 14295474329)) (node (lf 65424767508531) (lf 7379409283991684235292) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248672278) (lf 9372062982216054931510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618382004) (lf 141301337915474) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10537361549) (lf 927820693310562320) (lf 8560199075189475590194) (lf 10537361549)) (node (lf 8389107765) (lf 1135009371282964510) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 9372062995410194464846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 9224173752363426136072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100617059377319) (lf 1080973869248479299) (lf 9076743951245441122378) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 8855401018067335692328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445732885817342951584) (lf 141296774184974) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211529) (lf 8560199054298754662412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 94568470151309) (lf 3522881) (lf 7453286328980669349910) (lf 94568470151309)) (node (lf 3288670225) (lf 6641611576436974796824) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 8855513644349823500462) (lf 1157562554328760358) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1252047979033116695) (lf 3309935) (lf 111061680865316) (lf 1252047979033116695)) (node (lf 105015642841255) (lf 900822190525055004) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 981901279482298452) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421719) (lf 1157559260625666158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52228882882575) (lf 783713201077731358) (lf 16375513156) (lf 52228882882575)) (node (lf 4228309023) (lf 9372026940224896368670) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 9372081028500401651824) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606779068) (lf 1044909887589253128) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 89464347826477860678565896) (lf 1080981565829988419) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874766045320) (lf 900822191598796844) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577847527) (lf 1157562552718147598) (lf 16577847527) (lf 16577847527)) (node (lf 3522833) (lf 6567734522651896659982) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p39102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31d61dc88e30c721edc3da83c1245231d291ac2eb24f249c2914ce832452155c75b92931d9548a61dc88e30c721edc3da85d10b920f049148560a4631eec3dc860d0c1e335a6b6c60d0c1e35b2914c6af2511484649788b098eb0d3c3ae49a992322262471c7b70f6a0f041dc89a911c61d743ab86b1069d2fae1f287bf91061efc3dec7bd000d270600981be91c7148c5f588e3138238e47708ea900be3bd45c38eff0be217d47758e57246a07cc11b80131887213c0dd87c510692e1e1ea84b5252120ee3e8883a9383074c4e08e331d46017c1e891fb244927060e983b9079609ac2e887bb0bae27042658c430be6094c5c38e3b1c6e38a471a84b50d1231d2742d20f0451310e1ea92310bc22e1c47092291c461f1411b884f04512e1e1ea921093830f542f885f524220f041e58245078e074c10d87bb1c6e388c5c38e3491c7238c4e085d117d6148c4d481d30f721ed42eb83cb078e0ee413585ef0d461aa435884cb1d260c447428e8d1d223a0412984b5188631ec3758c76970f07cc11b8689170d238e5f58eb70f6e17ac94585e30f7248ec471449b87aa126a953d26b1095238e1ea852311c63bfc94884b51d51238e1ea88e3242238ea471c3d50a46178447088e30f8a1f2442788b5254a480c71452a587aa4a92457d243115d4a9625a849aa4630f5471b920f24614a2e4d487b70f6a17ac9455237800e48dc0df4cc98cb2195466452998bd6178c3dc87b707aa4a9424e849b099a12bc36d92a705424a6443352a78f721ed416d82eb0e223c1a952c5eb0bc61ee43db88b70f9a21a414f82b30dba3b1a951c01704414a861ea86bb0d720a7c4e1849aa53f233445b529d80de370a946c3d50d7e4a4293fc8fd116927065f582990b92074c2eb83c707724a3435186a9062249fc77282eb09d62704941527fa4fe3c1c949c3d5250549fe94981d305320ee41e3831124fd4a6e129822aa4ff148c93f92998f92238c94bc3d50bc149fe1ea87b90f6e219c45a829d24fe126a621c3d50f721ed412985e11886310447186e90f9222d424e52958bc220fc49788dea5270bac765529189364a3e45a87c924dd4a3614c89a90f6e1ed4945c3c107724a261a78758938f0f5424e82a1138722dc466886884b7096c0ee49c18f721ed41ea89c3138e27043748ee497d726a43db87b50d5e155c5f58758a50f24bc431528583e6076a941c2eb24c3178493082a0a5031ee43da83c707721c3438784e9061d49fe35e86bf19b949f641f87c110c60a8293bc2e924ed49ee2ed85d707ee18da93cc1dd240a218a93bc29d24eb218c3e0883f03b549ce1748e1ea4e30bac150526f91c61782936c86124d724b44195269a4ce49842f05267856e0a7a3f2c92d0fc9493e1e9924ea417482c44c52658f721edc26386daa4c7178414f926191c6497e47e8866a443102c909c007113224643e14ed5807e03625f5c52307820ee41a78beb0bc6488471c8ed500be0f4c77a9213046248f6907822ca42738e402f923d045a214c3e6889d2426492291ec237247a395a92ec3d30842368c92452578bf63c02926c6ef191d49261e98063081549163768d5ea45f1ee43db82c90db9486e6d1840c97e31eec3db922f17e12fae1dc81d3079609ac29185db0ba217bc90d92490be610cc926924507820f2c12287bb0f6e3b4c5f58e4ea48b491492b925b90a64966466889ca49b0f041e582450f761edc7538e4717d7094c5f5524983a60ee41e5826b2492493292bc3d100c6102c2118ebea493094c922884f0f8a2384924525587a6108c2055249a4aa1ee4924860b24823b4292ac7bb136a1782929c06124a30f4c211924f9b46102a926c253248a492e42687c1107e0762924c9b70bc149161299203045e018c717521b9daa148c77a83d300c6368c205921388463aa26d1d21f113126a63db87b50bda18f44d4875b1d7e484c1e9852303a60ee41e5826b0bda17a42f2921b11be23843e087c5107e213c44c80630816492412992451b454926917822aa48f2254921c92d1105486e92092129b47074c1dc83cb04d61eec3dc921b04a237cc0ed81ed0c5e3bac0fc8da2a437486c92152458f721ed416d870f1e020bac1588e8ca487018c1e9884d112e08ac205922f8f761edc32286471911484e7178ed504a6484c917523f802a3672917d2010bc1484e47092098f8a213c9154beb846e2fac5f8cbf10c822fba4d4c1d307720f2c135863d0bda17a43dc87b524121c3c91792131daa3b641299203109e1f1447085e10f721ed44d489bb0dd626da909c3c107720d3c91783d300c2484c91f524187a6178291fc5e51dea178447087c5109e08b491a8231247b0b1c0e8523b85961b7291cc1bd000e48de419892d0f7948d6901822d246708dc72b5231a4063bd2917ce2f245248b61e99226a4130b6c904522b80be08ba914c2531c71489e03192258bc2483411752239232213a910d201242238b290fc7c5243b23842f04c338f721edc6198c6f0d7631c290dc7c1107e077290cc70d060e13b290bc2531d85485632286471aed484e1e99211a406483e2f0920d909e482e48c88e0a41338b49048ec29b4700546d1520984a6480c0ee9207909a4816497883ea407017c129822ea4030f4c75a51ff84a63baa8fec6030e1d47ee77082531cdd125e1ea8496a3f311e4140860d0d19) (ReplayFast.packedGroup 6 0x28dc0478a3c84ab03bc04481ad23da13dc2e285cd0bae146428e851f0a26065c5958b6916ce2db456f87b101ba2d1435e832504aa13642b8857316c62dbc1bc83cf02da0dec03e8b3706b61c9615e83af10da24ec43b44d98f6212f445d87d311a224842e084d90e4d09561468287166e444c1ad82bd10da1f4c43b8255075d090e0b8812d01de0094013808904861cf439283b307764c3c1a9930a903304ec45987ed92322062392c023004a03bc98681710052002c004800d034e02f401382430e4a292c51f87ed076a0ec499790f90432088c2fe862b076243e452c83b10e7a04b45248389071e0d541538a4714ba1c3c37590faa1f31cf409682c706aa29223f6c023004a4c340a780e5265a1cf409687ec9c8b391c72283ce8fdb0d4c52447258e7a053c07791ed09ee17342eb85190a3a147c289931301d62cac5b48b6716da0ec41da85750f621fb4111860721f21adc25e88bb0fa6234449085c109b21c9287cc77d21f21ae45b747ed8e7a04b41638355169d090e0b8812d01de00940138089001a002400587ed04860ecc987814f263a0f0c1dd83370676091c0e48fa8a60f295c24692bd8c521a7a121c0230016002400681a7017a009c0128029257a1fb4077930d260e05c41218a3f1496053c0738fa90a2a3ecc10383faa65f053c072532786920bfc35882b08487053c07791ed09ee146428e851f0a2603ac5958b6916ce2db42ba87b104862cdc1b0932684870ed41d88242a60f05c40449306a65718ac39d5307829e03bc98980e526564c1c996c36714914c1e0969306a65703941638fa8a6530a341b782438382090a989c14f01de47b498984f70a32147428f8513166e2da45b38b6d06c215d43d8932782ba208c41287d30faa234445e84d10971397672e8e5f079d4c960d691ed0bae0f3a991c15d057a2094492886ea6431aa42f7530d825a02240d48195025a4c3298fc1c124b70dbc16c47ed8fda05c409680ef004a009c044925b07660eec987834f26154c7651f931b866a039298ac5fd0bdd496e92d814f02e203bc0148025004e02cc011807f025a022498a931987624c5e1da8244a62b4c3c98980e5147e0dbc1468244a62706b48f685d70a3214740758b2b26230dbc14683cea4b7053c059925b00fd4c3e0d48194a61b0edc0448197071a0e5c2e285b723da2a0e558808f15054c1e1a79307032a292497a8b4ea6172ca419d8a48a61320a41d787d910f94c1e0d481ad14914c162c58780a6071e6c33e525b8fda008c0448027004a00a4077812d02e2053c120930324b60ecc1e282cd032a039419d8b28a6070d3c97983b3222e070459592f5147d4c0619880e4a5f30e241a7525ba22e070453292f5176148461668203039d445e072925b01d5444e59f92f514851fb63f6814f02e203bc012800b0046000c97c85e70d5a1ac43599301222e444c26b80fb093a48444005301858e039407581cf25ff0cec92d52fb91fa214297cd2f9001a002c87652f98fda05c4012800125be0b6c07c88010f82205c09d52f1858e0aba971c1cf01ca03ac101925b8a3247b287bc2c701c93abe204925b04591fb63f6824b257a053c077800d0016008c87b86b121fa1ac489385eb0bce3abc15292f09d5f449c75781eb058e080c07292e301d543de3f692bd029e05c401280b3001a002c000807f04624bec97c824b05620da486f825921ee0914300828d03d54bf630081eaa5f7053c059807f046205c4012800125be4be616d80f910021f04426822ca5ef1ac42f752f5835a147409551ed835a04aa8dfc38b06a51fb60a78171004a02cc006800b000201fc1188227109a1f043f68801013a03ec07c82db099a10fc29192f523da14cc97b86b10d6646fa97bc4ad055a0b1c88052f5883e17b431e82ad058e43f28f6d0ff25be1ab435886b323da135c8f052f383520e340ca52f183ca073a977c60300414bb6908883ea5d726a445952e9800204ec3a1881d1f5f233449a4dc98bce1ab46e48faf058e03ac07281cf0a320cec09552e786ca4b52972c5ff0bdd4b8e28c812aa5c324643f744d58f5a16743c944d189aa13442e052df858e0ab296ec7950bfe1c5a96dc6390bdd4b663d685a10f254b5e3d68792a5ab1ebc2bd83af02ba21dc969c93b10454b463d9868d075e2424485887aa59f1ebc3d9864aa59b1aac25652cb8006000409d881b0f92226c20652c9923224c2963c5f50bdd4b1635685ee918325144604903920622964a288a4a587212c478c92d11e14b0692d9248a57f0b5c0e852bd804e094400192bba52a07626adc8df0bc1319e421880591fa20125f8c7bb0f6e1ed46b086551ab52ef63db8bf118cd2eee3dd87b9177a2ec43048bbaa5031aac94052b980be4abc91547c38f86001a95bc40d256b496c11747d1908e12743e888b8a567016c958c251045d4ab6907922a907b49ac41e4e2d802a08826b6c7bb0f7235b263ac7d110a9238e47186390f6e1ed463a86b10eae38b495683d52402155c75b52ad8c721edc3da86b100be1d5c29192ad24494abe42987cd800e1f2e3e687caa55b1eec3da824b04a21a046f1843f08b2486c75a52ab881a496c91552a98fa2211a63ac8e30c72074c3dc87b70f6a31d435485ff0eae4a04386870f0a46133416d8e83138e3ada945c1710276027440b9279925e1fb2914d27d03b9)) (q (ReplayFast.packedGroup 6 0x208c41287d30faa21dc43783af0e920ae417280f905421e4e94388008e932e8c1c08b96892b0e7c24a8af115da2b9457786eb09fa09bc32883fd0f26181c4a4872909731f54491449586ba2e7c5d08b9d0ade13f4216c15708571704411893b11a10bc60d382f108560d740aa8823104a1f4c3ea887710de0ebc15c82e5175e0e145c5442b95d6023c57042f19712023c5cd413f835203bc8f684f70b8a17342eb85190a3a147c2898197033a0e34178813f19da1ec46728ce719d2090e2b4824285e30bc45d843a7a6120552178c0eb15fe0bc40aa8823104a1f4c3ea88d1117a33942ba84b919ce33b43d884d085e30ed41d883a706ca0d846728ce719da33bc5ff857509b2070435b821905b24c9c3be42438b2612520cac1a7017a02ec013802502e2090c0ca808901de04b41d9930f05e228fc19e8a590002002c19a8a45065e291c09b88170f82200407d84fd261628cc1e383bb063610ac11e86b70d7a1aec5288a5b0b121df43a482ad069d10ae0d380bd0176009c012802902e2090c0ca808901de04b41d9930f05e228fc19e8a59066a29145258a3307760c6c006802300020d6c52081370ace205c52687c1100203ec27e820b14a21af42b884d884170f0c1d980890a2a0eac521808f149e1204010820b07f90eae0f0826885e30eec18d812d001a002c000833706760cc419f8adb164e2c9459880df165e1af4281823d06b62c8c09b8567102e2cb43e085711002136407d423d8f620af443687d310ee24841d782f10e4d0656215823d07720ed41d88171004a008c0058009001a069c05e80bb004e00a4096824304aa065451981ab149628fc0718a5110b629041d58a4d085a0d8c49f8a5b0b1e05b2216c42d260d24fe05983ab0046002c00680250052069c05e80bb004e04b40b8824304aa065451f842b10b6020a1d5c171004a008c005800d034e02f405d8027005204b41218255032a28cc51f823d0856038c5288a4b01de02241d5893f149e00840f381e1001a008c0008a49026e0e3c40b8a5d0f821eb440080fb0b3a2d8c243845f08ca10441fc86290cf924fe1da837b1496069c047911307220e640f08a4714ba088430386290c56295c52c865306424b421d5c023001600340d380bd0176009c0128029025a05c41218255032a28cc215823d076206ac2c68a3f10b629040718a510772292c077808900020eac1b18a49026e296c1c4838f0716205c5238a5d22261f040478801149e03ec01084cd0dde16740f3893f16c716a452a8569092924fe24385df0a361c5498282d721f5216e0e090ec8acf06ac2c6807d02d910ae011800b001200340d380bd0176009c0128029025a05c41218255032a292c077823d148a2284889808f149e12041dc83b5076228cc0d58a3f085629041ad92bd14ae2d8c986816d0b121634528842d149910ae11e83b102e20094011800b001a069c05e80bb004e00a4096824304aa065451981ab10b6294449f816d0ace16342158a4c927f05c401281950046002c00681a7017a02ec0138029025a090c12a885b14a208f4519807d149a15c4215c42b127d125627c84950b8212e4965c8d1117724ec45d493f86f60004524813707120e3c40b8a4714ba1f0418e87ad10020ebc07d887d09f2167446bc7d911ae1702450c38b149110ae2b8823d06f60654011800b001200340d380bd0176009c0128029025a05c4121825501de00041d58a49026e0e241c7838b102e291c52e91130f82023c40080fb09f2167437785c1119e23443ee87d3128622843c7842b0a6e4b2a42dc023001600340d380bd0176009c0128029025a05c41218255032a292c28a823d147e03bc0448001149204dc1c4838f0716205c5238a5d22261f040478801149e03ec2408021099a1bbc1fe81e70c56081c38a910a90b30d8c42d423d82e20094011800b001200340d380bd0176009c014812d048609540ca8a3310b20dc40d58a4b147e03bc04480e314a224fc520823d079e0a1c889808f16de293a216c5710c8a10b25b7c481004208241fc48578b8a117a11ec7b70f721eec52d8a5914ae15cc1b186b90a06190c25e823d117a249442b493f86e20a340e08e44914717d40e8485982e20094011800b001200340d380bd0176009c014812d048609540ca8a45149628fc519885906b20dd41bc81691482296c42d8a4d090e228c7d483ff0c460742451c4f70a1e146c28a8a5314b2294419286bd0ae6136242dc5770c8e10b611e842d10b623644514859834e02ec01281710486008c0058009001a02f40138029025a09540ca8a4516de28cc0d58a4b147e03bc1e7828d052a0a1c5208a5722260d6c3d9808f149e2d8c986816d0ace16242c6858f14a2293452d86bf0c8e08f43b98859121624fa986c1ab02d64c325b1c7b306b600042c885b50b5e297452983850caa2d8c997c31d0dde4cb61d792d7263b21d4989c94512854c3624085df21f314540744b6f801600043d587b50f6e1ee452e8a5b14b20d7c35d8325057a21b43e98877075e0e045b1c13701f2205c5a2c92f10011c9635d8724832b008c005800d034e02f405d8027004a00a40968171048609540778089035206540cb83970b8a171c2db8b45156f2a140478ab6968b008c1fb4ac78dd61bbc5664a939526023c5634b379502023c5504adf87fa28f61038020946f) (q (ReplayFast.packedGroup 6 0x295c1c086eb06be194c26892d8892b06ac3dc862b26560f3c11185f506ea0742216c0ef165a43e454043a78ace293212ac1ab06d60e241e7413f81de069c8f692f501ba037c27b85c50b9a175428f851304aa022c1d38287092a10b41c8813e892b0dac1c59324885b32bc07b8ce6874f069c24a8c5918b630c463086bd064a1ec426c82430ae2317462a840f0572057c21c42b994ca158212ac0ef23da144c28f80df25ea053c5b48b6704aa2db43d8824316d605045a7415781f206540148025004e02ec0d3800902ae0c6c15c83a714ce2cac5748337067e05f45cc8a4317950e9e18d833506760cf454b8a4b14762d8c55c42b982ae0f0c1d9831b01f206540778025004e02ec0d380890012002c011842d057228fc51a808b02fa023452f8a6b05ca0e9c1ae8a61065a0ce4531826f01ee19e4537850f0b5e2a4c27942e589020f1c1e187ad0f621ecc53c8a7514e619e4312869c85730c6c0d3851d066e0cc419f82b902fa023454082e4971317cc0e74aeb87760ecc1a7835315b71ac415642e597362f745218aea85732b6c5928b31164e0d743d88155104620943e987d510ee21bc1d782e505712d8e0be8a4386ba1ec41d34a37811e0234521442d82ae0cec98d415781f206540778029004a009c05e81a70012008c0ab8a3714ce2cac57491ed02fe13dc28c851f178a2f2c2ba87b1085928de0ab80f901de0094013802325ea28fc0468a3714d52cfe1c583ce95c70a141234a8189020fda51bc0ef25ea2b8a0abc0f9005200940448157146e2a04525808b150a0a1c0a28adf87160eaa540ca81146e055c07c80ef005200940118ade966f16a42ef4adf81ce05141c58adf165b2cb45274a81950228dc0ab80f900520094059800d0016008c59b8b63028a0a1c004800d06ce2cfa51ec287147a2d960f0821896c703bc5968ae3149d2cfe6db8db9079d2b7e2408ade966f01fc14681c106de391234fc7bb0d3d2cb6047808d22252bbe24385a91505293e527808b15112bb643b83ae95cb1784906822a95c712040738adf8a2a0fda51bca81032a0034004800b146e3e8251eca3d03c2088251bc0b3146e42aa557c1c104892a060ab80e494ef1a2432e453d81ee2a82178ca4701162a020abc0f9032a03bc01480b301120034004800b004647b42e285d50a3a147c28982f102ae14f453b8147028a0d1c1c48aaf0e223ee47e482ed198232f43748cc2955f0204541c40f08bd29de24a838b0289299625384a90d5e159229ed0ab01de02cc5324157804603bc8f685190bae06b407c8195004e02cc006800902ae03ac988807f0a7a0034004800b1f520acc006800904020b1c7dc92771f6514f68f6851901d614f49924157a3da14642eb81ad0166055a178c0ef01660bc41c781452156299688b8fa1146f070403f42f1a3da14642eb81ad05e203ac988807f23da146407585130a3e175c2e28147028a1d541b387a50f4e1b9c2ff8a370e260a8c1a84a379b920d4229ec3670289125624a808f011a2cfa24acb650116315a178d1ed0a32175c0d6815781d64c4403f8fa081f306540778025004e02f4044800d001206a407c849507664c3c0ce85b702ae04f41788a6489a34c741d742f187860ecc04483ab1505055e077808903520ecc0ce85b90b6616b42e18591078e0eec0d3931b146a29e45388a6f0f5a15bc121815714da208441187dd0fa6232446885c109a213f429e8a750e7a1cfc1788a76892b03e40778029004a009c0448023092a0e4c1cb8a3714ce297c0478a6b0b6e120423292fd004128de24a839b072e0e341dc83b501f203bc01480250112008c51b85b715be2aba570c1c104452b7e240845f08ca18ec01081e7257a19f255bcadf216128de01280f9146e1252549c71125de29f638786ab09d929ee0af8fc8946f0e5c1c68a828efb117c232863b0cf9125607c81a901de00940138089261e06742e485b7092a04f43be4a33a5de1c3238ac63f0bdd1c4638885eb0e291df63be8a64927f0c3c18b88178d5a0aba09fc817027d1df63be82871505205e15786ad03ca0c5a3bec161079d12560778089035206742dc85b30b5a17242e1859101f206540128027017a069c0068009092a205c51a8a7914e229bc3d6856f0486055c536882110461f743e988c911a2170426884fd0a7a29d439e873f0daa299453b83670ef9205e0778089035206742dc85c70b8a03e401480250046205c3d687c110022aea40bc023001202ec012802901de065407c8495102e022498781a9033a16b40a5485ba626208240bc089035206742dc85b70b6617242e385c50b22069c1b383cf051a0a1c55b8a93146e200440b836102aa208441187dd0fa6250c43b885b166e0a8c189830f06a2180c354870c90b70e0456392d7075e09641908a90902f29ec0478a7c900318ac1fe47c18f5a1ec456b47498fb6236a24ac0f901c90bc6367877c827f077c18740f9835205bc0ca80ef0052009c05e81a7011200340048023027e0c6c1d983c3066e0cec198833f261e06742c885c50b8e16b42d985b70b72125407c813d01be2edc5dc8243176903e60138495032a00a401280bb034e00241788b9915d20d7407c8154892b1eb43d88be685e306540128027017602f40d380890012002c01182f1092a03e40aa8af115da2b8c5728381265e194413740f98016) (ReplayFast.packedGroup 6 0xcac1928baf155a324c0e08041044529be3dd87b90f6e29b62f886db0bd618b2534c64107ae3a9a52eca5d0046299e2ed85d707ed29863db87b519c20d942bd87bb19b611f414181a70f72337c3d583cd14c1298e3db87b519c20d942bd87bb19b611f414181a70f72337c3d583cd0d72140c530c72b1242248c3e987d510461fe4469815b018617040968179011203e45a64a5f818e1fe43ea880f0239060607787b70f6a33843d585c9079a0ee42bd83650b82056c1d78181025a06645a64a5d8f6a1eec66d87b719c2176c2e88ebf0c8619045fe8cc5087a019403d807d14462bf40d382830af60d9452c87f70fa6208c0ae4a5b847a007c8f64a5980ca01ec51181a708fa031a52bc5371d9d29561b2857b0e561dcc529c92114a324ec49c4a4f81c22ab2526c5db079a0f2c03d80da94971ae428185730e56291e25d88bb12412916444883b037d290e3529264948320f40ed4a3f9072221e4668886902b1f6c40a4a3d8bda17943dc87b705ae1b7251dc01b23d928de2bd815c946b0f84441c5e11106228649688dc8d07370c11a8e548d031a0c2f48680863b1abc18e47c18d620d34158477d8bce0ac234ecef504a639ca338c5f50d4e48ba2b8c49d0a7b001c45a88fd0f8d13662ff867a892b0d340a2442d82be062c0a343a7a44622ca1ced29503b90c763db87b50eae156c471431b85d248a2178c3cb0772007c00d826885cb213c3e288e12481090e1188ae4847b0a340e0821884172bcc1b18b0e832b121c1fb417f885605720abc221043e0a34451413f8b921ed43be40f9877217240cd40298052009401380bb017a069c044800d0016008c07c8157027e0c6c0bf8195147e299c045808d14be29ac172820b14da2a0427b850f0a3629bc53a80f70486298c538832d14c21af426c857115de29a2105c481078e06ac07785890a2a177c2d7831c832b03bc0448195065e05fc51b82f1149e082c04580f7150a2a342878a80841705fc51b8a4f065e0bc419e833507760c6c07781a71496291452c87b12616082c52885030d7a08f41ad8a411502143c529824309b229542b88141074d05fe1e183bb0636069c19b833b06620cfc1ce808d085a2e645d28bcb1762037c5e285030d7a08f41ad817f170510b619f833106760cdc28e80df15020f0c1dd831b17ba2e6c5d38bd90a061af411e8bb306b605fc5c2439d867e0cc419d833707860eec18d8b25164e2cc406f930b165e140c35e823d06b62c8c0bfcaeb02be091a09fc15701f200a40128027017a022400680090016008c09f817f147e299c045808d14be29ac0778a810a1e0c7653780f714c607a4010417f835603bc0d3808923da4bd406e80df09ee17142e685d50bae147c2898b2b17322f145e58bc70116023435e87b1064a03dc1218b8f178613645d28bc90ae615c41c88bcd17820de420783cf08c60ae4142867904be057c0e48317061e3eb43538a32827f055c07c80ef0052009401380bb017a0224006800b004604fc0bf8a4b01162a140cac1e1004105fe011800b0012003405e80bb004e009401480f902ae04fc0ca80ef01120c741ce817f0a1e28f404580ef01122a3407b849505e105fe046817f01de069c0448a35085a1eac3db87b901c614f43388ac3158a2afc28188a08a7b20043dc87b50e2214f45528acf158e295a29ec7b90f6a176c07780f7155a2aa43748a4d156d10b61438371035603bc1e7838b14760dc40d58287079e0e64077838b07221a743e0853d090210b40718ab301ee2a8c1218aa68d3b1a7451dc671156128d60778a811659228635c85731007170496584bc873b022451e839c8fdf17043c79313119d1a76143862b26561b2439c822103c61c5a1cec1a7016602245968a810b8a17342eb850f0a3614545298a5914a21ec41218a550fde125452c8a53148e1bb434e839c8fdf0dc40d58b6f079d0e76388839d0282431234ec4810d3a29ec3cf84648d3b12041b881ab02da0ae4207808308ca07043cf90b0892b0794010442d835628ea18ec0230016002400680bd0176009c012802901f2055c09f8195034e0224216817d011a1fbc24a84f70bae143c28d8515100614f4400828703561a745528acd15920c7435e823d15660d6459f469d81ee2aa455187b1064a1af412184d9154e15c45778a9e8a7b2b04400853c892b0a1c07788a1092a1a743388801035628d45528acd15660dac1c583cf0f6a1c4456786eb14ad28d607b8aa9146a290c3da8aad0e221ba452bce3d149b057c6e54a4383560f3c1c58a9c9477160c59b4a35864a1ec41ac8379075e2aac43b86bb0fa61c9643682bc892b0a1c0d5880115420c7451a849515861ec4558836b079e1edc3928ac4946b0e2c55848a181de2a643388803953603dc54a8801872228d2338c4810b5e13b427983fd08ca1aac2fd86230ce217ba3f7c08b01de069c0448b2d14fe2a0427b850f0a3614545468a9115161ec419286bd04861364547857115de2a1a392c35f0e491a762408800885b008c005800d017a02ec0138025005203e40ab813f01122914216824b050e228451a8a470d3a296428d84948d3b055c0d580f9004a02ec0d3800b00020c9434e8a49013a0dac3f783cf0f8a1edc4018a5b01f60d7c35d84fd047928d614381df04d11a7619287b1035629241b583cf0f6a1edc3dd8a5d14b6)))) (q (q (ReplayFast.packedGroup 6 0xf041248c150c861a0a025c7b50f72353c3db8d510f76352c3fb8bd70c16012c60a81cd0c8617cc774404b80960b5c539404b94e6071c11882b30f721ed46a787bb1a961fdc5eb860b13da1edc6a88a590d7234fc1be8ee90eca1db477987c5009631a453f86390bde1ac435486af1d0e3bbc76e88b50f9221441144a7f87960ee444cc26b05030074137404b8f721ed46a787bb1a961fdc5eb860b009618e4775825904a637b400e8e708097092c3dc87b51a9e1eec6a587f717ae182c6c38a7305020ca402580650f6e354433e8eeb04ae038c96a8b168f8b1edc3da85e90bd61d5c2f0852311c21f144278899045a492402f8ed10aba38d21bec7b50f72353c3db8d5114b21ae469f8a73038e012c3dd8d4b0fee2f5c140832900ca0f2c1e383b914f618bc2fc85fb04d631a434e876d058e038c1888b170302068c1be92d494b329cc0e387b90f6a353c3dd8d4b0fee2f5c3058eed14f618bc2fc8a5894e71ee43da8d4f0f76352c3fb8bd70c161edc6a88ca1039e1aec2fa85f31dd929363168a378bd61b723fbc04b0f6a1ee46a787b71aa21fdc35d86b9194234fc0e08a2b81c602123fbc04b00ca06c43dc87b51a9e1edc6a887f7145628dc58b80850af60d940e08ca1064a068c9914a3780961ed43db8d510f76352c03b8a4c8fef1ed43db8d510f76352c3fb81c1182a190c16b8ef68fef1eec3da8d4b08fa0a0c0d3804b00ca06c43dc8d4f0f6e35443d58ca106be0c945398abd057a21b443787d30faa1fdc43b882501860ebc53f8a37162d29fe04487b90f6e1ed41e6815f01be03e413e8b7502ee38ea539c7b90f6a353c28583250f6e35441af87bb1a9611f414181a7009601940d887ab0b920f341dc82bd10da1f4c3fb880d10ee030c08c83af011203bc0be819d16e9012e1e583c1048e012a538c5db0bae01141fe404b80961ed43dd8d4b0f6e3544526cc150c863bdc36fc5f5257d012e3da87b91a9e1eec6a58a710c12347c3058bd7009628ac3db8d510d761ae46508d3f0382305436f8a4c8097176c1e683cb0096036a538c7b90f6a353c3db8d510f76352c5388ca1150229cc0e08a7f182a2c5c3218ef701c61ae469f4a7394e617cc1e583c1048e0732540c7b514e20b5c6504a7f8f6a29c46508a730f6e35443dd8d4b0bb60f341e581c1042e305406d86df145529ee2f987bb0f7217f4103862e94e329cc2f987b90f6a353c3db8d510f760f1c1dc82b30d7629c477b86710dba3a2c2f586a10c5e3be41038a7594ea39ca538c7b50f6e35443dd8d4b07960f045384a7586220bac0c04a7387820f2c3da87bb1a961edc6a88ee914e3190c1238c14916b219c45a829d0dda1262531c88307c9297646e85e094b71784905840894b33bfc3da83cb077209ac73c825318d1293e51f81ba949b038c58b4a23904624ec40649078fae2422447c01d01b11c962858a548dcb0f2c1e082448dbf053c118864300d6021c6e146378f761ee43db87b51b0235f4616864100f6353a31ac6370bc618d2347c90b111d09f637285e70dbd08f61e583c71c5906063dd87b90f6e1ed43d58ce119b6337c52e8cc308f2141c3048725155a06941958a4d17fa09f4321868f120e1f54407811d030201943da8725155a297466185db079a0f2c011803101b6288a0c0c7b50f76336c52e8cc308f21ee466f86090f6e33845268bfd0c861eac13e868f12121f5c46a887b120e1f5440789050fa6208c11e8ef70d76324c3928aad0656069452d850701c604640c08afc949b1ed43dd8cdb0f72337c52e8cc30c121edc67083cb0782293c35d8c93149a33143208ee9048a1eec3dc81c7038218da526c7b50f72337c3928aad0656069452e8cc30a0e1eec66d8479149a2984032807d00f62bf4511828314b21fdc3fc87fb0fa61f543eb8823101e21ec46a8181023529862ed85d10879293e3da8725155a08f43dd8cdb0f6e33842ed85d11dee19046628a4d14e610f2526c7b50e4a2ab452e8cc3004600c45268a228e4b296c3da87bb19b61ee466f8a5d1986182428387b719c21eac1e583c114c6293c07080df19262bf41af83250e56298449082490fa606c43924a4f94b61ed43dc8cdf0f6e293c6704a63847a296c3da87bb19b61ee466f87b719c22ff43218ef7149f1aec531423d94b61ed43dd8cdb0f72337c52e8cc30c1211e43db8ce10f561adc53885f10c5a17ac36e823d17fa09f432183630d1e24143e989390ee615ec0718afc847b29c42f887b90f6e1eec52e862d0bd61b742fe86370d6e296c3da83cb078e0f0411e81c1004609245278a7380ca1ed43dd8cdb0f72337c52e8cc30c12141c23c87ab06561cac49187d514c206943fc8afd00ee288c14180c694c301943da87bb19b61ee466f8a5d1986182428387b719c21eac52a8a610c82288c03d8cc494e31adc52d87b50f76336c3dc8cdf14ba330c30485070f6e33842ed85d11dd2190c3208bfd198a10f4032807b00fa288c57e8a6106560c945568a6381c2324a52dc7b70f6a33843dc8cdf199a1ae43dd8cdb14ba330c30485db0bae17441e38a69198a10f40328a7114de3bdc3218bfd00f601f45118afd14c60ca41958325175e2ab4649804114b529c62e885db0f6a1edc67087bb19b629746618a69198a10f403287b919be18241e583c71dd2190c5fe807b00fa288c57e8a630652) (ReplayFast.packedGroup 6 0x2ab63da87b90f7635f4083810903021c446b886ed1e0d2aae03287bb0f6a1edc6bf87b91afa01040218a8d007600545f2863502ae2dfc51683291b0e383c6f6827f02fa05c49738e3502be2c7a215c42b02b52aa62ed85d110462964553c06508792a961958727023a2a8e4948aa191b2204a54fd1ff1ce12a7690b8e6a953700741354a5986ca057223ac7bb0f6a11d42358d5c946728cc74f41578f761ed452c860902ad29663dd87b514b234c254cc3cb078e2b8254bc5c101861f5c46a4a95950e233a548c5db079a0f2c05180d6951f203c49288d28faf1f5c3fd4a8d8bae17241e683c7077204048f68a8b802a0672543c945105529e6021810123d9088e10d8019044529d637a8863122f24bc48b4a738f721edc3da86a10e1a1c3c36e84cd05b60acc24c8a6f93860a7229ec53d093129363e38006947f1ee43db82d70bea1b72519cd9b07da3aea517c7bb0f6e1ed45178a331afd1ffe3dc87b70ffd28f62f686da946f3a2c77c83c7077229d23fbc0db1459055e3078be480df17d40e7403580de295451f81570fee012c1e583c7146e00d416b8222946f055c51f806f14aa29343fb804b0f761ee43db85db0bae17241e683cb078e0ee413e84c7006a088c11081e703c2079451e85f5003e00742f7813f030213b40ce86a1083628dc77c8a699d5a108c76c40358bb6175c1ff87b5150a00d43208a791dd229663058bce94ab1ee43db80df01ba09f2526c5db0bae0ffc3dd87b90f6a2b5456b8a79157528fe03781570bb6175c1fb893a946f1eec3da8a3f16f235c40788a36947f1eec3dc87b50dda03d46be8a378c82384a3fbc7b70f6a1ee46c087bb1afe176c2eb83f7127629e469b415780961ee43da85d70b920f1c1dc8019002e055c2f185e7147e0c3c0c0870f0fee2a0427987248fef1fdc3dd87b90f6a28dc3208d7c947f1ee43db87b50bae17241e383b905960ab413e8317098e13b43864a37802e00643dd87b90f6a175c2e483c707720c3c3fb81810e1e190454084f3146d055e00b801900de012c3dd87b90f6a175c2e483c70772055c35086a50d4e13ac18b87f703022a0439286411afa28de3768d708e4b1ee43db87b51b021bb46ba41578f721edc36e80e30db501be3dd87b90f6e1ed40ab8d7f1b021c945f4860b1d761c9403786d90f6e1ed43dd81571afe012c3dc83cb078218d401f80430102039412482cb0fee28ce3228c2e8e4b01bc36c801500321edc3da815716421eec6bf804b0f72176c2e483cb078e0ee410d886d008a17c43168a37146217e4036827108ca371464886571ac11b6616b85f501ca01040e7406f82ae1eec3dc87b70bb6175c1e583c700de0b5c2fa91170dba073c00f85eb044218de1fb862c80df012c31b808100dd18de3db87b50f7236043dd8d7f0bb6175c1e683cb10da03645f480a10146182c1fb8c910d02358431a86571dd501be3db87b50f7635fc2ed83cd07960f0406d8249146230bc03786451b85055e35b804b0f761ee43da85db0bae0f341e583c707820ee40ab80e701d61b3416b82cb0c6e4c9410c801b0212041c1fb80d9030229bc36c8d7d1a6a29a46b4463780960f2c1e0803b01021fdc1248a2e82af012c3dc87b50bae17241e583c707820ee4263863701ca1b340ab8017008200ec27680810e4a178c2f385f5049228bc38687f7062e0ab2517c7bb0f6a28fa392c7bb0f721edc3da83cb07821b740e786a714b1055e36687bb0f721edc2ed85d7079a0f2c1e383c107724c9400d8109020e0fdc06c818102ae17c452641578bae176c1fb86b70f721ed41e381570db234d45f38a2f0066366a36cc5d70bb60fdc3dd87b506421b646cd8a7917ca00cc51646d98f761ed43d58d31179e2c4c69586410c1613f452a46cd87960f1c1e083b90032007c9924637898e1adc02587b90f6a175c2e483cb078e0ee416b86d905960384366863714e6007c00e84ed14660c4c0c08725111e088a392c5d70bb60fdc3dd87b90f6a1eac31a8a850c8200d41908a79179e2c4c3928aba94f3182475d40358f72175c2ed83f70f6a34d456b8be7006a366a539c7bb0f72176c2eb83cb078e0864539927b07fd29ce1e383cb04321eec3dc87b50c6a2a143208a791a6a2b5c5f3860d14e529e61e383cb04322a143dd87b90c6a1ed43d58a79179e2c4c55d83290e4b182c3924a79878e0f2c10c87b50f56141c3048e531ce236840f88af114f20cac52a4a858f761ee431a87b51afa2b545f28d310c1e29ce01a8da08c6f012c3dd87b507960f1c1e0801914e618dc10d8a3714b118de00c8017078e0ee418781810bae17242768015079a067402585db0796013c06b8085046218dc3fb4a819d2649cc73d46378f761ee431a87b50c8218dc6b88b7f17ca34c407b860f1c1d29ce02587bb0f6a0f2c1e0803f010229663fb8249147f19043238c2a946f176c2eb886d010224ec02283f6927717c43dd87b90f6e29bc31680e3146d223e3dd87b90bb6175c1e583c704320fdc2fe862c90db176c1e683cb078e00f4447821885771aec1af82bb0e5621b449d892093db057c2b1404b8f6a1edc6a8804b0f76352c75f86430dca305245ac3e5147e06f2106c7bb0f7217f4106862e8fff1a9c91d47f79d160f1c1dc8019002e39cc1878e1305d206023e2c7db0ffd0df61e5804b0f6a1edc6a887bb1a96)) (q (ReplayFast.packedGroup 6 0x1eec2ed83cd079602dc516811f01b502de3da87b90f7635f405b8d7109fa234441687b71afe15ec0d180770f5602ec1d083210302040c08f8b7f0b3e17040c480bd0172363205dc9210f6a1eec0268cad0f7235f405b8d7109fa234441687b71afe15ec0d180770f560f041dc8ab3023e1c9c376818102062dfc2cf85c11a260a8c1a7812d1246060c05e8d8c816f1ed43dd804d195a248443b87b71afe0d940d180770f7235f43d585db079a0f2c082810b16fe0604190837f075e2acc08f80e101b6359c516850304fe09ec3958be51856181c54c404d90ee20b440687b70f6a1eec6bf8365034601dc3dc8d7d0f56176c1e683cb064a203c56a83ff0b7613f42838d711a6202dc082810b16fe06041bf83af0312022406b8a2d009a02ea05bc3cb078e0f041dc8043264901363dd87b50bae0f1c1d1827f016e2f940c4804d16fe04148f640bb8f6a1eec3dc8d7d07fe141c69884fd1ae216ec406880f15aa0c9443b882d0f6e35fc1b281a300ee1eac6d7810502162dfc0c0837f075e062413f80bb17ca01346c64049808e01240ab492391a220b43db87b50f7635fc2bd81a300ee1ee46be87ab0bb60f341e586ed0302040c5bf859f0b82060c04480b901ae28b21ffc7b50f721eec6be83250f6e35fc35d87ab12421cac406880f07fe2b52447cd710dda06021ffc7b70f6a1eec6bf87b91afa1aec03b85db0ba20ffc70e8879887a00d21ffc6070f6a1ee43dd8d7d07960f1c08f83ff02ae007c11043ff8bb6175c1ff480f864a068c28581188b7f06942bd8a588aef38d438d8e3c8ae71ee43da8603060a1ab438744778d4a1b6a201c925101d0eae43c83ae875309a464543638f761ed42ed813f0d010aee3dd87b90f6a0f2c1e385f90c5a17942f98b650cf905f61e583b9075501de3da87b90f7635f45558ad50656142c03287b71afe0f040be83a906ca0d7c1b18b1f195a30ac0af856700ee012c51684771026008c018802f1a622f9453881c10c46223a0bec7b50f721eec6be8aab15aa0cac28580650f6e35fc3d583cd057616fc2bd85730aee2c7c6b3804b02be038c03e8079195a30ac51686bb04f6100c07c8b7f02fa1cac3038813006200bc6988a7117c9204e0d28a5e8cef203c49287f882fb069449189290faa1f643fc88791026030c1d7817d0231100e3db87b50f7635fc3dc8d7d01c632b435d8ad50bae005400e8195150a34c449d80311b490aee3da87b90f7635f45558ad50656142c3d586770806005400e8a850c0e0aec394872b0dce1adc49c8abc85771ed43dc87bb1afa2aac56a832b0a16069403287b71afe1eac2eb85c9079a0f1c1dc892112521f4c3ec88231026296408c8b1f02be06645bf80f301e235c40c084ed061e124c14c8a4b05762aa66b380e319592a162ed85d707960f1c11083fd150924e63dd87b50bae17241e383b909e60c5c23acd7101ea0602201c6770f6a1ee43dd8d7d15562b5428581a500ca1eac2ed85d70ba217241e683b9033a2dfc55b8aa9127203cc6b8845f09da357455c8abb093e35e4219804b080611d47698de502fe28bc0468b1f00ee28b255dcaab0f6e1ed43dd8d7f0f7235f46b380e70d72057c71d81711bed2ae62ed85d1086600d249cc7b50f721eec6be8aab15aa0cac28581a500ca1edc6bf87ab0ba217247058119157a203435b87d3104624e452c876f163e1cf40af85651c0214dc6bc4aa98f6a1eec2e4867707720f340ce8b7f0f7235f45558ad50656142c0d287b71afe1eac5608ab91ae203cc6e68119101a203c3e987d5155221e458f815f00fa01e47008c2b145a05dc13d83ae95731ed43dd85c90f7235f45558ad50656142c3d585d709da13cc24986e715721adc2638727148e359a55cc5c90bae1ed43dd8aab15aa0ee41e6819d16fe13cc37384ed0d561ee46be832b0a16069403287b71afe1eac2ed8abd01e2060455c870b09562b0c09f81e90042008c08e8aa5101a1aec55d4ac38f6e1ed43dd8d7f07960ee46ae841f0c7a18ec1378c8b012a37dc6f887651bfd2b063da87bb0b920ee41e6819d16fe2aac56a8035157a03cc6b88ac115721062560c5db0b922ae42328abf8c76107255ec7b50f721eec6be8aab15aa0cac28581a500ca1edc6bf8e1d02321ae435d880d1ace2aee65687d301c6208c52c8b1e95731ed43dd85c907720f340ce8b7f0f6e35fc3dc8d7d0bae13b424f85591ace1ae471d8df702e2387255bc7b50f7617241dc83cd033a2dfc3db8d7f0f7235f42ed85d70b32168c2cf8d791aba35c4276845f093e15642078d67006a1ae471d81791bed19de3da87b90f7635f45558ad50656142c0d280650f6e35fc3d585db0bae17241e683cb078e03bc00f80170036046406c880d101e28b43e987d5104621e44698a59163e057c07c8b7f156e17042d1859f1aba35c4232811303020dfc1d783f704ee34c45428c8b1466086433b85f30c592ade3da87bb0bb60f2c1e680d9145a175c23d83f71a612aae03287b70f6a1eec6bf87b91afa1eac2ed83cd07962aac5468017020e042400d8aad16fe06043888d7101b22c7c0d0832106fe13f42cf86ed145a15ec1b292e702fe03046d44ab38f6e1ed43dd8d7f0f7235f435c86bb1ace03846564ab184b239da556c7b70f6a1eec6bf87b91afa037c52a8d670d722ab2555c3cb078e0f041dc8aab2649) (q (ReplayFast.packedGroup 6 0x1b36486861d91b21ff22b0c3cd0bb60f2c76a40bb8f6e1ed401a87b90bae17241e583b90ca2195c64882710d9a07a400f801915b2338454980ba8a77176c2e484648a071eec3dc83cd0bb60f2c06c803f007a18d227ec28308fa030a25dc0f309e635d205dc4f3017511d635085f1073f17ec2f74155834e02342d180c30fea1fec4a2890b1056209c0c3839f02a910d611b8e5287ff08dc72843a9846e390a15ec57b14b20af43b940bb8f6e1ed439280bb1ae90df60d2832b0a160464551872a857b25040c1c8d9105105661e88a34820b1a842f740bb81ea387a05ccb1116c204c468640b79c721a2471a40778fb620c2034c0350f721ed468b860b177d01260ea8e70806b1ed43dc87bb1afa012458f80b700d2295456a81a5006a008c3d5850b154a1b9c2eb85c9078e0ee400c8017062e13cc4474069806a02dc03b83cd0f6a1eec2ed85c907960ee400a8019002e035c6fb819d145a2dfc04583a8806b01dc2e880350bb610f201ac7b50f76176c1e583cd00ee036c51680b700922c7c2eb83c7006a36940348be5005e2b5455691ec816f1ed43dd8049163e1edc6bf87b91afa1ae435d8aa880d31ed43dd85db07960f3403b80db145a01a43db8d7f0f7235f49948cad0d7600d47634069809601dc3dd87b5185628bc94e404980ee1edc3da87bb1afe1ee46be85db079a0f2c1e383c10772012407780b701b64c945168ad500d2012c0368d8d005e2f9401a8dc70d7632b49948a2f1b8501a62ed807700d2174421c40b78f6e1ed43dd8d7f06ca15ec3dc8d7d004602dc6b3810501722b5428581828173041403487b70f6a1eec6bf83650af6068c03b87b91afa1eac2ed85d107960f0455980e1195a056441288290faa1f64437894101721dcc0d8824901750416034804901de01dc3dd87b50bb617442e483cd077204b40cc8b7f026235e40828ad515662ae46e38eab1dae10d4212804a816f01a402480ef0f6e1ed43dd8d7f06ca15ec3dc8d7d0f5617442e483cd07721ae428182bd025a06645bf81311af215942b0873d09261dbc49e87d5016d0af63da87b90f7635f428187b71afe1ae403483650af6068c03b87ab0bb617440ac882510521f543ec88bd128212f43b98435009600d42148dc68307068c195811d14460562034c7b50f721eec6be81831ace140c3db8d7f0d720af4034812d06ca15ec0d1814f0f56056407388230082010c3e98be502ae2484194872a830701a43dd87b5030635e42ac80770bb6175c2e8887909950af602483ff06fa1eec3da8069025a0af43dc8d7d07960ee41e083c7009203bc9928ad50656142c2ed83cd00ee036c51681831af215642ae87b71afe0d942bd81a30f56175c2e4802f02b22f9441187d3124229c4303872b0e521adc35d86e7195a1ad427782a508e90af63da87bb07960ee41e083c7009203bc9928ad50bb60f3403b80db145a01a40c18d790ab2175c2e483ff06fa00bc5f28a710c3a13b415e8d7101e62dfa1bec7b50f76176c1e583cd00ee036c51685d71b1a01b40ca837c87ff1ed43dd83cb07720f041e380ef264a2b542ed83cd00ee036c5168d310062366a0c1c04901de1ed43dd85c9079a0ee40c185950b3235745bf80ab0339060e2918069029e051c096840100921edc3da87bb1afe0d942bd81a302b220843ee88c90a76124c0c185e90bda0af62e480ef07720f340ce87bb0f721ed42eb8a8d003a2b54276870d1271060e2e4804901de0ee41e68069029e051c0ce80ab083d02fe1e383b9061e180c1894069809203bc03b87bb0f6a17241e683b903322dfc0348d79026216646d9818315aa1ed43dc87bb1afa0cac28587b71afe0d942bd81a300ee1eac2ed83cd0796056441187d3101a234408e85c1004602fc3fb41838f6a1eec1dc85c9009203bc1e6819916fe04c403b85db0ba20af2034c7b50f7601dc2ed85d100d2060c56a82bd956621e471d418380921ed43dd83b90b9203bc1e6819916fe03c407987b91afa142c03485230f6e35fc1b2857b034604146b386b91c76056413e82cb104a389c3ea89c7016f22f425d40698f6a1eec68980b700d104163da87bb0772172402480ef079a06645bf87b71afe1ee46be87ab0bae1744285832b01e635c424f84ef0ac61b9c39e81050d6e132a082c3650af61dbc5298726816f0f041dc863d06a501a63da87bb0772172402480ef079a06645bf817100ee0f2c1e383c100d20414025841b152228b40368dad002a00749928d8d043202dc56a4069809205c4077814f0bae0f1c0c1806923da2acc36c8df680d31eec3da8a0d009204bc2ed83cb079a01dc06b8a2d02e236b403480070f8e1f24433814f15aa039407882b3058e0a6c6ed418381de1eec3da83cb078e0f041dc8015003a4c9456a8a8501e603c449c85f31ae206042fd87030bdd041603b8a60809301dc2ed85d1087a1ed43dd87b71afe01243e9804b104615ec0d1807707960f0452c8071048e30aa05dc439145e012a05cc6bb064a0af205bc02f17c901ae2bd804d83460572024c7b50f76068c3dc8d7d101a012456a850b06560462024c7b50f76013465689210f7235f41e583c707820ee405b93251566038470e8d6705ae140c024832900822f92024c3c7156601dc6d783cb07720f0499287b50f721eec6be87ab0e560124516806b049230aa05bc0770f6a) (ReplayFast.packedGroup 6 0x28bc51883c107720d441e5826b1d863b342fd868d0f761edc2eb85c904a6376455c86551a221cfc6838559003613b2346c7b90f6e1ed47438e71153e314c6288c4f0e7e312c2ac8edd25424a62224c93b145e0f041dc8351079609ac7668ec3078e1814188860708921e1c346444987720f1c18883cb145e09ac1e08351146224ec2008a1d04a61e146ec8e611446060417684491c06103c0c5814c946328bc5188abb15863b0c3018ecb0f0a00d4562c6891d7d2b0e55d8ac1803a37fa181c7bb0f72175c2e48d0f0dd61ba465b8d05060613ca55ec6eb24c12aee518860707820ee41a98a2f0f761ee41e583c704d62aec6278c4d0c1618245c68c45008b01141104abb945e2a7255cc0350d121a7255bc82b0f761ed467c865519f928c655b801d1461299e16d926090ab21543a28873126d28c651885fb1d7528c61dc8ab707820d4c5188a66955717ac1584a6787960ee4517826b07820d4c49d840114ce112454e8786944700d405d804b0c821a723c3c3b9078e0c443dd87b70f6a314c6288c4d18721cfc625840f188e1904511444987720f1c18887b50d1a28742248e770f0a20ac67e468d8f761ee43da8c4918a6313c6268c390dd6194c780444987720f1c18887bb0f562874129824d1d1a0bac0c08cb719621e1c237868d12061122533ce7f14ce2aaa55bc3c107720d4c51787b5079637fc6f9826f1bda17f42fd8dd91bf6094c3c28c52945f18042ff85f91bc628bc7354ab3a51e1272517c9c7047a3aec7658a2f05e6006c7044a2f878e0ee45178aa98f761ee45549231197e182c6604aad95020bac1798e0495573c2c91a8e9695531eec3dc8bab175a18245d24aa58bf22a8e2ed85d7002e0ff254cc6010bf22a561e583c725452a3e94a81da951b333c5d4860b19a124ee49d8eb494b3175c2e483c70772006c27983170fb524ee49d85eb00c629642fd86031bc62a345478ebb1cd608bc426892f107e07740ec82db03e60ab41638e4c9527194c6264a9180c60f4c3db87b518e631c439f92b6951f180c00d8e6b1c120c6c7414a8d8c062a72545cbdb17ba18245e14a858f721ed40ab8be695070ba49304a679e0a094c73f4a599bc6007452c4a618f0a197a3edc7b90f6a1f6a52fc7bb0f7231bc636860918ad296649d8de30f721ed42eb85c907960f1c1dc826b003613cc18b8a9d1d961f6e3ed8a590dd61ba461e4a598f6a1ee43ed81810dda31fa51ad2af045d23e649788f8943b3c041298e7a927717e4300881124022874125893b146a39b252ac60917c128d651a92ba92772874125893a946317ac1e383b91461294e47385e0943b287475a4a4b8dde1d1251aced103f248fa518c2b1145f006c18b4a1d8f761ed4340843f2402204430085f900c608f450e85e111ca23844668919113a213c204822d138e3afc3dd87b90f6e191c3228a2d9af62f8c3078d2e938f176c2eb89c6943b287491e4a239ce63be41758e8a943b08c42f18ee9046e073472949c7802a0ff245ec785117924f6900893b255a38ba49dd201244d24e63b2871b1a29248e0318a5a9243017c91e490980c60b96172822c91ff108c71448c980c63aba45ec7b518a522465f7865317d9223e6008af300da287221cc7b50872306a437c25115c910e62ed84010ba210e43dd8c0d182e2fb432a886e90f3176c2e4881108c521de6e2823b1de921be6e284271de920c6960822c9057196432b803490530f4c6d14825858e03aa411cd451a86190c607482180961eec3db8d390ca630343218d3c902317a42ed85c908be1ff2407cc571a4a1954690480d87a64aaa3fec7bb0f6a0f2c1dc86810cf6180413447fb83460c9c08e46cb8d961b5c2f747f7851e035a3fac65d0812496447f47dd8b561ea23edcc41249a31f23ecc2eb03ba1f5690382288fa70494074412b808204aa1fdc491052e03621fcc3f90baa0fea3e4c3790efd1f1e23f8a828ee7121c2bf85de8ee31ecc346472586ca1dc2240c50f0b5e12042ef47038b822a540c445798ba6170c1c68a8a8ac313fc079811882bb069c036857902b912ee35284c709550aee195850b0b822a3c08c40bb81761edc3da85db0bae0f2c1dc8015003a0fdc69b8a33057609ac54e8c9088f31aa43ac43f39bee37b438d8dfa865317e431742f18ab213aa05dc7b70f6a1ee46c08035017634dc3048ebb0f6e1ed42e483b90652006401180350f72360405d8d370c1211e43d585db0796140c518828307e61a34328846504e20bc21f9c7b70f6a1ee46c08507006a182423c890d11b222441f94329806a1edc3da87b91b0202ec69b86091d761ed43db85db07960f3406c8a3101761eec3dc85c9077218d415d846505e2078413842f18f6e1ed46b080351922195c39242bb8f761ee415d86348177299c05d853b0ca200d43da87b70ac228c423e8283034e1ee46c087ab079a175c2e483b90046005c0228043033a2fa456c8b810c160ca4285868d1212242c49388110e52046c37384ba81771ed43db85611462358405d870305e21c963db87b51ac21eec6488681011e37ca381c7b70f6a358438180bb0ac228c43dd83cd0bae17241e383b90256067456c8b81011a363c6f9802f0d0205f45f44703817600d423787b50f6e15845188283034e1ee46c087ab079a17241dc8023002e01140ce8be91702182c046868d018a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c406468d85e2096c113893c84b701a4089c5f91d7501a61e583b905e20224134806902261814113825b0c0e2baa302c3cb07720bc404482690f761ed42ff8681102239ec5428ad504a21e1c785411380920f2c1dc82f1011209a42f485db0b92044c3028465044e2b84558460580d2181c1e583b905e2022413480490bae17242ff88111cf61a3412884f31546096a089c60707960ee4178808904d2044c1138aee82270bc404485ff10222b5450d406985e2022430386e70c0a20440898a8507720f1c18887b900d21ff45518aa917761bac511860d19d91ff603486e707720f1c18887b90bae172451684f319721ba454641138dce181c17880890bd2044c3fe860482270bc4044887915aa0124373860707960ee4178808904d2175c2e48a1b0d1a13cc551825b143a044c02486070b921b9c2eb868d09e62a8c0ab855915521bac579801714652bce3dc87b71a661cfc6964a1b8c0e0f2c1dc82f1011209a42f583cd0bb60f1c1e080f906a60ac418b8aa31436005c06c4a1d84a239fa50dc25b0f72288c50e86090c1a286a50eca1d14452b165628ec2953f17f42ed85d7153d2bc638d86f29573136c454890b11892a2e3dd8a8b1572183c3058d2095731eec3dc8d590c1a348a385cab90e152bbe54c8aeb8bb6175c1fa4ae98bf2495a570c84715b3156420f4ad798761ee43da8c730dd631ba56ac0490bd617a4566c7b70f6a155c3ab491b91fa246a564c743126723f44994ab98dde2aa250dcb310116286a558c7bb0f722e44637860b18d92a963dc87b518e61ba46374a2f8aba238a024c0490c062a9400f8a2e954b01242e485d70c0613ac0f385db0bfa3aec2eb870b153f00641fe4a599e023a341768e18917b29646aa40bf8caa3c02024c2f1117a17fc113808907720f2c1388049017e17ec5518a9515333aec12dc7b904b52a2e3dd87b9151522f602482f10112175c2e483cb078e0ee42758311153209c411388bc953301241dc82f1011217ac2f487b70f6a0f2c13488110ffa2a143ac8ecd1cd609443c34a8d8f761ee45464a858bd617a43db87b507820ee41a8834f14ab15743ab4a1d8f722a145dd404985e2175c2e480490bfe17ec1138a1d099a13b454a8a551cd617a42e485db05e202242328847083e148c75d8eb707aa1f440ec81f9002e366a52ac2f1044e02241dc83cb04e217242ed84650f761ee46368c6f1722182c75d4a1d85e201242ff82270f721ed438882db1571239e1e083b911c60d4a423cacd1d8501260248eca84b7287454f8b950c122e3a024c5d70b9213ac178808907960ee41348049044e1f6c16d8ec31cd6096c423887311ce4a5c75b46e58f761edc636864318e1089e1288ab080930bc42eb85c909d617ac2fc86e500920b6c54a805b1cd609440ee883f125e213452a92f10bc60a8c113823103952956178805b1d7e08ac518c2371c991c2e3dc870b1591012655285f907960ee4178808904d21f6c54c8a55155228c40244a5584a239c2372c5d70b9213ac1e383b9062e271c2f582ad058e0f2c2fc87bb0f721edc1e3821b0dca29545fc8ccf19a633445d486430c163ba2566c4431d69295673582f31c111c2e3dc870b1ada2952518c7b902ae1bac3778a3080931ee43da8acd02ae01245e74acd8dd61bbc6944ac98e1634a43058bc6958f0f4474f48a1837e1784450883294af2b1c52b8e32958f14d42988e2e91971eec68345398a721e3c46588d912992b0e3b285e10e864b2447048fb923223ea560c92d106606ea55dc3e703da18d2556c745243e24c205fc7b90f6a175c2e480be943b1eec3dc8a1c953b07743e5c0070f962112542c60b19d92a062f080070f962392517c9c71d9511266af8c6f0caa3562178c2f108922a0430187b50bd617a43db8a2f0eb12a061dc84490f6a17ac2f487b705e21d643ab87b90bae17241e0834f0ab6378c00d80bf817e13b43884a59998e1bac6a94a319ada2f824e3ceb709ae3822385c7bb0e15112622482f11bc617a43da85eb0f6e1d643ab89c71d8628bc1e583b904d61eec2ed85c9078e0f04188834f0aba117400d8a2d0302332452c8eca938f1ed42f585e90f6e1d644e38a2f869a238c73549c78bf20f1c1dc8311138e08f475d8aa9003628b65568e0315020bb47304a238f761ee45dd8d0f0c1e33aa49dc7bb0f721edc516470b97be35b469342f185e2112600e8de282af1ee43da803502ae2a143068d3485e328bc518844912760bc46f18a2305b61c2c3468a9d157339ac75b83d50739288e2f585e90f721ed42eb85c90e220ab400d84ed0ab2107c51184aa953f182c3068c60944702ac0718146943b321c5c9860f18bd0bc61dc83c705e20c5c00d8de285e30f2c1dc8a2f04d628c449d85d70b920bc400d84f3153a22f63ed8eca8d1b17ac2ac84ac85e317a42ed85d70b9237cc6ec8dfb08ca094c3ed82f1083d112651783c107720d442248ac10c061a3450e801d07960ee413788bd1bf5287651783c107720d44224868d003a176c2e48465156d1a3600e8df288930f041dc8351145e1eec3da85db0b920f2c1358ec3089202fc00d8dd908ca094c6298c4d0ca63122224c93b145e28c41e083b906a20f2c1358ec31d9a11242fd868d0f761ee43da85db0b9228746298c4f189a182c3298b8d189208f42324a1d8f6a1ee422487111276) (ReplayFast.packedGroup 6 0x49642064925922244ba48cc15f01d5245637a849d0f06148c3b04911846e242e03183d5247923f600b90788fa30f543e8417f834605fa3fac3d30fe9055623881548577069415d42bd83460af2479c3d514e523ae0d192d4827f011409f48d983464b9a3fdc5050ff504ae19d812a91930f4c4644561834a1582392c7af0e4923361468ade91571ee499543dd87a20f721f2c3d107c91cae3d8872a8e531ec4394415b8346056a3c7c7ad0f1d1e463d6879087bf0f441ef43e387a20f8a1f0c3d107c11c9e3d88726818f069c06340c3834e030a08ec1a5023904660d281188237069408d476f8f5e1dba204c3d30811102e1e9840a880f0f4c203440d87a61032345c7b30d1521ce46c88aa905f2364417400790e6001a435c87310d5207e439881e901321cc40447eb90e61faa3f1c8730fc52076466881c900f233440347e9919a1fa23f0c8cd0fc122a648588a890bb242c42e48c3924a230a446c925111923a647e8914903723f440d48e5923223ca3f3c9190fcd236e49788ea8fbf24bc3ef48d5925a2442469c92d11d1178647285e08b83236c2e048d191aa1702467c8d30b8121f646885c090f7233c2e043af90fa0eba3e7c87b075d001e3e7800691cf1eec02287b50cf514e63d785970e7e15b429c449987aa126224ec3d5093906160d08184830f06840c340c5834e03120c4c1a103110bc631e82f08f8f16a43e347dd8f6a1f723e4c7b70f911fde0d787f691c30da457144fd834e13f21b1c04506c5065628a819491bf0cd498f48dd90562fc206dc1af01b503560d780d481b306bc06c40d7835e035a0b6c1ab02d922f60229280833b06a40ce41998352066234dc7bb0d351a663dd86988d2f1eec34b487f8f6647e23c0c7b70f011cee3dc873a8f531ed43d447398f721ce239bc7b90e6d1cd63dc8734832f06a40cb419b8352066a3d3c7b50f4d1e963da87a48f471ed43d147a18f6a1e823bfc7b70efd1dee3db877a8ef31edc3bc43fb835e0fea2b3c3750acd2126492884890cf0a84406822c907f1a1c21f867e8e930ebc2e0874910fd20ce0af814a88cf119c433915d22be43a48b083d503e608dc2f088df11ba24bc496883f10664a140dd82f3001641fc00b8f5890cf0bac87f929323b6476411b81f310ce000c52081ba88cf0f4c23388bd22da43ac0f992bb07a6178446f892f107e094481481db05e6006c840484f9232213c117439d87a60e7245ec06307a6439c45bc2372479227648c884f0459220603185290f22250c1168945047221d643a83ae90f30ebc440887e90cf0bac0f98a8e90230a84117880da5f6219a233c3d3250511862f0926111ca23844668919116e24c4525849c84e7119c2e3846084db09b41da827281f317242ed84651e0237cc42380f88ffb03e441587da863b0c7473b47f388463a7a3c3c4cd15651c2e02287b90f6a299c3874093808a1ee43da85d70b92024a07cc0f90f721ed445e468d9f5e2272302c0e3028911e63c28aac879b1edc3da847886fb1d94776431d9d1a0bac78043039d863b2c75d8ecd158a1e1401a42f18f6e1ed42ae86a90ead079e35f8d7282af0adc0dc4113919a1fca049c6ad24321c3a034c70b02ad01261ea8eb6808b01a40f3804500d207b402482f1011217a42ed85c907960f041dc82690d1a0d440898465044e31244238e6b15b2024c0ec4113808a1a34089860706060f041dc83510bfe096c3024303952a01a212dc3b9078e0c443dc85d70b9228b4279818119661ba465c404580d2079c12d804905e202242f485db0b92119402288471cd62b5456c88e715560b6c3fe404585e2096c11385c90bb6022423283b9079609c402480690bd20f1c1818ad9063a0df4303804514bd0c762f585e90f6e1ed41a6875886070bc412d82270b92176c044846507720f2c13883c106060d4c624430380920bc42f585e90f6e1ed43ab831d15aa1e1a12dc0690bd60f2c1e383b90bf218042ff8a9504360c5c96f40f98f721ed407c9245030103e637486ef199501a6178808907960ee403485fd0c0209bc07c8a9f153103e61e083b901f21a341a880690b92176c17880890c02119455b8ec281f301a42e485db05e2022430084650bfa2a7c07c8ad5108e2a2c75d40f980d22a7c1e583b905e20224300826f0bfa2a6403486010bfa0bc407c82591dd503e60348049153e17242ed82f10112180423286030bd20f341e083b902ae2a2c423809510562b6478080f906a60c0c5dd860d169d01a6034825b02261a3602485eb0bd21edc3da83c107721d643ab855b069d044e1788113044e17242ed808908ca0f2c1dc8269009217a41e083510d1a2b644238c488d1b0f041dc835105e2044c11385c90bb6022423283cb04d21eec3dc87b5189231346278c531d761ff432986eb15d1096e034804905e202242f585e90f6e1ed42ed85c904b611943468ad906fa156c3ab437d8b92176c178808908ca0f2c1dc8269044e211c75d85fb06fa3b645488f0a86fb17242ed82f1011211943dc8c6f0f560f1c1dc86e715ae2a9418b8c4918d603bc151810b18660df4544468d85e2096c11385c90bb6022423283cb077209a42f583c10d1a2b541a982b105b631243fec2f1044e39ac0ee8093907e24bc42683c107720d4c1e6808901f2089c1e583b9011209a459e8093045d1e1e2918e251cda)) (q (ReplayFast.packedGroup 6 0x2f241f24bd7910e0f925e7c42307c92f3692f8a4c978b0f4c291922090df08dc11980630e7a0064437806307a63d840058aa296db1d843ab836d0f01293e1b9878086330ccc39b424f849e0c64880480d949e0f82379c2df10710c6611b80630e7a21bc8bb4315845a203414f42ef86320ecc18a42e183da4aea119cbd70d5e2f3c1e9921d1352018c5ec84230816148c4408595087e356c48b92050bc2221c9118bc5220e08b4119823905c22f342fc91030d5e228c25584cd095e1bcc5b683dc85c3392c72482ef05c221e445684ab095e4acc1ee846d08952f366ad8917240a18e445184cd17992f665e290ec97af2f141279100979f2f148704bcd83ba1bd41258ade979707e40ed4bc9895e12aa5e3c4c509552f16031873d046e2f14437c01308460f4c90e85e114ba26a4472888724d6102c327864d07c20f940df81bb0ad20d7c35f886e953310fc54c4bc5846e018c1e99121243a488c1158251178a00548184bc594ba49ac5c98f60977f1abc31c8bb58bf217ba5d1c6af25b52e462a0854d0bbd2b86325890b91e22972451c6af0959093e1278ba31722018c5d18ae1049e00645da890b0bfa0f4c8838f4d0c7200345cd8007221222e44514bbb819601fa545c15f1066051c07380eb068a0d2c0d48a8a976f1efc1f04bb5974643b25d9c06307a62a025d8c2b3053920a64148408975f122434d4bad869a20ca5d5c4830d352e461e98063003a007c00c900f20e22e447a64ba9856609f25d3d2eb09352b861278ba3003e2b825d2c01d1e492e8e127806307a617843e68ba180262e7e0058b9d80323d820b3c1470356059c2ef4b9b8d462e162f885ee907f007c84141138226214a127cb85107e093c3ae910697330bcc07f475d84a648b23adc75d0bda1d6a5cbd047172b006c84b4b9383e22aaa5c2c24f170a43825c8c44304b2356c2f092790f9a00a404d4b8580c60f4c11b85e1243a488c115913104b2406c00a82df1ea52dfe00d901a954b0964115452584b22b92220c4090cae193216fc00b0f99093e1e982df107e356c2f08909240a08cc11c84410a4a0bcc0ee8251049e2e12292caa5099f0f4c90e92232565110692c8063099e134c57090ed1c96392400d84231102403c205844104a214945bf81dc907f018c1e988b685bf0b7c41f90e0971f027c080819c907f17e431c823700c60f4c8908423002620fc3e14b8d85e607725c5cb4501fd2e161e98d5b0bc22d1448b929f01fa03fc37a86f3125e069419585a5030e1eb452fc82f075d247652f891c970309440ee4b7f85de0b843a44b75a062296e00d9082922b22a4468488187a6108c52d487f8a221cda437c87f0ede294448244678026002c7a8439d856e0a7216fc6390ca2124c20082df08ce21bc03183d30bc2487494f922315aa24544978881073a0b6c3e090ac873b0e741288aa5a0e2006c807488187a6487491185e1253e356c48b8b450ca21cf417980ff01fa22041ce491595c2006c00b900f1e9a09440fc92ba90df21bc358806307a6356c2f0921d122e4a7c911892f15aa245485748818dea1bcc24e81a1070e0cac12687ad110121be03183d3154a440c00d823710de410a5b7c1f125752db630781da96d708dc0df4b6984a208aa5b3c1ed03992d961f68f4096c708140e44b4d94be178259fc00d0f992cde1a182ae96570d145954b318d4618e43b0875f0f361ddc1e74b2f859e080c0374b2d89160362595c34b079d2c9e28f80e8964b0b4c0e84b238bce0742590c8d510c12c7e1c9819c962f108c00683e0962702d4039490b87aa242c00c91c314ba49ac7b9910715fb08dc5584aef85660a7a554c4232491242e03183d515524874911801f0032242c488c24b045d242e485823312222b841ea921d244618040318aef15fa08ba577c3d515c2178494f892f215a2bbc5294afd87aa487491185e124b2356c48b863900c61cf437a86f30f061eb41c287230d0a10fc2068e4911012bce031822c95df0b6c3e090e707aa0bb40038aeb9e6600348374ae9859629ca570c4d720e12b7e3c1868495ab08dc1164ab183f62aae00581ba955324448814aa589ae424a551c89d0f851fa63f48852907f018c91189a911ca08ac204864d049620fa54fc3770f0129be537849895332394115864d04961a1c33f47e7816a00243e187e700e52a3693681be95170cdc1e74a8591ca193a16fc2df225d249638d84b19ab6245c37942dfa25a249416f84b0914712d424c44b187aa178492c8a85249214cc85b42df85be12c4546485d91ae2532258c3d524de497c2584529853e08b4159823103a112c683c835b85da0a8216fca8d15160f54937925f243a488c2f0929f24b2018c24c849d0a521494542840905420a7c116822f05ce0b7c159835b046208cc00d885d088239a473288a310f212c42e0485d9bae375412e885d0f9d228e4519132952b057c0424a91884e108c7d94a8b95162a3688d82c714e52a2e26b83d524de497c90e92231ab6236c03182a1053e08b437682b3046241e40e481ed0c2e44841f6893c9513102c542c4232241249649290e094e71ac41a682ae94bf4a7c24c4a4ba5d6102a520c499115e0f9250ec6bf053d286e35192c68f270a743c980fc928b109c2044915869a1f0416d891492870b2c157493d802e3d4a498c6b1055d24be299849c925b) (q (ReplayFast.packedGroup 6 0x3afa0bec421249d037606e87f31d6903760c28eb480ef1eec3dc87b70f56176c2e885c90e7a34ac01a8ebf00ee1cfc3b4876b0eca03740be8507086627a46a18cf30abe15942f08141028604b492c8b1516e216940d281a308ee3b5a0d1c1a3249e101c02b846d085506963dd85db0ba210cc4f48a5d248617246a1855f006a01143dc87b5095e128467e870d1a821ba47568ed907ca0004927418580c6493a0bec7bb0f72176c2e884331a8d037675f80770eca34ac39e87bb0f72191c06e8d0f184e0f2c1e083b906a209143388d2c81bb01dc69580350e7e1cf42e885c907820ee406e812d0aca0d4c465410b8f0a3bfa06ecd2b00ee00d406e85a1021600d475083d31915042e0c28ebe81bb3afc03b817d034a141c23987690f5621f406e92d3021506966c184231b0905f647f8e2e82171cf46958ebf006a01dc39f87690ed6042c3b2817d030b108c75a417d8ba217242af8035008a1eec3dc87b70f6a3a8475584270d4a1b6c0ad8cfd0e1a2c643748a6882171eec58d815b0852109c75040dd9d7e01dc3b485070f5611cc43d8a8711ae1d9469580350e7e1cf43dd85d70ba2172406e810b0abe232c09e8a6916f61e2437481851ad603bc277410b80ee3afc69580350e7e1eec2eb85c9021604f40a08b7b070e06140778a690dd213cc6b5410b9d7e01dc3b28d2b006a1cfc39e87bb0f721edc4658a690dd234142518cfd0db634041eb8eaa81bb24a44a680350e7a01142e885c90dce1c9c1d0832b064a4b5c32880dd0abe1aac38a40dd8f762b4406e8ca680ef3afc69580350e7a01143dd87b90f6e1ed43d585d10b920f041dc8a0b1af6141c0be855f1aee165c52b8a5d1a2204b447886490c9611cc2b58077034a2c7409e8b7d02161c34466c6ad06a106960d1836100e210aa085c7ab0bae17240d0838710f62a1c0c280ef09d901de3dd87b70ba21cf42e4855f1aee15ac52b812d006a165c3dc8d7b0f56175c53487890dd61ba466c8d6f09de03bc085811115a62df40d2818500ee17020bec7b70f721eec6958d7b14160f9c49d8ebf0c0e0114466817d0bde1a9452e88f10c9229a438d8d2d9dae108c755417d8bda34ac02285ef0e7a18fc1f3893b0c0e28cc00a817d06c523363db87bb0e7a011435585ef0c7e34443dc80450f6a1aac38783cb078e0f041dc83510ae60a8c10d822103a2005446683629a573ad46958ebf0c862422695ceb50c121ee43db85db0ba2242475f864508663532485c90b0c9d34a663a822c9a4f235452e48e39cf2238c7844d2580260f92691c3e12486212a406c0131019347e0f4870e925b018c4964d13815a117a67ec5d10b92127c2af48efa55223ba67cc2db05660ab25f1c1ed17c5339e1ea921c99cb01143dd87b507960ee4135826908b219ea1e6c23104510bc61e083b9079a0bc41a74ce18e361bc2566c6af1599337e0b8809c99b70f443dc87b70f6a178452e888724d60f940df84b50d7a1afc65c8d8090ab21541174cd392662142666cda9003239ea665c4b5169933262eb85d1093e132a61ac7b90f6e30d2662c88307c5330e12981d8925b24b41174bf394a221f2496c92d10a511265f987bb0f721ed42244cc18a62127265fc6531911248e1e98922997b018c2044c79913a22ca63bd1ed01d13126207855e952731243dd87b51526314a589c051162506ee00981ba8fcf01443f34c3598ee31e435d8c3499733b943c28ee699633bcc3c28eee995f12d4656c3e5110e0f442f04ca1896a298a649cd5b11b6185a648c25904a63762448c7bb0f6a2242572c25315c9322e39f921d135231fe031840c98371c6c7654bf390561eec3dc87b5190e194c6474891982e22445f94c1790561eec3da8c170caa306a63ec055045508f600e823c98e731cc6d081f31b2931ce0f881fb1ce131be1e583c7044523461998738875b069c46888cf0fae100c06283ad02390ae62e685c50a32144c15c4c6d8d624bc2635c375048d31a6145869a98c30e5c0cd4c5d8d12242c3264c5b8886096447d4c599bba377c2ef4c578d5e156c2554bc58e36184a47dc06307a6487491189a911f62f1262ac1ed039131360e681cf04620acc18a4c478b6a1172622ce0f1c1a0f3a620c4d709312f165e2822a987b108c1f2840b187712bc29184aa848709441214c3385d6076a618c2f303b530be57781d0985b156c4514b6784622d9a615d25f06b530561b78285079d30363b087590b02293a5ffcdbf1b7a0f3a5fece331c620f3a5fcc63904c64c0a5f8d2af04552fbe25a86c697d308ac11881cd03da0762121cbe904852fb6244869e97d307b41e992ba8487018c1e9824303992cde35882c3166d2f9e3de9243179d2f96148869a97c70acc0e74bb185d6076c0f68bb097c3246c4214bb19762073a5efc11f01d12f763b6856d0e912f6e118822c9733135c5cc44d189a21e4258bc3ed162d2f6616482ac859f0854167806e8fef12bc291849a8883122c3fb4073847601ca119c4410466018c1e9921d1ab6488c4d488fb240a2f641158bc50886403c00e801b21c22e348384bd984a60964807801d21c12f1620486450cb924060068f4690df31d448044418466018c1e98237243a488c4d488e50456094c12c844108464484127c01d206108ce437824f0466018c1e980190bc2221c3578f4d21da108c0068bc51793) (ReplayFast.packedGroup 6 0x1ee43da870d099a0fcc773871587aa2aca1f9c7b9008a1ed42f3870d015a175c2e484ed0bce17941f982f08de30f543dc87b70f0a356c529926f0176245c435927f0de2126435c84af1dee2ea414f43f3808a1ee43da83070e1d04fe2f385e50f6e1ed452a40bf89ae2aca056cebf0bca176c2e8871502de1df409f80bf0d12194447f85e5159a1edc1e583c107720d4c76688770caa223c12280ad1c6a388c2f88237148638ea056c6510d12223c2e485db08ca02b476385f1158e3a94729805f07e648aa056c7b70eca02b4628488f8be62b1c95680b690ef179456680bf1d9a0ee41e083530e2a05bc47f87b5079602ec32086430eca012c604840f048a091c03e85f5017238ea05fc71502de23fc2f28acd07820ee443b8353017e103c3dd87b90f6e176c2eb83cb078234446878cf30c8e301412281c30bea17cc0e38c970d763bb41fa8a22817f05bc43b8035070e179c25685e5159a0ee41e08353017e124c20085d70b9213cc37380350f761edc68885391a0d21de2f285db0ba21df62ac8a69147d1c5647f80bf0b920ee43be871510ee179456687bb0f6e2df4447855916f61cfc766488f8f760f041dc835316b51c5638a813f0ca2179456687b707960f0444788cb1c7e02dc2f885f31c7609147118765046e2ce2465c77d027e195444780bf0bca2b342f387b70bb6175c2e885c907820ee42ac8a3f028e0534256835109e615cc21e8ce500fa2d043218b32911f23fc05f85c9077221da3bec715027e194447f80bf0b920ee401a80bb0c82012c207877d10ef02ac0ce477d806a02ec320804b0c861ed41e583c116760914123807d0be6051c05b4715817e179456687b50b920f041dc812d03320d4c5b085e5159a0ee41e0812d06a602fc2e48199027e1eec5ad83b9078204b41a985c9033219544c092ac87e7004c957413f8bca01143dd87b5027e19f4761413f8e2a23fc2f28a2d07960f046728abd027e09141f98876827f23fc09f83f388b23b0a09fc5f30bea179456683b9145a28fc1e08353027e1ee43db8df11bfe37dc1f987651a2904fe38a88ff0bca28b451f8acd0bce01143dc87b50bb6175c1e583c1077202241a9813f19ca21dc12285f3038e2b1c1fa82af03d200643878a330ef921de2ed83cb0106006406c413f81121eec2ed813e8e2b23fc54985230bca28b451f843f017e2b341e083b90e2a02241a9887706c6092c1e583c1048e176c04480d70ba205b456288cb1c6e223c6d94ac587960f041238e131b5e223e11d888e91970164945487787960f0412383b906a617240cc8e191c7221dc0b88b348e2b17945168a3f11fe2b3438a88cb08b2378a465c3cb0782091c1dc83531e0a38e443b8f011336232a38ac3cb0782091c2f28acd077228b451f8353008a1eec3db87b5158a339433e8ef510ee1c52562c7b9008a1ed42f3870f05b617945168a3f0f7615cc55e867d1c7221dc746805f10cd2af63dc80450f6a179c68f4a938bca28b420e4a3f8ab21072516c8ff081e28b451f80ab0bb61744534c43d14af057c0a34a3f8bb6179c47f840f095a02fc2f280450f761ee43da85d70b9213cc09f870f03d23392516c8ff087e02fc2f285e7008a1eec3dc87b50bb628b438782db147e022409f824b19ca15cc52b41138226027252bc05b14ae20447024a5780b608bc4269279013a05c44088e26947f28b451f8ec294871d946034a3f8f7201143da85e70e1e0b6c2f288ff08b20d8c6e8824b19ca017c2b988111bb528b605f85c911fe103c2f385d709e612b249ccb57168e03d45244911a4860f9247fc5e5159a0f041dc8ad906a60ee42f288e7079623fc44c878891ff17944738ec29197232c77a87b90f6e17d42f98eff12723baa465cef51cae1fce11b8920817f179456683cb07820ee405f88e715b20d4c00d826f1d861e2655b8a928e2b30146038641180102fe38a84e9017d1df61e083b906a21eec3dc87b70f6a33ac6778cf119da338c3208ef9157a3a2a38ac5e7008a1ee43da870d017d1a0e26384a8817f17943dd85db017e007c672813e84b7091403f40bf8bca2b342f380450f761ed42eb85c9078e0f041dc801d0036339418b84f30cfa12b42ac83530efa28b412d8181196e02fc61c429b8ca2176c2e885c90802117421987f30535168612c86e48893018c210882886071db43a4429b8f762b14761829b1a7101de03b8ebf0bb6174421985d70c0e0fd41818eb51d8e1fcc3dd87b90f6e0f2c1e08d191a3a346c25886bb0c16302c2248c9c86070c0c75f450791b6356a258c7bb0f6e34643218d1c86073ad42518303046e28fc726430380c6480402287bb0f6a17b435086a3243a488c18189110cf90c0e303830289473ad40319201247911265578bc081bb00647364077808a1eec3da85db0b9201dc06e86390cfa344c33d40dd87960ee406e85db0b9211747618899089111de11b8c26844f089c6f9442b85da12c21ebc3cb078e0f041dc8efd046e3972192c683046e08ec6da41a5948613b206ecebf034a1ed403b86a90f6e037429187570c723ad4761806305361fcc414429b905648b203bc0771d99069603b8ecd034a1a8c60d8ec6834b1edc9008609006a1ee4765871b0dd63afc7638eb50dba08cc1598a530ce221ac14d8e8283470f2c1dc826b0f763aac73c8eff0846094c63240dd81ba)))) (q (q (ReplayFast.packedGroup 6 0x176c2e48d1283471eec3db882281bb068c06e862314e1068e02681a31d69088e2ed85c907960ee4231826f1121068e06e81ed009a176c2e885c907960f041dc81a30be217cc2198ebf048a088c436808308ba0c9444881e104d5088e1e083cb048a0f4c3dc87b71dfe395c7548423046e304c60880130d761ae445a41a381ba0f2c1e381a30bea088a0d1c77d096203743be81c50bb601342e884330386068c14d8ef51d52108c3c788210c120ea2410c7b90f6e35343218c1085370a6c75f45078a0e184a3c7c7bb0f721edc6a48d470d76327a0d1c5db009a17443be843301ba3bdc77f878f0d1208140d1478f8f763bdc7558da50d12108c1f68d188f0f08dc77b477d98de0372385c53309351a7600983e082b3108c00681588c9312e446740dd81ba0f041e58245009a176c2e4845d1d7e3b0c3248e4f046e29fc448464b8f761edc34e464981ba3afc76186491056393403182370456488c325469d8176194c614464b809a480490e464981ba0f041e58245009a176c2e4845d1d7e3b0c2e88649182e237432384331041192675f88fb1d85184612c869d003a37c22bbc4b507c5134e93783d7a4be0a7206ecebf009a17cc76184d31da21a2406e8ed10bb6175c1fa893a81bb013475085db0ba210cc2fa8ed70be63b4434483d707a2179c2f287b70f6a191c3b28edb0eae15dc52e921d11a6488c308822907da094c06e8d9c8aef01342f98ed10bea3b5c2f380450f761ee43da871b0d761ae476c870d1992328c0e38c1c87af0f443dd87b907ae351c5e986b90c1e10d2269cec3053612c62f98eba886b220c1ee43ff80c620c21ebc7bb0f721edc6a48bd50c1635321d4c4b1181508e621183e1110e0f4c2f04069a4d606fa026c0690bca1eec3da8045009a3b0c33e867b08b2378c02d824b016f0f5491240ad886a3ba2049c3a91df101a60568eb6809b02b475f804d00d2024c05b876504723b8a05bc09300d23afc05680b70d123b742f983fe816f013404980ad0e7a02dc03482311d7e17942e885c907960f1c1e083b90c92108411d8bff083a27b404242398bea0ffa049c04d1d7e17941ea80930d1208e490e88e525921924210841d0a461d0a11cc04d1d7e024c34480350f0a01a43b282391e0e17d41d4c2371cb508e634480350e7e0f5a049c04d00d23afc11c85f10be6024c3b282371cb1024e02680bb0f0a174411c85f10bae02b426585f307aa01a475f87bb0f6e024c7838ead1cb612d40098d6514ba19144884093847217cc1ea80691d7e02b42f3870b01260ea21bec0bb0f761edc65f8c70847301341ea8ebf015a179c11c86b7027e1e14777870b01263a1a11cc0691d7e3bb42fa843480d3013475f80ad06fa095c11c804d015a3afc1be80350d1202ec3b284d307aa179c03485f10e16024c74844d39dba17c4771437d815a3afc026837d016e134c76e86890c961d9477185f51d4639441e88a5d24d606ec55881f31b3e006473744d3815a3afc026837d016e1cf42f285d70ba217241e583c707820ee42f885f309963a8c7718e5107a21d94009864f14ba1084214926b083a2ffc0df856309670acc48c40b7815a239405b437d80d2013475f837d07ae1cfc32788e519cd0fce472864c87af179c02287b50f721c34266871486fb1794210841d0a460f542f380450f6a1ee403487870e1901a60268ebf015a1cf4034825719720f543c287b70bae17441e583c106fa3c1c3b283d70be63ab426584b5048a307a1ebceef0d122b821bec5f10bea3ab47778e5b14ba49ac0dd8ab103e6333212bc0350c8202ea034c7bb0f7201a43c280bb0eca08e42f885f31d5639641e8801314ba49ac92181bb15760f8211cc0350d121ee43db813f1dba17d41ea8ea51ca6004c52e926b248606fc1f282b3095e09f2034cee507aa01a209fc03501761a241be406994ba31744788eef0c9e17c43b28f06809b3afc05685e70bca1edc3da804d0eae107411c84211e1601a472f83d7027d08e63da87b70bce17940268757015a3afc02287b90e1a133420e842104720f5c72f8ee707aa095c2f88c5d1de5095e75880131dce0f546508f0884731ed43db85e70bca1d5c77383d50bea3ac46658f08827f3b9c1ea8c5d1de617c47588f090026336a026c13f009901a677387bb0f72175c2e885f50be63ac42658f091de612d4344871b1ac501363be83f30a463afc05685e70bca1edc3da85d10b920f2c1e383c10772158c3ac8a2f009a39bc5fe8069244602de90e83d11d4501a6056922b04b200746f4404d896601342f885f507aa297490e926b244601a402f8a31045901a671a8e251c462bf400c8d90809b0f54328878f1ab649bc46d927f009a38d405b8e3b0aee2f1430881ed07ce1edc3dc87bb1af6127494684cd19520a8c034404d87aa4874911926f24fe206c02f849d2456126c116813b0272135c269825904ae15d411c823b031220b4969804c8f1f17cc1ea926f243a49fc911878f045a08dc72392a51cb11e3e02f849b1c5212d471d44b387aa38f402f88771e0e12cc2f98ead1cb612d411b8c79093512ce02f83d51dde49bc90e8689103649fc9118035027604e424d822d070e1694259823904761e3c42d804c90ef17d445b8e5a8efb02b42f385e50f6e1ed42e885c907820ee409f92890ac504fe09f8ecc87e7148c05685e7008a) (q (ReplayFast.packedGroup 6 0xf5474242238346042c24986b70d6a3b343c28ef90eca1eec3db83cb0772088c1538d110caa11e41358c508447042c76687851df21d9411187b90f6e0f2c1dc831d0caa11e41358c37186a1af4646431d8f761ee43db8d7b19561af46b242238d6e124c2eb85d10995042e0d18ecd04463adc35286ab02160c7477a87851df1042e0858f06863b088c0d18eb70d563b3435983c107720d443dd87b90f6e1d9468a8d11063a15cc780871b1dd515ce3448cb0863b0f041dc81a31d6e1acc1a886ab04461eec3db83cb078e34442b98a7b04d60c446288cbb0caa0c722b9c3c10772068c75b86b306a2088c3558ecd0f6e0f2c1228c07046e024c3c28e568447068c76680bb04461a843558ee30eca3b7a111c0bb006a3b340d187b507960f041dc82230ae63b7c32187651dc61a9c1a889d91812294c1228c7514f647ec11445738176068c3dc87b5078e0f041dc86a50d660d442b98ef7146e29ec68b82d90d76326a2b9c3c10772068c3598351009a1eec02287b90c5a18bc05d80350f6a176c2eb83cb0c863024122821707ed088e0d18ecd0ae6088c7748eeb1dba1a9409f422387820ee41a8803503463b343dc87b504461a943118ef71df21c6c68b4623817600d434485a18eca3bfa111c2231dbd15ce0d18ecd0d661a9c76f813f1dc111861ea8f0108c23a32208c131161d0df631d85ee861b2d9c114428198a2314c39f8c4a83473afc0d18077009a01142f7863b1d85068e02680450bde3b340d180770f6a0f041dc82810e7e00d4025864308220c341a88ab713b23a12186cecd03460a043b2873f006a190c03b804b08220c343da83cb078215cc338837c8ae73b343da83cb078204fc53d837d848a269c60b8e84861b1944766804d008a1eec3dc83cb07820ee413588910f1209141a886711d5604fc73c83d10c5e094c17042818ca201dc3db83cb07720c34140826b06fa26e42088bbd064b08c47424281861a3b340d185230ca20f2c1dc8281009a01143dd87b90f6e1ed41e083b90e1e15cc16d835118a234444eb81df0d1218bc9308e86850311e4140832488f33b3405d87850f6e0f2c1e08689196229ec122809304522694907430d9d9a02ec3c287bb0f6e0f041dc82530caa096468883511cd615cc0d2c01d1bf5068e3288ecd00ee013402287bb0f6e0f2c1dc81a50bde0c3423c857304d6068c33885a106fa105464186551aed0df646e837c8b433b343b28ec6834719441e583b9034a11e42b9826b0f7201143da870f05b61c342668ecd009a17bc1e082450346224411b8e4104a607741be87650fa2168223ccecd034a013402285ef061a1e141e583c108f2091404981a30c461d943ff8f068c471edc3258c1888f33b3418687850ca201dc3dd87b707960ee43388f070eca11e46bb841511ba22641be44798ca201dc3db83cb07721a2432a8653196229ec1358c71082a320a186c65100ee1ed41e583c1077200d405d804b0c8610442098d57184a20ac1228c850ce209ac53d813e834b3b340d283c107720d443b287b713ae2b0a0d2c3c107720d44766804d008a1ee43db87b5034a1c3418686dd056611e4749862324c511e63c2804b00ee013402287b50bde104c68641a587820ee41a8804d0f721edc0d2830d0dba0acc76684790c471ed41e889d90f0a3ab223ccecd08f2294c749860590d60a7a186c3c107720d4476687b51e0e1e144ec8478834b3b1c3dc80450f6a1c3c1e083b906a2194402687b70ba217241e583c70db61b7425781a504d622f41878111061a18142b18c4a861b22f4328804d008a094c8fd88f31cc106963dc80450f6a1c3c186804d0bae17240d245a1809a01142f783c1079609143dc87b703461684311878905461b743c38e588c4701dc31d92328b4301dc02680450bde18ec3dc87b711223b8477f86db0dba127c1518c02834701dc20884150345140e35984ac896308ec63e44a38b4a0e1c3f74463870e1e42202c7bb0f721edc66b8cdd0c862fea1b1c4b5148108f62ad8146844f1014540415b82b613f43eb882684471a24770404b84ae012a0d1c7bb0f6e068c6078c230c8230820d1c2310f761edc90a81a2843307e40ec40f9a592488c11686470e8502b631c88e680ef01dc11884a280ef01342ed85c904460864113807708be02b40e68a7b03c237b47748363108e168477540ad809a089c03b801f0432088c02287bb0f721ed42eb85c9015a18bc0f281e101f229f427940f986c6176c2e4845f0f721ed438880930ffa03e2113c21907960ee413482230bb6172422f8363044e3afc6f188470dc9089e64882268433088c026801d002a01dc11e804d008a1eec3dc83cb078e02b410c862e847b176c00a85d7009a1eec02287b9047a0732111c04d008a1eec3dc85db0bae118c0e68223002a08f631b823c88c7118c111804d008a1eec3dc83cb078e007400a8077043218bc7294463809a01143dd87b90bb6175c1e583c70446007400a82190c5e0ff46398a33170511263798b928447013402287bb0f720f2c1dc807704460d8c13481e1087318bc75d42238bb6172422f804d00ee3ad41e583b9044609bc6f98eeb108e140c21c844901050ea635385ee864b1eec3db803519121cfc64041818f760bac56b81810ca630fa14dc05919bd037602d9224809b17943dd87b5008a037433e867b009a) (ReplayFast.packedGroup 6 0x144439c43c18c7217e45cd43b989d21aac2544357867a22aa1aac5b1072a1c243d2432186ee1dfa18ec1f90c2e23bc0ed42f58d3e1a6c3bf86190c720bc65cd878085cf05a407242e1847601cc3f48c7c84af147c39d42558be6072a111c5570839083635492e48377173c2e685c3003a13cc27686ab034a068c2c18589095506962bf85850955068e0428081051e03620c0c5cd02d6059e262815b81d6039c19b91ec806b00d460a4157806a2a2a09fc035166102de01a8166815f00d45c840ad806a2caa049c0350ee501de01a8480809b00d412a404b806a177a024c035079d01161aa83b106ad00d63dc87bb008a013402480af0d4604fc1ea8ebf0126012c72c823714ba00d49358eed0c5e07b40dd8eaa8097012405786a30096024c74880770c7a0bc478380ad1dfe02dc01a8eed14f639e4085c253246900d602480af0d4602b40498eff1d7e04fc1ea80770c7a3174210841d027e0f540258077009218f41788ebf0bc24a7c05786a3015a024c77f8689006a3a447838523093a1bbc93040b7827e012405786a30096024c74880770c7a0bc478380ad1dfe3afc1ea804d0462074415980b702163bb4344926f006a497c375829c82170f1c0258049015e1a8c0498ebf0476371c03b863d05e23c1c74880ad1dfe1cf41dc8a7b19ca39e418888e3145e094c0c0815f0a7602ac0a340b7809a08c402480af0d46024c75f81cd03da01dc31e804b05e23c1c74883c7077202dc7768a7b1cf20c441758404816f012405786a3015a024c77f8ebf027e0f54344850681273afc0568049015e1a8c02580770c7a2b343dd87b90f6e175c2e883c7078202dc16c809302161c6c0ab8e570d1232a46bd86bf0996358a0abc1570126042c38d83c70096012405786a3078202dc16c83cb048a3afc3dc8237056e2fda0abc09302161c6c1e083cb016e091475f80ad00961eec3dc8e8d1c861a2423b410b816e04fc1ea804b1d7e2974935804d008a1eec3dc810b1c863a1c11b862f03da06ec740410b82ae3afc09f83d514ba49ac3dc87bb008a013431781ed021602dc7264157827e02dc1ea926f24be499c7294093878e012c02480af0d460f0405b82d90796091409f83d500ee18f41788ebf14ba49ac056804d008a1eec3dc8f011d26024c72d8157056e07b45fa862f0d123bba05bc3c7009601dc024863d05e20ee405b8311003e0c4a05bcebf015a1eec3dc80b702b6068c38d81a50d1229fc64341a5815a3b0a0d1c04b00ee012431e82f11d95056e0568077009218f402582f102b60694780415b849604fc1ea804b1d7e01dc024863d159a0bc46ad891711b602b402281a303d607b400f8bc5138e1a2452c8af0816f056c05b81a39cd602b490b40b782b604fc1ea8077009218f402582f1009a01143dd87b9016e39ec77782e10c5d056e53d8eba816f01dc024863d159a012c17885d70b92339427587da815b0124056807708b2378c02d807700921ed431e87bb008a19f412580b7027f01dc024863d159a3ada085c23702ad02ee0b882ed169502be0258077009218f43db87b507820ee43ab87590aba0d3a025c077009218f4026804525ed01260578ebf034617b43dd87b5008a012c33e824b00ee239c22c8049243a488c114822f046e016c6e9404987820f2c12281a30772012472686b3046e0d444cd40af815e08c403b81a30bda1eec3da8045009619f4672804d03c20732057c1a30bda012c56387bb0f6a011433e824b1d09012e0d18ecd0f721ed43d583cb07820ee408583d5015e00d405d813f0d421a9c1a8815b1dea36247808e8d0096190c3b587692506345c6048e77048a091c03d8a7b144e3bac141847d24c21184390872305ce14ac3a4415b9d9a042c1ea81a3027e1a9c05780bb006a083490e92c904461da43b5864300960f041dc83510f6a0f2c6048745048e01ec03e853504b20194513815b162108360d1813f0d42042c1ea8ef914a621ac1064223834604fc350810b07aa4874529922310d6088c1068ef8844702bc05d80350c8608a2106c3c10772068c09f86a706a202bc0858ecd0f721ed474586f105421bb468b413f9d9a02bc05d8223006a042c1ea804d008a1eec3dc82f51dee095c321813f0c5e18b40f683e7243a294c52e92231076490c18e82531cf229ec1068e591556369218ec22b00020f8475542f59d9a02bc05d822307960ee417a8899015e02ec08584930f721ed42eb85d1191e1ae42658c7a85eb02bc05d8ecd0eca1842111c5a11de902be08581a30f721edc1e083b904461a843568351015e3a2c77b831d015e3b340d182230d5a3a2c08586a11dee11e41e083b906a21eec3dc83cb0e7e4a8468786551132313a057c10b07aa4a3c08581a304461ab43508ecd015e1d94748873f07aa1ee43da849d099a299c38840af9d9a11e43c6878b07820ee40d182230d5a0d440858493009a01143dd87b90f6e0f2c68886550ca61a246288cfb04d609bc0e98089015e2d7c17a81df08710bd63db87b91a2a1b9c3da85d70b921c4465d84ed064203bc17a8189105e21c223cc3c10772068c11186ad06a21a840858ecd0f721edc77a8eff1d1a1d9418ecd1507aa1ee43da926114a60b6c4358711053e133435e8b4c84473b0c7668785044606961298259034a39ea111cecd0f0a088c783831d04621b7c049431d8216))) (q (ReplayFast.packedGroup 6 0x1eb40cf85dd079213e443c894f12564b5c37387d71a0e1a7c303885d1a121894674847b0a121d2242ec5d3077e1cf43bf8d0b035a2ad4285872b0eca3af23ebc19f10f2243c0d68ab5035e28942ec83c508fa19dc3a486070a161ce468444f983522d642d28387035a2ad40d78a250f5a17641e2819f064e0c7c1958323177232d46848c950f9e341c23e87d70e72290437386fd19fe4b5c68184f910b91f5e303862b0ee233a4486850911ad1f3e2ee83c90c4e1a7a369c5d3077e1cf43bf81a9035602e43108b091a160d945ac85a5070e06bc51287ad0bba0f24328869b1a0e1954141847d050206b455a81af144a06a45ac819f07920edc135826f01121b4c65a81df177200bc19380c50fae1f3a369c0f1063e297c0c44621835206ac39f841188222d7a283c3050d5a0ab435683050c721e5443b86010e1e4b7419c8a4f14fe1d5c1a485070c421b4c2f745078b4e0ce4288860103d6007c12f84ed0092127c2834a4f8c0218e43ca83050d5a29fc1a488770e1e1b4431081eb04be01242e98a4e8c43180418286ad0f2a1c3c96e85110e7618e431085ee94ff0c1453ec6ad056121de1a1887706e60aaa53dc32d062d09c61cc867504e2180c3d44a7186820aba533c05b16d129662d384ec94ab160c0b64a438f4a0f043d44a4186721b5439d40db851e036a51bc519099528ce02c800691cf08dc473822c9463017c0034a2f845a28b695381be8227044c1174a27883a11fc20f4a2387a228860318be693db015411d84271061271e25780ea92770b2435386e292232b642ac890b8bda12b2477c2af065a0ac245ec63d16d9177e1c481d10bbe01ba23bc47f0d5e069435788a308ee12aa45bc4c109c6129a29dc63b083d13be1a4830105610f361ea929080a3014445e4155840e18c2033c5dd0ba610cc476405180a2103c476815480a3014403343258f2a13620aac0551b75014674d8155002a014420d84210bba174c000888f07c22214911843d035e06a4058824b079a23ca033c1af03520554058824b00a2019c00280551b820c94479415580b63782028c1af0356104c31d812f01020142097c1af03520f241db8a9b0161019e45b84930bb2172c1db85231216019c48880651d9223bc277893b0a7617f42fc87a91c0e135c24e88b1168a48144e3812f198e0bcc733412f8bba0f2434d84d713da06bc0d586531cea2e341798b9904f2288457d812f02a927b60d481ad199e2ddc0788aca938f06a40d68cd516f203c4567453b80ce17c45cd85ef0d4e174c2e588b7092614ea49dc5f1078a0edc18983170d4e4c52477c90b116e124c2ec85cb035206b449d805b138e006c47749c7835606a40d6855d028a271c15180e4938f0efc1db8350927713ac08a4911916e014400e893a80cf2444033801b00a1019e45b890b1222019c00e80509277006c033c3b7078a0c5c24985d90b9613ac0d781ab1b763b247038e6709ae0bcc0334911921617641e287370836108445b85dd07920edc0028523127617cc48888b5002a092c1fb801d04d617e431981ed138e4aec73149c791fe3b12485c41b0bf6242c2f788fb0be624ee1df83c9048a23ca488c91111fe016c6fa49118bb2172c2ee85d300b63162485c8b70d5a174c2e584930d5214ee29d856291ff00043c6453b835606a41df83b70a7501466dd80511bc123ee2ee85d30879019e510806715f522de45e805f00aa23ec479823111fe22dc71848ff80be156471548fb878a0efc1e483b717fe15646d848f3835e06ac03f48ef80be373a473c00111cd23b60d781ab0101239e546829e91c717fc35585ee91bb1aac38b48cb8eca242a45ec0631d6522de1e283bf07920edc02a805b0ab22ffc6f388b5049608a463a800514a522d60d781a9035602c420780808807046420183aa830f16941c38186915f0d943b748ab8d4e0ab244ccbcd0541224625780ec911f0fb46cb48778d620d0c3ac47fd87da1c6c1f187fd0c2d21c61638b8890db0f0c1dd832d048e072233bc28308fa1dc227ac32b0a16046c33b80c489e313d42e284f090b7022c1c18188908f0cbc14381df044120b61958726905716e40ce482787a20f4c8ba48238d66209c15892f3071a066c2738822904f1acc1c981110336208e2d684ac904314d424d47ff847e090402447fd910e23b23f7c60326411fae31d84590835035610385fd00320fec06a848f0c611fa610385fd003207341fd823f0c62123c06c47db82be05123e8d02322aa110c8a647bb873616e40cd47b9895e03a23dbc5810efd1ed616681c88f57081c2f98339039d1e3e2fa81048e631cc431a478d896a15ca3c4c5ab0eaa1e923c3c75b0ec21a8c3c0477d872a1e923b9c67b0e471a14390c28b0d3d024e2d380928de31a2432646eb97e61dba372c7eb11ed1aee1f683e08d7314342794671903e227a325c2d305cd10ee0e6836f039d10de21d85cf086d18de38787170a221cea311c4e5095918662d485af095918462ab88a28127143c04945df865e176a088c393022216cc0ce45db851a0da402445d7840e17f431945d1840e07322e4c1ab035a43da2b9c57307c9168602d80068ae722bc24d453b86a20512283c1ab035a039a240c6b3095111e62d9819688ef1434230c5af009510e62ff87950e1910162118cbc879f0e342d6814303310f2e1e9921a878f) (q (ReplayFast.packedGroup 6 0x3dc0c4420b82320e94285832b035e06ac0988a1508fa0a0c3d981730b32067c1df85d307920eb43a488d70c1624a457387270d6e1e04208820b06be2abc57b41ff8b960edc3d481af035604c450a847d05061ecc2cc83a5078a06a40cf83bf0ba60f240d686fb0df22be408a8b0701e20c7c70884ff1c2e1a24622872d0f02386c5ee841082ef06bc0d58131142a11f43d98599074a067c328866f0cea19e4581808d03ae05dc31486fb0df22be458380f109fe1c0a0bbc50b02ed075e0d583bf0ba615b42b48b0f160a05ee365878082ef06bc0d58a1508fa0a0c3d985d9033e177446b85c1121a1f143b880c50c0e182401183fd15fd05ce0d781ab023204c450a8975026a0e9406081a907460e1c0bb817307060dfc05c8af515f212f437d8b0b0c5211f427a802f004a1f3457388450436077c0eb86491cfa19bc3ca873c823306a40d58b590232341c0bd8387070602e425e8c4a82f706ac58481a916b217741e481191a0e1a6c34f81511a160d942bd8651035a2ad40ff8d090a160cac12481af144a03040cf817b017216943c8894d129e235c43c847104ee33dc3358c4a82f717741e4869b035e28940d48b59033e12f43338c4b19ee09dc2d184710e9105d62d2846282a30efc2e9877f07821e0208cc1ad156a07fc684850b065609240d58b09035e28940d48b59033e0efc2e983c9050611f40bd8d0b0efe1e040ba811906ba0d840a88c951806204c0178aaf177105d60d68ab5035e28940d48b5903560e1c0bb817307060dfc05c84f5189632d427c8023005e211c5dc411982ea11f41418749075e054c30e8aa109fa05c408c4175850605d20bdc2830a160cac1b2827f02eb05ec0ba840284ff0d942bd847d0506142c195874902e60aea0ffc249035a2ad40d58b09035e28940d48b59018217641e2819f077e174c3b381ff064e0c7c1918bb9196a32543e786fb1a0e02e423e85a504fe1e0439b83571a161b9c674857b0a12128a13fc1ad156a06ac584819f0d6e1b543688cff1a1615d428286ea849306a406081ab077e17742e983c90f661eb43d78d8b1a0e02e468587470d361a7c33182f083ff21dc3b3827f035a2ad40d58b09035e289406085d9078a067c1df85d307920ebc57683ab0c3a2a8443a8a51109233a41d08bb9005e1fec67f885d0f021cec68586070c4a15ec39281ff1a0e06c423e8643018e300c0328248874321dc3b3827f035e289406087cf074211f4683487783522d640d5838706fe02e437d8cb48ecf06ac58483bf0ba60d741b28c950ece342a1d0c1ad156a06ac58481af144a06a45ac85d9033e0ebc5768aa114a221d4674835710ba33fc2ba850507421d2243acaa10a121ca242ec6b70d9e342c2bd876e84ff06bc512827f05062ee43e78d068df317642e583c5076e1be43ebc73914861cda3b3c6d10f011bee2ec85cb078a0edc37d873914860c6239ec5cb078a0edc3d283110d621d7a324c3c9076e09aa10dc1df0b960f141df85d307920edc3bf87810e8e13e4324821b0f521c1c50d44bd8bba0f24334869a82bb04740ae84bd004a2eda394c03102391b4e0d581ad112103b636886cf01d919261e283c90cea077c50d821a89f3172c1db874708ea290a1d0c17502310a0600a80171bfa05c4710427b809e00bc6d540c18b960edc39e827b0f4a0a0437d86f9018206a40d681150ba60efc39e877f035e067c0d585dd07922d645128d0b16122ad46818cb50f5e15ec1b280f709fe167c18f837f1c221d9470d872d0d3e341c141847d0e91030639e85cb076e1e9437387a70ba60efc3bf81a9033e06b429385350a5e0e9420887af018204c427c893916ae13fc46788c309b903063d781a9035a04540d7819f03562b7450a8af9160e03c418f837f09fe137470888c711821dac40a887510f6030408d428184f60a0439e85cb076e1e9437387a7035e06ac31483a10c9213e40988a1508fa11c45858667160519261d2850b0656174c1df873d0efe10443d7852f0a4e06bc0cf81ab0bba0f241d688d70c0e24a434f87270ece1d243108131142a0a0c5854621835e06a450b828316b50e862e983bf0e7a1dfc20883a50b960edc3d386510f4a1b9c31083a08c5306a40d58b5d02622c32208c1a903561042310c1af035613e40988383142a2bd423e8669161513e60d781a9142e11f42388b5b0cce2d4a1d2c1a9035606b451c813114910e861d183a1074a14bc29381a9033e06ac2ee83c90a160eb446b86071252243434f87270eca1a2c5ad813116150a0639e85cb076e09ec3d386510f4a1b9c2e983bf0efe06bc0d4819f0bba0f240d682810d3e18845ac8a251a162ad46848d070f5e0d94195850b050611f427c881510f205cc08c462183562c2227cc92b121e1c9c3b2868a85031cf42e583b704f61e9437387a70ba60efc3bf860705010eb63d8832b0a16192439442818ca206bc0d4819f035606b45ac8a251a162c2455a8d090f5e15ec195850b0e52249c49489070cee341c3338cf70b4611c446b427b8ba60efc39e877f035e06a40d585dd079206b405c87ad0c422d645128d0b16122ad42d2857b0da613e413d828304fe09dc6018d0717720a045f2869f0c4e18a43358d0919d233dc285803108f602341d644f983562c242e983bf0e7a1dfc685857b06ca06a45ac85a5070e06b455a81af144a) (ReplayFast.packedGroup 6 0x264c649431f80be14a2181c00d0ff90bd61ea8b4c85e30f445db411380b6044a170c05505c10af60098cac857717d42ef40d58fd20352039c05500e504fe012813e84f30d9415e40c38506030a0a8c27902a10a06197886c84ff0024589420d8c7208320ddc01f037501ae2fd806a843f17d449d421d843e0f0c10e427b8c720c9213bc5f30ba109c62f985d6844718f4111425d8d524b7212bc6a9087109263008bf884371acc978412b835a04aa09ac38f0269082e28b8a4083ff0e6c41541fd867e095a0ebc38f0f11070e2c58320833f1acc15841898d660aba0c1c58f0f9105ee00683ed07c505de1bb80ed8b0e1dfa061c47d01861b3407641738d5a0c1c156415d850a09a20a8c6570ee1052624280d70f8e021209ac755026716ac3d3411d91aa1b1a08cc4cb01cd03de22c853a81e30f241db82690c0209ba076c2830d15031e3538942818308c436f40b98d4a12aa036d2af18f901ae2f8872d0c5d00be47c865a804b06a40d581491c56046406081af0352067c0d583bf0bba174c1e483a501da2b7450b806d005e18a419580250b7a11f4238847b16b62d4c5a7869b018e19ac17a865101722cf4208838504ee0d942684025835206bc0768a1702320e940d58add005e18a4195850b00da15bc0cf806b0172165c2e080f1004a04cc4c08a8080d706a4076806d02320e9401786290a1606ac56e856f033e01ac2e0832b026606bc50b898101e2009454040f1902a0472035c119005e18a40d481ab01da2b742b783a50182172c1df85d307920edc2c9852d0b2a2d5c5a980c716b601ac078866d0ce603dc3bf8efb0f4a3bc420886430dfe182c59a85ef1652070c12240f78f2a17642e583bf0ba613ac357875f02f612aa078c50b0352172c1df85d3076e1ea43d386e70e0a1bfc078863d0ebe17bc3c086b70dae20b45238b5481e3172c2ee845c80d703b40d481190b2a2d4c063859316ae172c1df85dd0ba60edc03587a90f4e1bfc623863d08ea1e043af406b8c0e03b40d48b5b023206ac56e856f035e285c060865102a219dc208890d120a060c52887250c8201ac5a840c78bba0f24333869a805f01b40d480ed023206ac09a802f01e2164c2cb8b570df202e2036c1a901da03040d583bf0bba174c1e487b30f5a1ebc6c58b5b01722d7c34f84f90f0100be0d480ed03562b7408c83a50bb20f1428284ff0a122d545ab8b4f0df202e407b862100da00bc39c873b14821bf43678b43168e10441af8323070223aa017c0f70c4206a45ad8135035e285c1e483b70c0e18ac594802f064e031c3fc861d109224340fe877103a6194432a826b167901b60d481af142e06ac56e85dd0ba60194036843d16a103de2ee83c901ed04d60d481af142e17741e4847d08f62d6c5a780f78c4a1a7a078c119035206ac0768add0ade06bc50b83a5033e17741e488d710fa17044a092d3117620540788b5b0d3e1f3c3128b29169e0c9c39440f1823206a40d580ed15ba04cc2b783a501820efc2ee85d301e21adc3c084110e4a19045a88aa70b7d01ae0d481ab15ba0d9447d806500d503c60d481af142e06ac56e8981077e174c4578b5f0f021b3c3688b5516860c8c1ae872902b903b608c81ab077e174c0d681730f0203c4076862881e3174c1df81730efe03c43c3863d0356046409885dd02ee06ac08c813101ee2c2c2cc81a901e202e43d681af142a11f41d2850b12ea04d4060819f11ae2534529817518ea195411741778ad610cc580417382ee06bc0d581190262285407b8b0b08fa0a0c0d480f101721eb40b98599074a03040cf84110eb615b477d8f030d123bc40c486290656142c3a488d70eda24a43954189835e06ac50a82811b5600c40178aff0c562b9a0bbc1af035604640988a1501ee2c2c23e8283035203c405c87ad02e616641d280c10bb20f140cf83bf0ba619443c8894b129a241c3b8860703121dfc208856d11ae142c31481770e7506261df85d30c721e1a0bbc6b7128e29444a6819f035615b43b788d706be141457b86d5160903de0d481ab01e202e43d68173035e04640988a150b320e9406085dd079206b434d869f0ca2181c0a8879108221d6c4a4894d129e15b477d84b901ee18a43e7862504f62b9a07bc1af035628540cf832b0a161cac46b876d08e221e458182770cd62bd2078c173035e06ac08c8131142a166406085d9078a06a40cf85dd079203c4585869b0d3e12f433186670cc2054457a8b030162075c2088277011611c46f78dfd0f5e1e541e08df90e6e37d4314871d0e3e0c0a078c1730356046409883a5018217642e583c503520edc0d6817701ee062431486fb0df22be408a80f11c421e543eb41898ca206bc0d58131142a2bd4045847d05061ecc4ba81350b320e940cf850b0312235c43d85c110be243454387c504ba1dc442d80c50c1603c40ed80250f9506260d585d9035e06a41df85dd0ba615b4587877f02a21d1c0eb8673016237ac30483f515fd03de08c8131035605dc57a8173035e28542cc83a50b960efc2e983b70f521e9c0ff86e70c52142c105856d161e1e043a386b703ae20b43828707123e2c1c57c8a8701ee216a0bbc1730232166409883a50b9606ac1df85d307920edc0bb87a90f4e1b9c0ff86290a16082c2b68b0f0f021d1c35b81d7105a1c141388707123e2c1c0448af9150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217612c8bf090b70f445f548498a66494a41bc81b027520d626b82ed123a2bc21c8c39104d120b60b888189057148c29a83af226d206640c849a901b20341f2481389ae0bd2406c32509351ff612892288ff7245422247f984a648a23f4d1030be244223ebc2370f111f3e009871d87a21c723e4c0610a6649523c3c4230f0d1ed6199873a8f670e340cc47978b8a06723c8c68f117d1dbe3b785f30bea47923c4c05f04591e1e030853314961dc625a870a8edf44442f8910e8edb08ec1164767a32617d4878475b801e015411a92368e931e543b0405380a6001a3a3c42914c51cf629a8ac28e630a4434f472b98aa076a394c13b103a21a218dc25106351c9e11081c88e4b157420f472385d22f2a38fc5e70bc61cbc386471d80b62a02381c85314cd185e38c86168dff2e2c43146fb98ce2e62109c2130f691be63b28bee8dd7045c07e43ad896a0adc1d646d7895e0f3236ac3ed03f6203234ec2ed14e919e655886790d390fce1f988848da70c1438946d18be21b3e2f285e30f2a1c8c13d46cd84a62fc2345c7bf02f515ce20f841b0a4610842b946798c8a185233bc5c30b9a13b233ac533174e4922312c3d10c4919be0af80e68cdb004c333c3d1198919862e785850345196e14882970105195603f8b2d010919261b782448c570ce439d4629866e144c8f64625910605ea201c367033d0dc61b8836f08060ef41b8836f01b201fa2bac30503d501de2ba80768c431d943a1461d837e193c47288348aeb0acc1e8900f0026411452e926b16d512664e18498822329146924077822215d403b45df87a22a022bac6d3095e179c48c8575095212ac07580e902d605a43c085130b4e012c2fb85e70bc6007c00c812b09e647b41c385df07660f0c17e826f03d515d682484b5208113f621981a288570b6c2694403810a122c03f435787120122173c42f05cd089e38d842a80ef089c088801f0bce01dc256852306ae100c80a9011084606121abc5e70952130425685c102d617942ab854b0ab2012c217841b090a0204041816904620d5c0c482ad05fe0d4a1abc3d10bca0d5c0098a53107613f40df4357a02e0d5c80a44fd89fa412203bc5c102d6179403b84c1093e15d4230c41f144e118203bc5f70b8205ac2f3891901d212ac28985230b4e13cc0258077080640547fd9253202101de28985e5085e106c00c812b00ee120c39891ec8bbf179c2f284630d2215943ca82492511175e3ca87568ba316b40cb41bb803206ea0b5c4c502d603aa2e0c1ad035603922dfc28901b116f6270804a8b4b0214147808087af06f41eb88368b330e643d345978d22121c31a457b8b021de22b7c0191e4914b659086c68947179c2f187130e1e144c2d884ec875f1e541ae4387860a0ab2088c1110ade0e1c296900e8747094c5c64387870e412425785e7095212bc36985e70bca12ac29f854b075e012c21783a308350ebe27184e109450e8e1d183d10bca16bc2328a27208a148c1d74387a01e004c25783d114a60e1c00984af07a212d448c8a31200915be2b785758806403a2b7c2270222403c2b7901a8747179c2f283a30aae107c51385b508c915be1e885e5208e487415e9223084228fc2b6d20320050ebe561904c86af1074111852315864062113c357201e089c82783af20b1089e113903e86af0d5c8074569883e289c1ae879708c9142e2be85850839044680781110a1614b600984af07a240fc075815f20060184540450ba01e044420144f980c2001a22ecbe115e10446088845d095e179c82484b5208212a407484ab0a2604242a584f288bb1794231900f0bce13e42668de106ae12b422e84a886af0d5c82045058b5619ea27cc50509f1117629f854b08b914162f283d114a60af42108a3f0a0a400a284c4e3098212a2282c01307a228c227cc4f9208113f615b902289f30f442f2926f057a49fc210849709eb148c20e44d1822e03a2251c4a309e512f608480e88973155c25544a38a2603a2231c44f085e106a22ec4c1009510e62ab822308ee107a113c01307a20af411383cc882349ac43092668223044480783ab207d100e81f83af20890ff65d3840a8757004c1d543af88460af21d6c01307a249bc52982bd11d220ec3638647037d0eae1e8806315010e9629883cc822304448119049201e0f4493443a1846e28b4473438794622464804435d8bce17941d0841c864f0b6c3c1871685cf10c40254149851201fa088c38706ba0f442f382e7055a205c16d83010222004c19381490f2a0e8c1af9004864f12bc48c414986a605242108a5315024aa40ee8a31044a402480588cb200d0b9e2f382ad102e0b6c17d830102220b9c539801307a20af454084210446017c80242e78bca0b9c20e814906a615640a083d114a60c9c95481db03e2012479480cf010105261de836906d60522173c421057905262f2841d0836052404341118bce404c08882e70f2a0e8e2ab8223074310c445e42e79ff6017c1e8835306d20dac540800d00fe3c7c01d82e6870f0e1c25a9048870f403c1abc5e506ad0dfe25a82f486cb22e4410435d87a2179c806801306ba407415681111ffa0d7e02f8a808223179c2f2855915b2289c25684550222138405b435da03e40342f284b506af0f3415e83258a460c92193c01307a2179454082bd00a20c96210841c8643) (ReplayFast.packedGroup 6 0x1e945ad87c70cf50a965ae80670dee0a94447c1c70b811ea676083c90bba1a7c5b44751911e3ae237bc5d90b9606a41df85dd076e104c31e8b58854b17742ec8b5d00320fdc11883c507920edc3a88be50d3e180410382710bde073c0f5801f0dee0a9418947518bba006421085cb076e1d442328ec116c217f430187a916d33af475c85dd0bb20fdc4478689101e317c32c8d3096c317742ec801907ee0f440aa8ebd18ba3ae23a8c5cb077e0edc300867f0cfa17bc3e380250ea20d4496287a496bb0efc1e4824496b717642e581a9077e17741db8025016e0d3a5acc025016e0d4a5abc523249d2d56031921319792d4e09184c901cd2d4635682ac969b0cf45a5c28d04412d1e1c7835296871a9c5ec4b4184060afc59fcb3f039d2c9e28b8b268e6b0b1c57c8b410e692cf62f98b3c96830bdc9088b3f8bce0ab2582c6b3071a2c1259ecb890bb6074259dc2c71601100e1828403103115d6301857496730b1c0e54b358ef61e042a08587163107960f281c896671ce41e3851709512cc63bd87b70fc21dfa315c5130a3212a22c7c6ad23fa2c34288862a870f1ab41c343798b1e0de43c04931868624c2596c2890d012cae1c4831695fb01e457e4b29851a31aa590c28f05260722441c2a31632038c0a547e1898602e21abc32d06ad16261ea87cc85f70bec16082ac86bf220c11540398fc2221c01c835f07c505b607280e90b1205b258ec57d0b56012a104c25f041207aa524c05914912c6e58d8b1d0a6614d48c74b1da32e14dc8c24b1ba18e430c29890c096331acc2554aed8a162bb2335c4830cd631a258ac2c702e52c4e15f82fb16012c461dc84e9060e05cc0708114961b1ab418286030e2d29ee0cf8a7b03112c2e47c8a6096131a1434085f90d3d2c1e0a28b0587260ac2581d1270eca4492580c6b305592bfe35686b10f452bf62c6816c814f16dc053819695f71a9c16482ad05760aba57cc20717112bde04084850146068a57ac5eb0bd2107425584ad0b0a2bb628684608baf18e42eb4ae78afa14342d3804a95c32c9c3704add80ae10942054ad3871a0d42567c351071a051a1d4c5f107512ade10b8870955712d44064a7585ae01ba50dc0ab029924ae22c8572905b057c32a473d87aa1cf23d7c3d314a513e61e984f88ae30f542b844398c7a10e206ac5f301a909e63d78278905717c453a48198d560e1a0a8c46f02a1118e31d84628f730cdc16c44d181fa134414e46ff82be03921d7c55d10650d7e08b87b881770d7c00680bb075e2aac2b4c0191ed50ebe1af80bb001a000456891291ea614cc00a901b02e219c41ed881881770d7c0088013001a02ec55b801d000200647928f1702e220ac7bc83af1eee135c17686fe875f18f430187ef14363dd425a88190a460ebc2b4482b82e20d7c00680010a6a20b409d84b5103a2b4c7ba40bb86be00340098011000204b4077829909262b3c5688fb521c23d4c00a901b02e220ac27882ef226a135c17680bb25e632ca415c82b0bc624aa415c63d1386286c89984b51032148c415856895af00547a64acf86be00341e88acf06be004c0008ad12036438489b81710a6a20b409d84b5103a44cc569c5f512852b461e88a82959f2a0c00a8f52959b0a341bb824695970da41a74ac7891a2f92268c2b309a12b162fe863d173522ce4598770957b47b42e6816c955714cc555480d917222244064abb829e0acc0754ab780323d3255ac217171120b629a805910592ace1758b8095634aa45d84aaf883e1d3c33d486d8c7a21b2392c63d0e492aae00083cd07b6493a545c23715151bfe37f835a954f17ec9904aa1a446497c29447d584a60c363ea82b3053e218c432920524460c340ec47d5839e07440f682310faa076254ec50d0e252a6e0e781d104061ffa549c7ad0f5e1d02546c5b10b31024640492a901212a2e21183fe950f18cc53fc2950d35041631d85ff0209014e1e8801100a529d6350872d0db5241692f8933053e24143a14505881e14142b14a638c761a6a52fc29301b129462d887a0919f017c46747fd85d61ff2527c0551f11292e1e88b3e949305c409d4a47867647b2522c259045d185e15986170dc11fe617487f89133018c44c435f87a20d7a46bc05b11ad290e2988b86948323443704a398b621e9a50bc05902e2285c5264a2d8a6a289602c8171106e29321d1cd5b240a0e8a048cb99171a02440034a17900a03fa50ac5850b12068a4a1c85312851a2e006868a8933135c24c835a921b1a8448649c38c7a4c82486c72d0dc122ce459890d117125d61298be892971cb438649478d624b6a4a1c869063d250629b840a92771cb40e886e1127305dc36e491fa52a247a495c3d1121d24a62c5843c924f108c45f491f85d2134c5f181da923b1b8c36d891586720f1a487d21d14a62436911886b063d24163b18904920f18f435785ee920b0acc37148fb85d22a723f4c7e90bea17cc8e248eba14617d483948e7a22a17d48fa48d7a55e4aca467c2e9113122fe00688bb87da0bc2457c17104b2044a338c0630ce122462e3843291074b0c326487d846e08aa202c405248e2f3a43bc237172521d68e085f1239519c6924867102751ca639482a090db157420e470380b61f3438143f387e60f92430c3770eb11fd622187f490bf08dc42e45df8026177a064c0c90101)) (q (ReplayFast.packedGroup 6 0x10ae21581ea8fbb057c54a865500fe080406981cd16f210ca3d1c2cd02be0e5c09786d387120e4c0a2439794de0e5c0a240e7801a3db206ac26b001a035407386df05ae2cbc369801f1e72003407787a31e86057c88b47a38462000c49046d381ce0b5c1358b2f001a009400f911702be3d5c79b839981763d021a1cf6b18b63dca18ac6c905a6012206ac00d003e007406a83151e59035606a834301ce17d426386a50dc10dde59f821b16020e240f2c5dd03c90d0e16b80e7801a3dd206ac01f04d600340008afb06860acc16382d71eba3cf406a80e7029e057c7a28171026e1fb4432829e81ab0b5c166801d0982082c07187370be609dc10385fd01aa02045d4823f0bba07ac0ca8263175e05521a1cafb01d2131c7ba43158bea0b5c26386a50dc22bec07442ab80020c52135c00d00223c5a0f1c317040201220efc1e303be0e6459f825f00920da453781e10391078e155826b0bc6078c59c426b85560e6457f8b3f04d61e9c51c87a30b8a0c14369827716861cea135c39903be09ac14381e90055077e1cc81df15fe4bc20efc399167e097c02482c3055e0e6459f825f00920b0c2f3834303be0aa21a1cb3f04be012416181ce85570e6459f828500920ddc2ee88e1006a2bfc155830503be1f743d1843b0bca1d7a135c343009209ac59fc2f71681215e2ea8856942716b4630487b8d3e0f0434d435786ce0d5a402c87b0b53230426d451b8b5211fc025402d8a361cda015c2c7167d009e0158027005a284a268c80524be13425e2c5f32629176e1c481d1039e0cbc2ed4a9d8a2e2a724a5c5fb129529161d883bd04d1240e2ff89028f3b10a411d864e8eab016c52245638bca178c20d841f17da15fc33d81d70f3a1d542b14bc18d5612ac254853f09c2012a5dec5b30b6e24425dcc71b19252ede1298c7c97530bf418485dc974f0bac5e546958f2a18e413d87730d2a2fb25ccc33b0441252612881f924964aca461c8c312912d965b290cc82330fb408c4b91828e2bd40a5411985d604625c5c52317912e0e1de83c305b12e061f08b7d87da3db25bcc5e70ab22de42564b7b819a0202362cd270d8918a631480e696f3179c2f2855916ef1efc2554b718a26039a5b4c15f15ed2c4628187bf163116f631d841d0d5606942de4307860e208c5884b6187a6109c46545b9873616e25aec1030339240e3ca86390cf90a0e31e8282891f005c0ce403f891e00fc06c444b80362bea0a8c46f0cae0544481844a84df0ec41de826e81af0a2406b4b5b87321e925acc3890bb51a0e3528682965b0a5c5964b3d802e07fa58ec7a7020a1e920cdc5ad033528f62f28a3c95f70cfc28f91ec95eb0e340ce45b98b720662021c04325e92bb62c2848700952b9e28f833f0e6d031623e80c495372a6c882823b1f552a6e11b82351fa5188e355862294fb1cec10e8221051a1b7a537c367071601224a2c531249d1afe92f927f12660a7c24d86bf0e8520be00680111e211a7634e835a830f2534417818691ff127c37148f39eae23b68a883ed22792336841909307da3cda036c235001e01b245ac81d0bc1030e128825301850a0e2a2841c818b0a0c06248838ab61f044418a72860f2c4427483070286140a44ac5ad0b66140a017c689005e356a3a4c6a90c721d22447cc430459213e29883ca8fff039407382b3095e29ba3e5c4630a8a012a181c1f9060500960128afa8f7f00945764461804a11823d4c02515e91d460128b1c8e0f00945734357804a0d5a37bc02516791b260128a9a8873009421c42e7804a0b9a2eec0250ffd024e01280928577009415d4477804a11da2edc0250bb500d60128034815f009405740ad804a02b2025c02500950126012804887fb23fc25a83fc8bb3017400345bd804a1aac20f8a27095a11542de4307860e29f206dc07b01b51416003889f0a0a10322ebc5ff0c764b122e9c6b3098e0b2c37145cb83da1726128924b14cd170629b8a248ae3135c2b84505812a28d221ac1711301009674d83d1004a015400887cd10a608b411d8ebc804b00946dd43df887e092c49643d784b228d2034c06911290f2615b83d6878b015c4a243bf80b216221dbc6a509510c763e581d8862317e44a342a5909e21020d7cc752565019e03392b2835b004c0de402591e6009447641ab893e04520d4c55f028d04be10385fd03d5046638d831c81e310841ff4067a40e2e02028c6a90bad00961e88421035e06ac0d68b5d004a17242e080e70db2237c257804f07ce10d2012c42104622d7403386f7004a03c41e881ab035a17242e080e716b6071c16b84af093e01442078557094217bc08c88b5025e092c47185f90ea206a47478e8911963a520d4c1a91b261f646d341a987a200343df83de82330edc0ae83c503520edc0d68021022a0c4447185fb0e0e1ea2078c5d90356174c0d685c101ce0b5c2654025803a2d741528b59111e019c1e483b704de177437b80f102321a7c2e581a903560efc2e985ef03c2073c01287c70cf62abc28287a5119a0512012c025054e2d6a08cc0190bb217741fb82070be6073c2f785d90356174c0d682710d9204625acc2a501e20f241db826f16ba006403386f70bb20f142ee8b590be60fdc2f788e304e21a9439b4b59854a2d7403380f107920edc13785dd0d3e223c37b85cb076e17bc48388e30d66) (q (ReplayFast.packedGroup 6 0xb54024464f8846193a44ed099096a4242442c3e5113a22122d1c5a308891dde35187770db906de0db92628c33179c30c450b8a161454025427d898e09f20f1c1e3039100be3c2802e983b145c2404c1b978e012a29ec4b509ae14f2498c5e70bca24c43ab4c1987a601743e644d185d2134259ac01901a91d36128821884fb179c25585f1055e1d3413e4931966a0dcc4984a71858a29c2599cb790bad1bf615b82aa84fb1acc2548b0104fa0ccc37e8b32982f222461e436389ae0d8a60ac51317910cd619a8a6e888301ec22048058b3613ec4024c1380760cc48f6432f865e0cd4580471d801a1c72608c5e706620cdc156431d80b6094418e4c0f80fe0204078c23101e124b688285f323811ece2218259125904f6058801b0f6604f4040435f84760d7a5b6c5e70bca2db2605c4570095129625f84e109491f9e1e9842704761f9a604c1f91985301e3c48cd30e81301602f80551f45176622a804a874317643d742ab846e0aac1d0439d85d60e723ebcc750fad2fce29180f69673002c79a414f8886053a379c6f317e52a1e11d8b38873b49d41ce462d950e18b2314c62901d50e5629f804a82671cb44a58713072a04ca194c6930651300e28a875098033e2c11a901297ff13ec1f84bfd855e176c5a843d98be60b1c1ec887116a22d640e84bfb8e5a17c42fd806b0c662fe624683f697ef015c21288be97eb0b443e94bf383f6002c0de4397876a0e5a036c05500d92b862648ae090bb016c42e474780221d1a26ec59d09b9053e02d814e942b1aac50a46958bfe1a520f1c32f03c52d561e98b5494fb0cf453e485580be21522e0c3d30b81163e182858e955f17ac5574a2d87aa28b2345c3d10d1513ae2e384ea95ff166c57f494180c225023e5c5510f952c1e1a38b068e6b0ddc39a41558bfa0552587cb0f0a35252e350894a96bb0e4c5ae44b98d5e12e2552c05b154920be009882e85770b5c15d42098bfa0822486c5f112192d661978b588e9b0db43a6451b8afe146a576c51515d904460098110955f18ec5574bf18e5a1a842f886db06e62432565c7130b621c3a3a3c3d10e8d14f61ea853c8e0f2b2c38346778e2e1c3c33b8acb0b6614440254beb802a1f1a03cc0790879061e2d785b10d0905d60c3817497d316bc2d8867a8907120c3424be78f2a18da275c5d515960c2c27543cb80c60f2a5b8c50d16e12f76795905d07da40da5ecc4590e492f565c1911697a708dc7bf4bc3a0f244d426b912a94d70e2c522834e943341847c78429207111f65e18a19006229aa23dc47b08fa11c46904bcd871600d25e4c57f0b4e012a05fc3d5017d137637784dd07012ede57a8f6503e63d4213fc23b04fd14b6296829e975f153c0254ad5913e31d456a4b478f2a2d1a5d2c5a709e617342b24b4d8a8613142534b4382c20d040a246298c5212a24d9c2cb098e03a24b1c9b312c6122c06b4b4189122f92585c75504b22c2c4264b3987a6109c62e4b238092177410781c894ef108c1fe43e985b60fa24e3c15f00fd21f66619207176d21be02d887c829f0964552886f14ed01d63f2924300ea0f940a789c69017230440543818dde0e02587c5c50b9a312257fc46d08892bd67a590f303f2437a26ac3d121d90e061c084d489bb230c26e474d8e9a1eda565c5c70baa13b254fc057249d28f63a58a3c943b31b416385db15b528560cf87130e2217fc09a492187aa297247fc54b0b8e170c21e8418916b0b5c36f8a75169a1b82455c7130e1e0e3c51c4835858a24c2409c5f30bb51f763b2875e8f471a943a688fe8dd70c143e046b78bc617ac370452f87660eec160835089371d8c93f925f00a2148c50e849a8947173c50a442b8b662bd21f5c46109590fa615988aa87230b2c455428b8c7209ec342828b07210f66163881687330ab416d8066870f00041748810862b1e7c184863685130b2c1c340d58026003406a8f4c838b237c0f540e790c61ffc5a286ea81ab003406a80e7096a0c540e28f5706ee204c7bb41c581ce0034135831507323dbc00f80d5096a124c35b80bb106a3d047bb815f038a445c1ec9210838b0034073826b062a0e647b780d5096a20d47bb860301763d040af800305660b341f4807f07d6071400e8655051210aa1f5c1cd0402007432a43e98c0608fc0e085dd17520e5c0f543998be62be413b9211058e08fc2ee8f570f460e621ecd11701ca0bf40fec1fd09450dde1638386862b007c0068f3682ff484418a40e7801a039c00f8f3681cf00345d2826b001a039c0bf8f5706870b1c1bb417f81de09ac0c080d50d6e003414c892115f20fe459c8f6f068610e43bc8f790eca1f740bf815f16f24b8a0bfc00d1ef2366414c808901de00440228f41193233bc68581710a5e149c15a83e907b20fac5af817f19ea11e45878567164612b23eec08901de152c2ac8197008a3d043afc17116bd0d0e59c80ef04d6060404480d5001a3dac21187dd0686148c2ad8f4102e219c21a1c00d01aa248459c834304d6022407781811ed6108c3ee86390d5e0a6435b800300022d047a081710ebe053c45a475fa22e2bfc1d98a9f15961d7a5a0c8a302be08f42d98b908fbb0a647bc868d0a4614dc7a0815f0fba20cc0a3824115a51a36924868d0c412ce60068f7095ff1954042807f01a610ca490c2b30006498a45ac8b5026d) (ReplayFast.packedGroup 6 0x3fc1e8917905c20d544c783d522ee1a5c5e480f72062044c2ff86012302234448a9121160209440b2c7d92279044e1e882e1179203dc818863b07aa45dc634918300061e0c33d867d17d210fc125804b0b1a05940a3816f02250d5624383f485c303fc1e8850f0a220b84343806a85c31a5c4208421000a024e3268d2911ed01ae4c7863522f1000e04984b70c760f441ea917718d2460c03586870b620d54420869701fe10842cc87a50bfe138427482e721063f04001912109aa2b6433f90bf0496301c42a87650a4612ec8bf400387a2000c0f5801d049640c400c8c4f05c116661e883d522ee00143cf838f2302067c89e886705da0bac841801f224112de1e883d522ee31a42d8835501fe45f451c859914a20e3c38284e9033e07ac841913d0ff24482035c6971082108432688f718ea16c4634835501fe0f4400284b700d617a431d917d0b3207ac94d9120896f16c463488410d2e10842c587790efe12dc1d88b1c80d731a41e8918306aa210434b80ff00d645fc3b289a5132a282c4e2848916821cc433485f9137207ac0ea912080d70f441ea917718d2210434b84210d4a12dc03589a30bde198c3828a50896f0f441ea91770c9a23dc63a8b790f1242fa035c06b0d4a17bc3828c49123901ae35280ff18d212dc03585ef0bf2294225bc6a5176a2d02049c8410d2e31a41e883d5134e070c5088093141a122439882911682298c2fc918322ee1d948bf86a51709024e6348697134e070c508884107a20f548c191770eca45fc25d8c690d2e269c0e18a1110820f448c187690eca0f548bb80ff132e103c049849f13f227944fe846f0c1a14041f78791096d21061e8917a900f1d944c44697846203fc63483d107aa45ec8bb8807093e104c20785a7012608dc11d90ed1f8210bc17381cd178214442f185f317c245e434b898e900f0f441ea917722f608c407f823721da07342f285e716ed1a762f684aa8c3f17b420f46139422194c4fb43c98e7e194c4f842a58d123f420f0c6411345076663486530cae269c546899881ff0f4407f9083003e0f441ea917701fe420c27184e722f6209c0f6912103c218ec1e481d9054a210485f9223147e12c41738fc087930f44128801b20610a964f081d883c30f4489083d522ee03fc84184e9230231a48c18a5122fa1e1412989bb003609b207fc82703da0f4400280ff03c20f2489084d522fa330c12982a489ab0f4426a913d087e0f548bb8459166640c485f825118b113561e8831b0ff240c422c917c879303fc0f083d107aa45dc27084e518d2209c26a917d089e0e542de41e181fe0f441ea917718d203bc41383c92242180c309917d0c762b6485f801d206211e40b88981008a100c0f08b470d09184e1e883c9224203fc1ea917709c213944138c6909ab19441e8917b09aa08c411b823b21da3f04103820105ce45e434c80850d12060c4f48647141513561e886510c060f548bb86ab22f607b40028003045a223c42690ed11b6081c10091790d321a2430989d313461c645ac88aa879303fc1e883d522ee1384272917b104e07b41e48fc109aa21f48be44d583da209c1e8917b18d2460c07f83d522ee139427083c91f8218ec56c90bf0c7617fc1e88005000608ec2e48789111e40c442890ed01ee24cc3c785230c4245fa1e4c3d107aa45dc17384190836156431d90bf22fa330c12989e081ff0f448c08c6907a2460c077882701fe0a541e484f30b86171c2d38a6308c10f2607780ff09e20a544138c6907a217342ea850f0a2229fc531869f0bf2187c26a85ef0d4a1acc8bf913d05da0f2226ac0ef07a2448417985ef07a245ec35286b30ef245fc17787651389059620e8b110b1601144ec89d70e7e274207fcc6901fe29440f683d1099a45ec8be8785186a2834890868922f2081c26a83d122f600140018237111d03fe0778c6907a2133427880ff0f060d542d887a5071e067c34e913c81ff0f4441380ef09e218ec0f68c69099a28242d78459089e13cc81885cd01fe448430081e10cf903fe31d8c3105e6211440380ff02de05c485f8a3f0ab21ea40a38b11029a10f433e816507160d42504c63b07a22b6433d8681217e180412591211862278690488408ff70f4c3fd4993a3ce478c3b291e4932308dc2e4487d847621f24c7c98f141227843068992931f31cc4c78609132131ce307860b13bd31c60b8898512aa023c4bf4c6f803244a2635c43922e931a61e883d522ee10e44134c67800a000c517c237145d2e361298b8c98cb0f441ea917698b305c40894c538d5e15045e34c518b4e16bc20b4c4f816a3d82625c3d1087e113c089825922f9312624f87be87930f44001863304e207b41e490ec988f1abc02580af09ce12b260bc89f182d19de0ff86768f5315643d44c25802200347874bb7802600347994af5976e2bd461281fb22451df61ea92b88e031c043be4c45a0ee3cd40fc9086988700440068f0c844b4aec52e8225158130fe1638b50987b12d43a34c29802210a46144c3985620d9c1564c378a760e562a5839497c31dcc5ad87a50cfe0ed45f64b8d85e62f845c64c3585e630c45f0cbe10de930a669184b0984f309c00780091e95309e7d4800b1e2930960f88af4984740841289118984307c40d64c1f95c6091c148867e8d930804101804885ab080410185f50d92)))) (q (q (ReplayFast.packedGroup 6 0x2344ab848b072a18ac28b896d136e03cc19584db118e231440a868f02360fbc011860907f626d2062c3d1206102d60498131000631943088911016a031402280d681b70254047895481af0f444c089ab139a025481840c5816a024c098800318ca184448880c5008a03bc3dd83d113b226ac4e680d70cb226fc1c9819b095a45f42f585ed0d09035e1ea89d9135627344e786590dde166c1c088c309bd031605a80030262319448887bb0c220f4c1ea85d1032e4c3c97985c306f60ec41c989bf13b227444e786ef0a721dfc4eb40b5812604c40018c650c22244404480c50162006c05a40c587a2122c00d8015003a3d8489e908301b6448417482a110c648140ed8bcb03da07c48bc90ed0be6073205ac3d30b7201144d589d9139a273c1c286590b361134439894d25ae0e0437386e9137e27541c983330625024e04983d10262000c6328611122242fc05a80c505b6092c1e8922b109a48140ee80a4818b1acc0cf8c39237d02d61e8913d0226007489082e914b5029600e9120812704c40018c6507a22444052824b206202f40498487032a0fdc24084a70a3a44f450981d9018a254405a922912b207a489040c5800604c405280bd07a240c46328911012606542538a1303b2120489e848707ee14740628113016b0f4416d80f5022a420a049c0a5017a0f447b08131000631943089183122242fc74e8e9907aa024c2e2854b0a0601144e689d1139e27244ad84710a4e00cc0188805131a25bc0778a468127029405e83d120623d84001813118ca244463081d901260b9c7e08153016a13ec4ae40938126000c0988c651222318405280bd07a240c47b0851f01ae031401889db011a260a062c96b011a25c205ec48b0b7d024e001813118ca244463083d12062029404985bf000604c463283d1206224446308093018a13dc0528f610c2242fc0ec80d7017a05e44c1803112d614642408045130105e61e883d502f202340b884db13b627d4462868f07de181c304872113e5035e1e8813109ee45ec001903103b2173463286112306244485f8e9d1d320f4c1ea895d12be2554236859b02e2136c40288c50ed222a44b48aff01ae1dfa0a9c00302620f4481881d9014a3d8463286112306244485f8e9d1d32092c1e983d51f8202d44ae895f12aa11b42cd817109b62014462852702a622a44b1895315fe295406bc65104dd024e05283d11ec2000c0988c65122242fc1ea84690912122c21781d91f8202d44ae895f12aa024c27d83ef0b3605c42d4888a814b0294243826d0262000c632891107a242fc8be80d70306171428a851d090244f408980152062318400b908302e203d44b54183826230dc63240d7814a121c098800318ca18444888183072a140c06b41838262000c63286111222029428a848101af01144e740a584da008c001813118ca24441e983d122fa060c06b80c509ee02944f789dd08da0fc444588a5088e168c0448c61130d02960018c6503060f44136917d01ae031405286690cca1304240913d02260b6c00b908305da23748c041138496001440840c5872a044a052c00302620f44136917d0306035c63286112306244485f80c50149035e63281310a9614ea062c3d122fa18ec12583d501ee09942918395224213dc9158855109a1e0c90284d903ba460417984dc814b000c0988c651222008c13683d1217e031405280b3030645f430891830496001481880d708820b9c8bd853b09ee148c17089f30136267c3f8864315910b861e983d106aa166c1e983d513be260c23785a302e22ae2052c0a518c103161e983d1079211ec191859b088a229c456888d0f8a0b844ef80c5011231841b943c987a60f444ae895f06ab11b41aa8afe86e70f4c1e8847b0646166c046844513060d56453888d17fd060e1e8826d000604c48be8c650c22460c48890bf1d3a3a6401183d308d2171c244848b08c63f048bd8323030616ec22288ad0f8a0d5427d89df12ba0314044808d18c2260a1aac9ff12c20d54062418387a60f440c189dd07e2222c452844706ab022463081d883070f4c1e8859b0ff611143b48153114e223417089e3030625da191c3d107aa27bc4ed89f312be13ec1f8888b112623043e280c5011231844c2817902e2136a170c46d17fd09b63288019002a09b20ecc96113de02344c3416586e61dfa098c1650b6e16d422a8591081e000c1e8917d07a20f548bb92cd230204c43088785230504c61e883d522ee129c5038a03131607644bd8147026242fa0ecc3d501c6037c4de8973064603cc27f85611016136a0b2c3d122f60f548bb840f08fe000c30892cd095a129c8c191810d4a16148bf877900961d9428b8a01141e1bb437489c50e022842089c04b0b0a129a049c96512ba18244b3400380061eb43c188410d2e31a41e883d51d32460c8bb809322fa1e143c5918109ca1aac270811302ca11a423f848703b2070c17087650ed20d548bf849f105645e434489df13f6140440141d9934607644cf43558e7e0f2450242e18c26282a0b2c3d107aa45dc5e48c1a822712245a08bc9009626842c5873f1349024e42086970842001408986870125044e31d80030f0605942fc867b08fe044a0b2c2e107a218ec1ea917700061e0c34b80ff22f20d544c783f5089e136433d86812302234448a860104962c040b2912087eb) (q (ReplayFast.packedGroup 6 0x13da322d24309bd190e0038c168c83001c4444225846e142a001c003044911260018448805f000c01741b7800606da18ec0030639185e00192388c27000c5b7460d80061bca1d0c0030741089e00182268c17000c492452580061492304c003158517860018bb88bb3000c91245bf80062ab2036c00300d9141600185048b77000c51a45b9800628922d4c00311f5024600180908b47000c46745a18006243a1d1c0030745167e00187028b37000c3f945998006235a2cac003142d1646001885c8b17000c42f458380061d6a2b0c0030d9915060018a308a73000c51945278006232a28ac0030b41143e0018c5c85bf000c16f450b80062a8a280c0030f7913fe00187c289ef000c52644df8006297226ec0032439136e00185e089b3000c6ad44d580061f32003c003000d134e00188a08987000c94144b78e321b0223dc003096a288223ac003150111c611b825110de4a9c5c9446f8be22a9c26384bb0e9620aa236c003113111a692f8264876f000c529883b03e2002c1db845199f206f2226c2311381111e001926882a316540a84445a00600547a04435846e018c211801315aa2214205840f895e148c58c43f5a19242b41d590be87e307cc1e443ef85d60f220d6c00314a62974336883b11a612bc30b81ac87d3000c52943d785e60f221eac1ed0791047e08f831687a7000c1e48be309a50f461dd91168793000c54743b7800607c4547439f800607c46ad8a5d240a49ac0ed83e918410e0e2f9839e870317cc170437b88ea1d4c4a5437380062a0a1b0c019040e2fea1acc00309a50d560978bcd04ed0cce16d839085c30b1c170432b80064982191c20710e10c4e001891e85c32c042ed81888537000c5724293897e029a13acb77095909be2a087e084db0f9c12c8c2884cb000c937421f8bfe1e5412b85170061037612c800301b9078620e8a2712510766174927d03b5068682191c3088646a20cdc531153d06562d5871683070ed41de835082f30d9c1a8417780064aea0b2cf5705d23cda0a9c5310a6e42f2098c4ab0a1a12b208dc6ab09561efc966411380060f5a076c0030d7e49ba05ac003096a1b12001c3d307a2000c8ba40a5853e44fa018c70d0f6a1c5a002c60b1325000e6328003000a00c42ac869d147d00c6002811300620f44052918322f642fc9158851126602d42f285ed0956148c3a186210ec645fc3718905056644f4633821f21d902d6001841a814f1aac5e0854b09550296053843f000a044c018800307a2460c85f922b109a49e447c80a521060a6c81887eb08ae45f45308bc12301029608983d1230600c485f922b10a224cc42688f922f6029c21f800507724604530917d0c76029429183950c42138c1db917e814f10fc002811307a2113c2289183217e45f48188b0b189646040b883b9210501ae4858a3e800b0f448bd8113230600c4002822f10a224cc03585230c42131c8bf406b800a00c41e8822f109a23e48bd81132306000c05380ed00d61d948bf84c3097e03fc8be80b50062000c32e865f0c821cfc4f340ff8c76105c07ac44f0bb101ae1e8800300d62afc8be406b806226e41c5800507a208bc42889330226460c3a0917b0f0a460407a868700d60da4142824500922c4c1a840ed86da03b207ac005006208bc42688f90006197405ac43f0831029e01883d122f6000c4d580a713a619ac20c40a78006272c3228641133605dc4eb40a580061072035c00300d60294321864713d1029600189eb0c8a282a045c451181501ae00189a503c22672018c06b00620f4412c903080d700c41e88253014900c61e983d122ea0f448be803107a2000c3f5903104a2006489040338a2a143c240403187a2000c3f59031049600cc04580a700620944890403187a20f548bb85030a96000c31d8a3f0fd6208c7b090bf2062180400f908302e201ac6388955089e142c1ca89830a3200c44b5406b8c76000c3f583fb0cfe19f42278c030ea2036428b829300d5029e045803307a2029c8908601003e0f441ea913d000618ec8bb8a3f217e044c3f59031210605c405a8417008a11540cb8980816b0f4481890bf210605c41ea9177000a148c25085d1016a1ca44c3918105b603d43898afb12d5029e1e880030fd60944818408b800618ec019841b083a0f441ea9177022628fc24087eb206201141289121014e256c0458981003e1742053c3d1217e40c400f80a7086a420a019c0030c760f441ea9177147e1fac62880f301fe0f447b090bf20620f548bb850f0a22138c035819721060fec0b8898312aa00cc4be41138006088a079c63b08361074227839481b7160c31440d7a2ca1d948b040b5800a05c41768728812717ac35b81650db5008e00a8f6a8007209c001813118ca02d4281854b0902008c4888093012a122c062c4c107290256058801b160a0662035c3d100d5008e1e89031004602d4001813118ca244441185030a96120457686b307aa02544f7898513b6167c0d08383011613ec4af848b08820e544cf862b0a2e09d44b889f501e61ec419584db118e21e41ac836115fa25e204ac023016a000c0988c651222208c28184810d66069430883d101b602542458395097e460c8bf917b0ef2201a011c0b5000604c463289111046140c2a5848115da1acc04983d107aa26bc4d8897f135a167c27d846d018a) (ReplayFast.packedGroup 6 0x87e354821e8127178c04948238d5a2ff218ac60306290e5e1d98396897f000441144a5897e129203cc58d00f1215650a850280d71564035482f905e309a383c10718251aee00686ba8dc7127c38343358a3a29e20aac5f302a90436371810c850f0a1c19a42fb8d5a0bea04ec1b1013901d600880748073003401c428b8bfe0a2a282c05d0a0921362f9893a908317d445a431587660c522c5c05b0b15149602d85248823110c5854235846a10420b3c16302cd13f633f8b5b0cf508662e384fc806f07e41f68b17006e086241ec0171e351bee00d909282eb135c61a81750df520ae1eb9158904f135c61892ed125d208e0f980028e2b14cc38a480b803641ea3fbc01b002a3cda3dac0151ead11c63ed817d813e271a04ec7f7013a00040db409d8fee002c009800108e2027403687b5184e3d8c7aa815f175a1ac45398835160e148c1608049019605f404047f780da1ed43fb85998b3211d23fcc01b211d1fde7b083ab1ed516660f880028193057c06444b3895e12ca04ec4710b3202723ecc01b21391ede6298c46813b01b41fa809d0f6d1f1638187888f87001c44f842515ba30ec42d47b780da0fd402f8225235506ce00081b288230adc20847b5802a11c22ccc00b00261ec20d9c1b30f2111c62cc84710b321126128844888bb0bac22e8ab28b3301b42cc87ad976640fa215c15f0ab630b411e8833021e10aa3d1c9190fee20ca3acd08309d24602248c49101011ca631c86a90f2a21841ac46fb8df630c236ac4bb0d0609f406382cb0f451606009800b1ec1120e31c87950bfe120c48144b78c86454a23bd2ed186111c6009903088931f640bb43ada4462a921acc7950d5218e43a483118eb216043c0422b896e095a04ec06108e901b621c806d06224402036c31100da08ac04e855d10da006c392847706370dcc848422b80da0c4404e855d0e4a21b423b86e3229d027621c87c50622432a036c4390622410418887c500da432c392855d087e0d648c8823704a2016c115884d24f202740b78a5680db0c441d6831b0e4a21b42ae847708e201b4224801706e63fe2224cf8b00aa1122036c311075a0c6c2ae872510da11dc0368fc488e31574392886d08ee04348a043ad86220c6c436855d0e4a11dc82083598026166218dc7c5062210e4802806d1f490c4618d831106b21b8c00d90ed08e2439a1acc31b21da0c6c1ac83ad08e32b4483843ad8636202c1884359863643b418d801706b20fa428a900e86b300347a6431d83e2002c001847486370c4418d8bd90dc6006c18e917d227a1fe4841431d80361b8c5ec8015063a2b4479b873f212d0c768a98f5722aa08dc411431b8622043418e8359206244f418d908286b3043400987ad15a23fdc3949094863b0c441d687c3075a005c436842100260d640f8831d208a1c8482143ad802e04341d690311ec211c48bd43ad80261b541ac81f100261eb418e87b5075a411236ac01307820d640f88791063a411a1acc69d1e490c461ac8311217e004c4138089062218f4222873f21a2116486787b7046e434c36a83c12199209e1888827002642fa413c3110d3a400a411c1f1172620f4661481580aa20460088474901704348734359862242b20dac359036a0f22371c55d0e4a0d3450d46d58fd6108436a90be8b6b0154371410d8aba1c9431e810d0d620d3440585b50ec1202e3e0834d163e053230ac0171ec104362ae87c1069a04340a6411380b6044a249c0551f050c463e284930c2a006c1888805a1da02ec83846158f8a20140008615201d20163e2900f00b2162442992b08fc33d3400b907086231f14873880506221f823f4c00908e91f863e290ec86231f1418891010f8a00543f091031e9a441c006805f0fd6108445d47e1802a440c3f08f4c86231f1431e8607220200547a6800d00be001c403831115561fa2403c2530b7520163e288038aa2403a3f0c00d03f21f82188c311220d1fee11d87188aa306bc1f4445783f21e42141c63d0506106c20f855105cd0a0e22b808b05ce0a0a3f9c0151ea91b3e23186ce89df1ac4277461584a21762061c7eb08b21a5201bc615018600da3f8c5b1117906ce0d9829a889330042248f288daf148c36b47e180be16244228cc28fb306cc38c47c58ea6002c00987b10f891f3600a8f168f8b1d4c00987be8f8740c48bc917b03e626423dfd03122f61ef611b8718882310440df47b5a39608dc3da47ada2a608dc3d647bb800e2aaa3dbc4b50ae51ed62cf90488f6300547b047ad8b3e408a3d2c51515551e7e009800f1f811e4612981768f1700547b7477f802a3dd2036c25100d91da611b8ac109bd1d6e12985d88ea7017c23a475185d2420a3a5c01721211cfe12986128e5f00548204729846e167a390c2370da91c6632f8a668e0b42dc30090d08ba73d0c00a900486db174c25d80c706da1eda381c4d510a516a603182530b511c0639b831906720ab2379c1ed0ae91bbe176832a8ddb002c11246e989ae3302371c00f08e91b362128a9e836f0fa423a8c75036e08b2362c4d510d11ade59a84748d3b14541f4469785b60caa13ec2cb04f90b96031823505c91a3e1168cd30c411a1e35683b68cd720ec1f444a58d5612943978a3c8cd316ac01846659a520fa2331c6ad11560ac232fcc7507d10f6e031894508ea0f6c1d2465da4fe))) (q (ReplayFast.packedGroup 6 0x7c0058c19227a23d41b291570cf220b411883c522a50cfe07382df229a408c075915b217614dc00c8f5700160cfa1b2c6a5096d0b7e073902300b609e42598019003e3d5c00582df06ca214c8aa863b09da15640af8ad908aa2e42276d0bb0f1208dc8a944b381ce16d47dd44998cde1ee448c427981ce09e48a683ab22790cfe19f90ba84f3039c07580192046016c8a78f5700160b7c28a883910a624d489e82790b6a3eec1b291550c762034257891922a60acc5b543658b16454a13cc05b09ee206c8ad90bb0a6a0d943c485b502721d0c25a823704f10cfe02c84f70a0a20da073c019116a039c792800b067e40fc1d59030867f16d47c3801f067e400c2ac86b8867f1c0c11b904481cf00640734129803e3fda073c8b5208216d43a48f8702be007c7fb833f0252412c07384b3093104a600f860302510cfe45a87490b6a1adc7c3412982be1a8482282ab05661bfc88b8331067e04a456584ed0e251d26801805f036d1c8635284c70c510a76122882c81cf0bb426b80e705391b9e2ac806b0d73057c0a38bbd17211ade0af801f0cf220b41e8c2450c920f4233cc3c317a9190e03a884a86bf018c52741fb83f60fb426d83e909be221c41d88d30cf103ae075835f21cd14b6004851486bf03ac81184db00323d5c02d82de85e310a41af40eb85e21c8407590ff201e14b402d83c121da4414211910300323d3406a88ba8a5b1ae480743fd80b61ada075c72101d64404357900f00b60bc487f910521da2cd432140eb8e420bc43d290ad221243fc88286e70fae43b425a842307fa148c02887490ec60d1429687810566161c07547d78e42403c17886b9a1fe1ae488347a5a21243fc882878721d91c8617888b5207e018c23a800b0add18163eb8c1686bf016c12c835e85e30bc4807860520922b148218439003241048188f25003e3fdc05d900310da108439090448c0b18f415b843900324104792800b2062181455542f180b622d43d28ac5220610e400c910121da3d3406a83ed05e2108443690ad003e20123d2c63d221210e400c910121da03543d248b5803222d247fc4210d75234648c85190dfd22d62c0869c80e7016c039460d9eea18348e2489d8aba1c940a385b71721203e3008ba28fc3006c22b46458c8a1aea3e2c89d210508d602480ad02c1003e00782348efb004c0058f6282c305840a5476d846e19921d3c821074e1e223b5c3530e670dac88b470380be1f1232cc35106ce0f42193c26524be0a8419385be8caf22d431841ad8be206b2329c65718be318c329880e8caf092c40786590cae34c21b2c53906c91c0626b88d08dcf442c11991048d73316c882465f84a61df232ec559023518b62ac8ad9147e289c23285c3177a29a22fbc5fb0c6116ce2e685c50abd167658c86b90a05115e2ac84ab095a143427985af11fd01ae2ac815f116e051c5de810f05ce01aa1fbc3f70c590e1627492cc86431b8c27985b3028d09f632f81f4843b01540fa80090e0507de02f865d104107d602a876c835b1ccc316417b80aa1fa208fc60507d10316359862b09820b04074405388ae19448818e4921fe439c72590e100da44340299101018a1b9c26d826507d24a7c49992a9023e43b45c391090722441416d87430e8a1dac0ed849d03ba07dc0fa859d070a4cb208fc4dd2446148c07b92b3201d031687090e700a64404881910b21da099449083e924fe490c95480c5095e12d488480c707220b2c1c482db17963d345fa811f01d10316620817b0fc1014e02985d70bee09f42eb40538d66014c26381ad0c5626ca029d10321c218ec45e90ad21da442c1f49109043a41c417980530c163eac26684630a060314240421da216440c884871b21da1acc2848701002e440c8708f4d043a07e41f68320921f148c30442938c76118c08d82930729235e1ca88038982029a22bd0e108ae440a36ac00911ad115e88384571e9a0054401436d8daa0db20dac00b036a3d9a3f2c4b50fc9242e0308588920b445c1e1882c836b06d423a49018462497c617486185ae21823f2c425002232b20b1c011176501ce28a8c190a02227c42987e500e503ae0b180ea8a1f10a4287435f8d120d7a47dc86b156123e68cc8bcb1ecd237611d8b6091af015440348d18f0a2e32467c425002232b42078a9e919707e40bb47c380221f0a463c06300be4322462c0551495230e03180551fc52306071885e8c830b3402443e3895e19041f148bd8ab22c4245ac02d0c5d22be02d86c58d8a0d6a456c42116ad223e29b86089117223c44548ab88f2174445148a9888622ba453cb3915d50bae17583d2914b2294009800d1e912296872800b1ea921f6233887c9143310c7c280091e45226692c8940912730947c980091e69223e00680111e2522367a7800d2231222e7aa80091f71222635284c7108106d617581b490fb240486f41e3858e078c156487389aa2114429897490df073c5a581d090cf050488b486385c21acc163821b055a0e2418b83bb18220d4c37f828090c303ac42fc1cf16520742327c2cd17110f163b2864e835b1acc13e839105962902047c1fb07da06b2039c3c5084e12c4047807290bb292c26d421f8d56087c25442cf8be61a9416b82cf098e2b8463b485b842220b2099c5fb02650a2e3ca828a909b1a8442641678b9a059a1b6c27d06d9) (q (ReplayFast.packedGroup 6 0x18e42fc83a902c21fac22c80f70bde15143a78aaf0d0a1a4c3488267087a01242ee8b2482c30ea42f987030b820ea431385f30dd60bac10a85f3236247548e688b3096a29dc86a8523080a10fc11a826704c20a1c0b04405880a003400a8f76846b17e431c867f0d0a1a4c3cd823482c3058402446eb85d64602313c5f9042a17cc14c86a90f2a189a1d4c3a90b8217e42f989c30de90ea62e085f305320ea437a46db8de640c21d4c5f90c7208542f9879507521b6c143890309061a14349845f015a16bc97c825c8c4f0ea436d828712061a4c05688c725f21c3c3138c4c87531e543548639181a1ca40e84287842a17cc1c583a9050e2f340e645c18dd61702381c3130e051d2603189748dd70c343758ad117291bae2f986eb0e9218f4568801b154e0bac84d46eb80c61baa3b1c00d10e51bae2f986ea8e9317cc18987f8861b45f412985f3061917062f985c10c7a2a9c37a47398c7a15744368725144e11942db85c314d11bce3fe91808b8317cc37985c08e2b08542f985dd086917062f985c08e17126c82a47038036424237bc3130b42419a37ac3e9093623ec82546f387d231d426c920500c6090c4ba90468ddb08fc2ee80ad031a1f6a375c4dd09b2488c90289748db70ec416983a88d97168424d90028d73074c0104187830e13ca33ec67d0d0a122422f46b7907a3e6233bc01b1f2d112602d84488c1b18347974663802a4112327c015208505460a892488c2f130c7bb460d80363cfa303c2ad16560aba224c44908e9175e7dd8f5722aa002443945cb8936409225bc4b72299170624d903e8b7b126c81145bb84620d7c332459580c6016c828458b8a6249222c3c01b01cd0ad618985a109860ad48354583a2aa480c85d452ba1263cdc604909687a745447ab8c0922a90ad61e982e305ba0994499925f0eca18245498741053e1f5418685230a564b5c15a824d01ee253c70a887882a7054c49982648ae7217c88b456f89ba488c1d28789219114f6463822c89db0b1c1a383a882a745a48ae81530c4112de2d090c88967006c838449b84a21c645b38176886b216c0e644038462172a0d6c5d5035904ce350813287fb2edc45343a9842a1bda1afc05b06bd01e62458078842b08543274059836201621d0c01d00b9000e00080028667004c44241a7834e2a5a073c0e7201d0a26299870b045712bc25940ed8a6203b210cc5c30431082e198911684132a6c14d4135896a099417a88e90936133411540e780ba039a094c20d0c7217fc2ab84b9067e1b2c02840eb82e24ba42dc40e78aa2438203bc63b1179017602c900f00b20ff4876405981ce01dc02c881908060c140cf805d04160d1c09a805900ee039c40c830704161394182819f00321acc094405d81ce01dc02c8305033e006418386b300ba082c104833280b3039c03b8059041603ac818903f086a4112075c6b30ab2140c58c801f0a1a03ac190420b80b240c480184db00be292c2b741298252082637181410c5107de2e3843c826b120442a83390412082a094c289163103ae0af845680bb0c140cf8503026a2c3202cc01f00b2016c84a80190dda3cda02cc05900ba177c5cf83a100b3039c03b81290d66016407581f680b3039c03b812907520fd402c876d23550ea65d083a900b6089486743a9974218ec2dc852316210d8e00c8f7286670ccc58c41298f9e2e8409443339032188c144c0e3172107de30b869c8253044c8be40778d6e07dc03b904f00c604a20fbc6b70b7a01dc00980e70512412c03b86b703ee40fc2dd904c85130c145a882b3207e018c25b41fb89ae1c520fbc5bd00ee039c0fd86eb118e07da0fdc6b700ee40fc82586b70b1507de00983050b822d42094c5df0b7901de35b904106660a242de86b7209a04a4073863b002607ec82484b503ee400c5558573000e01547c3801900ee175c82584ed06c507ee31d860107524114821801903f63c92283c2370026142a276c42116d10cce14485bd01ce0434199900300be004c11290448667007c199801300b6089484a433380260434300805b128e08942768333219d13b6009850700b608948e643338026135c29e859510ea0b6c303839115b60acc00c860c851316f400980e70666180c356801f060a00645a882b30cee13b42c3866315f6160c25b8f8700be400c144866f02be2a740a385470995161e1828b510566004c086900300be12da276c30516a20acc00984ec866716f407386b72096411c2c3904d0f0a04a4132891b09ae0dfc37a83332091161e00985868d6f1f3c2de461780321df2104c2090091170615984b68b7b2e8434e90308b77099493f86e90251162e11990448b0f04343a990028a0b16b40ce44ed80b612de2dd861704961bca19fc7950d5e0cfc25544b382722aec14f44938e721dda1e2c63d0f96107420f845505cd0e36214852686fb017c24941ff83fe1f6a1b2c72d0d4a1b6c5f88b3081d72de4075433f80a2161c5b6411b91ae046a075c60106f9039e00c80e71e9a0d9407390e7003e03ac807805b09ee142c92f8231053e0acc19f815f12090cfe02d8a9b0a1503ae07380eb1e9a403c856801f20e20cfc1b2c00d21d90cfe873910d022617044578a2d0b72441c87f910b22020b7e29185bc84f30e3432c40e781d6039c8ad902300b609e416f914d09660cfc00c815f1eae) (ReplayFast.packedGroup 6 0x45d2268c0c3230512de00d908c893f2af488b4491979600e4422445d8496120c0254283910e4964277411985f240aa061c0c30872046213dcf870e8e411210fc78b208505267e6827d23550466061811907d231d426c920511060b1c4638b0105b6124208cc1190be617d42f285e30186314c35781d3043e44f48ab914d22a2454c03184dd10ba494444084d909b626a42918917110e228c5b684ef099a1e0c7dd87b519c21f440a49158843f046413d821f0506006c00a806310ba059419542838186046414185f304f60fa443585f50bca178c0e980630aa21d6c93890470292412a10fc0630bea030c2f982650eb645f42619181043e0cfc2668759093e134213dc3e918ea4acc13d42838bea0f1c22e84db0d5e49640fc84930506492429184c3067e3f62249c0570f8511768bd827d1f810f1e7e691ab0ff609ee1b981ae8293052401841618f36058208cc0c30d5e124c5df811922a244f48a684d909b616f43ef920511b6221c92c84ef006e1ed208cc0c30d5e124c5df820d04f6046412184d909b616841899205110e496427783c718ae12bc22e86250fee10ac7c3445d8df6410a1e3d0d5219a2e9c22241198186124c5df81d30d5e08341e3827b235246bc8d881191ed612dc6168015099a117481f427b893609ea277c011084a2e2c56e43c7898e1a0c16b86e110821f4c1e3449389b20fa49028c75092645343a4915489270fa463a84d9240a126c18981af0e922e5a0d7c7f9207d04d661690be8187124c09a8a1d0be631b41a482c714e61ac415681af03a613d406183992081030e22c80c309dd13d616382ad05b613641f4920518ea076c0f681dd0392094c118878921b1124e09a86b1058e29cc15683e918ea0b6c2494135835e04d48a74037801a00da249c4f50a7906be0d78493058e009450e8a730be614ac86690d3096a154431284448a571ac4163805f055a0b6c1f48c750a55158e0c887da8927124c0d781350ac6018c42e87b48ac7133c8114493835e04d424985630be6159a2b1c493035e04d42b18567a29a00541f484df2552490c8a883d31eae23fc3f54563892604d4132927f0ac618f400d8aa722b241f426b83a3093a2fcc8aa4563826a4532249c1350807154481141af835e100c35882c7092514ae11684f584620f561ea81c889270fa463a92a9055a0b6c0318491845a08c43954403826a44f20d7c1af026a124c20185e70bea17cc89e82c7055a0b6c24844ef8036158c1e183168923074c1f484d92552245c00a801b03b623e462284d722fe2bc48bc4403943a44f20d7c135035d0be60e7840303a106be24885e70bca124c0e9913d058e20d463682ad14e60d240d79175002e0c5c0f18c110fa60394257856709ea0f320d7c5e7058e0ab416d83e909b6074c1e481ed039206bc2ee82f9004106be1fb81af0b11124650e84908927124c1f492a9227a30fc1638835162a0bec27782db14e6012400a911703b607b40e4823f157a05b2249c49307d231d4295913d058e20d42a2c2fb09de2c8a295c3f70a560b1c41a82fb09de01241078bdb039114ae8a290210ff63ee2249c4eb092617cc1f492a90a5630fc16382fb09de0b6c0ed85dd18a914ae0e98c231eaa232c8a144eb87ee0fa423a81af835e2282249c45f0923126c810445f858e208a1f6c49b209d07e621184251fa500e60fc83ed0071101602d80551f010fde02d80551f090f162ee81cc8783425405d90ce87530b5c5ef884080eb004403a850086bb005c7924311900208d2186c009000d08d63548234848f006c7c842358bfe2f9a09fc01b1f2504d609a86df14ea0a340f6823105ae17d4351813f046a17243c88313172e2b8418683c5048e0eec249430d826a1b7c118813f046a0fa463a8af3098646c211aca7503da1b7c11885f50b920c4c3c88b97046a05da13dc31316e908d6125890309061cc209ac13f026a1364902823504f646ec8de91b502321ff4175c72f1ed909ee26191d5238e12d43128f7715a2005c84d4235a2f2460436d8ba70f61048616681210dfd04d611a813f05d618e42ff879501860c341888135234e46dc031842324a220a4291843f00a21a5413d877306f2124209ac0c309be04d492191cb238a46bc58b877e86230c448db827d1f9d0c4609a91cb04fa3f5a186c13f22f21364902801b002a420c3918f6085d704fc11a84d9240a006c00a83730a550a0e3ae8fd484d346bc8d58c3d1f9908d609f829903a609a41758795041a0a0c0a4846306ba1b3c48182350d3d0a0e2a8828285d709a439c83e918ea15442b69046850741248229041206230f47c342698d5204fc0e982830c7217fc3ca8031148a0d641c5826907861a5c31b42838aa240fc3ae9046846b1f1c32d4149948a0d64535838b02be05740a4826880631e5435484830d0a215c22f85af006105861888760827f08d40b08a7503da0bac1f785f30dbe29d416b8283027e085c8d88f7700c61d8c1e091d085d705841e0830c85071a8c31e8b9b0c361b8436e84c905062b3212bc217042a17cc97f91170dfe217a11ac161027e0f0453a81ed0dbe08c42e483ef0f22418a09fca750422085c16b86a3042a17cc2fd890d0e5a08d426482570eee1e54024870f06160aec52c813e846b1a8c2fd890d0e5a13243bb80490f32252c38784eb07ed058610a85f30b82))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc0238ad10186099424d85a124be07f45c3852302c641b483482b51fe107f68358aef0335054e09c8ad10186074c00d81530bca17cc13283e909b603b492f8c75110e07f425a8b870a46058c20e842107ca0f740068b650a6a4acc30641fd8aa20a7c82f8f2d056600e20a9c139027e006c061849b20922e1c29181630d9504e6568815303fa006c09c84b509b6221c1f48c750aa222842bb8bdd03ea3c343128f8c8273154409c415395a2054c00d81fd912611d402a8f9482a717cc13284db0936497c44388a1027212d45c383e50a46108414f82b3171207b43c88abf143104e67c88f2d00aa2172076c3bd07760b4c1208726814b0acc0cd4047808e009402386df0462242405280470bea0e32064c86f10820cf449c40a5808e1b7c052823101920fa463a8af32299032636f823105ae17d448480c3027e168486489190dae058a052c0470dbe08c448480470dbe08c4332808780aa3f32023c0c303a603b406485e70be6029416382ad055e0e2406b8353077a0eec12081690c96072441285190442132c0238585010d035e16385e7055a0abc1c4815f14e21bfc0838c111646445a052c0c301da03242f980a501ae018c03281b107d2136c0fe8c75110e08ac117813902a6459a09cc2651266206c03185510656176442e85d305c60b741268537027223643a1422fa3221d9c58d86088457465c8f991f1162e3df4959801520b5035e8ae832b0aa20ba43ec904e814b032407680a501ae018c2f285e3018606c413281fd126608ac298884f24a210fc2ec875b0e8a2e1c1258adf11cd08ae132927f045647dc42490dc84571dc486b40d7814a018c06180c901da01940d8826507d213744998c75135207f458d853d18fe493c117846b049a21643a180d7229507f60cd82d3038e0f6a06bc26524be206c58d90c704560f32052c0c90362099492f80a522c61544150905505d2006c47540a58186032413288e924fe03b405284b523662084864819b05660b4c363816301ae148c35f419b92321bfc28c84cb0afa16140b18241152902962f980c3230e44fc8c5918f0aa2099439e832b098640cc92f90c905b6463400d80a503fa1bfa064c0ed0192066c163845f039e090c1d281ed23be13641f6920518621f62121c243074b018c16381d104d308c43324243858e073c0f6845f048647a41eb82690e15090e16381d1039e030c8d984b504620b1c5c3856f0a461bfc419833b068e17720cdc47701920e940318243033603b409f80c322ce4944123815288ef10941d2442d88461a32212c06304ca0fa492f8c750a510f6e0b188ad15290e96121838d89ea4572121c0c903360f6c121870b22c60c4c134c01b2145090e064819b01da12d48a6849b027e030c18982692142006c828419b81da0324061838d23c245ac8f9806301860c4c2d0824324a242a486d819b20b50e3607680c9071a018c06184dd07d2488c435822d04620744159829f22b50e3606191eb0186459406185a109360c4c5c390c920ae066c85342698e7a0f3486482478a46058e0af8acf106504fe169824103a1032606480ed027e018c26e922302c6464c8c8824704d245020b1c4dd244609940318531128a058c134c2c717b60742123c49b206a0c4c2d08609210a430c0cdc5230859058e0b180f9233d058e35f8609228904fe061849b207a04fc06182c708be073c8d281ed07ae12da09fc49b207a452c18984b6819303b4061918f2316074c8c3849b09ba0fa4819922310d602940e781d10462149c3c4842121921bfc09f823f01922e6209fc9190dfe057c10a8ab50bba064488b8123099615f40a340a585660b1c05240ed818603b42f9813f033607e40b18fd3048e3f9426d8887162e3c6c00a85511f15091e03189451fb5066e2f9819b1fba3f847ef84b50c4a3c6400a85511f11066e061826923c247748ed817584760e3209fc0c301da06c409f806302ea465c3b38fc511ba46420bac0c302ea3f1c7e98fcb0a6218220bac5f30bca178c06181750a6217942f1819b109e109c21f85d90eb616fc1258adf233905d68d0919b0476109c54384dd1246468c9118a98827f3f0c13e918681db03b4163845f039e07b409f817508ee018c2128fe907d24aa442e8c310d6d05d609f80ed058e073c0f6845f018611dc0ba824709a2290c7f583a51f3513467ce83d71fdd091e0ba847700c604fc07682c70186005c2688a4305f2091a268c85d1e39109616381d10462109403182c700e911de07682c7039e07b422f81751fc60f5c17c84d082eb205409fc0ed058e073c0f6845f027e465429583d7210904fe06180ed058e073c0f6845f22ea05d47e58fc905f23e1409f83a588ee1ba20bad17501da0e942958063058e073c0e8823108be0be406181ed02ea14c48c08571210505d62b081748a5703b400d82c705f240c21d2c0090c2a117c16381cf03da0be400491810f620f5c7fa4175a11a4694413817481db030c07683a50a5645cc8b491631f7e14c4366452b874a03b42958fbd02c64572295d14d0fca3eea1d2c0ed074a14ac8ee81631fcd14ae06191af0a5610942b385310b160ffc480889a8acf030c8eb43a581da0e947e780ed074a058c8d343a5818612d42b387e5074a3f6a2b3c8151f9914ae1ed8fec89eb0c4c3ec83ec89a319dc7c440eda27a45fc8bb84d101da) (ReplayFast.packedGroup 6 0x11c06181d30112022c07681630ab201940b383e909b2136c18987e32552236c443908f212600dc79b408b82ce0fa41898c751f2a07d484a40898112030c0238167059e085402683e9062631d4435831f20ca130c84580f303fa04fc0b1815f0a9e022c88b408981121bdc0b3c01b00990226061804703b20134044813f02c6153c10a801b02be445c04580f30626130c84d408b82be006c0b385e90bda18a4260804b019a271c04088df090e12243184089808e013400d816703b2085404480f309b60c4c44388930116006c189889307d221ac95484751762230a045c01b0f52156456c8a3f01ee022c21084c107c2129c1f3887f0c66425c0f687908113011c026801b02ce08ac2f680470036022426d8313110e49640d784ef1f2908ae2f6801b042a156422b8623259a12ac270808b0096106424484870bee084412b82d301c601240c88146809b01342f9822b204645444a48f568457154411590311e4a090c801422b809a17cc2fa80470186074c5bc822b01da058c2918551045e091c00687ac848f40dc81e8609207508be7978f2d0c123caa115c04d008e2de41af822b009a011c5bc84cf078d08ae450847482db139c0c78114809b013424d9030809b16f402686ca81e71aac1c1404d81e6013402380c303a603b40b1855902da074c079804d01da018c061826907b503ce02380c303a6076402684350e2a04fc0b1815f0462148c2ac8021031a1f6c143838f01e624242e541db8d5613a438b40f381e6076c1ff8c0f08420fec57b868083b7030c385871920ae182482840f381e61c64031885d1e4903ce38c87d520a5013602381d301e601320ecc119059d01361af804c82db154481f4119898e0b5c25e868281e7156401088b7023214ec07980f502a72d342c6810f028d04662ac862d020b17b425684ab021e23040a340a5888645f2051c49f02d901f62e285a70cd101361358474808f028c8bb8047014a028c0268025058e030c08c917f2306420c8c0870105e6135c082917d0c1640c403e91788233028c05282c700360414818404d858e030c0e98c3f05f60b6c180804d002a0fa463a84d9240a076c0f681c9046217741fb822c809b2c5402680208193035c1a940a3814602941638119002a032208cc0a3014a0b1c02380c30232054c0ec804d1eda46f48da909105e61242026c2c7102e0bec02688670335076608c86b883370b1c40b8c3f05f60c043b54153814a028c163804710e207b408290410f2201f48dc4119814a0b1c051801b0193041482040a3814a011c08c80150036030c0a984b509b64a7c064819b18822e1c291804d1eee18948e3404d802a006c1638823102e30fc17d85e50602445c20f8a27083a0dac02680a30b1a10f41a9823f138d066e79b86252125032600a801b004a074c43883d903da1e441e48b8701920bcc29180f723a1054e00a8025058e3dd40a991c50072136a0a9c0250036426406191d7058e0f648ea8701239e01f631d807c8233029408c8017004a0b1c061810509b63fdc8269049253e12d462088212096400c41180d704f504660e98021014a2c5401282c7018604148258f25209a412425a84db06064a7c8218821200613b43d1827a820b0e642f382f880fb005400d85f3042a074488b83750fd611642fc807d183d0296052914f014a041400d831a820b02942a8904081933cdc84b87c50042003405ac63b1255029605285f505ae02d4064810505f2005481041058192005c11540c9a27a29d40f682d70bea030c0e982f92062006c064810503b2422a082cc33108630ac84140b5814a29d40f682d70bea011c05a8153002e00543c88119020a0be40cd415394ea07b406181d302a60324415907c83373fcc1eb902e82a70b5c2fa801b05f2408a05ac0a505ae17d456880b5002e00540a986d905f216840af8ff0816b2b440528a7503da030c0e980b501920fbc84d40c985ae29d436f85f50d42213406440b5814a030c0e9801b016a17d437a40b585ae29d436f85f50d42213457083a914fa24e2052c0b5227a02d4052819b045700542a8832b05d23fd20cdc0a5016a030c13283e9255208ac0cd908d1ed20ba41898bcb0be6466a0cdd25f01860cac14f82e90566422435f853503364192115c37303fb3e4c79a80550619029600b80a4827313dc55084fe814b030c05a801b0272099492f84eb0aa240f481b873d053e029480041398aa240ea05ac0b5002a100c05a801515a204e40bbc5511fed054e202855110223e0209cc017016b011c09c815309b6221c05a91570d7207f43da40b582a6074c2f980b522ae00843da84b5027e136c44383e918ea030c00683e508421fac5c382470b0502d626d8887111602d40bb84b507ca10843f58fbb00aa175a0bbcfbf118a3d720a9c0c3003609941f484db11d24aa4443902304a2126c38c81770be608c40f681c90566054c0fe8f5f0df23d6a0fec00d11da15da0a9cf5d0e9a45ba05ac26509b623a444385bd0be6054c25a857707ca07f4128871902ee08c40f681c9056602d45f7860f0c8e45b20fed0270c4a3c820a9d1711f7e1fec8164139808e030c0e98ad10272054c11780ed09b608ac44385e503fa12d45c3852302c6107421083e5001a3cec798873d1e7d07f60238ad102a604e4132925f01863cf40fe824380be2172117c5f30457)) (q (ReplayFast.packedGroup 6 0x17ac2f4872517b2115433987570eea078407a815f16a62e42105c6010bfe17e489685eb0bd2178c04785230a6244a407b853b083a115421086451ea6406c00b8b910d3a057c0088fb4811f44b4132927f079a12742578bc307524384047893c83df180404885e3225e017c1f48c7510d607bc88d859b063e43820f7d12103db00940eec50721c106be300912a81231804048912b0c0202442ff91350bf244b48909133096a136c312929f1ea6310447e40918bf200dc04890ed03a645e2048c0910bf200dc88481d32389024604881af03a612d401b85ff01ce442c1818ad6835f06bc04841d3897e06dc01141af806e17fc88091bd03e60fa495485e118621d2c5be40918bf246d42fc85ff006e440c25a8013238e02440f8839d004502467b7821f002e424c62080911171069e10685f5067d02fe2ab86af095a12e428684f30b861fc205ac4c70be211bc1b240a7814e200c262804b072a188a036cc75154a44c2011c06d07d220ec01180b520461ef48a940b58f6a21dc8a9402380da02fc01180b5045d05ce1ae8ff6827b005c00a8ff6816b0fa495480130d3a02d4353839f027a05cc1c882cb05b615040ee844504a6082c1214173873e1a9c1f4883b002603240d7821e827b02d41cf827a816b004c1f485b50d3a1374472883b016a04f415e866d02920f3417a842108e615ac1f385e90bca17b431d852309f6164c20c83b703a608dc3b492cf037e07b40f981ef0566087c0d382ad0c6218cc18c8bab0522145c14b8a1e827b004c34e84b5209200542ef813d1ee902d605a801307d21a7435683b70a8205cc22240b5802616d434e8f871fae02d47ea873f0f9908be05f806d0026008c1f4883b0d3a09ac2ef8541000607c422282eb0d661b9c00a806b045d05ce0af83e91076004c35682fb03a608dc0df82b316a205cc1218015222d09ae03680bf004609ac35683b704f7004c34e85b50f9a3e1a135c0130d3a177c2da8c051f9e3e1c35987e0804702fc03685df0756000c12881f10045082e00a8f7283a7198c7b8406d83a600dc05f90e700da4404135840100a6095c073827b22121a9c0648391059600548838f4d0cbe1b54856820b1f5509ee01b827b04d502d625a80b484f709ec7d580e7002a12d412b8475170e32b402f8523084242b45b4841884f712d43a3910484d700dc87f827b221209ac57483f51092441213dc03704d61f947d58b870a4614cc5d690ac84d700dc031910d0a624944882406d806e02fc13d806d04d509ee01b910d01ce006c13d426b84d643fa13dc037017e439c12b80e703a641c413590ff00a609ec02a805f1f5642b445e863b220e02a41d1910a84f700dc87f86b301ce13544038935220e03dc064852322121884882426b806e2ecc12bc0e7001a2b5a128c06300b640fa126c05b00be3ffa123c15f002a006c3904243806e074c37f8919020e12bc0108cad084208aa117c15f14e22c1c11782c126020ab2117d11700920acc2268bba8417057c37f801b041508ae0af8a950102033c1074215813e03345d781468423005407341af83e611441f840bf817e046e01b87bf01cd02fe05f811b063a1fca08dc0bf006e439205fc11b035e02fc8be8253002a184c7b040bf842a4604108917701ee148c00d80bf2105085634387b0842345d403181fc841f09143248369055d07f600a8581044a45ea09ec1f10005021e03180868237083c01b811b229243941f492a90fe607c4618880a823700540d786b303f903262f8811a81530bec3558559019229c40af85031066188c024814709c2032c05480ab05ce04f201cc63b0071083e00a8037227a43b435581fd876e3d820ecc09f010106be01b90ec82ef1de42bd8bc682cf00f403f41518476109c031850109fe2d544789223135219340a884b08187030c8ab416580b60df20b0c6b102c100b62fc85f304220ca4349802d0c6105861a4863902c1056649b8620829332b419283cc826724fc154405780ae1d1c20792508257114c08c407d80fa188a08ec765023a137a08dc63b176904661308b2d016103263598301068e0ac2061d1531f7623748ad404789d21a9409984ac808307d402a823b0852190a01bc0c9008e00dc10d82c716020e2417080c30232035c1a9864b048201040e44119808e00dc10d82c716020e2416d80c302320d4c1b483d4823300dc02382c716020a04064821b07120b8400a8b790682012410785bb03910326023803704360b1c580838905c217cc06181d3023203b4064411982323d848bd821d1f8104660618047006e0b8410d82c716020e240e985f3050204641a98b790236445c0a08b19095e09ac0a484db03f22f5a08dc6b300360e647c3827d208904661de83690e4d022e02d9002809b17d40264037811600dc26e9223002a4acc811404d82320132045c037002a022600b837302ed013626382d714ea1a94570812b01d100e6231811a806f00dc89e8047006e00e42f98f5722a6003447683e902b215048a68b79217500e60e9804702ce00e401b80c322ae3d5c00684df07d2136c478854124b242ec8a9915b0eca1e747dd813f02c601342918aa9229901362ac816280730b3c4444037809a00dc1f4886b00361d441504037806e17cc0b383e909b621ac150829f05d205941598039212500de01b831302ce420a01bc1670dee) (q (ReplayFast.packedGroup 6 0x19bc2578053138e2a5404f842101ce137c46a82bd16061b1a029c22b0cde12bc12382cb22660b14159810d0136035c14c8231048a034c157828f051a0a442a385ad0842132c5768517009e18d443e830f00a508ae12380d7058a0b04159809b0532057c0808335024a08c412280d3076a0a3414883cf028a0054225887d0c6a134c02941258202057c4e38169013e19548f683b50f2d040e12380d702be148c419814706820d1c08189c7152a1084092809f01ce02dc0d482b305820b2c02480cf056a21f4899901b00b628bc89282f3227106a648c86ff055a146438341258136091c15a9128820f008c89441038a460a6401180d390660d0406b8245078608c40af8147048e034c00a818b10fa445c87082b309a5034e11882472036016c33240b78d4e0a9c129409b81ae057c200809b14e61bfc05b80d305ba0d041a38049024a096c0818523028e027c14e410381ae02dc20080d3013629cc16e8341048a497454a40d3816e026c37f815f0d662c045388b070662012205bc09b12321bfc28c840102be02dc3598b0104561c1c0a38523181d02de20080b701a503c614b88c881a7026c15682af08420f0c48c86ff0a32057c383810700fe445c11882850522303c4648523087e051c00a82b5048e406c200805b08422cf43408102813710040af82c1058a03c40698b070092026c15740d38d620a9c16e409b876a03c4069840102be026c2e28123035206741348bba835317142e68495035109a615a80d7048e438415983e9107608c40df800104d1026e06980e102be026c0a382b1002a062c0ad42b181a60384200809b02be051c080815f028e20cc0ad8b910af22242081c2971051026e210840101e2034c0af85230a36040c2d5809b0076303a04dc0d301c2091c15a815f02b6006c80d805b0816225c93c8c0f2036100402d80b3165a0a5c158809a820715fc2af81030f8103c606980e1058a0b040af86b309022c6458381090a46012431482af01e205a2069c2c50582057c18686b3160e012415784210cde131444184af048e0ad416591330566100406b843301a6121c03f8231051a013c43e830f21be288c871430f8222449489387650c390c36337830d058a035c2c2830115290c36337840105960b14160815f016e132c58385d500920c0e21982ae86030abc12242a386020672081c0e102be0a8c41987db0afe16b40818433163e1754180c01502b50abe0af8081051e2a52115c2ad0dfe0cc448c8519055e035c08191ed002a15e4115889116b902de0af86b10d4e0b74153834712321bfc28c84cb0b86173c2be8585016e2e3c04042dd82be20cc3ed85ad0abe17342be857f0cde0204080803b02b5091e06b83a0815313040af85590dce01ac28180a9064104fe48c866f066e091c24c925b06ce11c2076c13f02c617cc0b380ec856f006c16e42ab8df21d94542891282d300ec4e3413382d20eec0998371222d04ce0b483bb0762059c87082ab22360b14072803b00fe0da4099416782d20eec1d885dd05a6059c0e442ab856e0aac897427b82be1b4c1878331065a1bfa07ed12b226603bc89a84f1178603f488d834d0d621f0458388ef062d03f6077829905da0bbc3ff811715ce09ec07e8cd1168a1af44588c4085f73ed421c91370602148c17d4301963212bc3a3912e85f7015489782f984761a3a179c4b50579028e05191ec85d7005415442e38ab6090a154c69d2035035e0af82c701ae073c37f81d1067617741a386d305510b7602d901a8297179c2f184cd0e262f0a0a2c14b0a0a0512164c2cd01c90ac612c9130852f44a4221913084af40c425a825683bf0b0c16486ad052e163c0ef82b085ab175439b8270859f410402e801920620b3c1439049096a2be412b42cf858e017214bcb3f060a1ab45a88355056109ee26b827a850310ec140804882cb059423a425382be246437f85190996170c2e78547016e04045c84033859e00cc14b805d040e094a019c03300320a5a019c033052f0ad480d4033859e017459f82970bfa081c2f9865705aa09c40198bf885ab21fc60e8736859f0ad480d829720921acc11a904d20860b3c16d83052096182c26684ad0a46182482242cf9676017215ac29900450a5e14c82870046406a143c02500b909ee176879284d70154004813884bb0dcc01141df83be0e3c3648574827f04fc0b142579e4a40c43129042846b08d48188019046a03548228439207e1ebc51184af18ae13e48014253967e0c1440c8575004a067c0ef83550b1d0926344823b085200441f940bf8bea02fa121c639067e238a11ad01b045f00dc04e80e6843f0074128420d824603a20f2c2010399028e19b833b039d00ae3648b3f00560b1c0f280a2841706c41d040518c0201743548bc504160834018825f043e007c028421f80ba080c18840518d522f14105820d0f2a180410f83bb05fa0d6412e870f069e06ec288878100a2156c52c421f8f2a1aa411a85dd03920d5c606420d8bea2cbc16a83c484171aa41da826304920c54241887a83df035428a41e1853e4472047c1e1011e00dc2ff85f92216074c8e341e18122023a0d7c01304ad0246132802324be49c2047c1af012217fc2fc86010bd6178c328912103de1c1410581e10a46023a0f0c601226e17fc89a81e122521374911912f046603060608af283c3) (ReplayFast.packedGroup 6 0x4240f5812f0d36180c3d084dd11ca488c05e91cf09b6221c03580b301aa32b205ec3f9154a194c82186f117b902ce03580d5096a2e048f7406ba33a149c8d1403d807a01ac0368053016603b42bf848b086502ce035848b00da014c0af801901b20ed41de801f013500f603584410dbe122c036800100a6057c12982d3007a007c00c809b076a036201ec06b00a601b422086df0002094c16981630aa60b9c2098b0f0a46122c0598037203600f400b812301b202f41fd8a5f0cde0ed40e684af02f2178c3ed867f02de137407d92e104b2016c04b403d80d6014c03684410dbe000412982d302c6154c1738523006e008413d803b007a19bc0e684af0a2e052c132927f092e44aa035c06d006e00040298a95055e08c412081630a4601ac06c85cf0b8e17542af8103003e118c80d80d105ae246425780fc81a3014c036824102c6148c01b800101a644cc15980cf89ba0fa4964886b01530a7c054406b80a601b454a824102c608c401b800102be005c00c86d901a200ec04d827b0cde1bfc257806b0996145c37181c70b8a16cc0678711071e07fa067d01b0a461ad4067841b0c7603f626e83ad01f70f3489d40cf882a119404785ee80db057c03680fd010101b607d801702be01b42e1857f172101b621080cf047e08c407d815f0db200dc00c901b0002034c16685dd015a0e5c41987db075e148c5f58b3d086644a402d848908161a04036889e81fb033c11f80fb002e014c00c827b02be1b6401b9079000200ec33782c900d6132c28b80ad16e21f6c59e871101f9033e07d801702be271c54a813f02d2084c067866f015a01ac1d7843281f7057c07d81170b9a17540d1811d172204862ae8432823b057c08b85d50346108401b8053024619bc37f84af0566007c234829f22322234656411781f6057c08181210dda2a5409f804b0b0a15fc3378125028d040e000815f02b62e442be84cb05ae29d437f833b222d03ee0af8555028e16dc392821881534474310911e80d7170c2be8b90809f17342c2815a800b1104576804e8003014c0af800108721564373806b1066051c00a82788003014c0af80a9098a13042638001003a005400d821500fe00140b78191020620cc1b48163016e30b401b85dd099a0b3437f811720f203ec40483e8821f22941b983fc8207057c05484c50982000410a8081084201fc00e801b002a131c291805302be02dc01b8185225102de33c83d0800b057c05484c50982000410a80810036005402987db047a051c28d80b107161962000c001002e02dc002842b020610ac029810f06d22b4a087c15f26320512081c053020502de000842b01521304262805302d204fc37f804b0a9e00fe419836702c5001600280372252000421580a909821314029815f01da148c2a7804b01a2303a000c005085602a426084c500a6057c0108219009604fc1188001006e44a411f8241056e03b429180a50fb60d441c5838f007d0296080818d0c821bfa01fc0b72035000605484c1098a057c0028219009604fc11880210856131c029811d0dfe0acc5c1925b065a0ecc0a1810f0672029446f80010b2e1a44040803f0c69000607387a70e2219ac4e081bf0002119c0da88a4814b1304262804b027e10ac010811d0dfe0acc07382310149050e0d58146823b014c08081038fb60da498b8350814b0fa441d802793822bd40dc4005803e006402e842b0152131c26084c5095e014c0af82190ef22e440258523094204fc118823f0482042404d810307661a648f691170e760acc46f8027000a02941e5811d235102960d0811d0286189405290308287050c0528f228287108c7b8411d823a18947b5400589b6221c26e89a904e606a40a18d3d1a76101c69c800517a1009e26e89a907f2108424580270353492479385251ef5009e26d888709ba26a413980270287068435d9249023b40cc2929188804f101c23e802707ca461c8c7811d231504fe4e3848b1529042602e860100a6057c120809b07661b4c13181c5222d040e31f8bc481532464159866f066e315c029815f0152271c54a8169024a108424587db028e30540bc83670a461a0c1da84990caa00dc00e91292492226c92f829f223502a602982310152007409f80d7806e242489440a981522464337833702be035c02e801f0382177431486d3072e17ac0f540d78152315c029891906de058c2a1854f0a4608c4337833702be0084080810902461f6c341804b06a22f341c78499006e44a480d805b016f303c11683fb090a214c3409259052e1032054cc5700a624641b781630a4608c4337815f0032005400b803b0102108404d83b5048a00dc894901b00b620c204dc3510289014e14c82470136041c029855901522c62029c09b048e0a64083829900460434081824701ae057c02987db1686051c1a385530286039c80d80b70352094c89982b3058201241578421045608c44e380cf10fa08dc892878d227108ae02d822d109649ac4e091250d1e449a0d4c15f059624640d484c905ce02020a1c15f028e151c08680150036050c37f911701a60cc41c841438fb60d1c0af814716860b0402482af1776032c5878bcd0161034e48c8a370dfd014e0af805312321bfc28c80d304a6132c04f84310101034e0af86a7018e06a40a180d300fd014e086824701ae0acc16591330456)))) (q (q (ReplayFast.packedGroup 6 0xdc1fe41178066408a088c00107e9043e0008fd6821b0d5c2ed40b989522e9405c41098c4613940ca4103891a1a6a06dc4c501b62f1a080c07d0096130431584e1164e148207ecfd3054a3f5207dc4790ba212b2013c0270be6081c2fe8657158e0b545f240f18baa1cda013c5f3004e1eac563827081db005443e406980d203868948787225d03660348fb481a713e460b40d18a120e541f54027840617f401340cf9f6a10a489740cb962a066a063d229004500b61e1802c81830ec40b040bd825a231a047c223011d02de1c380228167168c01140a981521cd2058d271004502b601b9128815700cc16740a9818e0e4415d83a0814b03d429d400780c60024213823b000e23dc326409fa17619d48a6409b83a6427a049c0011f6501fe03f9133009a44ac04088530181020692c87c9224101fe03085370c4224d492c8a8880f700547a98075801601be0008753216d01b62ef912080d7017c034c001216d014e02f80551f3d013e06a8474808700047e0403f8c8a3c5a01ec0011f6900ee1d090e0806b00047da801100aa00d489b810d0c7a446c3dd91330bea04e201ac0011f6a44bc11d80011f6a10a401a82b305ae0aac899403580023ed4214805500e9009e3d5862e8043017c09c400fa26643840078fb4800b008c88d400180a600844e3813f0086000400286ff009e05a43ed818301b2009c1d9803c804f001401086ff02d2271c0af804f027e014c02187db0306036400d8658800b009c010813f00022a542bf804b0aa610ca000c021000a014c2e685c511a2000401d87db007e19bc2648b83006a123c416403f80761f6c010806911a100ee0008043004223444e3800500a614bc1b3817905b20ed4264882d007619ba000c04300422344013800500a60004238866f0a5e0d9c26482d8804f010c029803e8003147c28e88d101c20004002805302be006c0108bbb002a0acc2e68043027e2a544e38b0f0b66104c23880a106ce05e424c838f01262c240d6802707d220ec435806b021e01b414f90e680db06f40f981f117a501ae1d090e1046e0782021c021027e2a54021857f0241010e0af81470086013e010813f152a271c48c86ff11a216140b4804b0326063c06c83c323d9010e0af81470042010c027866f00d30cdc092404f90660d2c1a2815f028e008409f8a95000a014c2c2804f05b2132402584330b6e1c92027c021152a161400083c305a220b426585c5091d010e0af8147004205f201ec015147500d61d983b1000a000402982d901a50086002931900a6057c0108035028a0da41a8889d007a01ec2108021000200141d0805302be00d40a2836906a208bc80d815d046244a41ff8523028e2e442db825b052201b4078403d804200140af8035028a0da418040358042005c01a803d06e2013a01ec005007a00141d0806b056600d4010815d0462014c0af82d900922d4c1578291031e0b9c00b815f0086012c33081010cdd010e210800501ce00041d085cf08fe010c117806d2252406c2338063052e01a420440438002014c021406b806a013e08086fe8087157c0b140358fb60da40028035007b0f0c1224035804200141d080530fb60da41a8822f02be051c2ae91290a4601241478c0e8043006c0af803d028e005402987db0cb215240008021008600542ea80cd02b60204265847f05a200d4058404382be00f40a3801500a61f6c32c85490aba010c010403d802a057c01e804f03b100f60c98001000a0e8401082b30462014c0af803d00d601bc151804b095e0334265808105a2108423f8489006a01b403f809d0222448203fc3a121c243fc88390ed20e2439c0d785a880db18e4036406f807a01ac01085d5008501b6047867e804f0e841f4883b255221ac01390e1053e0f4a021c0050606192201ec193000200141d0805300420dbc15980150462057c0b1855f013e02040e182e7016e192426482d1052219bc021851f14da0fa441d8027023e439a010c015000a057c00d911707860eec12240058002014c0af8005002a008441981470322062c32c803d047e17740ab82cd0dfe234497f806f0996027c2c28080807b0084419815f000a051c0c8801500a6062c32c834500022a545dd86df009e012416680d2804300f4010806d0b8601fc2198a9480ff01b42d687db0aaa148c01e8005002a00dc029815f046209041a883b3003a006c894911705660b5c8998af300fe2142036c005002a057c03685cd0afa006c0ad407fa4be24cc054406d80da2a54002807f0196008401e80010abe012c46882cd015a158c2ee406d804200f4036407f804200f40af808100db15fc2194021800a0054000815f0b9e17540668081003611fc0ad802109961bfc97f8a74807b00140af806d0aa600f42178b7a807b00f4036c005003a014c0af814701da01ae0558724807b001400e8053006e148c2ae85470096234415982d7019e44ca010c15f00fe001416685dd03220e5c05840058002014c0af806d007a01fc040824102c615fc03584330042154c36c82e701a6049c0e080050cdd01ae2bf85c7085e157a010c15f007a0204029806d00fe09040b1857f047e10cc2a982e716e2008409180a50dfe1f6c1ab81148043057c01e808100fe014c036824102c615fc219855300022c3c210823f0462008404d83b30da6445c16b81c1072e) (q (ReplayFast.packedGroup 6 0x3f6c21c80f91f990046037811301de044408b805b002204748e4823b085204c48e982870a4e473a098d1c90d66220c21c90d1235a14e460b411d822203bc06e411381de044408b9153227a3eec8aa82f122a1044600e806f81de008c002813f225a44c489786b30d1201bc7da80cf0476092432684af11ea23dc58c828318ea041c3c48559216d01be0118111002a3d4c006806e8223008c89880dd81ba045a082c05b03ba44ba077c007003603ba04ed129015a027487f40f988461fd2077c00701de411c00f8551226103be00383e901ba4aa482180ef02e6302400f901a81171d54045405980b2406a075cb01058e0e8206dc62b23d9031e1d983bb06a623ba05cc3051032077c1d040b7800e4532059c5a1223502c62d0913c8123113c3db408f80fe008a033c0670009022e80d807f8036001a036c01f000d01061498090804305c45a7400780ce0074003802100ce3e1c00c80070042016c02080c700ce01b45bc8fc101aa04e2036c0070042019c03680d51f8101b600380211f46016c058804102261b142dc8fd505be3f62010c041018e019c05882990032007421c806d00020134022877900fe02cc06a808b00421794047852304e9023e0479045209a400c824854102b1023e02d85b909fe433c86b80f9011d02ce818917b230642fc3ee917e8117179c010c1390042022a03fc0fb032e174403f408fa17e400c7a0805b016e22fc866406d803214fc0dd84a3094d01060338007043e01047e08067043e010400e9031011e01b405980c700ce02c4454894322fa20744078a490a6e460a047c0b100ce031c00e806d043e010414c85e50bea45fc818917b18b645f405c8051011d02e68c1876500e202ce00090be80e314dc075406d80ce087c8ba804180ce00640278066800f2054033806d00820e840588071000e023e3779180800f203c8be86030fde0064483917b094a3d848ba836122f21a2400340718082019c036880f22fa01c43018019120e45ec7b0917500121f9c543815080e30104033806d101e0e848c0917f016201c48bc82270b42133409a4071804e09da036c06d008231ac036917b0082019c00e82350fce2e72036c0410d5e023c03685f3017101b602086af00da10e424991a880db015402086af00ca019c03880c700da02cc3e18568818f0e8403340b98872124c87f407180aa010403380b306c6006403840b38d1622fc5fb84af085212e48d540719ee208ec2874041808220548c1404180820154047806701620e8400e8019016617d45bc80b90012087428584ff22f624b486790450fda22fc0b88071026d02e67b08f7502ea3dc2059c06700aa0e8409c826b01aa3d82020c05500ce010405b83a080830104059806701620e8405c85e70d56006413586ef1eed02e605c849322f102e603383a10172031c06e8493049d031e249917c8173024405c917f11ba45ea05cc06717ee0a0c4298869053e07d457982b31ee208c45b140b380ce00640bd8f78808345d408f82b3008246aa047c20b00cf02c412e806680db18ec35784b90c2204a405c85ef0a1a13cc04785c303ed019e039806b00ce01b4870406780e601ac000847500ce01cc21c8299008a42dc8979137016201348909133001a1d947a9801502ce406c3bd817101d62d7c29180fb032e01fe2db861e80e73ed406d80550165019e0588067225201fc7da80c71ea6005480d807301b70044890407380e644ba063cfb500c6002426a886906b6448489a86ab092502ce26a885303ea44ba03fc0672252018c23a800100ce42dc89780b321c244a4058829900fe44dc3578c53224200342118f53002a406c45588a902e244c43388523114604c40d3913505de13cc17685c708662d22059c0672252018c0db4067816200dc06380db00ce02cc088406785d200dc0d7800b1ec2005403340db806e036c0d790ec81b700dc87f80b105d211b2063c0b105d2021c05f84d510d20a8205fc037035e1e7c87640bd81da004c07340b1816241e41d080bd009a4262058c0b11e6e420c00680370b3241c205ec0bd20f200747fb805b0162013c84140bd806e41c437e9094817304a405f40b1817200dc05840b9a10606bc34e813c816f081c2f98c4c8163006483c409b8872156445b809b147e289c05884610096129c5de814d028e060c08680df02d902c62ac8152813700042ac8104812301340588091176606bc87680010f3d024605b912904ba02dc894804d20e6024485280b5013502de02683a081630134058805d07ea02dc1b68004816f017c0db80e680cf44840339030816300741fa86a50172031c05e80b101da44a406990e281630fd405886a50ea61a0c25d84e509c2005408e80db016e11742b240c78d4a031c894805f0026181489740c78026166c0599094816302e41fa80b10026031c01184c302872ecc8d840c786da446c83c86ef226902c687080bd0046050c83a80c70161050e05e82e90542031e43481af09a902e61b683f5017202f487290df21de41bc17480c70496050c26190fa828743d40a190fd054214dc434886501f222620a1c5ff04de2e8c24187950da2186402584e10e3d02e6890809d0d4a131c34184bb017213942b2801501b504fe14c8023224104b615a90de82470a640118122824f22540cc4125a1c201ec091c2e51f6904860199020823b) (ReplayFast.packedGroup 6 0x15407682248083205401cc01b00fe0084008802701da003c7d38123225201dc0298224805f00447cf88152169009e03f8015004d00b6008912e804300440109118804f006c0088027224a3d4410e8fb2804f003c008802722521fac00d80f70a7e10f424584890ab2152c21c84590c7600b4010801b001e1acc04a80c704ce09845ad80490cf60b0c61c85e30bf2062442388e1039500b60078011004e44a400d863b0bfe1e3c89982fb2235009e00d8011004e44747db88cf2249009e008801b004e09f47d940278042004402b8fb48043004440a8fb0803700b400d8039001e0db43598027002200842e3889508b600bc58c85030b620464020820f10c624c4170404180021acc0138011001e021404180e30142181c5848639018d00be007845b112a000435980270022169c2d5854d0902046406388630c0e083c5154021802a0604000802f004e16740208a6509e60ae407482c7056a00440104041804e1674008802f001e0db400a8181000215940608a7b03ae066401c86b3098202bc066812b010608c406b820e807300bc00786b3004e004421081a50866171c22980cd0912167400080950a46159412582670c7229ec0eb867b0bc628741fa82b52252492403092b4805f009c00a8011001e03dc3f5845908c6152c2ac83950036130401686b3018a18a43038079012a099c1308a6f14f500b600d802c804f003c01c8041004e0044056800f009a006c01b85ff0d5600540008181005e032c58983d9058e049c3ca8b3707f2040409580488083009c00880ad001e013400d80370d560054000802f0182032a017c0070022447488c888d118e034c859402d8022019a013c01b000e00440118021a252004400d800700460492008c01d00320084013800f0072007c02086010d5601740178ba904ee01f417e8309005a004406d81810c964be4364804906b20f140e4825f0aca179496684ab0e12038c33e85a4805f0174010800f003e009c02086ab003200bc103820304020c5402480db0c9500be010801f000e003c013804100221aac02e86010032060401c8109005a093407d81eb04c6097c0bf85e50be60144479804502ee159401784ab01aa0f8a016c001004f0074008805d001e009c010801f000e0134171801911160592013c01f000e004402e804d003200b2010c011001e0e8402680210be600645df801d004e01b4016d15b1f763d5c8ab9153022e44f4214876504fe1b943ce4027801e00441d08021040e00742f98bbf009a00b400f843b004e001c83e8b31025e456c8ab9153022e05fc000810d0eca0e4c3af90ba805f001c83d90b90242452c8a287dd228d008600880210872006400f8007016e23cc89e915301aa08e2010c019003e0082015c00f01fe03d4015402180220e8402680070042456c8ac915722a6454438d876509be235436186c1056612bc25584a701d2179c28980a2804300441d0804d0042007400f8007016e030c83e811722b6455c8a9876500e2012a010c0190ab2152c03683f900220074479801f032e011483e8117004242ea015cbe1091213f2013c00f04be098c1d081cd087605fc5714011801e180435980b9003e03ac17b8011074200640f480db001e086c16382e101ca03a42f281410982061c2814011874203ac17b82ff003e0b1c0c480190e6600aa007c0270022003c017800f00220e8413b801d003e08c400391550a4a045a025c0012175009e008800f004e02e400f82fd0612001c8aa913d22a60e842f98207078a3eec13b8281003a0a4408b826d02a9009e00780110742081c53a83a1040e17cc2fe802703ca09541968657009603c434d404b8cae040c319402f833e2c041d082bf06a9003e008800f239244c401b8023220e1bf426191cf016a4742007c00f009600bc01b8023000e161c0d9810b028500be025912f225200bc002800718b62dfa017c00f226a012c894802f0022016489b912f070208ca02cd1350822406c03d838121c1012e017800f0872012c897913700d644d43c2805922661d9413289330e810166897912107d231d404581ed0009012e01b8023000e005c2c3873f0c2d00be0178072808f09f47da402f806e008c05f8a9b000e167c017805500363e1a017c0370411003e008802f000a001c1c2806f0096003c2ac807f002e18fc12880f3153620bc073829b0b220162007c04b00de00bc0028007008e0e142918c05001e00dc89791331f6a0be489b400f809630140178005000e011c3ad800e809700bc00280070d5600442fd832b05b6076c084802f000a001c1c2800100de0ee42be85650d5600442fd84e9013a012c21780470a461e9c1cd83b1076a0c2c08a80df010a08c41228037056e44dc897868f226502762e28517153a1c3418587a680df00bc0028007070a148c2ab809d00361ecc11a4047870a13a4008837b008d00be00882b5005e02d4899402f856a0044017806f07b24382037c2b5225e3ed411d8055053204fc09180cf020e0ccc2578b190972148c3479136805f0ad48978299005e438403d811700b6141c890402f87b20046077806f0022455400e80dc802301bc008811106860172008c06f01de044408b8113017200448bc917b22fa46047e0823b04b200bc0a78c6b230500460378113017203bc088811700b600447e88fd501fa3f4c7ec8259005e))) (q (ReplayFast.packedGroup 6 0x100400083a10076004c8904003800600041d080051ea601d401d40099f6a000c0008fab0f3e2eca000c00b00023f4c01b912f0012021c00c87e91ee1002e0058001006e004400785f304fa3ed47e08fd1003207e401f4011800e002400080871f9e08ec332400f8016000401b827d1f6a3f0421184db110e003c7eb886114ea12bc10280d5179d003e59a8cae8017001c0008009036200148d38f6b1f9a45d42148c3d0e8e19148d7876f001500060088019000e003c00a800121950056003800f09b600848bb400f802a11d400780050012004406a9174802b002400088c6801f003c008801522a6000400f83c1001e45ea00ac0110036007c0078001219e47340fd9094801f003c0088009002e0074132927f24be206c031806500020054144802a802b212400c8014803b455c89e84b50002108c04f4017801e0044032801b003e000400c826509ba49fc4d480150f9224bc8c084d72105005601590d301aa11ea007c00f004a00442fa80630032109489e9151124e3d5a008c037000242dc8908007006e002489580e1002a44ca007c007001200dc00b91292256448400780112235005e004801d04a2081c00c804f0be6073c032802b058e02c2005c4af10c1002600b8401000a00dc00490b71e820074801805b10ba42fa004c037001205ec005801d0079002600485f50802001401b8f53165e0b5c000801f0ae5002e0bd8001002e3e1c02d885d005500260038401000a00247b68017219600040bd8fce8013005c004802321a5002620080050016008c7ba8009021d002e005801d00461a7482440238046002c00f8401000a007401483e9080200140138f6103de3c92013c3e9002e1004002817b0056035425a81490a2a179401390028057010c85f40299eae408c38e913c804f099492f8401000a48440008aef0ae5002e00b8401000a00dc7a990b70002002a011c02700461004002802900363ddc000817b1fb1009e0118037004e00ac0168265005e49fc620883e805f100400280d50cce099493f8c41003e2332016c401000a00b48bf801d01aa1a74055402d8056008c2008005096a3d8400e800107d2095c2968fc080570c8c014c023006e009e01a91208047001c00b8037216e006c86a8b3f21a6100400282c70152007c88b8af920ce13c41bc90cd09ae1c6c17a81e71949005e00b8401000a00dc02f84db004221747a980d50b110086003805f14963db200bc037000e1004002912122ee3d8402f801d09b240c41f484db24f2207c1df801f210605c40148099012e10fc12c917d0a76148c09d400b82f63ed2001c0050016000c011803706560ba42594003863a000c7b8400b80161544792400b806e039c00587530892400c2da80011f0d00160108005006e005c88184490c9d005e01b81d3042100166378019224200148998017017a0baa00bc007225600d485b8015804a17d40594005a25e001c89584b5002a0fa41328747203649fc7da801720f20dfc28a8bc3017a000409990b7017620840029137058e1512010c01500420064890901b020a006480d805b004e2adc00240278032177c87085f3042e3132010c0150112008a006c4db006e039c87f80151e9a0034000890b2159006e1bb83a08023001c00090b7225644a40089133225e17d404089428027001c8959129000242dc8978533151500460039129224244ac3f280691f69003e16385f3004a28740e89133226e08c43f284b5074e0362003c00f0022000c003400f80360044003800f002600cc814844703a6412482e86a5019216540db4013800e1124008c01300224482009c0070026004400d82a8800f006c0738037002200c40038001008d001e0038011006e00b41638b010436204c018804d226600848948041111e44dc41a83890d66006c80d805b0cca448489682310846191449e81e2800f00dc0089121006e004401380070036406c02d885d12790086008803700720084003911a804300e40108b79013500860088037087244dc01c802b05660114017811f004100be007863b083a10c40174045802200dc0269133121e00c2015c00f0c7600ac231816b01a200bc1ca84a1041900be00788b7014900ae0088037087244dc0269133005a00e4018802f0042168430485e30bce17cc2918bc7095a003c31d84e309ce00aa01cc02d00220b1c580821b10260e2417085e3001e01dc359863b006e006c80d805b0bb21994125823103920cbc30380170a1208841de829506a6024433f4031802200dc897402d802200dc897800f0bfe00dc008804d2266006c016821b05c230fc1ec83890bca00e4894804500920104025913700620f7c145404b806e0044026888f226501264f6834d012610b489b4045806e0044007804d2266006c016830704360f6461f838905c2179401c91290bfe1aac03e819d058e2c4c80d805b0a46090c89b81770eca14dc020800114e22a4421b804916e62c84514808d1051010600890b68073003c2ff8011003604a432e80a7226e0d4c22783bd148a182433f852317da105a016c00f0bfe1aac0088037005a001c27483850a4600e48948129064e44da01cc0370022448400383850a4600dc008801b2036016c928402d806e009e008911a800708dc011876d06560fa40018c7503aa08a200dc08f005a004400d807f0042009c020812d0072) (q (ReplayFast.packedGroup 1 0xc004827d2209001600083a1000616d40044003800e001400184010002002c880800d21d9002e002800300c6002c0fe811a80170eac00140058006) (ReplayFast.packedGroup 0 0x80050742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39102 : (runProg 6 (evenMask 217) (s39102,get4 s39102 0) p39102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R Z7072 u98 98),(R u1 Z4 1)⟩,⟨Z1016,Z4687,Z1016,Z1016⟩,⟨Z1871,(R Z5455 u29 29),Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6236,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3620,(R Z7348 u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z4967,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z5577,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2837,(R Z6496 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u67 Z543 67),Z3825,(R (R Z7532 u35 35) u99 99),(R u67 Z543 67)⟩,⟨Z1399,(R Z5139 u29 29),Z1399,Z1399⟩,⟨(R u48 Z2253 48),(R Z5734 u29 29),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3038,Z6696,Z3038,Z3038⟩⟩,⟨⟨Z743,(R Z4211 u29 29),(R (R (R Z7739 u35 35) u98 98) u99 99),Z743⟩,⟨(R u32 Z1579 32),Z5312,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z5872,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3210 u118 118),Z6885,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3451,(R Z7118 u98 98),(R (R u67 Z139 67) u99 99)⟩,⟨Z1040,Z4843,Z1040,Z1040⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨Z2669,Z6290,Z2669,Z2669⟩⟩,⟨⟨(R u67 Z332 67),Z3672,(R Z7372 u118 118),(R u67 Z332 67)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4994,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2115,Z5624,Z2115,Z2115⟩,⟨(R u113 Z2921 113),(R Z6540 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z594 74),Z3859,(R (R (R Z7588 u35 35) u98 98) u99 99),(R u74 Z594 74)⟩,⟨(R u32 Z1420 32),Z5192,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2292,Z5764,Z2292,Z2292⟩,⟨Z3060,Z6737,Z3060,Z3060⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4351,(R (R Z7762 u98 98) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5349,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6008,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3258,(R Z6936 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3501,(R (R Z7138 u35 35) u99 99),(R u67 Z175 67)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨Z1981,Z5529,Z1981,Z1981⟩,⟨Z2748,Z6352,Z2748,Z2748⟩⟩,⟨⟨Z372,Z3716,(R Z7445 u98 98),Z372⟩,⟨(R u74 Z1336 74),Z5030,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2166 74),Z5669,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6586 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z3878,(R Z7690 u98 98),Z654⟩,⟨Z1498,Z5233,Z1498,Z1498⟩,⟨Z2327,Z5803,Z2327,Z2327⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R Z6784 u35 35) u99 99),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z920,Z4491,(R (R (R Z7782 u35 35) u99 99) u118 118),Z920⟩,⟨(R u96 Z1651 96),Z5373,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6078,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3320,(R (R (R Z6992 u35 35) u98 98) u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3553,(R Z7163 u118 118),(R u1 Z212 1)⟩,⟨Z1184,Z4939,Z1184,Z1184⟩,⟨(R Z2026 u99 99),Z5548,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2815,Z6408,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z501 74),Z3769,(R (R Z7492 u35 35) u99 99),(R u74 Z501 74)⟩,⟨Z1369,Z5074,Z1369,Z1369⟩,⟨Z2218,Z5707,Z2218,Z2218⟩,⟨Z2996,Z6640,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z703 74),Z4027,(R Z7707 u118 118),(R u74 Z703 74)⟩,⟨(R u32 Z1533 32),(R Z5267 u29 29),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,Z5837,Z2343,Z2343⟩,⟨Z3157,(R (R (R Z6839 u35 35) u98 98) u99 99),Z3157,Z3157⟩⟩,⟨⟨(R u67 Z968 67),Z4579,Z7802,(R u67 Z968 67)⟩,⟨(R Z1735 u50 50),Z5405,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6134 u35 35) u99 99),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3357,Z7013,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3430,Z7079,(R u1 Z36 1)⟩,⟨Z1022,Z4711,Z1022,Z1022⟩,⟨(R Z1894 u53 53),(R Z5463 u29 29),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,(R (R Z6260 u35 35) u99 99),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3641,(R Z7359 u98 98),Z300⟩,⟨(R u96 Z1235 96),Z4971,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z5582,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2841,(R Z6514 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u67 Z547 67),Z3829,(R (R Z7536 u35 35) u99 99),(R u67 Z547 67)⟩,⟨Z1404,(R Z5143 u29 29),Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R Z5744 u29 29),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,Z6708,Z3044,Z3044⟩⟩,⟨⟨Z749,Z4247,(R Z7744 u98 98),Z749⟩,⟨(R u96 Z1599 96),Z5327,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z5938,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3224,Z6893,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z154,Z3456,(R Z7123 u118 118),Z154⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4874,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z1943,Z5504,Z1943,Z1943⟩,⟨Z2673,(R Z6312 u98 98),Z2673,Z2673⟩⟩,⟨⟨(R u67 Z343 67),Z3684,Z7382,(R u67 Z343 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4999,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5647,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z6556 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z607 74),Z3863,(R (R Z7597 u35 35) u99 99),(R u74 Z607 74)⟩,⟨(R u32 Z1431 32),(R Z5197 u29 29),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,Z5776,Z2306,Z2306⟩,⟨Z3077,Z6741,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4375,(R (R Z7770 u35 35) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5357,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6024,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3262,(R Z6949 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z185,Z3510,(R (R Z7142 u35 35) u99 99),Z185⟩,⟨(R Z1147 u118 118),(R Z4926 u29 29),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2001,(R Z5534 u29 29),Z2001,Z2001⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6365 u35 35) u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z3733,(R (R Z7453 u35 35) u99 99),Z380⟩,⟨Z1342,Z5036,Z1342,Z1342⟩,⟨(R u74 Z2178 74),Z5683,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2976,(R (R Z6594 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨(R Z668 u69 69),Z3883,(R Z7695 u98 98),(R Z668 u69 69)⟩,⟨Z1505,Z5249,Z1505,Z1505⟩,⟨Z2331,Z5812,Z2331,Z2331⟩,⟨Z3138,Z6795,Z3138,Z3138⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z4515 u29 29),(R (R (R Z7787 u35 35) u99 99) u118 118),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5377,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z6094,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3324,(R Z6999 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z258,Z3560,(R Z7302 u118 118),Z258⟩,⟨(R Z1195 u85 85),Z4943,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,Z5558,Z2030,Z2030⟩,⟨Z2822,(R (R Z6415 u35 35) u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3793,Z7514,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1374,Z5078,Z1374,Z1374⟩,⟨Z2231,(R Z5712 u29 29),Z2231,Z2231⟩,⟨Z3005,(R Z6656 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z714 74),Z4043,Z7715,(R u74 Z714 74)⟩,⟨(R u96 Z1547 96),Z5271,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z5851,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3166,(R Z6847 u98 98),Z3166,Z3166⟩⟩,⟨⟨(R u67 Z979 67),Z4607,Z7815,(R u67 Z979 67)⟩,⟨Z1830,Z5417,Z1830,Z1830⟩,⟨(R u113 Z2511 113),Z6144,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3436,Z7087,(R u1 Z42 1)⟩,⟨Z1028,Z4731,Z1028,Z1028⟩,⟨Z1900,Z5478,Z1900,Z1900⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6274 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z314,Z3658,(R (R Z7363 u35 35) u99 99),Z314⟩,⟨(R u96 Z1242 96),Z4976,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z5586,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2872,Z6524,Z2872,Z2872⟩⟩,⟨⟨Z557,Z3842,Z7543,Z557⟩,⟨Z1408,(R Z5147 u29 29),Z1408,Z1408⟩,⟨(R u112 Z2274 112),(R Z5748 u29 29),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3048,Z6717,Z3048,Z3048⟩⟩,⟨⟨Z764,Z4299,(R (R Z7749 u98 98) u118 118),Z764⟩,⟨(R u96 Z1603 96),Z5332,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z5972,Z2401,Z2401⟩,⟨Z3235,Z6898,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z159,Z3467,(R (R (R Z7128 u35 35) u98 98) u99 99),Z159⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨Z1959,Z5511,Z1959,Z1959⟩,⟨Z2677,Z6322,Z2677,Z2677⟩⟩,⟨⟨(R Z350 u69 69),Z3699,Z7409,(R Z350 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z5004 u29 29),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2139,(R Z5655 u29 29),Z2139,Z2139⟩,⟨(R u113 Z2937 113),(R Z6568 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z622,Z3869,(R (R Z7601 u35 35) u99 99),Z622⟩,⟨(R u96 Z1445 96),Z5205,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2312,Z5785,Z2312,Z2312⟩,⟨Z3087,Z6764,Z3087,Z3087⟩⟩,⟨⟨Z883,Z4399,(R (R Z7774 u35 35) u99 99),Z883⟩,⟨(R u96 Z1643 96),(R Z5363 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6042,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6960,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3522,(R Z7147 u118 118),(R u1 Z195 1)⟩,⟨(R u21 Z1160 21),Z4930,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2007,(R Z5540 u29 29),Z2007,Z2007⟩,⟨Z2787,Z6376,Z2787,Z2787⟩⟩,⟨⟨Z392,Z3759,(R (R Z7457 u35 35) u99 99),Z392⟩,⟨(R u74 Z1349 74),Z5047,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2193,Z5695,Z2193,Z2193⟩,⟨Z2985,Z6608,Z2985,Z2985⟩⟩,⟨⟨Z679,Z3975,(R (R Z7699 u35 35) u99 99),Z679⟩,⟨(R Z1514 u85 85),(R Z5259 u29 29),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2335,Z5816,Z2335,Z2335⟩,⟨Z3144,(R Z6808 u98 98),Z3144,Z3144⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z4535 u29 29),(R (R Z7792 u35 35) u99 99),(R (R Z934 u66 66) u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5382,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2479 112),Z6112,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3328,(R (R Z7003 u35 35) u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z267,Z3578,(R (R Z7311 u35 35) u99 99),Z267⟩,⟨Z1199,Z4947,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z5564,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2829,Z6428,Z2829,Z2829⟩⟩,⟨⟨Z518,Z3810,(R Z7524 u98 98),Z518⟩,⟨Z1379,Z5087,Z1379,Z1379⟩,⟨(R Z2239 u99 99),(R Z5716 u29 29),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6670,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4091,(R Z7724 u118 118),Z735⟩,⟨(R u96 Z1557 96),Z5281,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z5859,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3182,(R (R (R Z6851 u35 35) u99 99) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z992,Z4631,Z7822,Z992⟩,⟨(R Z1840 u35 35),Z5429,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2550 113),(R Z6152 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3386,Z7053,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3445,Z7094,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1036,Z4791,Z1036,Z1036⟩,⟨(R (R Z1919 u69 69) u97 97),Z5486,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2660,Z6280,Z2660,Z2660⟩⟩,⟨⟨(R Z322 u3 3),Z3665,(R (R Z7367 u35 35) u99 99),(R Z322 u3 3)⟩,⟨Z1254,Z4983,Z1254,Z1254⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5606 u29 29),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2888 u118 118),(R (R (R Z6533 u35 35) u98 98) u99 99),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z588 u10 10),Z3854,(R Z7578 u98 98),(R Z588 u10 10)⟩,⟨Z1412,Z5179,Z1412,Z1412⟩,⟨(R u112 Z2281 112),Z5757,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,Z6723,Z3052,Z3052⟩⟩,⟨⟨Z773,Z4315,(R Z7757 u98 98),Z773⟩,⟨(R u96 Z1607 96),Z5342,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R (R Z5995 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3250,Z6925,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3495,(R Z7133 u98 98),(R Z165 u3 3)⟩,⟨(R u21 Z1104 21),(R Z4910 u29 29),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1974 u118 118),(R Z5521 u29 29),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2718 113),Z6336,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z3706,(R Z7434 u98 98),Z357⟩,⟨(R Z1328 u10 10),Z5018,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2158 u10 10),(R Z5660 u29 29),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2958,(R (R Z6578 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z3874,(R Z7613 u118 118),(R (R Z643 u9 9) u29 29)⟩,⟨(R u96 Z1452 96),Z5220,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2316,Z5792,Z2316,Z2316⟩,⟨Z3103,Z6772,Z3103,Z3103⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4415,(R (R Z7778 u35 35) u99 99),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),(R Z5368 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R Z6064 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6982 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3531,(R Z7153 u118 118),(R u1 Z205 1)⟩,⟨(R u21 Z1164 21),Z4934,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2019,Z5544,Z2019,Z2019⟩,⟨Z2807,Z6392,Z2807,Z2807⟩⟩,⟨⟨Z404,Z3763,Z7470,Z404⟩,⟨Z1355,Z5056,Z1355,Z1355⟩,⟨Z2208,Z5703,Z2208,Z2208⟩,⟨Z2992,Z6624,Z2992,Z2992⟩⟩,⟨⟨(R Z694 u10 10),Z4003,(R (R Z7703 u35 35) u99 99),(R Z694 u10 10)⟩,⟨Z1519,(R Z5263 u29 29),Z1519,Z1519⟩,⟨Z2339,Z5832,Z2339,Z2339⟩,⟨Z3153,Z6831,Z3153,Z3153⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4551 u29 29),Z7797,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1725,Z5390,Z1725,Z1725⟩,⟨(R u112 Z2483 112),Z6120,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3337,(R (R Z7007 u35 35) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z288,Z3616,(R (R Z7323 u35 35) u99 99),Z288⟩,⟨(R u32 Z1210 32),Z4951,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5570,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2833,Z6440,Z2833,Z2833⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3820,(R Z7528 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨Z1389,(R Z5127 u29 29),Z1389,Z1389⟩,⟨(R u48 Z2243 48),(R Z5728 u29 29),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3031,(R Z6684 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z739,Z4159,(R (R (R Z7735 u35 35) u98 98) u99 99),Z739⟩,⟨(R u96 Z1561 96),Z5302,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z5865,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3205 u118 118),(R (R Z6855 u35 35) u99 99),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z999,Z4647,Z999,Z999⟩,⟨(R (R Z1867 u98 98) u99 99),Z5448,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u113 Z2602 113),Z6162,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3394,Z7061,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R (R Z7073 u35 35) u99 99),(R u1 Z7 1)⟩,⟨Z1017,Z4691,Z1017,Z1017⟩,⟨Z1873,(R Z5459 u29 29),Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z6244,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3632,(R (R (R Z7353 u35 35) u98 98) u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),(R Z4968 u29 29),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z5579,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2838,(R (R Z6500 u35 35) u99 99),Z2838,Z2838⟩⟩,⟨⟨Z544,Z3826,(R (R Z7533 u35 35) u99 99),Z544⟩,⟨Z1400,(R Z5140 u29 29),Z1400,Z1400⟩,⟨(R u48 Z2254 48),(R Z5738 u29 29),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3041,Z6698,Z3041,Z3041⟩⟩,⟨⟨Z746,Z4215,(R (R (R Z7740 u35 35) u98 98) u99 99),Z746⟩,⟨(R u32 Z1580 32),Z5317,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z5914 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R (R Z7119 u35 35) u99 99),Z141⟩,⟨Z1041,Z4848,Z1041,Z1041⟩,⟨Z1930,Z5501,Z1930,Z1930⟩,⟨Z2670,Z6296,Z2670,Z2670⟩⟩,⟨⟨(R u67 Z333 67),Z3677,Z7374,(R u67 Z333 67)⟩,⟨Z1281,Z4995,Z1281,Z1281⟩,⟨Z2121,Z5634,Z2121,Z2121⟩,⟨(R u113 Z2924 113),(R Z6544 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z595 74),Z3860,(R Z7591 u98 98),(R u74 Z595 74)⟩,⟨(R u32 Z1425 32),Z5193,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z5765,Z2295,Z2295⟩,⟨Z3061,(R Z6738 u98 98),Z3061,Z3061⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4355,(R Z7765 u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5351,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6016,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3259,(R (R Z6937 u35 35) u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3503,(R (R Z7139 u35 35) u99 99),(R u67 Z176 67)⟩,⟨(R Z1142 u85 85),Z4923,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1993,Z5531,Z1993,Z1993⟩,⟨Z2749,Z6360,Z2749,Z2749⟩⟩,⟨⟨Z377,Z3719,(R Z7446 u98 98),Z377⟩,⟨Z1338,Z5033,Z1338,Z1338⟩,⟨Z2168,Z5671,Z2168,Z2168⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6588 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z3880,(R Z7691 u98 98),Z660⟩,⟨Z1499,(R Z5236 u29 29),Z1499,Z1499⟩,⟨Z2328,Z5807,Z2328,Z2328⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z6786,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z922,Z4503,(R (R Z7783 u35 35) u99 99),Z922⟩,⟨(R u96 Z1652 96),Z5374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R Z6084 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3321,(R Z6993 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3555,Z7168,(R u21 (R u1 Z213 1) 21)⟩,⟨Z1192,Z4940,Z1192,Z1192⟩,⟨Z2027,Z5550,Z2027,Z2027⟩,⟨Z2818,(R Z6410 u98 98),Z2818,Z2818⟩⟩,⟨⟨(R u74 Z504 74),Z3771,(R Z7496 u118 118),(R u74 Z504 74)⟩,⟨Z1371,Z5075,Z1371,Z1371⟩,⟨Z2219,(R Z5708 u29 29),Z2219,Z2219⟩,⟨Z2997,Z6644,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z704 74),Z4031,Z7709,(R u74 Z704 74)⟩,⟨(R u32 Z1534 32),Z5268,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,Z5847,Z2344,Z2344⟩,⟨Z3158,(R Z6840 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z969,Z4583,(R Z7803 u118 118),Z969⟩,⟨(R Z1736 u50 50),Z5413,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2506 113),(R (R Z6136 u35 35) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7014,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3432,Z7081,(R u1 Z38 1)⟩,⟨Z1024,Z4715,Z1024,Z1024⟩,⟨(R Z1896 u53 53),Z5464,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2646,Z6264,Z2646,Z2646⟩⟩,⟨⟨Z308,Z3652,(R Z7360 u98 98),Z308⟩,⟨(R u96 Z1236 96),Z4972,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z5583,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R Z6516 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z548,Z3830,(R (R Z7537 u35 35) u99 99),Z548⟩,⟨Z1405,(R Z5144 u29 29),Z1405,Z1405⟩,⟨(R u48 Z2261 48),(R Z5745 u29 29),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3045,Z6712,Z3045,Z3045⟩⟩,⟨⟨Z761,Z4251,(R Z7745 u98 98),Z761⟩,⟨(R u96 Z1600 96),Z5328,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z5951,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3225,Z6894,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z155,Z3460,Z7124,Z155⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4875,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1946,Z5505,Z1946,Z1946⟩,⟨Z2674,(R (R Z6314 u35 35) u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u67 Z344 67),Z3686,(R Z7401 u98 98),(R u67 Z344 67)⟩,⟨(R Z1302 u81 81),Z5000,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5648,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R Z6560 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z616,Z3864,(R (R Z7598 u35 35) u99 99),Z616⟩,⟨(R u32 Z1432 32),Z5198,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2307,Z5778,Z2307,Z2307⟩,⟨Z3078,(R Z6743 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4379 u29 29),(R (R (R Z7771 u35 35) u99 99) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1635 32),Z5359,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2430 112),Z6026,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R (R Z6950 u35 35) u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z186,Z3517,(R (R Z7143 u35 35) u99 99),Z186⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R Z2002 u35 35),(R Z5537 u29 29),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6367 u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z3739,(R (R Z7454 u35 35) u99 99),Z382⟩,⟨(R u74 Z1343 74),Z5043,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2183 u98 98),Z5684,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2978,(R (R Z6596 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3884,(R Z7696 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1508,Z5252,Z1508,Z1508⟩,⟨Z2332,Z5813,Z2332,Z2332⟩,⟨Z3139,(R Z6796 u98 98),Z3139,Z3139⟩⟩,⟨⟨(R Z931 u81 81),(R Z4519 u29 29),(R (R (R Z7788 u35 35) u99 99) u118 118),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5379,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z6096,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3325,(R Z7000 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z261,Z3561,Z7304,Z261⟩,⟨(R Z1196 u85 85),Z4944,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),Z5560,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2823,(R (R Z6416 u35 35) u99 99),Z2823,Z2823⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3794,(R Z7517 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1375,Z5080,Z1375,Z1375⟩,⟨(R Z2236 u99 99),(R Z5713 u29 29),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3006,Z6660,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z715 74),Z4055,Z7717,(R u74 Z715 74)⟩,⟨(R u96 Z1548 96),Z5272,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z5853,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3167,(R (R Z6848 u35 35) u99 99),Z3167,Z3167⟩⟩,⟨⟨(R Z984 u81 81),Z4615,Z7816,(R Z984 u81 81)⟩,⟨Z1832,Z5422,Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3437,Z7088,(R u1 Z45 1)⟩,⟨Z1029,Z4741,Z1029,Z1029⟩,⟨Z1905,Z5479,Z1905,Z1905⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6276 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z3660,(R (R Z7364 u35 35) u99 99),Z315⟩,⟨(R u96 Z1244 96),Z4978,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨Z2873,Z6528,Z2873,Z2873⟩⟩,⟨⟨(R u67 Z558 67),Z3845,Z7551,(R u67 Z558 67)⟩,⟨Z1409,Z5156,Z1409,Z1409⟩,⟨(R u112 Z2275 112),(R Z5749 u29 29),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3049,Z6720,Z3049,Z3049⟩⟩,⟨⟨Z765,Z4303,(R Z7751 u98 98),Z765⟩,⟨(R u96 Z1604 96),Z5336,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z5978,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3236,(R Z6922 u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z160,Z3488,(R Z7129 u98 98),Z160⟩,⟨(R u21 Z1099 21),Z4904,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5513,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2678,Z6324,Z2678,Z2678⟩⟩,⟨⟨Z353,Z3701,Z7412,Z353⟩,⟨Z1307,(R Z5006 u29 29),Z1307,Z1307⟩,⟨Z2142,(R Z5657 u29 29),Z2142,Z2142⟩,⟨(R u113 Z2939 113),(R (R Z6570 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z627,Z3870,(R (R Z7602 u35 35) u99 99),Z627⟩,⟨(R u96 Z1446 96),Z5208,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z5786,Z2313,Z2313⟩,⟨Z3092,Z6765,Z3092,Z3092⟩⟩,⟨⟨Z895,Z4403,(R (R Z7775 u35 35) u99 99),Z895⟩,⟨(R u96 Z1644 96),(R Z5365 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z6044,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6961 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3524,Z7148,(R u1 Z199 1)⟩,⟨(R u21 Z1161 21),Z4931,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2013,(R Z5541 u29 29),Z2013,Z2013⟩,⟨Z2795,Z6380,Z2795,Z2795⟩⟩,⟨⟨Z395,Z3760,(R (R Z7458 u35 35) u99 99),Z395⟩,⟨(R u74 Z1350 74),Z5052,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2201,Z5696,Z2201,Z2201⟩,⟨Z2987,(R Z6612 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z680,Z3979,(R (R (R Z7700 u35 35) u99 99) u118 118),Z680⟩,⟨(R Z1516 u85 85),(R Z5260 u29 29),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2336,Z5825,Z2336,Z2336⟩,⟨Z3145,(R (R Z6809 u35 35) u99 99),Z3145,Z3145⟩⟩,⟨⟨Z936,(R Z4539 u29 29),(R (R Z7793 u35 35) u99 99),Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5386,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2480 112),Z6116,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,(R (R (R Z7004 u35 35) u99 99) u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z270,Z3613,Z7312,Z270⟩,⟨(R Z1200 u85 85),Z4948,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2041 48),Z5565,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2830,(R Z6432 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z519,Z3813,(R Z7525 u98 98),Z519⟩,⟨Z1380,(R Z5091 u29 29),Z1380,Z1380⟩,⟨(R Z2240 u99 99),(R Z5721 u29 29),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6672,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4119,Z7731,Z736⟩,⟨(R u96 Z1558 96),Z5283,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z5860,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3184,(R (R Z6852 u35 35) u99 99),Z3184,Z3184⟩⟩,⟨⟨Z993,Z4635,(R Z7826 u118 118),Z993⟩,⟨(R Z1843 u35 35),Z5430,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3388,Z7057,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3446,(R (R Z7098 u35 35) u99 99),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1037,Z4796,Z1037,Z1037⟩,⟨(R (R Z1920 u69 69) u97 97),Z5487,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2663,Z6282,Z2663,Z2663⟩⟩,⟨⟨(R Z323 u3 3),Z3666,(R (R Z7368 u35 35) u99 99),(R Z323 u3 3)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z4985,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5607 u29 29),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2890 u118 118),(R (R (R Z6534 u35 35) u98 98) u99 99),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z590,Z3855,(R (R Z7579 u35 35) u99 99),Z590⟩,⟨Z1413,Z5183,Z1413,Z1413⟩,⟨(R u112 Z2285 112),Z5758,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3054,Z6724,Z3054,Z3054⟩⟩,⟨⟨Z774,(R Z4327 u29 29),(R Z7758 u98 98),Z774⟩,⟨(R u96 Z1608 96),Z5344,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R (R Z5996 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3252,Z6929,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3496,(R Z7134 u98 98),(R u67 Z172 67)⟩,⟨(R u21 Z1105 21),Z4911,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5524,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2719 113),Z6340,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3708,(R (R Z7435 u35 35) u99 99),Z359⟩,⟨(R Z1330 u10 10),Z5020,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2159 u10 10),(R Z5661 u29 29),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2959,(R (R Z6580 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z3875,Z7614,(R (R Z644 u9 9) u29 29)⟩,⟨(R u96 Z1456 96),Z5221,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2317,Z5793,Z2317,Z2317⟩,⟨Z3104,(R Z6774 u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4419,(R (R Z7779 u35 35) u99 99),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),(R Z5369 u29 29),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z6066 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6983 u35 35) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3533,Z7157,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨Z2023,Z5545,Z2023,Z2023⟩,⟨(R (R Z2809 u51 51) u53 53),Z6396,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z3764,Z7473,Z405⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨(R Z2211 u35 35),Z5704,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2993,Z6628,Z2993,Z2993⟩⟩,⟨⟨Z695,(R Z4007 u29 29),(R (R Z7704 u35 35) u99 99),Z695⟩,⟨(R u32 Z1530 32),(R Z5264 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2340,Z5833,Z2340,Z2340⟩,⟨Z3154,(R Z6834 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4559,(R Z7798 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1730,Z5393,Z1730,Z1730⟩,⟨(R u112 Z2484 112),Z6128,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3339,(R (R Z7008 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z289,Z3617,(R Z7343 u98 98),Z289⟩,⟨(R u32 Z1215 32),Z4952,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z5571,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2834,Z6444,Z2834,Z2834⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3821,(R Z7529 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨Z1390,Z5132,Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R Z5730 u29 29),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3032,(R Z6686 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z740,Z4187,(R (R (R (R Z7736 u35 35) u98 98) u99 99) u118 118),Z740⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z5869,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3206 u118 118),Z6859,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1005,Z4659,Z1005,Z1005⟩,⟨(R (R Z1868 u98 98) u99 99),Z5451,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2603 113),Z6164,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3395,Z7068,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3427,Z7075,(R u1 Z14 1)⟩,⟨Z1018,Z4695,Z1018,Z1018⟩,⟨Z1880,(R Z5460 u29 29),Z1880,Z1880⟩,⟨(R Z2626 u99 99),Z6252,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3635,(R Z7355 u98 98),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z4969,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z5580,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2839,Z6508,Z2839,Z2839⟩⟩,⟨⟨Z545,Z3827,(R (R (R Z7534 u35 35) u99 99) u118 118),Z545⟩,⟨Z1401,(R Z5141 u29 29),Z1401,Z1401⟩,⟨(R u48 Z2255 48),(R Z5739 u29 29),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3042,Z6700,Z3042,Z3042⟩⟩,⟨⟨Z747,Z4223,(R Z7741 u98 98),Z747⟩,⟨(R u32 Z1581 32),Z5319,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z5922,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3222,(R Z6891 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z152,Z3454,Z7120,Z152⟩,⟨(R u21 Z1045 21),(R Z4854 u29 29),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1931,Z5502,Z1931,Z1931⟩,⟨Z2671,Z6300,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3680,Z7375,Z334⟩,⟨Z1284,Z4996,Z1284,Z1284⟩,⟨(R Z2130 u97 97),Z5640,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2927 113),(R Z6548 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z605 74),Z3861,(R (R Z7592 u98 98) u118 118),(R u74 Z605 74)⟩,⟨(R u32 Z1426 32),Z5195,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,Z5767,Z2300,Z2300⟩,⟨Z3073,(R (R Z6739 u35 35) u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4363,(R Z7768 u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1631 32),Z5353,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),Z6020,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,Z6939,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3505,(R (R (R Z7140 u35 35) u99 99) u118 118),(R u67 Z177 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4924,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1998 u35 35),(R Z5532 u29 29),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2750,(R Z6362 u98 98),Z2750,Z2750⟩⟩,⟨⟨Z378,Z3721,(R Z7451 u98 98),Z378⟩,⟨(R u74 Z1339 74),Z5034,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2169 74),Z5679,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6590 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3881,(R (R Z7692 u98 98) u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨Z1502,Z5237,Z1502,Z1502⟩,⟨Z2329,Z5809,Z2329,Z2329⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z6790,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z924,Z4507,(R (R Z7784 u35 35) u99 99),Z924⟩,⟨(R u96 Z1653 96),Z5375,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),Z6088,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3322,(R Z6994 u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z247,Z3557,(R Z7297 u98 98),Z247⟩,⟨Z1193,(R Z4941 u29 29),Z1193,Z1193⟩,⟨(R Z2028 u99 99),Z5555,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2820,(R (R Z6413 u35 35) u99 99),Z2820,Z2820⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3773,(R Z7512 u98 98),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1372,Z5076,Z1372,Z1372⟩,⟨Z2227,(R Z5710 u29 29),Z2227,Z2227⟩,⟨Z2998,Z6648,Z2998,Z2998⟩⟩,⟨⟨Z705,Z4035,Z7711,Z705⟩,⟨(R u32 Z1535 32),Z5269,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,Z5848,Z2345,Z2345⟩,⟨Z3163,(R Z6842 u98 98),Z3163,Z3163⟩⟩,⟨⟨(R u67 Z970 67),Z4587,Z7805,(R u67 Z970 67)⟩,⟨(R Z1737 u50 50),Z5414,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2507 113),Z6140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3433,Z7082,(R u1 Z39 1)⟩,⟨Z1025,Z4719,Z1025,Z1025⟩,⟨(R Z1897 u53 53),Z5473,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2647,Z6270,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3654,(R Z7361 u98 98),Z309⟩,⟨(R u96 Z1238 96),Z4973,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z5584,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,Z6520,Z2865,Z2865⟩⟩,⟨⟨(R u67 Z555 67),Z3831,(R (R Z7538 u35 35) u99 99),(R u67 Z555 67)⟩,⟨Z1406,(R Z5145 u29 29),Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R Z5746 u29 29),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3046,Z6713,Z3046,Z3046⟩⟩,⟨⟨Z762,(R Z4271 u29 29),(R Z7746 u98 98),Z762⟩,⟨(R u96 Z1601 96),(R Z5329 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z5956,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3226,Z6895,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z157,Z3462,Z7125,Z157⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),Z4900,(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z1950,Z5507,Z1950,Z1950⟩,⟨Z2675,(R (R Z6316 u35 35) u99 99),Z2675,Z2675⟩⟩,⟨⟨(R u67 Z345 67),Z3688,(R (R Z7402 u35 35) u99 99),(R u67 Z345 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5001,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5649,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),(R Z6564 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z3866,(R (R Z7599 u35 35) u99 99),Z618⟩,⟨(R u96 Z1440 96),Z5199,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,Z5780,Z2308,Z2308⟩,⟨Z3080,Z6745,Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4383,(R (R Z7772 u35 35) u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5360,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6032,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6956,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3519,(R (R Z7144 u35 35) u99 99),Z187⟩,⟨(R u21 Z1149 21),Z4928,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2003 u35 35),(R Z5538 u29 29),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6368 u35 35) u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3756,(R (R Z7455 u35 35) u99 99),Z383⟩,⟨(R u74 Z1347 74),Z5044,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨Z2982,(R (R Z6600 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3885,(R (R Z7697 u35 35) u99 99),(R (R Z670 u69 69) u73 73)⟩,⟨Z1511,Z5257,Z1511,Z1511⟩,⟨Z2333,Z5814,Z2333,Z2333⟩,⟨Z3141,(R (R Z6797 u35 35) u99 99),Z3141,Z3141⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z4523 u29 29),(R (R (R Z7789 u35 35) u99 99) u118 118),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z6108,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,(R (R Z7001 u35 35) u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3564,Z7306,Z262⟩,⟨(R Z1197 u85 85),Z4945,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),Z5562,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2827,Z6420,Z2827,Z2827⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3799,(R (R (R Z7522 u35 35) u98 98) u99 99),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1376,Z5082,Z1376,Z1376⟩,⟨(R Z2237 u99 99),(R Z5714 u29 29),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3009,Z6664,Z3009,Z3009⟩⟩,⟨⟨Z721,Z4067,(R Z7718 u118 118),Z721⟩,⟨(R u96 Z1549 96),Z5274,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z5857,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3176,(R (R Z6849 u35 35) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z989,Z4619,Z7817,Z989⟩,⟨Z1834,Z5423,Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,Z7035,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3439,(R Z7090 u118 118),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1030,(R Z4757 u29 29),Z1030,Z1030⟩,⟨Z1911,Z5480,Z1911,Z1911⟩,⟨(R (R Z2651 u50 50) u51 51),Z6277,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3661,(R (R (R Z7365 u35 35) u99 99) u118 118),Z320⟩,⟨(R u96 Z1245 96),Z4979,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z5603 u29 29),Z2084,Z2084⟩,⟨Z2876,Z6530,Z2876,Z2876⟩⟩,⟨⟨(R Z561 u73 73),Z3847,(R Z7557 u118 118),(R Z561 u73 73)⟩,⟨Z1410,Z5161,Z1410,Z1410⟩,⟨(R u112 Z2279 112),(R Z5750 u29 29),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3050,(R Z6721 u98 98),Z3050,Z3050⟩⟩,⟨⟨Z771,Z4307,(R Z7752 u98 98),Z771⟩,⟨(R u96 Z1605 96),Z5337,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z5980,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3248,(R (R Z6923 u35 35) u99 99),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R Z7130 u98 98),Z161⟩,⟨(R u21 Z1101 21),Z4905,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1972 u98 98),Z5514,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2679,Z6328,Z2679,Z2679⟩⟩,⟨⟨Z354,Z3703,(R Z7413 u98 98),Z354⟩,⟨Z1314,(R Z5007 u29 29),Z1314,Z1314⟩,⟨Z2144,(R Z5658 u29 29),Z2144,Z2144⟩,⟨Z2942,(R (R Z6572 u35 35) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z633,Z3871,(R (R Z7603 u35 35) u99 99),Z633⟩,⟨(R u96 Z1450 96),(R Z5211 u29 29),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,Z5787,Z2314,Z2314⟩,⟨Z3100,(R Z6769 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z897,Z4407,(R (R Z7776 u35 35) u99 99),Z897⟩,⟨(R u96 Z1645 96),(R Z5366 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6048,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6962 u35 35) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3525,Z7149,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1162 21),Z4932,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2017,Z5542,Z2017,Z2017⟩,⟨Z2796,(R Z6384 u118 118),Z2796,Z2796⟩⟩,⟨⟨Z401,Z3761,(R (R Z7459 u35 35) u99 99),Z401⟩,⟨Z1351,Z5053,Z1351,Z1351⟩,⟨Z2202,Z5697,Z2202,Z2202⟩,⟨Z2988,Z6616,Z2988,Z2988⟩⟩,⟨⟨(R Z692 u10 10),Z3983,(R (R Z7701 u35 35) u99 99),(R Z692 u10 10)⟩,⟨(R Z1517 u85 85),(R Z5261 u29 29),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2337,Z5827,Z2337,Z2337⟩,⟨Z3147,(R Z6829 u98 98),Z3147,Z3147⟩⟩,⟨⟨Z941,(R Z4543 u29 29),(R (R Z7794 u35 35) u99 99),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5388,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2481 112),Z6117,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,(R (R Z7005 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z272,Z3614,Z7318,Z272⟩,⟨(R u32 Z1203 32),Z4949,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5568,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2831,Z6434,Z2831,Z2831⟩⟩,⟨⟨Z522,Z3816,(R (R Z7526 u98 98) u118 118),Z522⟩,⟨Z1385,(R Z5104 u29 29),Z1385,Z1385⟩,⟨(R Z2241 u99 99),(R Z5723 u29 29),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6676 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z737,(R Z4147 u29 29),(R (R (R Z7733 u35 35) u98 98) u99 99),Z737⟩,⟨(R u96 Z1559 96),Z5284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z5862,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3190,(R (R Z6853 u35 35) u99 99),Z3190,Z3190⟩⟩,⟨⟨Z996,Z4639,(R Z7843 u118 118),Z996⟩,⟨(R (R Z1865 u98 98) u99 99),Z5439,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u113 Z2557 113),Z6158,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R Z7058 u98 98),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3447,Z7100,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1038,(R Z4802 u29 29),Z1038,Z1038⟩,⟨(R (R Z1922 u69 69) u97 97),Z5490,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2664,Z6284,Z2664,Z2664⟩⟩,⟨⟨(R Z326 u3 3),Z3668,Z7370,(R Z326 u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4991 u29 29),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5608,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2891,(R (R (R Z6535 u35 35) u98 98) u99 99),Z2891,Z2891⟩⟩,⟨⟨(R Z591 u10 10),Z3856,(R Z7583 u118 118),(R Z591 u10 10)⟩,⟨(R u32 Z1414 32),Z5188,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2286 112),Z5759,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3055,Z6730,Z3055,Z3055⟩⟩,⟨⟨Z775,Z4335,(R (R Z7759 u98 98) u118 118),Z775⟩,⟨Z1624,Z5346,Z1624,Z1624⟩,⟨(R u48 Z2407 48),Z6000,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3254,Z6931,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3498,(R Z7136 u98 98),(R u67 Z173 67)⟩,⟨Z1121,Z4913,Z1121,Z1121⟩,⟨(R (R Z1976 u98 98) u118 118),Z5526,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2724 113),Z6344,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z360,Z3710,Z7437,Z360⟩,⟨(R Z1333 u10 10),Z5028,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2162 u10 10),Z5666,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2962,(R (R (R Z6582 u35 35) u99 99) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z647,Z3876,(R (R (R Z7688 u35 35) u98 98) u99 99),Z647⟩,⟨(R u96 Z1457 96),(R Z5224 u29 29),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,Z5794,Z2318,Z2318⟩,⟨Z3105,Z6776,Z3105,Z3105⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4467,(R (R Z7780 u35 35) u99 99),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),(R Z5370 u29 29),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z6074,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3540,(R Z7158 u118 118),(R u1 Z207 1)⟩,⟨Z1173,Z4936,Z1173,Z1173⟩,⟨(R Z2024 u99 99),Z5546,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6398,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3765,Z7487,(R u74 Z497 74)⟩,⟨Z1362,(R Z5062 u29 29),Z1362,Z1362⟩,⟨Z2212,Z5705,Z2212,Z2212⟩,⟨Z2994,Z6632,Z2994,Z2994⟩⟩,⟨⟨(R Z697 u10 10),Z4011,Z7705,(R Z697 u10 10)⟩,⟨(R u32 Z1531 32),(R Z5265 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,Z5834,Z2341,Z2341⟩,⟨Z3155,Z6836,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4567,Z7800,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1733 u50 50),Z5394,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2485 112),(R Z6130 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3341,Z7009,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z293,Z3618,(R (R Z7344 u35 35) u99 99),Z293⟩,⟨(R u32 Z1216 32),Z4958,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z5574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2835,Z6446,Z2835,Z2835⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3823,(R Z7530 u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1395,Z5137,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z5731 u29 29),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,(R Z6688 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z741,Z4191,(R (R (R Z7737 u35 35) u98 98) u99 99),Z741⟩,⟨(R u32 Z1577 32),Z5308,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z5870,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,Z6868,Z3207,Z3207⟩⟩,⟨⟨Z1014,Z4671,Z1014,Z1014⟩,⟨(R Z1869 u99 99),Z5453,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2605 113),Z6166,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3397,Z7069,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3428,(R Z7077 u118 118),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1019,Z4707,Z1019,Z1019⟩,⟨(R Z1892 u53 53),(R Z5462 u29 29),(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2628,(R (R Z6258 u35 35) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u66 66),Z3639,(R Z7356 u98 98),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z4970,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z5581,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6512,Z2840,Z2840⟩⟩,⟨⟨(R u67 Z546 67),Z3828,(R (R Z7535 u35 35) u99 99),(R u67 Z546 67)⟩,⟨Z1402,(R Z5142 u29 29),Z1402,Z1402⟩,⟨(R u48 Z2259 48),(R Z5743 u29 29),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3043,Z6704,Z3043,Z3043⟩⟩,⟨⟨Z748,Z4231,(R (R Z7743 u98 98) u118 118),Z748⟩,⟨(R u32 Z1582 32),Z5323,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z5930,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,(R (R Z6892 u35 35) u99 99),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z153,Z3455,Z7122,Z153⟩,⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),(R Z4858 u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨Z1934,Z5503,Z1934,Z1934⟩,⟨Z2672,Z6308,Z2672,Z2672⟩⟩,⟨⟨Z335,Z3683,Z7376,Z335⟩,⟨Z1287,Z4997,Z1287,Z1287⟩,⟨(R (R Z2131 u73 73) u97 97),Z5643,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R (R Z6552 u98 98) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z606 74),Z3862,(R Z7596 u98 98),(R u74 Z606 74)⟩,⟨(R u32 Z1430 32),Z5196,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,Z5775,Z2305,Z2305⟩,⟨Z3075,Z6740,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4367,(R (R Z7769 u35 35) u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5355,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z6022,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3261,Z6946,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z184,Z3506,(R (R Z7141 u35 35) u99 99),Z184⟩,⟨(R (R Z1145 u85 85) u118 118),Z4925,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2000 u35 35),(R Z5533 u29 29),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨Z2754,(R Z6364 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z379,Z3724,(R Z7452 u98 98),Z379⟩,⟨(R u74 Z1341 74),Z5035,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2172 74),Z5681,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6592 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3882,(R Z7694 u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,(R Z5247 u29 29),Z1504,Z1504⟩,⟨Z2330,Z5811,Z2330,Z2330⟩,⟨Z3133,Z6793,Z3133,Z3133⟩⟩,⟨⟨Z927,Z4511,(R (R Z7785 u35 35) u99 99),Z927⟩,⟨(R u96 Z1654 96),Z5376,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z6092,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3323,(R Z6998 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z249,Z3559,(R (R Z7298 u35 35) u99 99),Z249⟩,⟨Z1194,Z4942,Z1194,Z1194⟩,⟨(R Z2029 u99 99),Z5557,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2821,(R (R Z6414 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3774,(R (R Z7513 u35 35) u99 99),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1373,(R Z5077 u29 29),Z1373,Z1373⟩,⟨Z2228,(R Z5711 u29 29),Z2228,Z2228⟩,⟨Z2999,Z6652,Z2999,Z2999⟩⟩,⟨⟨Z706,Z4039,(R Z7713 u118 118),Z706⟩,⟨(R u96 Z1546 96),Z5270,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨Z3165,(R Z6846 u98 98),Z3165,Z3165⟩⟩,⟨⟨(R u67 Z972 67),Z4603,Z7807,(R u67 Z972 67)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6142,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7019,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3434,(R (R Z7086 u35 35) u99 99),(R u1 Z41 1)⟩,⟨Z1027,Z4723,Z1027,Z1027⟩,⟨Z1899,Z5476,Z1899,Z1899⟩,⟨Z2648,Z6272,Z2648,Z2648⟩⟩,⟨⟨Z310,Z3656,(R (R Z7362 u35 35) u99 99),Z310⟩,⟨(R u96 Z1241 96),Z4974,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z5585,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,Z6522,Z2866,Z2866⟩⟩,⟨⟨(R u67 Z556 67),Z3832,Z7540,(R u67 Z556 67)⟩,⟨Z1407,(R Z5146 u29 29),Z1407,Z1407⟩,⟨(R u112 Z2273 112),(R Z5747 u29 29),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3047,Z6715,Z3047,Z3047⟩⟩,⟨⟨Z763,Z4275,(R Z7747 u98 98),Z763⟩,⟨(R u96 Z1602 96),Z5330,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),Z5960,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,Z6897,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z7126,Z158⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z4902,(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z1954,Z5508,Z1954,Z1954⟩,⟨Z2676,Z6320,Z2676,Z2676⟩⟩,⟨⟨Z346,Z3697,Z7405,Z346⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z5002 u29 29),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2136,(R Z5653 u29 29),Z2136,Z2136⟩,⟨(R u113 Z2936 113),(R Z6566 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z620,Z3868,(R (R (R Z7600 u35 35) u99 99) u118 118),Z620⟩,⟨(R u96 Z1444 96),Z5201,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2311,Z5784,Z2311,Z2311⟩,⟨Z3081,Z6747,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4391,(R (R Z7773 u35 35) u99 99),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5362,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6040,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6957,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3521,Z7145,(R Z193 u66 66)⟩,⟨(R u21 Z1159 21),Z4929,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2006,(R Z5539 u29 29),Z2006,Z2006⟩,⟨(R (R Z2759 u50 50) u53 53),Z6372,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z3758,(R (R (R Z7456 u35 35) u99 99) u118 118),Z391⟩,⟨Z1348,Z5046,Z1348,Z1348⟩,⟨Z2192,Z5694,Z2192,Z2192⟩,⟨Z2984,Z6604,Z2984,Z2984⟩⟩,⟨⟨Z671,Z3886,(R (R Z7698 u35 35) u99 99),Z671⟩,⟨(R Z1513 u85 85),(R Z5258 u29 29),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2334,Z5815,Z2334,Z2334⟩,⟨Z3143,Z6807,Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z4531 u29 29),(R (R Z7791 u35 35) u99 99),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5381,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z6110,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3327,(R (R Z7002 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z263,Z3566,(R Z7310 u98 98),Z263⟩,⟨(R Z1198 u85 85),Z4946,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z5563,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2828,Z6424,Z2828,Z2828⟩⟩,⟨⟨Z512,Z3800,(R Z7523 u98 98),Z512⟩,⟨Z1378,Z5085,Z1378,Z1378⟩,⟨Z2238,(R Z5715 u29 29),Z2238,Z2238⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨Z724,(R Z4079 u29 29),Z7720,Z724⟩,⟨(R u96 Z1556 96),Z5275,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z5858,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3181,(R (R Z6850 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z990,Z4627,Z7819,Z990⟩,⟨(R Z1839 u35 35),Z5427,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6150 u118 118),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3385,Z7036,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3443,Z7092,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1031,(R Z4773 u29 29),Z1031,Z1031⟩,⟨(R Z1918 u97 97),Z5484,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6278,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z321 u3 3),Z3663,(R (R Z7366 u35 35) u99 99),(R Z321 u3 3)⟩,⟨(R u96 Z1247 96),Z4981,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2105 u9 9),(R Z5604 u29 29),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2887 u118 118),Z6532,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z565,Z3852,Z7566,Z565⟩,⟨Z1411,Z5164,Z1411,Z1411⟩,⟨(R u112 Z2280 112),(R Z5751 u29 29),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3051,(R (R Z6722 u35 35) u99 99),Z3051,Z3051⟩⟩,⟨⟨Z772,Z4311,(R Z7753 u98 98),Z772⟩,⟨(R u96 Z1606 96),Z5340,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R (R Z5994 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3249,Z6924,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3493,(R (R Z7132 u98 98) u118 118),(R Z164 u3 3)⟩,⟨(R u21 Z1102 21),Z4907,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5519,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2680,(R Z6332 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z356,Z3704,(R (R Z7414 u35 35) u99 99),Z356⟩,⟨Z1316,Z5013,Z1316,Z1316⟩,⟨Z2157,(R Z5659 u29 29),Z2157,Z2157⟩,⟨Z2946,(R (R Z6576 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R (R Z639 u9 9) u29 29),Z3872,(R (R Z7604 u35 35) u99 99),(R (R Z639 u9 9) u29 29)⟩,⟨(R u96 Z1451 96),Z5212,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2315,Z5788,Z2315,Z2315⟩,⟨Z3101,(R (R Z6770 u35 35) u99 99),Z3101,Z3101⟩⟩,⟨⟨Z900,Z4411,(R (R (R Z7777 u35 35) u99 99) u118 118),Z900⟩,⟨(R u96 Z1646 96),(R Z5367 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z6062 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6966 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3530,Z7151,(R u1 Z201 1)⟩,⟨(R u21 Z1163 21),Z4933,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2018,Z5543,Z2018,Z2018⟩,⟨Z2797,Z6388,Z2797,Z2797⟩⟩,⟨⟨Z403,Z3762,(R (R Z7460 u35 35) u99 99),Z403⟩,⟨(R u74 Z1353 74),Z5055,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2205,Z5702,Z2205,Z2205⟩,⟨Z2989,Z6620,Z2989,Z2989⟩⟩,⟨⟨(R Z693 u10 10),Z3995,(R (R Z7702 u35 35) u99 99),(R Z693 u10 10)⟩,⟨(R Z1518 u85 85),(R Z5262 u29 29),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2338,Z5831,Z2338,Z2338⟩,⟨Z3152,(R (R Z6830 u35 35) u99 99),Z3152,Z3152⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4547 u29 29),(R (R Z7795 u35 35) u99 99),(R (R Z958 u17 17) u51 51)⟩,⟨Z1723,Z5389,Z1723,Z1723⟩,⟨(R u112 Z2482 112),Z6119,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,(R (R Z7006 u35 35) u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z287,Z3615,(R Z7322 u98 98),Z287⟩,⟨(R u32 Z1209 32),Z4950,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5569,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2832,Z6436,Z2832,Z2832⟩⟩,⟨⟨Z531,Z3817,(R Z7527 u98 98),Z531⟩,⟨Z1388,(R Z5116 u29 29),Z1388,Z1388⟩,⟨Z2242,(R Z5727 u29 29),Z2242,Z2242⟩,⟨Z3029,(R Z6680 u118 118),Z3029,Z3029⟩⟩,⟨⟨Z738,Z4151,(R (R (R Z7734 u35 35) u98 98) u99 99),Z738⟩,⟨(R u96 Z1560 96),Z5299,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z5864,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3191,(R (R Z6854 u35 35) u99 99),Z3191,Z3191⟩⟩,⟨⟨Z998,Z4643,(R Z7847 u118 118),Z998⟩,⟨(R (R Z1866 u98 98) u99 99),Z5440,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6160,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3393,(R (R Z7059 u35 35) u99 99),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3449,Z7104,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1039,Z4806,Z1039,Z1039⟩,⟨(R (R Z1923 u69 69) u97 97),Z5492,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2667,Z6288,Z2667,Z2667⟩⟩,⟨⟨(R u67 Z331 67),Z3670,Z7371,(R u67 Z331 67)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4993,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2110,Z5621,Z2110,Z2110⟩,⟨(R Z2892 u118 118),(R (R (R Z6536 u35 35) u98 98) u99 99),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z593 74),Z3858,Z7587,(R u74 Z593 74)⟩,⟨(R u32 Z1419 32),Z5189,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z5760,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3056,Z6734,Z3056,Z3056⟩⟩,⟨⟨Z777,Z4339,(R (R Z7760 u98 98) u118 118),Z777⟩,⟨(R u32 Z1627 32),Z5347,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z6004,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3255,Z6933,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3500,(R (R Z7137 u35 35) u99 99),(R u67 Z174 67)⟩,⟨Z1133,Z4921,Z1133,Z1133⟩,⟨Z1977,Z5528,Z1977,Z1977⟩,⟨(R (R Z2731 u85 85) u118 118),Z6348,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z366,Z3712,(R (R (R Z7444 u35 35) u98 98) u99 99),Z366⟩,⟨Z1335,Z5029,Z1335,Z1335⟩,⟨Z2165,Z5668,Z2165,Z2165⟩,⟨Z2965,(R (R (R Z6584 u35 35) u99 99) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z648,Z3877,(R Z7689 u98 98),Z648⟩,⟨(R u96 Z1458 96),Z5225,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,Z5801,Z2326,Z2326⟩,⟨Z3108,Z6778,Z3108,Z3108⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4471 u29 29),(R (R Z7781 u35 35) u99 99),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),(R Z5372 u29 29),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z6076,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3318,Z6989,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3542,Z7160,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1181,Z4938,Z1181,Z1181⟩,⟨(R Z2025 u99 99),Z5547,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6400,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3767,(R Z7491 u98 98),(R u74 Z498 74)⟩,⟨Z1364,Z5063,Z1364,Z1364⟩,⟨(R Z2215 u35 35),Z5706,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2995,(R Z6636 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z702 74),Z4019,Z7706,(R u74 Z702 74)⟩,⟨(R u32 Z1532 32),(R Z5266 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨Z3156,Z6838,Z3156,Z3156⟩⟩,⟨⟨Z967,Z4575,Z7801,Z967⟩,⟨Z1734,Z5404,Z1734,Z1734⟩,⟨(R u112 Z2487 112),(R Z6132 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3619,Z7345,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1218 32),Z4966,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2836,Z6448,Z2836,Z2836⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3824,(R (R Z7531 u35 35) u99 99),(R (R Z538 u3 3) u9 9)⟩,⟨Z1397,(R Z5138 u29 29),Z1397,Z1397⟩,⟨(R u48 Z2249 48),(R Z5733 u29 29),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3037,Z6692,Z3037,Z3037⟩⟩,⟨⟨Z742,Z4199,(R (R (R Z7738 u35 35) u98 98) u99 99),Z742⟩,⟨(R u32 Z1578 32),Z5309,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z5871,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3208 u118 118),(R Z6869 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1015,Z4679,Z1015,Z1015⟩,⟨(R Z1870 u98 98),(R Z5454 u29 29),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2612 113),Z6168,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3399,Z7071,Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39102 ok39102)
