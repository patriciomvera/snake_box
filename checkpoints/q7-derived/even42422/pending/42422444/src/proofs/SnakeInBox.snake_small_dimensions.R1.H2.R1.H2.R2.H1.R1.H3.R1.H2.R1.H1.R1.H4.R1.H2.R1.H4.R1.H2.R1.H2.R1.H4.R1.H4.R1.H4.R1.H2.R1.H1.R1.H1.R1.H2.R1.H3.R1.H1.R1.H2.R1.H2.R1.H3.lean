import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s43268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408153) (lf 9224254833649393369126) (lf 90117)) (node (lf 57727112241161) (lf 7895981161854204739600) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 1157560353292206088) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 135249326424076) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3162439) (lf 9224480056511715786868) (lf 1155085)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 12249052440094493409292) (lf 16509747233) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17114734823) (lf 137448483930126) (lf 17114734823) (lf 17114734823))) (node (node (lf 1466515) (lf 3375481) (lf 1466515) (lf 1466515)) (node (lf 135802102669491) (lf 9150548923247225389096) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368595) (lf 1126007669787672644) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 97867541135396) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8117414157133615939724) (lf 918828887084204067) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 8043708259921224646714) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 9076491713382424199176) (lf 138003676356763) (lf 138003676356763)) (node (lf 8389615677) (lf 9076599809669085937690) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 8560172053591711318066) (lf 4630814725)) (node (lf 128104984289445) (lf 8043618169236979400728) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468220762355195970) (lf 891801246301208588) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1099005867796758692) (lf 8560027917512914272268) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 774704907479523460) (lf 3293523) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686377) (lf 7896026205547059920926) (lf 16174686377) (lf 16174686377)) (node (lf 1695943) (lf 1098966830100152346) (lf 1695943) (lf 1695943)) (node (lf 16175145137) (lf 9002749776382260445198) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295474309) (lf 3473789) (lf 14295474309) (lf 14295474309)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 1157560359734657128) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393817) (lf 107764085456946) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319069) (lf 981883680853491747) (lf 1319069) (lf 1319069)) (node (lf 8523341871) (lf 8855401035659521736776) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 9076545756577952743432) (lf 16980353243) (lf 16980353243)) (node (lf 17114816735) (lf 9076897047244492931098) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 9224480020227832070194) (lf 13356032135)) (node (lf 1523886) (lf 9150296715071022415900) (lf 1523886) (lf 1523886)) (node (lf 57729259987013) (lf 882794047180668942) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 9076599801972504543244) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376486105234) (lf 8043699237328807100446) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448521) (lf 1125990077601628196) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 9076599803072016171022) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972878685320454280) (lf 900799095143424016) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 9076428662987640897544) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 135253218738246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125905424130181) (lf 1135019264605519907) (lf 125905424130181) (lf 125905424130181)) (node (lf 499761) (lf 9372081013107238862932) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 9002902895471056437256) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 7748515306650433257508) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111943) (lf 3359035) (lf 8560235114981610897478) (lf 110512261111943)) (node (lf 1360121175547961358) (lf 7600896313666168111132) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 128107668906181) (lf 17248337958) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 9003056020057410568204) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854089) (lf 3441009) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 9150404808059149271080) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 945853789087875122) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 9224317870850037137422) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073901723) (lf 1134992876326379548) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 9150548930943806783542) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 97865662087176) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 7748371185964799000602) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 96218610196615) (lf 1144046255204073507) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 725156514947497992) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 7231763265011608305676) (lf 761937) (lf 761937)) (node (lf 3211529) (lf 9224416962136467374116) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3522841) (lf 9224263840848648126502) (lf 548875)) (node (lf 89464347790445215167578120) (lf 8043618164838932889616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 117111478853765) (lf 10805673996) (lf 117111478853765) (lf 117111478853765)) (node (lf 876579) (lf 6567734521552385032204) (lf 876579) (lf 876579))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 6862945487022662680606) (lf 7583703085) (lf 7583703085)) (node (lf 13758931085) (lf 17249026170) (lf 13758931085) (lf 13758931085)) (node (lf 17114652879) (lf 7231817309306648477710) (lf 17114652879) (lf 17114652879))) (node (node (lf 14161436819) (lf 3473785) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 9298275998224501112872) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 1098987171535028294) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 127554355527716) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613844549646) (lf 981879282806915107) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12684992669) (lf 8855419042361449857082) (lf 12684992669) (lf 12684992669)) (node (lf 16846119067) (lf 7231862342004387381256) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606975708) (lf 9076680874462378754074) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 8560181060790966075442) (lf 13221568645)) (node (lf 128105521160329) (lf 6198817663272125448220) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 1044923633632083980) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 6567788564747913576460) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 3359063) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11289668611578937106466) (lf 7379535385880762466334) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1695887) (lf 1125988427864424474) (lf 1695887) (lf 1695887)) (node (lf 16846332147) (lf 7231871352502177021966) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848893111255172) (lf 3383707) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1157562559697469558) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 134152364916786) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 319523) (lf 1135007169977434147) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 9372062992111659581512) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 7748434226463977652232) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3506479) (lf 9076689904751377694788) (lf 22541666230281)) (node (lf 11879686309) (lf 8043537106642709839900) (lf 11879686309) (lf 11879686309)) (node (lf 57729259970569) (lf 945844441963970574) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 9002893890470824935436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 1157532867514368038) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 8560172033800502018062) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437539397643) (lf 1080943082922598416) (lf 32437539397643) (lf 32437539397643)) (node (lf 67623924949019) (lf 8043618185729653817398) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 6124958618387998687240) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 135254024044626) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810742502202318980) (lf 981897974504865827) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564857) (lf 9372062999808240975958) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9076743914961557405704) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 9224254832549881741348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 9003056051943247773766) (lf 110511187435657)) (node (lf 1450159) (lf 8855274910680699322396) (lf 1450159) (lf 1450159)) (node (lf 7969930299079227113608) (lf 17248583748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584178253) (lf 9224470992137856385036) (lf 7584178253) (lf 7584178253))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 8855274917277769089064) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739747986) (lf 1098976173398310945) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040563618513076) (lf 9224480000436622770190) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 981886983818403986) (lf 954849988058832926) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124077) (lf 9298140897932261146678) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 127552476479496) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578857147) (lf 7231871359099246788634) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 127005875364007) (lf 7895891089861657165840) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 17248092168) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 9002650696090946486284) (lf 1827037) (lf 1827037)) (node (lf 3260685) (lf 7231925408891845099558) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 9003056034351061729318) (lf 1204359)) (node (lf 92919941079177) (lf 9298275985030361579536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964864197) (lf 747674506507853836) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 8559982881516640485388) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3539273) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 1504253957957607494) (lf 801729254693158938) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139654084739278) (lf 9002704740385986658318) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 12147990675) (lf 3187075) (lf 12147990675) (lf 12147990675)) (node (lf 1107986675685277862) (lf 9371765739143089799212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564368581) (lf 1157562556476244038) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957968363734) (lf 97867675353126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104910) (lf 1135001672419213347) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341815) (lf 9150666026733141884986) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 9002749773083725561864) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 9002902905366661087258) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1351813) (lf 3260711) (lf 9002956961756329164850) (lf 1351813)) (node (lf 8560118005452542083208) (lf 6715326497336932417564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575865450695) (lf 9529729038) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781959) (lf 8560036924712169029644) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816619602099) (lf 7896044219945569435678) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 882795697723179044) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 9002758783581515202574) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087519273092) (lf 3506559) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 6051162634893771505672) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554745) (lf 115461874925636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10773132750418941878306) (lf 981894675969933347) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9224173752363426136072) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 9076545771971115532324) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740205143287027277828) (lf 3277107) (lf 9076743947946906239044) (lf 9740205143287027277828)) (node (lf 12684992653) (lf 6862972507520915324956) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 1107974028549603342) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803273) (lf 8560181039900245147660) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783713206245908614) (lf 3309929) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363716799950966136882) (lf 9371927861033094037534) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948497) (lf 1157540564095877158) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 7748524301755060109326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738740763) (lf 981868287690563608) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 9150485880549023481910) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 7748272096877392019464) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 137454523727976) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1026919682631049348) (lf 1135024762163740739) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548473) (lf 9372081016405773746266) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 9224416946743304585224) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 9224471024023693590598) (lf 7379382255801213173892)) (node (lf 1433767) (lf 8043681221830785957916) (lf 1433767) (lf 1433767)) (node (lf 8560262142083443753096) (lf 17248698450) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389533773) (lf 91268994875406) (lf 8389533773) (lf 8389533773))) (node (node (lf 97316511015049) (lf 3309941) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 9298059825442386935848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1157562555134066738) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 107762474844186) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164982626875817996) (lf 1134993975838007326) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094074909) (lf 9372062982216054931510) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955625000986) (lf 6051225685288554807304) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1144052860663513274) (lf 9002758790178584969242) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1035927981128999046) (lf 7895909104260166680592) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 42336097181701) (lf 1157516372826439688) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826977) (lf 90169349013516) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 9002812839971183280166) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 9224471006431507546150) (lf 2483101701)) (node (lf 101716168335497) (lf 8043483061248158040088) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026937276964839556) (lf 801729253753634828) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241445) (lf 6567779557548658819084) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479126669) (lf 3162451) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 1712335) (lf 945844442769276954) (lf 1712335) (lf 1712335)) (node (lf 139653413453998) (lf 7231862345302922264590) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14295474329) (lf 3309947) (lf 14295474329) (lf 14295474329)) (node (lf 3825655861) (lf 9150548925446248644652) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 1157559258746617938) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957162926262) (lf 127554489745446) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270365) (lf 981880382318559267) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 9372080998813587701818) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 7231871349203642138632) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 9002956948562189631514) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 9076843017243103920178) (lf 11208302727)) (node (lf 12483674284) (lf 7822131141761518780444) (lf 12483674284) (lf 12483674284)) (node (lf 1035945575865442438) (lf 738678859104550926) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642313) (lf 7305712370893166362636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863536651) (lf 3473761) (lf 43433863536651) (lf 43433863536651)) (node (lf 133602945163411) (lf 9297996769550045495326) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965257) (lf 1157552658589745188) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 7305712371992677990414) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028833030774792) (lf 756683904920084496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 9371765743541136310324) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 7305541231908302716936) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238745) (lf 137452107808836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 1135017065582231587) (lf 99517413531813) (lf 99517413531813)) (node (lf 516157) (lf 9372026966613175435342) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 9076680864566774104072) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 8560090981101837107236) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454791) (lf 3424565) (lf 9224416979728653418564) (lf 92918464454791)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 17248239642) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 8560235083095773691916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837191354310790) (lf 3260781) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622771) (lf 9297969753449839362088) (lf 12416622771) (lf 12416622771)) (node (lf 12470404365078758056002) (lf 1125991177113255974) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104933028021) (lf 9224263827654508593166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404369013426501148682) (lf 918820090991108124) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325083) (lf 7896134305132256542774) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 9224011622776840503304) (lf 14564384921) (lf 14564384921)) (node (lf 67627146502203) (lf 6125057707475405668378) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1324083581899038754) (lf 1144034160575987747) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1515697) (lf 9372081032898448162936) (lf 1515697) (lf 1515697)) (node (lf 9371950412022486253726) (lf 78074720927756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3514795) (lf 9076743930354720194596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767399556) (lf 3227973) (lf 9224416987425234813010) (lf 7379454317793767399556)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 1786060) (lf 16375513121) (lf 1786060) (lf 1786060)) (node (lf 1639378441600843852) (lf 115458251046926) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 7674638256168252850316) (lf 3228023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 8855364989270316662824) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 1044942876494856260) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440148023) (lf 134150754304026) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537361549) (lf 1080956277062393896) (lf 10537361549) (lf 10537361549)) (node (lf 8389107741) (lf 9150485882748046737466) (lf 8389107741) (lf 8389107741)) (node (lf 14832853147) (lf 7305604282303086018568) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 7305712378589747757082) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 8043492064049366286352) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926090784102505085681668) (lf 945844441561317384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810593) (lf 108861046964236) (lf 1810593) (lf 1810593)) (node (lf 3457297) (lf 7748515307749944885286) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 7748524314949199642662) (lf 286725)) (node (lf 57727112224777) (lf 7896026197850478526480) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 1125988426656464904) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 137448349712396) (lf 1712289) (lf 1712289))) (node (node (lf 24740152582149) (lf 3211591) (lf 24740152582149) (lf 24740152582149)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 14027432133) (lf 16510099574) (lf 14027432133) (lf 14027432133)) (node (lf 17114734799) (lf 6051225688587089690638) (lf 17114734799) (lf 17114734799))) (node (node (lf 1728659) (lf 3408249) (lf 1728659) (lf 1728659)) (node (lf 135802102669479) (lf 9371909852132142661672) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 945864784204152902) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537855774774) (lf 107763145932836) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870927) (lf 918828887084392492) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058221) (lf 8043735281518988918842) (lf 12685058221) (lf 12685058221)) (node (lf 16846119123) (lf 9224065665972369047560) (lf 16846119123) (lf 16846119123)) (node (lf 8389566557) (lf 7305793443383040573466) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 101716168319113) (lf 9371864807339775852568) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762757849154) (lf 1157533965281181708) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1908967) (lf 9002749775282748817420) (lf 1908967) (lf 1908967))) (node (node (lf 918820095555379332) (lf 3342675) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 1157559254988521498) (lf 13893165199) (lf 13893165199)) (node (lf 16174948529) (lf 9076536752677232869390) (lf 16174948529) (lf 16174948529))) (node (node (lf 14295670941) (lf 3506557) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 7896026214343152943150) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907527) (lf 1126027460996972648) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440393785) (lf 108863597101106) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319065) (lf 1135006070465789987) (lf 1319065) (lf 1319065)) (node (lf 8523341855) (lf 9150548940839411433544) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 9224119709167897591816) (lf 14832853149) (lf 14832853149)) (node (lf 17114783967) (lf 9224470999834437779482) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 891803995215036551) (lf 3408175) (lf 7748524331441874059332) (lf 891803995215036551)) (node (lf 1417261) (lf 9297870667660967264284) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 1157532865903755278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598065704) (lf 9224173754562449391628) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96216999387271) (lf 3195235) (lf 96216999387271) (lf 96216999387271)) (node (lf 1089973376620322962) (lf 9371864810638310735902) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16174948559) (lf 1157562554194542628) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 9224173755661961019406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 918813493921341456) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 9372080995515052818484) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401673) (lf 9224002615577585745928) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 137452242026566) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413499013) (lf 1135019264605519939) (lf 99517413499013) (lf 99517413499013)) (node (lf 466993) (lf 9150666042126304673878) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 9224263824355973709832) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 8560172045895129923620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110510650499205) (lf 3391803) (lf 9002956972751445442630) (lf 110510650499205)) (node (lf 1360121175480778766) (lf 7822257242551085383708) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 119310502109321) (lf 11946696754) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 9076842996352382992396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898505) (lf 3457393) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154611) (lf 9371765736944066543656) (lf 16443154611) (lf 16443154611)) (node (lf 133605361377491) (lf 1157540564901183538) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 9224416950041839468558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 837756402579759250) (lf 783713199668355102) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 9298122883533751631926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 107761266884616) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 8560027925209495666714) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 127005338443943) (lf 1144046255204073539) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105505) (lf 725157614459142152) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 7305550241306580729868) (lf 729169) (lf 729169)) (node (lf 3293449) (lf 9076897052742051069988) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1161964990027087876) (lf 3244315) (lf 8560235097389424853030) (lf 1161964990027087876)) (node (lf 89464347826477860678565896) (lf 9150485859658302554128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125908377247941) (lf 17248124940) (lf 125908377247941) (lf 125908377247941)) (node (lf 194620672196642) (lf 7231817308207136849932) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 24740957888517) (lf 3375433) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288670225) (lf 7895963155152276619294) (lf 3288670225) (lf 3288670225)) (node (lf 14832738445) (lf 738678859909857306) (lf 14832738445) (lf 14832738445)) (node (lf 17114652847) (lf 7305604285601620901902) (lf 17114652847) (lf 17114652847))) (node (node (lf 10537345171) (lf 3506553) (lf 10537345171) (lf 10537345171)) (node (lf 855785096552530086) (lf 9372062974519473537064) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916741) (lf 1157559257941311558) (lf 14295916741) (lf 14295916741)) (node (lf 136905775308983) (lf 134151425392676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 855771900802187406) (lf 1080958476085461027) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16980091053) (lf 9150566947541339553850) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 9224254827052323602458) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1155205) (lf 3326245) (lf 9002902918560800620594) (lf 1155205)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023109831) (lf 1157552656979132428) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023655) (lf 7231871351402665394188) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 1378131176279400482) (lf 7527109338470707314718) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 122609439662223) (lf 1157562553523453978) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 7305658328797149446158) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519273106) (lf 3408255) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416639157) (lf 9371783754641110941742) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 5239505895649074839560) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 135251876560946) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 417827) (lf 1135007169977540662) (lf 417827) (lf 417827)) (node (lf 17114325179) (lf 9372081006510169096264) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 8560090965708674318344) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 7748380198661611896868) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 9224263857341322543172) (lf 40133852274697)) (node (lf 11879686285) (lf 8043555121041219354652) (lf 11879686285) (lf 11879686285)) (node (lf 99135754527527676485877768) (lf 1044923633766301710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 9076680866765797359628) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 8855419026968287068190) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 891803996489564198) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 9002893891570336563214) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029725442059) (lf 1116971880478695440) (lf 50029725442059) (lf 50029725442059)) (node (lf 11584834534455804051482) (lf 9150422830154240180278) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 6567680476157833232392) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 137453047332946) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1026919682631073957) (lf 1080977167783411747) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564849) (lf 9372081014206750490710) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 9224317867551502254088) (lf 14967070879) (lf 14967070879)) (node (lf 3293443) (lf 7748524313849688014884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 9076843028238220197958) (lf 110512261177481)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 8560226109437932765320) (lf 13288874054) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389484621) (lf 9224479999337111142412) (lf 8389484621) (lf 8389484621))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9150422822457658785832) (lf 12685058213) (lf 12685058213)) (node (lf 1089988771796639890) (lf 1157559256599134258) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618382004) (lf 90170288537626) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981886983952621714) (lf 981871586225446942) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124061) (lf 9150666024534118629430) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 134149546344456) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578660539) (lf 7305658335394219212826) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 819750800968704134) (lf 9297843639466133225488) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 680003) (lf 725164211529007112) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 9076437672385918910476) (lf 1827033) (lf 1827033)) (node (lf 3293453) (lf 7305712385186817523750) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9798992004) (lf 3375389) (lf 9076843010646034153510) (lf 9798992004)) (node (lf 128104447402149) (lf 9372080975723843518480) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284611965060) (lf 747686058225090572) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16242229476) (lf 9002704739286475030540) (lf 16242229476) (lf 16242229476))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 1504253957957607438) (lf 882794047985975322) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139654084739246) (lf 9224065669270903930894) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14295474323) (lf 3219847) (lf 14295474323) (lf 14295474323)) (node (lf 1107989974287311014) (lf 8043618180232095678508) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443449557) (lf 1044950573076250706) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968363702) (lf 107763280150566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 999903581619609742) (lf 1135001672419401772) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228341807) (lf 9372026955618059157562) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 9076536749378697986056) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9076689881661633511450) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3309863) (lf 9076743938051301589042) (lf 1613957)) (node (lf 8560118009301034123400) (lf 6862900449926877265948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 963883583378350214) (lf 10805690382) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577781927) (lf 9002758782482003574796) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213615283) (lf 8043618172535514284062) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 891802896977936420) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 9076545759876487626766) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9372026949020989390894) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 6124949611188743929864) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 127556503011396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773096719422698307588) (lf 1080973869248479299) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819226783) (lf 9372062994310682837068) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 9224119724561060380708) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205152083120300036) (lf 3309875) (lf 9224317900536851087428) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 8043564128240474112028) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 1157560353694859278) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 9002902897670079692812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394321764486) (lf 3342697) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11363716797751741530148) (lf 9372026940224896368670) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8855378520966094717072) (lf 1157552658723962918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 134706483601589) (lf 8560181040999756775438) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50031738707979) (lf 1134990677302861848) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107355) (lf 9371846809433940754486) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 8559928836122088685576) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630683) (lf 135256305746036) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1368103) (lf 1080983764853276707) (lf 1368103) (lf 1368103)) (node (lf 1548465) (lf 9298276037806919712880) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 9076897037348888281096) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 9224263839749136498724) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 9224480031222948347974) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 8043699236229295472668) (lf 12819226767) (lf 12819226767)) (node (lf 14698537165) (lf 15570108449) (lf 14698537165) (lf 14698537165)) (node (lf 8389533741) (lf 97866064740366) (lf 8389533741) (lf 8389533741))) (node (node (lf 114908697043081) (lf 3342709) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1157533969039278148) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 108861986488346) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958042) (lf 900812289283219496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107765) (lf 9372080996614564446262) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 6125012661583527231496) (lf 14832853203) (lf 14832853203)) (node (lf 1144052860663316666) (lf 9076545766473557393434) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1035927981531652230) (lf 8043483056850111528976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734143692805) (lf 1157532865501102088) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810649) (lf 91268860657676) (lf 1810649) (lf 1810649)) (node (lf 3375377) (lf 9076599816266155704358) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 9224480013630762303526) (lf 4630585349)) (node (lf 128105521160359) (lf 6862900447727854010392) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 1157522970164740108) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 7231862344203410636812) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3195219) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 1157540563290570778) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 7305649321597894688782) (lf 1974385) (lf 1974385))) (node (node (lf 12147957893) (lf 3342715) (lf 12147957893) (lf 12147957893)) (node (lf 3825655833) (lf 9371927868729675431980) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 1157560358258262098) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372058511608756486326) (lf 134151559610406) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270361) (lf 1135002771930857507) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 9371864833728054919240) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 7305658325498614562824) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893577273406) (lf 9076743924857162055706) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13355786375) (lf 3506473) (lf 9224416969833048768562) (lf 13355786375)) (node (lf 12483674284) (lf 7895918118056491204636) (lf 12483674284) (lf 12483674284)) (node (lf 1646665) (lf 747686058359308302) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 7748434228663000907788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 837769598330101906) (lf 9371783745845017919518) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436416017) (lf 1098968479837356068) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 7748434229762512535566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416393353) (lf 774698303698001936) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 7748263089678137262088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238713) (lf 115462009143366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 95119098552453) (lf 981896874993221667) (lf 95119098552453) (lf 95119098552453)) (node (lf 516153) (lf 9372081009808703979598) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 9224254817156718952456) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 9002812838871671652388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499207) (lf 3506485) (lf 9076897070334237114436) (lf 110510650499207)) (node (lf 11142112670088899641358) (lf 8043600157037493141532) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119310502125705) (lf 11007172644) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 9002956940865608237068) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 7379517376979811090472) (lf 134702591025331) (lf 134702591025331)) (node (lf 1522263958689046594) (lf 1157562554328760358) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905641205941) (lf 8560235084195285319694) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102814874558611) (lf 981870486713819164) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845889723) (lf 9150512902146787754038) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 84671522357256) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445885018) (lf 6567779565245240213530) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1324087979945549858) (lf 1117024657037197379) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1515681) (lf 88520216551438) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 6051171644292049518604) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 9224317882944665042980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3260741) (lf 9076897078030818508882) (lf 1006739467)) (node (lf 11745419407) (lf 8043744272225569259548) (lf 11745419407) (lf 11745419407)) (node (lf 1786062) (lf 16375881844) (lf 1786062) (lf 1786062)) (node (lf 1639378441600843820) (lf 127552879132686) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579666835947558) (lf 9150512894450206359592) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12544308438262711230532) (lf 1157552660737228868) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975031351) (lf 135250265948186) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861595) (lf 1116985074618228776) (lf 12684861595) (lf 12684861595)) (node (lf 12685107381) (lf 9371846811632964010042) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 7748326140072920563720) (lf 14967070931) (lf 14967070931)) (node (lf 8389615733) (lf 7748434236359582302234) (lf 8389615733) (lf 8389615733))) (node (node (lf 22542605918217) (lf 7895963147455695224848) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 1157540562082611208) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1777873) (lf 115458116829196) (lf 1777873) (lf 1777873)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 8560181054193896308774) (lf 548869)) (node (lf 89462576903014139050622984) (lf 9150404794865009737744) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 112713432342661) (lf 725157614727577612) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 6051225687487578062860) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 9372026939125384740892) (lf 3288703017) (lf 3288703017)) (node (lf 14027432077) (lf 17248993398) (lf 14027432077) (lf 14027432077)) (node (lf 17114734767) (lf 6125012664882062114830) (lf 17114734767) (lf 17114734767))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9298239969427482083368) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206611) (lf 1157540566243360838) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672243) (lf 108862657576996) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882915343) (lf 927836086473162787) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058205) (lf 8043744288718243676218) (lf 12685058205) (lf 12685058205)) (node (lf 14698569883) (lf 6125057697579801018376) (lf 14698569883) (lf 14698569883)) (node (lf 8389566525) (lf 8560172040397571784730) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1122437) (lf 3227941) (lf 9224254840246463135794) (lf 1122437)) (node (lf 128105521160357) (lf 9372026936926361485336) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211393167559) (lf 945844441829752844) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 9076536751577721241612) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9150404802561591132190) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 1107974029354909722) (lf 1827023) (lf 1827023)) (node (lf 1153054011328954544) (lf 9224110705267177717774) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14295670917) (lf 3539325) (lf 14295670917) (lf 14295670917)) (node (lf 3825541145) (lf 9150404811357684154414) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822162) (lf 1157562558757945448) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950943288) (lf 115460666966066) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 963870381587218467) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 9298239987019668127816) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7231925392399170682888) (lf 14832804045) (lf 14832804045)) (node (lf 17114783935) (lf 6567788577942053109796) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1122313) (lf 3440943) (lf 8560181070686570725444) (lf 1122313)) (node (lf 3020201997) (lf 9371657643955939688476) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 891801246435426318) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 7305793435686459179020) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 8043708244528061857822) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1157522971909570598) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 7305793436785970806798) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 954842291477438480) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 7379535399074901999670) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901719) (lf 78074452492296) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 127557442535506) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 1144026463994478627) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788214909369626001440) (lf 9372026971011221946454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 8560235080896750436360) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 9002893903664964468772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 9076743949046417866822) (lf 110512261111941)) (node (lf 11879702695) (lf 7896044218846057807900) (lf 11879702695) (lf 11879702695)) (node (lf 128106595131529) (lf 17248436274) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007723) (lf 9224416948942327840780) (lf 1007723) (lf 1007723))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416622757) (lf 7379535391378320605224) (lf 12416622757) (lf 12416622757)) (node (lf 120410953375891) (lf 1044932980890206258) (lf 120410953375891) (lf 120410953375891)) (node (lf 134705544077493) (lf 9076897040647423164430) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981871590655615122) (lf 837756396606275614) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 9371909859828724056118) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 108860778528776) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 9224110711864247484442) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127004935774343) (lf 1135043453861691459) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445588753034933305504) (lf 1157503178686709768) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 7748272099076415275020) (lf 1056857) (lf 1056857)) (node (lf 3178765) (lf 9224471005331995918372) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 9002956955159259398182) (lf 1106053)) (node (lf 97318121824421) (lf 9371864802941729341456) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 725164211797442572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 7305604284502109274124) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3457353) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 8043537107742221467678) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989720716) (lf 747686059164614682) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15503843503) (lf 7748326143371455447054) (lf 15503843503) (lf 15503843503))) (node (node (lf 12147957907) (lf 3539321) (lf 12147957907) (lf 12147957907)) (node (lf 9076653869361651925158) (lf 9372080988917983051816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 1157560357452955718) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421687) (lf 135250937036836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999887088878043278) (lf 1080958476085649452) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 7748371176069194350600) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 7748524308352129875994) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 9224263847445717893170) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 6420178592157042720796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211393151111) (lf 1098966829160628236) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892551) (lf 7305658327697637818380) (lf 1892551) (lf 1892551))) (node (node (lf 25839664226315) (lf 3539287) (lf 25839664226315) (lf 25839664226315)) (node (lf 1378133375302656034) (lf 7600896314765679738910) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 1157516374705487908) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 7748380186566983991310) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250788484) (lf 3441023) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 76974940848136) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 137450899849266) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 981886979388424227) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9002812823478508863496) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 8560036937906308562980) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 8560235113882099269700) (lf 40134926016521)) (node (lf 12684992677) (lf 9371720694350722990108) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485861384) (lf 1157552657113350158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 9224254819355742208012) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113811198697607) (lf 3178857) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363464596172608782372) (lf 9150566932148176764958) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 1157533967026012198) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 9076680867865308987406) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738724379) (lf 1134986279256350736) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091634) (lf 9297996782744185028662) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901705) (lf 7231763262812585050120) (lf 8120901705) (lf 8120901705)) (node (lf 68727732002907) (lf 134155988795496) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1026915284316102788) (lf 1135020364117164067) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564833) (lf 9298239996915272777818) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 9003056017858387312648) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 8560181053094384680996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 9224416980828165046342) (lf 110512261243017)) (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 17248600134) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389484589) (lf 84671925010446) (lf 8389484589) (lf 8389484589))) (node (node (lf 82209907429036952849055752) (lf 3228021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 7600959370658021179432) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970819895442) (lf 1157560356110778418) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9150688575524852891828) (lf 91269800181786) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1286173) (lf 981871586225709086) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9372026953419035902006) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 135249057988616) (lf 67626341195803) (lf 67626341195803)) (node (lf 138005018534075) (lf 7748380193164053757978) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1035927981531660455) (lf 5829873768000938803216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1613893) (lf 738678858701897736) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 9224011624975863758860) (lf 1827025) (lf 1827025)) (node (lf 3162383) (lf 7748434242956652068902) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1089541) (lf 3391773) (lf 9224416963235979001894) (lf 1089541)) (node (lf 97318121824393) (lf 5829873772398985314328) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026932878649892996) (lf 747674512614801420) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 9224065668171392303116) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702673) (lf 9371720695450234617886) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720590862) (lf 891801247240732698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131956832059566) (lf 6125057700878335901710) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14295670931) (lf 3244411) (lf 14295670931) (lf 14295670931)) (node (lf 1107989974220161190) (lf 9371783753541599313964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007206597) (lf 1157552661676752978) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968232630) (lf 108862791794726) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1318945) (lf 1144008871808172067) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9298276008120105762874) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9224110701968642834440) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893577470046) (lf 9224263834251578359834) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 9224317890641246437426) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 7379409283991684235292) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035941177416278150) (lf 17248141326) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503777959) (lf 9076545758776975998988) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 133602810945683) (lf 8855274911780210950174) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583965261) (lf 1157533966891794468) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 9224119712466432475150) (lf 16846315731) (lf 16846315731))) (node (node (lf 1261056277933719577) (lf 684626310546522128) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416622745) (lf 9372062977818008420398) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 6567671468958578475016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 134153572876356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773132748219717271556) (lf 1117002666804314147) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 9372081008709192351820) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 7748515291257270468616) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 7231925407792333471780) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083657170948) (lf 3326259) (lf 9003056050843736145988) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 6862999529118679597084) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1125988427059118094) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 9076689873965052117004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837190414786694) (lf 3178861) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11363716799950966136868) (lf 9372080983420424912926) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1157559255793827878) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 9002902898769591320590) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10404369013426501156891) (lf 711654507528044572) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16845873339) (lf 7896125297933001785398) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 9002650693891923230728) (lf 14564384969) (lf 14564384969)) (node (lf 69827243630651) (lf 137455329034356) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 30239724216359) (lf 1117012562409111587) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548449) (lf 9372063014101892137072) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 9224470989938833129480) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 8560235096289913225252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379454317793297612932) (lf 3178821) (lf 9003056058540317540434) (lf 7379454317793297612932)) (node (lf 1564847) (lf 9371864809538799108124) (lf 1564847) (lf 1564847)) (node (lf 14631420108) (lf 15570575464) (lf 14631420108) (lf 14631420108)) (node (lf 7583932461) (lf 107761669537806) (lf 7583932461) (lf 7583932461))) (node (node (lf 6493974569610265067656) (lf 3162487) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 9371864816135868874792) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995625029) (lf 945863684692525124) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511255) (lf 115459056353306) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 918826688060915747) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 8043681238323460374586) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 6567734519353361776648) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135045111048782010) (lf 9224119719063502241818) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 891801246032773128) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 97865930522636) (lf 1810641) (lf 1810641)) (node (lf 3408145) (lf 9224173768856100552742) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483134469) (lf 3359007) (lf 7305793456577180106802) (lf 2483134469)) (node (lf 128104447402121) (lf 8043492068447412797464) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664488512367419458) (lf 882794047046451212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16443547813) (lf 7305649320498383061004) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3227987) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 1044923634571608090) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 7748371179367729233934) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295670937) (lf 3391869) (lf 14295670937) (lf 14295670937)) (node (lf 8120639543) (lf 9372026947921477763116) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1126015366369067090) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 135251071254566) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 1135002771931029550) (lf 270353) (lf 270353)) (node (lf 8523341879) (lf 8855365006862502707272) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 7748380183268449107976) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893308837950) (lf 9224317877447106904090) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 11208351879) (lf 3522857) (lf 9076897060438632464434) (lf 11208351879)) (node (lf 1425580) (lf 8043492070646436053020) (lf 1425580) (lf 1425580)) (node (lf 44535120453701) (lf 1157516373229092878) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 8560090967907697573900) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593105863934074890) (lf 3514795) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1089973376620331187) (lf 8043681222930297585694) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965201) (lf 1157559255659610148) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 8560090969007209201678) (lf 2007157) (lf 2007157))) (node (node (lf 14563877001) (lf 783705503086960656) (lf 14563877001) (lf 14563877001)) (node (lf 16711622809) (lf 9298059832039456702516) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101254) (lf 8559919828922833928200) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812360920) (lf 127556637229126) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125905692598437) (lf 1080976068271767587) (lf 125905692598437) (lf 125905692598437)) (node (lf 516145) (lf 9298122900026426048596) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 7748524298456525225992) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 9076599815166644076580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 9224471022924181962820) (lf 92919001325703)) (node (lf 1360121175547961382) (lf 9371765730346996776988) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 128106595147913) (lf 17248321572) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 9076743917160580661260) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 7896026211044618059816) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157712302146) (lf 1157532868319674418) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641074869) (lf 9002956941965119864846) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 1080949679992365084) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824091) (lf 9371900852629469298742) (lf 12550824091) (lf 12550824091)) (node (lf 16711885013) (lf 90169080578056) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445884986) (lf 7231862351899992031258) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1324087980348203042) (lf 1135039055815114787) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105529) (lf 141303619682337) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 6124958620587021942796) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 9003056033251550101540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 3293509) (lf 9224471030620763357266) (lf 1812045835)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 16375619700) (lf 1679437) (lf 1679437)) (node (lf 1639371844128178220) (lf 134149948997646) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544570728498) (lf 9298086847040151207976) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311307530437) (lf 1157559257807093828) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537923154006) (lf 137449289236506) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 12684861581) (lf 1134999473396146216) (lf 12684861581) (lf 12684861581)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 16846151899) (lf 8559982879317617229832) (lf 16846151899) (lf 16846151899)) (node (lf 68727732084797) (lf 8560090975604278968346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953868501719538221060) (lf 1157552656710696968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2105561) (lf 127552744914956) (lf 2105561) (lf 2105561)) (node (lf 3522833) (lf 9002893904764476096550) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286731) (lf 3490073) (lf 9002902911963730853926) (lf 286731)) (node (lf 89464347826477860678582308) (lf 9371765723749927010320) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377215173) (lf 9395511308) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 6125012663782550487052) (lf 876611) (lf 876611))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 14832738501) (lf 16778535034) (lf 14832738501) (lf 14832738501)) (node (lf 16174932143) (lf 6567734522651896659982) (lf 16174932143) (lf 16174932143))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 9372026945722454507560) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804051) (lf 1157552660871446598) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 115459727441956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 954857684640038947) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091061) (lf 9150548933142830039098) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 6567779555349635563528) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 9002893898167406329882) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 7748524321546269409330) (lf 11074084997)) (node (lf 128104447385737) (lf 9372080980121890029592) (lf 128104447385737) (lf 128104447385737)) (node (lf 113812943986823) (lf 1157540562351046668) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 9224110704167666089996) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453732493) (lf 3539285) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439284441139) (lf 9371765731446508404766) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972559) (lf 1157560354500165658) (lf 14966972559) (lf 14966972559)) (node (lf 16577896691) (lf 6567788565847425204238) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733705035399300) (lf 3359103) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639529) (lf 8043618181331607306286) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822150) (lf 1157560360539963508) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950812216) (lf 127555295051826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 981884780365135907) (lf 303139) (lf 303139)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 7305712368694143107080) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 9002902928456405270596) (lf 13745036271621)) (node (lf 11068316686594672459788) (lf 6862945485923151052828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729259986953) (lf 1157533965415399438) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 8560172032700990390284) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198713999) (lf 3260771) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638579237) (lf 8043735266125826129950) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 882796797234806822) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 7748515294555805351950) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50029859676187) (lf 981863889644052496) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 7896044233139708969014) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 6051171642093026263048) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979499) (lf 134154512400466) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125905692565637) (lf 1144026463994478659) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564861) (lf 9298276023513268551766) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9002956938666584981512) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 9076680879959936892964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 9224317901636362715206) (lf 92919001391241)) (node (lf 11879702671) (lf 8043618171436002656284) (lf 11879702671) (lf 11879702671)) (node (lf 8560262142083443769540) (lf 13154656324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389533803) (lf 9076897039547911536652) (lf 8389533803) (lf 8389533803))) (node (node (lf 82208726765350394861289480) (lf 3506545) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 8043618178033072422952) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954121427) (lf 1157552659529269298) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618513108) (lf 9224470993237368012814) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 981886983952629915) (lf 918821190502735902) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 9150566945342316298294) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 115457848393736) (lf 1794139) (lf 1794139)) (node (lf 140204578857179) (lf 6567788572444494970906) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 100617059360903) (lf 1144052852273938499) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 10805641224) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 8559928838321111941132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244301) (lf 9224480012531250675748) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 9224317884044176670758) (lf 1204357)) (node (lf 101716168335525) (lf 9372026932528314974224) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840311429) (lf 1157515273583230988) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 7748326142271943819276) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3490121) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703057) (lf 9150341752166807830558) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1157516374034399258) (lf 1695823) (lf 1695823)) (node (lf 17114456239) (lf 8559982882616152113166) (lf 17114456239) (lf 17114456239))) (node (node (lf 14295441555) (lf 3162491) (lf 14295441555) (lf 14295441555)) (node (lf 1107989974287311026) (lf 7896026213243641315372) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704738771141) (lf 1126008769299300422) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310192311) (lf 137449960325156) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609754) (lf 1116987273641484332) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 8560027915313891016712) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 8560181047596826542106) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 8560235103986494619698) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 6641539521041959993372) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 1157559254048997388) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892519) (lf 7748380185467472363532) (lf 1892519) (lf 1892519))) (node (node (lf 43431850270731) (lf 3359067) (lf 43431850270731) (lf 43431850270731)) (node (lf 1378133375436873762) (lf 7822257243650597011486) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 1157522971775352868) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 8560036925811680657422) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087519223940) (lf 3473791) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 5682227753418909384712) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 108864805060676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29139809902597) (lf 1135009369000796218) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819292319) (lf 9371909871923351961676) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9076599799773481287688) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 9002758795676143108132) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 9002956971651933814852) (lf 40134926082057)) (node (lf 11611185293) (lf 6715398554930970476572) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 1098966829294845966) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 7748524300655548481548) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 3211625) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593337380) (lf 9298140884738121613342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 945847192018108454) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 9224254820455253835790) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859659787) (lf 1134986279256612880) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107379) (lf 8855337975369133785142) (lf 12685107379) (lf 12685107379)) (node (lf 5973286937) (lf 7305550239107557474312) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002875) (lf 135255500439656) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1026919682362613892) (lf 981902372551442467) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105535) (lf 9372026973210245202010) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 9076842994153359736840) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 9002902910864219226148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 6198790635083801870468) (lf 3506497) (lf 9076897071433748742214) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 14094180434) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181279277) (lf 90169483231246) (lf 7181279277) (lf 7181279277))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 7896107275837910876200) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954113170) (lf 1125997771565187105) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9298262528114529304756) (lf 97866870046746) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 33537051025421) (lf 1116979577060089886) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074925) (lf 9298276005921082507318) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 137448081276936) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663513306) (lf 8560036932408750424090) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1035923583082487942) (lf 6862891436130552741904) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734412161093) (lf 747686057956655112) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 84671790792716) (lf 2105567) (lf 2105567)) (node (lf 3211535) (lf 8560090982201348735014) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 872488965) (lf 3440925) (lf 9076897053841562697766) (lf 872488965)) (node (lf 128104984289447) (lf 6862891440528599253016) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276696404100) (lf 1157516373094875148) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3490127) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 6862972508620426952734) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 1157533966220705818) (lf 14027448519) (lf 14027448519)) (node (lf 139654084542638) (lf 6567779558648170446862) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 12147990681) (lf 3277179) (lf 12147990681) (lf 12147990681)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 1098993768604794962) (lf 14832804037) (lf 14832804037)) (node (lf 9150697582724241866934) (lf 115459861659686) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270367) (lf 918829986595848227) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 9372062984415078187066) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 6567788562548890320904) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002893577470014) (lf 8560235090792355086362) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9003056040948131495986) (lf 9597689991)) (node (lf 12550791341) (lf 7600770212876601507868) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575462789254) (lf 725164211931660302) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 9224119711366920847372) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 3440993) (lf 25840603750411) (lf 25840603750411)) (node (lf 133603213631667) (lf 9150422816960100646942) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 945846092506480676) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 7231925395697705566222) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028833030774792) (lf 711647908310794256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9372080992216517935150) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 7231754255613330292744) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775325369) (lf 135253084520516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10773132750418740527108) (lf 1117002666804314179) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 9150666037728258162766) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 8560172030501967134728) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 7748434241857140441124) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432583) (lf 3391797) (lf 9076843027138708570180) (lf 84122371432583)) (node (lf 846773498580074636) (lf 8043591149838238384156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035271) (lf 10805788698) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 9224263826554996965388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354318991) (lf 3244397) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716973740197) (lf 9150395800859894513704) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 1157560355305472038) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 9076689875064563744782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426366930954) (lf 837755297094647836) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325107) (lf 9371864823832450269238) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 9076437670186895654920) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 137455463252086) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10846928735012546469922) (lf 1135026961187029027) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105533) (lf 9372081028500401651824) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 9224479997138087886856) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 9002956954059747770404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793767399558) (lf 3195205) (lf 9076843034835289964626) (lf 7379454317793767399558)) (node (lf 1433743) (lf 8043708243428550230044) (lf 1433743) (lf 1433743)) (node (lf 1687756) (lf 17248878696) (lf 1687756) (lf 1687756)) (node (lf 8389238829) (lf 108861181181966) (lf 8389238829) (lf 8389238829))) (node (node (lf 7674566190327676371080) (lf 3211639) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 7896134297435675148328) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 1157540566109143108) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 127553684439066) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958028) (lf 981877083783626787) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107757) (lf 8855337977568157040698) (lf 8389107757) (lf 8389107757)) (node (lf 16846135515) (lf 7231817306008113594376) (lf 16846135515) (lf 16846135515)) (node (lf 1144052310303523002) (lf 7231925402294775332890) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 26940786663461) (lf 7600770206279531741200) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953868503918762827842) (lf 1157533965012746248) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105565) (lf 107761535320076) (lf 2105565) (lf 2105565)) (node (lf 3440913) (lf 7305793449980110340134) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630618117) (lf 3490079) (lf 7748515314347014651954) (lf 4630618117)) (node (lf 97318121808009) (lf 9371765728147973521432) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468216364308684866) (lf 1157532865769537548) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15369543845) (lf 7748371178268217606156) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 1157552657918656538) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 8560027918612425900046) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147990661) (lf 3416479) (lf 12147990661) (lf 12147990661)) (node (lf 3825639465) (lf 9372062976718496792620) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 1157559260223012968) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 137450094542886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319071) (lf 918833285130780707) (lf 1319071) (lf 1319071)) (node (lf 4228243487) (lf 9150512912042392404040) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9002758780282980319240) (lf 14832853197) (lf 14832853197)) (node (lf 17114816759) (lf 9224416956638909235226) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 9224471013028577312818) (lf 13355835527)) (node (lf 1523884) (lf 8855148809891132719132) (lf 1523884) (lf 1523884)) (node (lf 48933166964805) (lf 801729253887852558) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 9002812825677532119052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105864873598986) (lf 3539297) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1089971177462849682) (lf 9150485867354883948574) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027448525) (lf 1157560355171254308) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 9002812826777043746830) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14564139161) (lf 819734301515366416) (lf 14564139161) (lf 14564139161)) (node (lf 9150418326558640242840) (lf 9371864822732938641460) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108007568553951430) (lf 9002641686692668473352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812229816) (lf 134153707094086) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229469349) (lf 1117004865827602467) (lf 125906229469349) (lf 125906229469349)) (node (lf 1056831) (lf 9372026969911710318676) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 8560181037701221892104) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 9224173767756588924964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 9224480030123436720196) (lf 110511187370119)) (node (lf 1360113478899384334) (lf 7379535384781250838556) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 114912455598217) (lf 11141390374) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 9224317869750525509644) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854093) (lf 3285391) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170917) (lf 8855256902879259574312) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846519874) (lf 1157533967831318578) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104664461525) (lf 9076743918260092289038) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194820755) (lf 1134992876326117404) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845856947) (lf 8855401025763917086774) (lf 16845856947) (lf 16845856947)) (node (lf 14564368537) (lf 91268592222216) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 7305649328194964455450) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100617059377319) (lf 1135039055815114819) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 137449759055994) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 6567680478356856487948) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 9076843009546522525732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812062219) (lf 3342661) (lf 9076897090125446414440) (lf 1812062219)) (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 5167947789) (lf 17248977012) (lf 5167947789) (lf 5167947789)) (node (lf 1639378441197944876) (lf 135249460641806) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 1269907) (lf 3309943) (lf 1269907) (lf 1269907)) (node (lf 101717107957927) (lf 8855401018067335692328) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771155) (lf 1157560357318737988) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537923153974) (lf 91270471270436) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14832345229) (lf 900814488306475052) (lf 14832345229) (lf 14832345229)) (node (lf 12685107357) (lf 9371864826031473524794) (lf 12685107357) (lf 12685107357)) (node (lf 14967070875) (lf 9002704737087451774984) (lf 14967070875) (lf 14967070875)) (node (lf 8389615709) (lf 9002812833374113513498) (lf 8389615709) (lf 8389615709))) (node (node (lf 57727649128487) (lf 9297915697060171284496) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953868503918561476612) (lf 1157559253780561928) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1777825) (lf 134149814779916) (lf 1777825) (lf 1777825)) (node (lf 3375385) (lf 9076680881059448520742) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p43268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161a8f3c1fd160d428e30e86ad2145479626f91e38016227c46f87c6a3c318ac34851df8c5a10e23efc9110fbd477686f81dc8b0f1ed43d9876f0b0e137286cc83521b210828edc7b30ba618128ecc299037208aa8ebc7af0a8a16cc2f3431d8a8a1ebc18e83990df20f1439491a310d5470626391c0a3ab1ecc34951d3879e17bc0c851d18226004a0adc15b0025473e30b8418a39b0dfc1c4823ea397179c3cc9197116546fe0d085a3237d472642b82d4a3570eb40ef91ab2349471e30f81cea38b18640e751c3846e02828e0c40108d146fe2e38604a36b13042e391b50c0a11cc2ad84188d4b1ee426686a4a37b07841154c1f983a307c1f251bb8bde17c41f251b98d5e0c3a8dbc7b90d4946d62ce859f083146ce43483c4a33346641e251b1884e004a8d7c0ff024d1c5638a86110e3146b618591ab86261acc16051a98d5e1c428d3c7db117d46960ef830aa3471f5448251a1923e20fa8cfc1a10b5a027c0c0519d923e229245dc7d91176179a493c5e711661f744939144a337109c021519990ce465e4948926a32b08cc020846ea3270f1442b891f10d146462b08740a2d301048b4480b91f6202a8c7c04108d1463630b8416a317152427d518984da09028c3c51905e146160dc8256a307195c3a15181874a0902661ccc119860f928bfc1a322b217f41f2517d82ee0b5440b8859920e21628bdc6af0c2545e63548612a2ef06e41c182f0a2eb18a4309517387060a641f2418b833e062a8b8c5ab0f2145be0208012a2db0b9410781cea2d7049c8b190caa2d318d40f9516785be0b028b2c62f0c25458e2af9158a2c30b7c093515f8c5e07b28aec6b70c25456e0d18563028145660d18140a2af067c1d4818aa2ab010c00951538c56184a3f8c8fb0fe1454623e80a2a29f0b7c15f514d8f3e18ac38d514b8206004a430c92910c14526250847aa28f0d7c120479d8f5616fc3ce51458f561e728a1c7ad0b360f140bb88692283247c40a513f8f621a741e288e311ca21b289ec7ad0f6219ea89dc50b09d944e644e913791f6245289ac453086144ce12780a0a2631874309512f925222a2896c929112944ae45086cd0f9a23c246ac91111a944a617781d0a24f437c0ec51259186182a891c7b90f6a1ecc59b8b330ce22cb2890c5f70bde0424082858aa19f15bc8854ae98c020f8c1f0809b01f11d1e3da87b30e8e1d3c3aa875917a12b963dc87b715d62b9431c8ae88e9b1ac486747478f6a1ecc3a38b8f0e9a2e623a3c7530e8e2e3226ec7b50f6643e426e511f98a6107a88ec8b1110d1f0e3e1800aa23700dc0695119a16e20b2886c7b90f6e443288ac1010025444600587cb8f9a1f2a3e8c7d11069442641a842321b31f4444444dd83a6137435790d78c56433a861c3eb221113763dc87b50f661374306860f0d261dc412c834121ae430c63247ef92261fba86bc4dd19da1ed43d9860f0ee20d043dc860d0d26096486b44dd8f721ed43d98c6509ba1a4434b861104b21dc41a090d7a1b2433265fc1f5040207f46008cbf004e0732866c1a9219a077226ecc6503a60f3c1ee830d0f721ed43d9848f09ba1dcc3b783410c221ad4349825921ae430c2508d0ca18706a417c90c32179435e64282f9217a435c8884d1b87d206a43dc87b70cb2196c21d81f5083e0764629c887116220ca26ec48f18ca074c1e783dd061a06a43dc87b70ace160c25484a108e631b41f491151a36329c629807f09ba1f04441841f087633fc69091178c46196267fc43b0882111c67f8c010052105226ec7b70f6a1efc44d800b09ba0054278841919fe13dc69386a90dcd44561f481a90f721edc3da87b305f244443e0884d055e0d043b886110d2609640ee88330f9a221c211841f0a4210ec32c8d15088233dc889c033082944461f481a90f721edc417888303b6108c20f81f50a4210ec5b586631a29443e014801296d71ee43db863d0c7e2daa885c3eb2215443631e863f1785442e29091098846137c883c8831226226a882c07d22070ffc880c8750f7a1eee3dd800aa1ff093c0e850fd804206da85ec1a9217943ee3e490ba90571f4441550f98d6e43de1af8770a1eb00bc2448418a1e70fac26e50f1a13e226284bc00b212e06da877c2f921db148486e50eb87d61b0435f82ad21b61372874c8b111414396872860aa1cf182c26e90e5918e438e46f889ea1c300c40e850df8c1620bc48988c2a1bb0fac26f82af21b722844588852a1b30be464250d79226213286ac1fd03b5434e0d482f92157182c85582aea1a300bc00950cf8f6e1ecc1ee83cf06161c4a866c82f0f82213415750cb806204ba864c60d0f721edc30085fd0c4e11a433150c780ba0502862c0310025430e0ee90c1a116213285fc2ab109a1f0441781daa17b0be415750bb918e182a85cc84b216f244441050b5a16642ac30550b385960ab23f2c9110fc942c63db87b50a1a1b9a857c60b215b0ab4855c8c72153237c42850a780b603ea852c0ef006e035259ac6fb1669428e3db87b505c21ba2850c03f0025427e4888874a13b0424161509b85c61ba284cc00b212f208448887baa12b00dc00950939186424648988828f8b1f14847c8c50c15423629b8710a117244c41750898f721ecc1388692a10f06a40ee42a983560aa2842c1ab055513661f584d8a1070f841ee81df0459) (q (ReplayFast.packedGroup 6 0xbe444847c191861f04441882f11821ef443a87b70f662ecc3da8bb50d822f746178373167218644e289c70f722ec430083e307c2196c32c81f5044e084c21d80fd17fe3354506801703b2076c14783fb063a33f421084531a152ce63db87b317661ed45da87b9176219cc58b8b390c3a071468f86c1167d2ce63d987b917621ed45da8667138a271c3db8bb31672347c360877b0d7e34945ab86b50d6e1abc68a8ce71a4243ec428c851113e0aac5aec6f909b52d5e3da87b30ee20d041af860b215a339a59cc7b50f6e2ce48f84b539182182a59cc6bd0f661ed45da8c2b035a271c3db8bb30d521aac69282ef0f022cfc378851909e20c8c68a87a919f6007c1ff82d510ea215c3de87d31132240c26d85450e552c7e07f80129623205448f880091c71f5c4714ae3807a03ea553c7b90f6e347c65e82270cc1198e3dc87b70f6a1ecc5ec8bd5163e19c404d8bb28cc3198c306866094bb2fdc5f9844117f91bc6378860f0dd5287e1f083dd045a08cc503c027212922463d987b916da1ed45b98b110f661ee45b687b516e6224490348e1a4122382448c7b30f6e2dc452e8a1f0652066c3fa8b530a9a1ee45b68aa71122026c503828f24224812448caa70f661edc5b887b516e62d5c3608b3914ba287c19487b916da1fd45a986390a9a12e430085f707c20f5c246825707da06b40dc844d15c62244146820b0fb620f25abc7b30f6e2dc452e8a1f06521ee45b687f516a618e42a684b90f6a2dcc3d486010bee1cac338890916ae1f5c4468aa7089a48641f6848c954f1ecc52e8a1f0fea2d4c022804b23fa281a52ecb5d0f661ee45b687b716e21fd45a986390a9a1ed45b987a907c20f5c90f920d023a046459c8a5d06e60c8c3958aa71206095c3e981ad239148365ae87b30f6e2dc43da920d16e5487e3d987b916da1ed45888b72a41b1b049064b118ce62c4290cc0810f661ee45b687b716e21fd45a986390a9a12e43d483290e5624143ea8aa703361fdc52e8097140e0a3c0764aa781021ecc3dc8b6d0f6e2dc43fa8b530c7215343da8b73154e19c4503809b16ad483608e8b3896bb1ecc3dc8b6d0f6e2dc43fa8b530c721ed45b98b5d0d7e48340198417231a186c68f520d8f6a1ecc5b987b716e22d743dc8b6d0fea2d4c31c86010bfa17dc1ee867116ae12340409219242619cc588809b013a027c5038a5d241a0c9c194832315c6287c59c91770202004c90dc05d22b148662fb86010f661ed45b987b916da1fd45a9867116ae123404087b716e218e41f083dd0ce62c4404d809d013e281c52e920d064e0ca41918ae3143e2ce40dc823500ba48560868012a4271ee43db87b50c2a1b9c3088658a417186c8b7c03308312d9630083e307c203ec06180c50d2d1fd63d987b916da1ed45b992070f661ee45b68b6515c61fd402287b516e617f41ee8673162247f4503804924252d963fa80450f661edc5b887b916da1ed45b986010bfa17dc1ee8673242a2c448fe8a072416123423884690102027404f863714ba48345ae8b65154e1b0459c811522de47625b2c7b30f6e2dc42a2855116ca287c214810f00252a9e3da87b316e60de42cd87b916da12f4147819d0f6e2dc43d483e3154d48363da87b316e60de42cd87b916da12f4147819d0f6e2dc43d483e30d7e1524553c72b120624143e987d5102a1fdc45b817501d2179c0a181850156474c553520b8f661ed45b992150f6e2dc43d483ed08022d7435f85490b26482c31b872b12061f4c45284faa4171fd402286010bfa0f841ee846f0466010431a91f384e207ca3fac7b30f6e2dc43dc8b6d0f6a2dcc30085fd07c20f743fa86370c762b8c8f98471046a19cc338861f16222d5c0dc840116721bc43608bfea3e71ecc3dc8b6d0f6a2dcc90387b30f722db43db8b710fea18ec571806b140e01b450f806500c2483490586010bee486424684010806486c8f98b11010a297490ed1eb002547ce3d987b916da1edc5b8863b15c61ed41f083d704ae47cc0dc86f0a4371ed43d98b730f6e2dc45ae86bf0f722db41f083d7185e19cc3789185162148663d987b916da12f43db8b710aa2066c040921781da48463fb92098faa200c09c47f58f661ee45b687b516e618042fb86730ce22c445ab92152422482424680810136027c5038a5d033a0a3c2cd8379240a1fd43e9881502ed48563d987b716e217f41ee8329241a484e8ac8a1ea4231ecc3db8b7116ba15243da8b730d7e1ee45b6867116ae19cc58887a907c20f5c39589050faa1fdc9088bfd23fa2ffc5038615051e1bc437392050c22095c0dc865aa4231ecc3db8b7116ba15243da8b730d7e1ea439589090fae20e448287d50fee1ee45b6867116ae19cc58886010bee0f841eb920b240a123412b840308ca06b468f820b0de206e457152058102026c503819d2409483e84f8880a41b0c9c1948ae300da287a905c28d051e2b8c0358a06a4131ecc3dc8b6d0f6a2dcc20092078ce22d5a902c4bd01d9480e01d8012a403247c48e51fd8c020f8c1f091fca3ff432432d51fd813603f28fdc3f7004221fc41581b6a3f31aac85851f7905247d6458887ca3e71ed43d98b730f6e2dc45ae86bf18fd20263ed8808a3e30bbc3744cab8ea232aa8f7c60b10ea47b648888c0a3d717dc1f183d701fe06028f4c3d7079e13741b145878d6a) (ReplayFast.packedGroup 6 0x43ee3388bd4a19300443db87b50f6617f42f783dd079e0b8c15f86f1062614348464cbd807600e43dc87b70f6617f42f783dd079e0c2c44887130ce2321429e8bae976700ec01c82d101821ee43db87b30bfa17bc1ee83cf15861a9c3558535062622446428bb196ca19c45ea8baf8df22f125b2c7b70f6a1ecc5ec86f917952b0e3db87b50dd2048c37342d18f721edc3da87b305a22f5c5ec8baf161a18ec63b8baf16ca2eb43da87b30f720b445eb800d01821edc1f083d70cc2016c0518ac2975f2d945d680390f721edc1f083dd045a018430a9116975b004400682ef0c3a049c02e81ce96cb0b44008800d07ba2d94177916a96cb00340608b6501462d5a5b2c7b30f722d925abc7b50f661ee45eb83e107ae2b0e12b85458cea2c82168c011001a0f841ee83d7079e0b44094812f05de45fc00680c107c20f5c02b80a316ad0b46008800d01820f841eb8545024e2b0c02e805701460b4430e8b5784ae0b3e3dc87b3059d0b4600687b90f660f841eb81cf05a12b0e1f083dd07ae0f3c8bf4545944603041f083dd05de1b9408e8545158601045ab8af504692d5e2fe860108d229d259fc63914ba33ec571c4431a0d2b0e3dc87b70c0217f41f083dd04562b0c8ff847095870f741f0822b14eb19c444fc7b90f6e19843d98bd5144a2c1c5d3863f0e4b013c5fe45459446003406087b90f660f841ee83d700721514392822d15c60b42392c03707c60034060860107c201e407c80a904861ee43db86610f6619c43318b07174e18fc63b4545801a03043dc87b307c20f5c02d80a305a3095c167c6710cee2c72060c7b90f6e1ed4167889f197a1f04060861514460b440098ae30cc2196c30890c90dd21b9c02d812301450b4616880c10d7a1f04040889f0c6e1edc3d98bb30f6a2ed43d485fd0bde0f8c1e780ff0206063c5618197165a29d42cd837902ee20543e989030e561c942a286f30a722eba596c7b70f6a044c08886f095c718042fe83e107ba2b8c0518b1700c2463c1154b178c2a1ee43db87b5242619640918b5695eb1ee43db86010bfa0f841ee822b08d218a432c4a238a32482a506c36304810b463d98cbd0f6e2ecc193832906462bd45118b3f22524852060c7b3197a1edc5d990fb0202004c060832722522bd2060c7b90f662ec43da8bb50ce62c5c3e080c1012e28340ce90fb054a227c31b87b717661ea48be8bad0a921afc168872b167e242c08b87d9144621a64038134818332f416787b30f722ec43da8bb521f6040400987c10102227c3db8bb30f5218041f183e114ea028c0cc859b06f205dc40a8ae30fa62bd43308869051a016c07d80c301822cb4561839f064e0f128bec89f0c6e1edc3d98bb30f6a2ed43d481190246288c59f855105a12b8e30083e307c20f7402c8ae304550b46360837305a21cac42b891f120544a63db87b3176617f41ee83292436288a87dc7b70f662ecc3da8bb5059e0f741eb82f1167e1b0463f50ad87ba0f5c8c3509b88ca1052693c3ff23ee06d267ec7b90f6e18a410e865a99ef1ab484d47fd84de07ba3edc7db0ff91f061f082cf0f661ed45da87b917620f5c3e04cbd859e1ecc3da8bb50f722ec41f083d700561f0612b87c0913f1edc3d98bb30f722ec444f8af50c7631da5cdc04917f9227e3db87b317661ee45d8889f059e0f841ee8235197a2e6c671c63918ed32f61eb83e1059e095c3d98081008a1edc5d987b9176201ac0368a0d1446067414784bd01da15445bfc32924210b3e3d987b5176a1ee45d882cf0f812dc6849860a859f093c1674b6d822a004a5abc6110dd1271e0cc917c902f241c40b48518c3a44a2167c1ad0f6e1ecc5d987b917620b3c31c863b17362bd43e48a0d10a2067444f81b9167e1edc3d98bb306461ed45da83730f722ec431d8af50c722e6c16a88570fa620044e3804500da288c59cc5510271271e31b86010bfa0f841ee846f0466231e31a9088918318042fe83e107ba01848ca489f8f661ee45d887b50f822ed243ac61d05de4382428c7b30f6e2ecc3dc8bb1059e18ec57a87b5176a1b0444f8b3e8f9318041f183e100d603f2167c7b30f6a2ed43dc8bb1059e2cfc44f8b39063a1ecc1678b3f0c3227144e387b717661ed45da87b91762198432d843b0c2218945ab86bf175a0f741e782df061a22445b686bf0cce1dec30588c1118e1ef43e4887507ee2d746648cd70a1621446684b5d8f6a1ecc17c8b5d1a512db63da87b3198a1dec6788b5d8ee20d8426e4b5796721ee430c87b70cb61ecc5ae82cf167e2d5c16f8cea96bb1ecc16782ef167d227e0dc87c18ce62c5a18ec6190f721edc31482130cb50b3e3db87b30f6a2ed41628b390c3227144e387b9176218041f183e107ba0f3c33382cf21461ba430886a70d56196c32c8227042603f41868a0d11220674147860b08760b143da87b70de213c43d987b917622ed43398b1706e6271c5d985fd0bde230446387bd0f9221d444f83f70f820a9c5bf823722460c745d784db0a6a114c67b47c189e233b45ae8ce2859f1ecc3dc8bb10f6a2ed433387b717660c8c1b986c1058a2ce430c81ad138a271c3d48b6d059e215c3e989030e5615345cd80310c16073c32387c096db2ce43db87b317661ed45da86c10f722ec433389c5138e2d5c3e0860a96af0a941ee83cf0c52189466a8d27061a))) (q (ReplayFast.packedGroup 6 0x2f940c980b315a507963d987b70f722f545ee8a250652154404087b517ae0f741eb81e507820de41b98377150a2d0458e81790246467c04b80c1141e12dc8ff8045009601245d38b07118247640dc85450c9e010457a41e58f661edc3dc8bd517ba2894194855101021ed45eb87a903ca17842cd85930b2e2a145df80c10246027c04c8b41163a283c360828723e21cac31b91ff009601245d388c1160d47fe0cd921683cb1ecc3db87b917aa2f7451283290aa21ea40f2803f006e00f48ca863723fe1cac35e91c8a3ff1ecc3db87b917aa2f74512832923fb15448f8c19b10d3242c3ec8868a39f2efc0918b40a32b18042fe83e107ba08cc237889e83cb1ecc3dc85ef079e0f8c0c98ad30f6e2f545ee8a25065215440cd87b517ae1ea40f28489186a04d440088030fa61f548ca886b150a05e404f809918b22c745078183050e0f120f2c1e523931ecc3db87b917aa2f7451283290aa2066c04087b517ae31fc09a86bf0d8220045df8b410fa6048c40a91231509466e30c865899471ed43d987b917ae1edc5ea86bf0d822efc08e8b4090bb24a442e4bdd87c20f741eb83cf22fe008c04087b90f661edc5ea8bdd0026017402f86610e4a31da5eec3e30f6a1ecc3dc8bd70f6e2f543d485f70bde0f3c07f8103021e0434085818f177e2d043788a8515a6164c35f837317ba448c6518819028e1f645e789230b161d143c351958c0217dc40a9123010212328c7c3290e4e04e48c3c90b22fb22f44034b178c7a2c5a8b5cb6d039d448e1bc817695c7040c2754a5d95c62974679844719f52bce3ec819b100e04e2392c7b90f662bcc31c872495e71ee43d98af3174d2e6e31d8b9a91ef1f74459481d9006241c45b47f98fae1fe240bc5fd0bde0f8c1ee83cf22b200dc0c947dd92522072331c5fd0bde040c29b45458066473a168c5450f6a1edc37882e305de288c1688025008a079406087b30bde0f8c1f083d7079e0b3c121801304ae03fc596810d0102028c0c7866311ee065c89186710fba289c5438bc10a960ca409c85991006205c0b851238f721ed43d98bd7177e2a1451285970a920de419490bf82722c440bb47dd832e030416787b50f6619c45138a871782152c1948139028a1ffc5cc87dd23d208dc420912305060e7c12e48f78f721ed43d98ad50ce22b4a463c91311ed1f361a490aa8a8b151446387cc8f8f1f1c00547cd94460b4401281e5222a1434060887d112242fc35385fd0bde1f3285fc54510fa224428680c10bfa17bc67e87cd8a721f3267ec7b70f6618c43894b3f8c3a1ba2561c025002521f61ee83cf0615151651182d1004a03043dc87b70f6a18042fe854508ce185443e86a70c4a1ba4561865b05de01ac59f82ce976306a485f4b3f87c20f5c051825690fb185467b8a2305a233f428680c10bfa17bc1ee83cf0a6a0c3444887cd967e32122a2c50d14460b4401281e501821edc3da85fd0bde0f741e787cd10fa187485184290dd2089c10886a7061a14d42a28891167e348467f8d0c967f1ee43db87b3176121f606082cf0a1a079451182d10f9a2cfc30a860f0c1a00943db87b50f6617f42f783e107ba0f3c0098101021e14dc03a8711045a0c3c0f982370ee221f259fc7b70f6a1ba4354887d94460b4401281e5167d1f360128b6c85a3030416887cd10fa2b8c2fe860108d21512571ca5d08922b8a43ec2d10f9a17f4300846901822fcc6798cfb088e15123e6c5fd0c0211a43dc87b70f6a1854330865915ea18448f845458f721ed43d98bab0ce22e9a168c7b90f6e0b4430a86270cb619640fa843b10fa1f3463442cf8f721ed43d982cf0a8a2f5a3e6c61503ca1edc3da87cd19bb1ba43738caf824a2db23e6c1e501821aa435587cd05de32bc607c3e107ae095c1678b568f9b1aac35481f503ca1edc3da86f109e20f9c0d580c10f721ed43d9847f181e00843e64c0f995e303c0188b3e995f00ac59fc5f70bde2cfa5d9c58b08f121f667b81e501821edc3da85f70bde337423f8bb310fa306c2868caf005a0bbc00986e908f203fc354858a99ef1edc3da8cf690fb069c0f280c10f721ed43d983e700422ecc27887cd87fa21f43e68829036619d433b8bd697671edc3da85f70bde1bc437382e30d521aac23f8c1b00562cfe23c8a75802603fc2c542d183ca03041f083dd07ae0f3c8bf82d08237046c00947258c7e2c1a214c61d039d0b4630085fd08e21edc3da85ef07c20f74168823504660bbc30e86350de21ba421b850d0d4e14e2168c6010bfa11c43db87b50f66227c3388bd91756289c58686390e4907965118bb308520b4487d8b3f01821ee41f083dd14ea08cc0f281e123a929d630085fd08e229d2579c63b15e543ee3db87b50232045c3784b17809a2ff2214ca2305a22ecc59f80c10c0217f41ee83cf0c2a2c5c561846908521a9c0208313112232143dc87b321f619c45e250fb8f721edc3d986f921f52cfe3da87b30c0217f42f783e307c20f741e78b3f007e010407d819322b2284c56a8a27197a2c5c8cd9129977643260598c34997b1ed43d987b717b21ee45eb86010bfa11c45d5863900962ff259fc7b50f661edc5ec87b917ae18042fe8469162e2cfc5d54bb381821edc3d985fd0bde0f741e7803900762ecc306860f21920c2c4488713197a321429e8b64997b1ee43db87b3197a) (q (ReplayFast.packedGroup 6 0x18042fb8173091a0fb42008bbf0d7e462a0b9c48102e6009c3ea87d30bfa17dc060885702ea224c3e4810305a2146a449c7d50fa6205440047c98f721ecc04387c882eb1ecc3dc87b517ae1edc5ea81750d822d040b984810faa1f4c42b80c1004e20542cd81992246021c08a87c9941e016c009417582e612043ea87d310ae101c0608027123a20543da87b30f722f5c1bc859b01ce1ea43c38175010e283c3e4805b22d505d63a287b50f661ee45eb83790b36066407383d7079e05d4617814321460d8c5998c1a90af03043da87b30f722f5c3db8bd5177e1afc2a488a5102a166c0cc912308fe13ea240c173004e1f543e988a50f6a1ecc3dc8bd70b36039c3db8bd50c0217dc5d3854d09022efc35f87c1091a03041f784fa8f83187c20b448182e6009c0d687d50fa6215c40a87b50f661ee45eb83790b36066407387b717aa18041f183e122461f045a08481141e03e401b88930422089c08a8a1e9127047403a44818f721ecc06d808509022c723e0c6c106460b52240c0270372047403c41738faa1f4c40a87b50f661ee45eb859b0332039c3db8bd50c020f8c1f080fd141e224c5df81730d822d048918085163a06e4240811d113d12063d987b90faa1f4c4498481177d05ce3dc87b30faa1f4c4498bbf123a20543da8bd706f2166c3d487870e8a1ecc3dc860107c20f8c07380fd141e1ed45eb83790b3606642fb85ef224605cc04381430f82123428c850b0b1634642b78bce91271ecc3dc860107c20f8c07380fd141e229440a87b517ae166c0cc87b717aa17dc35f8549224613ec04383ed15a520063d987b90f6a2f5c1bc84b78b362002240c7b30f7218041f083e301ce03f450787d50fa6224c3da8bd70b362e4c1f684010182021c25b848097271ecc3dc860107c20f8c07380fd141e1f543e988150f6a2f5c1bc859b0bee20040438ad3891a1f02400c19902ed1f563d987b903321edc5ea88010faa28942a8832902691f563d987b90faa2d0448187b717aa0f841ee83d7079e45fc0868ca3004a047463f8bbf05de15245698327160e2c4602e801295a70f7465180e718160f841e783d722fe1ecc3db87b917aa1ea43958ad3141e021412b8b1c95a7019c034872493c32f1437c88908fab1ed43d987b917ae1edc5ea86c1058a039c30085f718fe1bc416881e58a321232073c7b50f661ee45eb87b717aa02045ee8a25033615441948b110f6a1ecc3dc8bd70f6e2f540738b410d8200ac0f28013165a31fa3dec19b0b36448a2c9c109002512b60a38caa85571edc3d98633060e1acc38940e781ce00ac0f29114850b20fc00940e781ce1ee43db83dd07ae0aac142831d0c52479c1784285855600ac1ee83d70f7a0a14178861f13c10a160f280e70f721ecc15586010b2617f4142846f0c6a07c43de8b9315a61edc5ea8bdd144a0ca42a8819b0f6a2f5c3d483dd079e1af430d830f0de61a9c38887270dce1094482840117721f5406085c1095a22dc8d84b6d900a20e64728838850b1ef40228285215a186c15589e38056278612781cc8f7b0aac2c980e703ca18042fe847108ce011431a81f1050a1af43de47d7833642fa3dec7b30f6e1ee45ea8bdd144a15440cd87a907ba0f3c8c786f3061d0a163d987b905562c1c07381d30f6e2f545ee8a25065215440cd83dd07ae0bc40d68139100a093c3eb8b1d10720a141024593805607945ee8075113d13e63da87b30f722f5c2cd8593150a048c5df42ab8f661ee415587b517ae13e45df8593239113e601581e516d90aae0fa82c50f661ee45ee8a250d7a0bbc168847d215a1ecc3db87b917aa0ca42a8819b13c627843da8bd70f5204d46328c5d18d2200440380211a4e1f4c3ec81b50b262294485882109f21c9c3de84d50de6212c5d782aaa15b1edc3da83dd079e186c85692090dce1a9c1878891175f1ecc3db87b917aa17f42f78c850a722eba904c7b70f6a142435586e6a40b241c40151e78c2a196a58fc02b163d2e4e0f2802b002603fc5c951958056004a588ca850b36448c588813490d721ac1e24b938bde0f8c1e7818e96670d245c9483f87ba0f5c08082f081cf1ecc3dc80e70c5a1116250869083ff185c32c40e783ca1ecc3db87b917aa2f7451283290aa2066c3da8bd70f522ccc0228023026e004c40387d91216039c31b872b0d7e1b045df81151681039e3d987b70f722f545ee8a25065215440cd8b33008a04dc40187d5116e20043e9883f102a17bc1e783e301ce064c5698c3518da31841f083dd18ee07fc11691e718b907fe3d987b70f722f545ee8a250aa2066c04087b517ae1ea40d6824f163a0ddc123828703fe0b3c5078b07018201ac04c8ba7150a11142cd8175030a179a599c7b30f7217bc1e783e301ce064c5698c3518da31845ee860107c203ec8ca92052412283c30c82590166188c68d40e784ee1ecc3dc8b33241202ac3d987b70f722f545ee8a25065215440cd8081008a03bc09b8a0f10060a043ea87f701cd48269029207849e08f2902cbe918c21ee43d983e107ba08ac62e81fb160d46f63dc87b70f660f841ee86230cb218648de8692a363165c2f350c98f721ecc3484af5802200343dc87b30f6e17bc1f183e107ba0f3c01f8041032608cc1158ad30c4e186432c91b121922ee21e0c011001a1ee43d985ef07c60f3c8d8803f1772) (ReplayFast.packedGroup 6 0x5c42fe85f72296146a3ebc7b50f661edc5ec8551010205c42fe85f7013602640098b21150e0dd42f18bc10206146a2f1c5950fad178602287b50f661edc5ec80e707c618041f085e30bc212f425a8a13176a03e40358069013602640408b0d144e2c84543832706ea1f5a3eac0e70f6a1ecc146828f161a01ac50946e580c21ee43db802518ee198410e84b18026109e3db87b307ba0f3c08181010cc60c2c38a8a0e80c31ed43d987b717b2039c0308bab0c7231dc3da87b30bde0f3c1f1842703262b540cb804501ce1edc5ec8061175618e425c87b90f521b943308a1300ba0a3c513869d0f6a1ecc3db8bd906521534470442781ce1ed43d987b717b201845d5863907c618042fe83e107ba03ec5098141144e012c5fe87b90f6e46f433040618f721ed43d986010bfa1bac50984b1091e109c030846f0c461f548ea406181ce1ecc3da86eb142612f4147819d0f6e2f643d4804500c2017c5868a270c760c9c2a888e10d391f5612c86eb0f721edc30085fd07c20f7423784690c2e196c0f0822b0faa1fcc4098d1b17e2037460b481397ee037461147f3801a093c24480a48fab311c68d8c3c89631ed43d98bbb09621bac50983e30bfa17bc1ee83cf0282064c5138ad501662f940248b0d1182191c86444b181ce12c43d987b50dd6284c147819d0f6e2f643d483e30bde0f3c022806103262c3456a863b01661a7407588e70f9322f43fd46eb87c618041f090a68dcb1ee43db83e30c020f8407d805b00b21982256c28f097a03a2168c7b70f66189438841e5864e0ca4586806d144d05c63da87b30f6e2f6407386010bfa05c425681e505a112b60b887b50f660f8c30083e107ba003442886e5008200fc01d822b01f6284c25686150fa91b963da87b30f6e2f6407386010bfa0b46168861b0c2a119c6718baa85a31ecc16887b70bfa17bc67b90b1141e14dc38a81750e210b4635586ad05a110be3da87b307ba0f3c37541718f6e1ed40b887c919ee10bc37286e68dd70c3c409442f8dd605c43e48cf70a1a1fcc309842f10fb1edc3da87b30bfa17bc29b817510372dcc40bc7150fa510be3da87b3008218c443e842f10271f4c5b947f38d4e14340b887c919ee283a375c7b50f6e05c43e48cf70dca337208dc10d02351b9635582d18d4e283a0b8c2d10d7a1ed43d987b717b2039c040802b0136284c14784bd091205c400981030202283c35385710dca2f043758549021a289c1948cbd008a47fa372c1010206283c37987b50f661edc5ec87a9022a043c5a18a27064615448f887268ae31a9c30a84938c4a184a0b8c2d10912039c3d987b50136284c25e828f013e2a1c01580810f6e2f640088171144e04a4372812682e3039c25e819d0f6a1ecc3db8bd90bfa17bc40b8ad509262eec2398bd10b2216e40a381711026206c4948873115e22fc2b891d709aa2f2c21685368927039c25e828f033a02cc2e080e90fe624a444a84928dcb0ca42a886e50da647fc0228049009632f45868bab0c8e184a40cc8e70d391f6607387b50f6618042fe83e107ba08d42378b0d162e2eaa256c7b50f661edc5ec80e707c617f41f083dd008200ec1168141161a2e6c51341e58d7a12b458f802b01021ed43d987a90bee17bc1f183d7079e004c59681030202063c4f08b21149a0de40cc859b02ee20643ec89230f0e1d141b1858b03c927860738673141e1a9c4f04a0f8f6a1ecc3db8bd90bfa17bc1ee83cf0a720c3c5e588910df232124f0c7b30f6e18c4389908910f9229613780d8895b12b416880ff0902229248ec0e70f6a1ecc3398085150d229630085f70919227e07f90c49127066c1948551026a461c3954857917a206240ac6a70c25200631384708fab1ee43db86270cb51f4e5b28c84895b0f5c1e784ad0faa0d8c35687d30c1a33da3e9c7d305a11f5635482d10c5a1f4e30085f7091a13e630d861282e705cc5418a6f02a22912256c4f9095a45220b9c1731576051c5c747c987c20f5c30e825689f31ed43d986a90ee112b630085f7095a13e430d848c89f317dc2f791f90b1512b625084768783128c23d42cf880212320f2c7b50f662c8454a8b1b095a2c520b9c14d028a2b42090c62d0d21047e6698d2105f2339a073c7b90f66039c0b98a8523d6047c012920301ce1ecc3dc8173150a047c01291eb00261ecc3db87b917aa05cc54287c90faa43ec512819b023e01143d48551231e1bcc2fe85ef07ba0f3c01c83130a7a278208fc7d5059e039c2fb87b50f6e180408f81e50de1047e3d987b902e62a14073811f21f647ac09080130f661ee4512860107c20f8c07380fd141e2bd4583889f00920f02090c7b90f66039c2fb8173150a048c5df84f9023e1edc5ea90fb144a0ca42a882cf0f921ea430085fd091a0fb430d84fb082e229423787d30c6e240c395411f8f6e1ed408f81210de11f563e48c7e859f1ecc3dc860107c20f8c07380fd141e1f242fe83dd05a22ffc1678b070092456451247c98f661ee40b98a850f6a2f5c3db8bd50d7e1b048e742cf8f661ee407380c10f6a2f5c3db8bd50f922d0436082d118fd030616780c08f930f841eb9184890300cc009417587ba0f3c1858633061d05ce3ea87d3102a20043d987b901ce0f5c1f0817304ae2c741228c5c82e712043ea87d3114a1ed43d987b917ae166c07387b717aa)))) (q (q (ReplayFast.packedGroup 6 0x19603080ab0f6a1ecc3db8bd901ce18042fe806505562f042a48c770c7218ec5d58b0d08de01ac03680450faa284c513819d097a2dfc07542ab98ee019403080ab0f6a1ecc3db8bd901ce18042fe86390c762eac586846f080201ac02287d500da2ed45098a27096a07fe0ce83290aa24844075406580c200fc0328013020207fa032c029006a01920ffc0e70f6a1ecc3db8bd903fe2eac31c8061007e109c30f889f01ce1ed43d987b717b22eac31c8061007e0f741eb83cf055647a41b18cd30c6a09bc30991b903e50aae64f8ce700c21ed43d98b990692349426e8cd3050b09bc12041ff80c200fc3da87b30f6e2f64073845500ca31dc31d8b0d00c200fc44f83dd07c208cc030803f08361ed43d983e30bfa17bc1e7818f02822b5451381970a4e109445240658f6a1ecc3db8bd901ce0f841ee8235161a18ec21380332229018e3dc87b70c4e114c0ff4061986a018c1f185fd07ba0184225845d02821ecc3da860107c20f8c03180610896117407d8a1308a601940b885fd0bee17bc1ee83d7079e289c25882850a36012425c8b0d05e208ac15581930a722b543e980b116e6077c59b44b18f6a1ecc51387b30f6a18041f083e300c60184225845d01f6284c2f783dd079e064c56a80b101662cdc5dd842509621f4c5f48b7300920c4c0ef8b0c89731ecc3da8b43144e112c31b87b717b21ea45e086c31125112e030806500c61ed43d987b717b2039c1f185ef07c20f741e78c770c762c3411a806b1426064c56a80b101662cdc5dd9083084a206a213c1711a3e32e43da87b307ba0f5c1788ce705962d0a030c7b30f6a039c3db8bd9175618e42138c770f6e1ee403186270cb2185c30780610f6a1ecc21b866101ce2eac25c8bd90a9a106c31c844b111a2394402817107c617f42f783dd079e064c56a81970bc2040c29987d917fe05046008a270e4604e23ecc0611585178603180610bfa17bc1ee83cf0a720a1467e8025043a445418544278f6a1ecc5d583e30c0217f41f083dd008a03ec509804b0282289a032c0650f661ed430083e107c6109c07d8a13033a018c20d85fd0bde0f741e781410326289c56a804b1756149c21291288a4f1ed43d987b717b21544194817107ba0f3c5e585bd18fe04d43ff89291152149c379871f16ca31dc5b9831d0625019621387b50f661edc5ec83e30bfa0f740a08a270aa20ca403244b18d620b42142cbf302e22ffc3da87b30bfa17dc5fd851b09ee2f02032c0e70f661ed430083e107c6109c07d8a13097a0a3c01880610f6e2f6409991ff00ca18dc31c863b197a2eac1428b0c80cb1ecc3da860107c20f8c21380fb142600c4031806117fa019422987d6884f06b43da87b30f6e2f640738045084e1f54258806b00d22c34513863b064e1b940cd855116da04e2258c42700c611542f087d5008a00c403087b50f661edc5ec80e7142612c431d8b0d00da289c194855123fe1f5e04087b50f6618042fb921d091a2a1c0438bb48dcb0c9c10544b180c6109c22e8c76884f01140d68063083605c43da87b30f6e2f6407387a9175612e431c854d08962a9c44788bd11ce109c509828f0d39109e03180650f6a1ecc5d5803100c20f8c30083e101f212c4213861f00621f0420a809b195e0742213c0e70f6a1ecc3db8bd90c7205c42fe85f719f6146c2138bc0896300c4030914a884f039c3da87b30f6e2f6431c84f722963452032c7b90f6e189c8cd40638f661ed430083e107c6018c07d8a1300ca1f6421386292111109e21387b30f6a18041f083e300c603ec50987d90c2e1ee43db83dd0456188c32d40658dca180403180610bfa0194237831d0961019603287b30f6a18041f083e300c603ec50987b717b2039c5d586390fae31345fe80dd18551f5e213861f0f721edc88b442780ca1ecc3da860100c61ee43db85fd08d2109c5d58a5d0c32445a372c065006600c4213c6010f6a1ecc2fb848d16ae2ed2032c0650c020f841f1806301f601840b887b50f6617f42fb83dd0056079400984690206109c5d581410a362974098831d107d079624480a280cb01848ca806501ce1ed43d987b717b22eac31c87b90cc6040c0808c77141e0b4443e860f0cb1019603180610c0217f4234802f0026180403185fd08d211bc30b811321e9018e3da87b30f6e2f64073804500c618e431d8bab161a1f54036806b144e284c1948551097a47fc3d987b501ce1edc5ec80630c722eac31d8b0d00d6284c03680650c0217f431b846700c20794142c0810f6a1ecc90e8a87123a021c5908bb50372100437241e58102039c3d987b50f6e2f640318639175618ec586806b142601b403286010bfa18dc233806102e2079414286e5825a47ac09841e58f6a1ecc2008bb5010e474454340638f6a1ecc3db8bd90dca079437287d518ee11942f087b30f6a018c509819d008a1f5c45e87fb01da204c4748873107a201c3db8bd90fe62c340368b39144d204e07387a90d391fce04087b50f6618042fb83e107ae082c0d6848d04ae2ed40448b208faf1b942f087d501ce1ea440c40638dca31dc23287d5008a01840b887b50f661edc5ec83e30c020f8403180f900d601a40408b0d144e0c9c0cd85510fae1fcc5e088131642025c54380130bc604e41b88807168622f441f883b035a082a409c7b30f6a2ed433a80e68fe7) (q (ReplayFast.packedGroup 6 0x47c28e84eb11c202ac3db86010bfa119c20480130dd6214437a86f90fe9214642881d5154a02c45024851951e02c44fe48038bde1bcc2fe853d0de61edc1ee83cf10a20c4c40981d50dee2c020bac58909b9047e316862f023e200c0ba48078f721edc40348138f721edc409489f8f6e227c5724a1f943e335a501c1d90cca437a4d2cb5d19e1047e08f8803079e0f7418685fd0bde14d447080ab07c620740c9888d11c202ac3dc87b516462d7c5b18aa10d1a2d640598a03134a08fc574867116a9269659187b516c61ee45af82370ce62c3a08fc623111a238405585ef07c60f3c0c98803103a09641208341047a0f7418685fd0a6a1ee43db860107c229745af8b61134a2ba407c8479049e159c1168a45023d200e315880319092a0e1ae82c2943f33342908cd08ff71edc3fd8a1e949b442c66840618ef60182401ca830d1a29341ee83cf0626200a526c6110f6a1ecc87b4803900617dc2f78a4c95071ee43d98697091e09041ae914714df32246368c71219e316252eca0301622a82526c35d0b1611ea522c63b15b9289e3a58b0890071844161912108f51fee3db8803221a1fea157c1ab055d28961f4841e943f200c5d1863b15dd284e1f483e719e520860db860b23da2082507c1a71a4d1f4e66281ab0682283a3d4c7d30f521ed444887d30e962da2073c7b90f6a039c5e6874b1711283e40e82ae91c3238461a4a0d806a07323a7c74f0c152786332860a923b0fa48849086920b0fa488f908691ef422c43b48e18f721ecc13b84a90d2d1f163e289148f9b337c68283eb1a221f3464b483d9a0a0fac6888c970ade20f2460c1ab215522be247847a82eb1edc3d985fd0bde05d2454c3e903524772452c349193d227e31d8b78912b06ac3e647cb8c16002c3e588c8912734a466b8ced194e0d24866488d98da2234642488f84b243320bac1750a6e1c52446c52118e1200e3dc8802903b2074630411f99ce341c690811f21da34523ffc7250ffd1f5e39287b90f6e1f5c3a58ae5172218fc5bb47d78f721edc3da87d690072bfc8868ba08e4b1edc3d980e70e4a200c31e8ba890fb1844434c58509dd21463db87b301ce2f2431d8b02907f0fa421187558016220c48987be8e9f1d3c3aa8060907b439426f48198f721edc40c8b6b169e18ec5a8481d990a0be4632481b99a6047c8668ce690331ee43db8adf15c218e456d4817a1be076a409cb5f15ba18ec5b0480795f22bec31c8aec90071edc3d98725161515363db87b30a9a200c37b86f51645200e3d987b70a9a224437c8b308fff0f741e7830d023e22423fdc63916011fde465860a8fe71bec3b047d98a3a108a3ebcbd3160a18fc5d247d5806e443a3e9c7b511222d243a48b4c8f531d5c3a880608dbf0f741e781050d9f0c4c16146c38c1a00bc20a469d8cca198e0d491268cb302cc05a8a9880f3424c20f407780f2003403b413983320c9409c45e18d9e1b7c3094599853603e22a6cb25166a2cba293c13b025912e60b584ef0ba2064a236c4d1054603ea235c46b0bf611b21c6c38d0f1d12d6263859f0c0912c63d8869c8897133c07c442f8f6a0cdc36c873e884f1acc18ec10909dd04c60148617213504ae098800f02550b462aa85cd09821812155c5e711ee06220bbc031238905c60ce80870b3205da0a0c6ab0206030628684ec80c70ca42a885e7103a04d2030c7b30f6a0304513806100c600dc0b887b717b2009408d80131686043c5e086c318fd03060308063006e011405587b50f661edc5ec80e70f52066c19485510272201c40188bd120e242c3fb80250026040c0808a0f0de61ca431c863b17562c343ea806b142612f407540638f661ed430083e107c60aac07e8a13033a1edc5ec85fd07ba050451383290aa20304483880300c62eac025813880c71ecc3da83e307ba17f40a08a270182241c401860107c20aac07e8a130f6e2f642a88329033a018c58680490271018e3d987b50c020f841f182ab01fa284c03183dd0bfa05045138cbd08d2189c030803f0f6e2f643d48551065218dc0608907120a1ca437985ef079e0b4418e80310626004c5b987d3020614e2168c03f0c020f841f180fd0bde0f741eb83cf045609bc0f980d1061e063c1ae8257047103063d987b50c020f841f182ab01fa284c03180e7097a0a3c0ce8061015617f42fb87f701d612b4025804917562c342468469176a030401f8c0f03761f5a155c0630f6a1ecc3db8bd90f520f8c30085fd07ba00ac15580130202040c0a08a2703360ca42a88a0f0de6109c5d584710c6e0b42213c7b50f661edc5ec85510652066c07387a90c720b464348728855700ac03180610f6a1ecc3dc87b70c0217f42f783e107ba00fc01e846917562974330822b0c32093c32c81d10c4a0b7c29e842e80c700cc15580630025019686c81da80c70f8c1ee80610bfa00dc0a0803d00ca018c30b87b90f6e17bc1f083cf084e112c18986250d66196c168822b0a6e0b7c285812c88971ecc3da806500c61edc5b988170f6e1ecc2fe85ef0a6e14f435c86250e25109e3d987b507c60f7403085fd006e0504513803d00ca18dc3db8bd9079e0c2c5b985510652066c3d4813518ca318440382f9117a242c39442ab80ca018c30b87b30f721edc1ee83d7079e040408180ff0cc6283c31282d10e2a196c35791a51419) (ReplayFast.packedGroup 6 0x7d435c8d110dd6280a091c3dd079e183c36740e798da01e41ae811f21121ecc3dc8691091e1a4c12c87f50dbe1ae437581a9111a108c44189131186039c4f08d2481cf06a4375888d0846221c458883303b217f42f78535221a107a03cc7b3023e1ee434885ef0d26096424790890f6e1ed42fb83d7079e048c03c80e70e9a15c40928cc5191e334466a81ab21ae1abc1b18cdb0b16100a092c7b70f6a17dc2f781a909ba47a42c581251a22337c64b8d0b1a0a100e1a4856f171643ac5c64125823e346c307840881cf047c844812518c101e609187b3023e42243db87b500f21d343928cc519a206ac07386af0e261c443b7877105e614742b3834121b9039e08f874d198a06ac6688c8f19a61edc3da86010bfa17dc2f783d7079e0d8c66d858b069215bc23c80e717162e3431c90eb16ea3354233840308021a9c37347258246047c84480790e9a1edc3d985f70bde06a426e91e90b161c946888747107a21f43e64725823e1ecc091908900f21edc1ee83cf0e4a14743ffc30b0e291f6616581b08e4b1ecc08f87b90d22123c349825900f217bc09190890e9a1edc2fe891d05e61c6629b87188813047c3db87b30e261c44179851d123901e609187b3023e1ee434885ef0d26123c84487b70f6a17f41ee83cf061a04946668cd719a601e420486b50d5214d46688a1f19aa442c38f856717862f1c3b982370ce62c62204cc8f198a1edc3da87b307ae0f3c1b18cdb0692433c66886ab19aa1c7c5cb8b4b172a1bec3a48b8709c62e2a03ccccd023e1ed43d9861300f21dbc2b38583149901e66478cc519a633343db87b30c0217f41eb83cf06c6336c03c834908ce33242208b4516f61bdc5bc4125823e42243d987b90d22123c3498259024604921f0c1a90fb1049640e8125079e0f74186881d112247a426e87b70f6a224c20486f516de1d2c64441238f66047c3dc86910d26096424790890f6e1ffc35c81230e261c44179851d024b318448e8c6c80f30fa466987b90f6e1ed41f083dd0c36187c66a822d195a1c7c3bd81a70cca2f4c584860b0c7a01e2091c11f0f661ee434885ef0d261ffc35c861302121fd412c848f211217f41ee83cf0a7a0c4c27784eb057e0b0c23984f1058a08dc39286190c2e049409180a914261ee43db8813087619840fa8819182e32b4664801d034e11fc69348198352076441a88651196278464448139426204c60b8cad199209140d3847f23f5204e50981a9083e32d46798c2308fe09148fd441f8352107c44189fd19111c964098819190a1c9463b481987c20f740df822c902718042fe840708cd1ffe08f87b70f6617f42f787ff100f1acc84647ff8f66047c3dc86910fea123c5378c848feb1ed43d990f88dd70fa41f58d04880718042fe840308cd047e316862f023d10261e783dd061a1edc2fe85ef103a14f44488b470dea2d2a08fc11f0fea1534311862b0fea0f8420483dd045a08cc01386eb07c617f42f783d7150e004c29e90c708ee291411f81b9233e049a3fac62b0dd6047c2fe85ef07ae0f3c3468a5d0482245c1b147d78a7a13ba375c11f0212102430883e107ba0f3c311862f0c5608b4189914e881318bc20445878072443a204c11f07ae0f3c204868d0c46161c66987f5198a1bac52e854d19b60d8c64787d706922b9431e889e8dd718ac2c38cd70fea188c3758cd28feb1024311858719a618ac66b862d0d1a2a143924587881218ac34682590fea1ffc08f8587103a153444947ff823e161c204862b0fea34a43168d0d0c4634840d482590c2204243ff823705860bcc0ee883510ca232c1f489e08fff0fa408f85871a5206a430687fb997e280a3fac11f0b0e102431586230d1a096440387f51a4a339c2a688a510351fd647080ab079e102431583dd100e0c3408f85870c461a343db87b507c60f5c37587ff0fea206437b82f919e211dc2a6836323a608fc3eb8ae90ff618f45138aea8dd7238405583cf081218ac1ee830d0c5a188c34687b707c618042fe85ef08ce11bc0148a87002614f440e81930dd6204c44886f516b62a940598a04950f040c08f48078c46201c63b4a0b8e3e1c02403c4090d1a2a14315862d0e491fee55f80b314151fd63dc88070fea18fc31d8b9c8feb1ee43db8bb70c7a2e7a392c7250bfa17bc1ee83cf0a7a0c4c3fa87fa950b047c084862d0c56188c30886010bfa17bc233853d09d6100423b44098c5a102243ec51d05e61c52204c40910fa18ac66b487d8482188c43e811f23d2041c2fe85ef0c562a1243ec409023e161c0d487b90f6618ac34b8d211a1a34a424783e910fa14743ec842293fb244c46189e090fb34341f4848f023e161c69481090352184430684ef08e633fc20f87d98cca2dc2204c62d081115362c2847a8813102437983dd079e0c4c37985fd0bde14f42a644098c4610223e9c24f091910263168241023e1ee43d983d7079e1a5c247840913fa33341f48a5d06c61f4c08387d910f91f4e37982411106244c42687d2950b14f45224a5d823e18443da87b30b061dba522c11f0c220f5c1e784ef10fa160c1b149fd8de6047c2fe85ef23d2245e083853d10f910262048c6091fb237c47e4851834e43f2204c40918ed200e46f891688130f8c47080ab04820d748e9811f02121bcc1ee83cf10060c4c20487250feb1bec40c44098c22))) (q (ReplayFast.packedGroup 6 0x1082587c4c308692c3610981ee961746643cd4b0985c20afa583c0350c3e1a94150829d03992c161738428960713c4580c56721e52bfe265859895f7136c21d851d086d2be628e842295eb006c6c24aef82023eda576c02300252bae28584ea95d30f2c11a4a4d88ca2932572c7770ede0e043a14ae186621cf256fc49d08ae10d256ec109058123161fd91f703650c5627684e7001e14744624311862a0f241884adb83ea198a56ac259210d2b4e10081da95a3040c28384ec957f23545a94abb8a1213ac0078418954f1ad42774aa5a2020fea550d11d08452a561629084951f00cc8c64a878d5218543094a8589e243ca53ac02908aa105a537c62708a610d252ec033082522ce0fd88b2949b00a48c64a4580324442513c81f0789287e5b884209427155c39e4a058ace137a501c6170c2527f601080191b3127861659084938f22c43b849a5887613c420b492983f6198a380c7010c7e076a477c43b11de105a48fc4410841245e2238420922b11246bc491384220722439c8730c1524462108907a20e136a481c01b222123ee3bc867e91df13c426d48eb85ce083c21448718c3e21c2472c4cb01f523862b2812c91bf0bac0e848d7920648043c348cf8c5e09ac10681ee919b1f6442548cb858a0722464c0dd0125231620b843b0841230e16286ec917f110c21048bd9aba006c78148b7898622da45cc7930d3122de15091b6916b080c459c019036522c61c587429157096434d8694914b037400b87c30fce024a450d085113f42e40db489790f21fd433f4893803a06ca27cc6a909f1224645d8930911b05e405448878d361a42441c61f006a106243ec105058121ce87484da90e300d40e8486f89b621b687883fe90d31aa489845ef81fe17ba433c455007601c2432c63d0cf91c0e38184df0f26159c3bb48638b3e29d2410c1a71041018e0cd806290bf0dc44e34855865a46aa423c199228521060d490ee8bc7152c2f141398a9604e241ec339218d149e0128526906f06648914835866645ca3dbc7b723050fde1f383f687ff0f9c1ff472b8f5e1caa394c7af0e511e663d587988f371eac3cd47958f561e523cbc7ab0f2d0fe61f383f887fb0f9c1fe43fb87ce0fea393c7af0e4d06ce0d381b2883b0fa420e442187d210820dbc1a7036d06d60d381b48363069c0d840ed833a03b2074c19d01d104d60cd8134826f066c09b47878f5a1e1a417c8bd112d207e45e881e80172194005481d90ca2152408c8651021203e458880e8fd722c43f547e391621f8a40dc8e5108d206648388aa9027241c42f480d923e218a403c8df11dd1fee46f880c8feb23ec46b47e791f61f9a3f9c913119d1f8648987e08fb3244447547d792222332305c8c90c15179e45f85e68f9f22e42f347cd916e179a3e0c8b50bcd1efe45985e6878b21bc1e247b590da0f12005c7cf00151ea63df800a89b70fac26d44df87d6137a075c19d01d51e9e0d590b2855b06ac15641db8352076a0ebc1a903ad07660d481d888470fa42114189832e06223c8c7b723210e363da838c8b3306942cc444b834a112a0f2c02f03c91e3e01a87c0895b0674256478d8ab647023c5c33323b11e2601691328e9f1ed48b8474d866645da3a3c03122d903f60d280fc81ef069407b40f5834a03d207dc1a501f503e60d280f8830306840c04193833e064a0c7c19f031d1d0e3da87908e831edc3a1473f8f6e1d0239ec7b70e7d1c963db873c831b067c0c64191833e064238cc7b30f4d1bee3da878e8dd71ed43c646df8f6a1e2a367c7b50f1111b60d2846c8c030e248cf45fd920e20da2fbc3c50bce469c43845ef82f205a226ec867078912e61e2887310e1107e07f816a881306a486a44038c1642ac46488c5116223ec45089150fe6137a032c3e900c90f8e494884087c300dc56143dda122208a032c1a900c90f5e1a083cf848608fa0eec35d048105d623d816101b1048e137803d03e5039e1b0824080f307f40924061823e1ee43d990890d2609dc03c80610246039a092c1ab0fb1048e08f83e3079e1d3435881070b0a0d7425c40e7823e422403080e700c2047c3db87b30bfa17bc40340e7823e1edc3d985fd0bde0f741e7830b0e31018608f908918c201e43d9811f0f721a443498259091e42241ee83cf0352039c186817500c2049408f85fd0bde346c3078123020e16143eb40618f66047c3dc869300f205d484483cf07ba039c18681a904b20184092cd0d1a22337c17c81dd106a20bc43289131196213409285850f520d04866412583521bac3a790bc80c301e40ba80e700c2183c092851d07ae041c434412587d2047c3d987b90d260964348848f123a108c1f089a480c301843d9811f0f7217bc349827700f20f5c2c28107046e0f8c1e7819302d501863d9811f0f721a44349807902ea0f5c2c286130d560fa484483cf07ba039c1868259091e01846788d291a4a0be44828b6b103101863dc811f07d206a43d9869304b2422409280610ff63482030c3cf07ba0c343db87b500c2224437a8b670e922dba030c2f90df6018467541758f6a1ecc1b081750ee50f5e08f90890f661ee4348848f0d2609640738122824b0fa408f87b30f721a4424783e10845048e40e888d1239039e08f87b30f721a4c0d480790d22096424790890f6e1fd41ae810501ce048c32d86131a36) (q (ReplayFast.packedGroup 6 0x1dec84f89531352257c1ff831b0bc52616893917313ba09344c289bd132b0e0411f4985a24e06ac0d489cd04ee38a412683d308fa08fc1bf838106aa26148b58ff50d1e11cc4ca89910e9226228b9c27113992776893824d07a627748b881d10c3246dc26484c308ed45c6018912693bb0bac89349cd849a08f24e5c60d03e126164c289cb0ce627324dec98b137a260433989c09227009c489498b931619d433889909317262c33b89dca2db0214714516b810245ac33989c112be273404284bf01f225328b5c081139626f44ae84bf01f225228b3c37f047d4586389871b0aae1d028a7c44307f5450e2ac9158a2671c7c68dcd1b0c8544c619690cea25311041fe50ed84de00f431790ed0509449e0d581a71e01448e3148a86a243160c553511f84820df411e511784ca0a7411e510f84e208f2886c35302f6058a236c46d054646dc3179109843a2e3a880c62f0d3143f62aa84b4a1f709c40f750f984e2039a20fc361083d43de1aa823ea1df121c2288604a1bf18d402090dea1db07bc875c23d074a439619690c8a1bf07bc1968241074a433e8678240a1bb17540c950d784e218bc86b8d1521b30ea40c950d78baa175c34c50d584da08e2867c23d21930a641be83e4a18f09bc01e90bf8c5e07ba859c32d07c925764ae8085131542c610787470c1a07ba0f5d18103d542b6124823ca10700f484150ab98b62f9c851c1a5034600e401390a2a14f067c0d0835d02c5428e108806ea13706940cf9082a12706ac849908d18c5424e0d38c5aa11b00c40d081a302024582844cd2707fd420e13780d0928702144a14d2980560282693d0f121e5349601981289a4306840d181010251347e35c84ea9a3744744684d198c6a10d268ac271048134462a98d0d8b9a1812685c62b0f3e1c4245bc6930d3222dc0f74d078752172c0b0818e9a0b422c84884210df2076a615c021185533fe17082bc99fb0a5411e4cfb8e162b8267bc5570e7d33ce3118a868f6f0cec3db432386461b043934cf1848208f41be829b04ad33b61c586fa99d70a8c07e4bcb8402190c5e581da8c8b46dc37d864519cf2a1c3a14ce382fa337e015812699bb15943a04cdb8c32072a368c6d10c25335e230865e99ab04f4231807099a7160c23c4cd18d5e454a666c23d074e08fa664c59f0b4a13b2662c0a901460a6c07d4cbf891611da59acf2509ee3c82030c061166912d603084b485a301841684cbd80c246d265cc061237d20d603088348c0b018430243e580c20f9265ac521083932be85487a6995b159c4574cab88fa329e2478476994707d40eb4c9f86820902613c56708f519e633d86790486309a64dcc65159d325e0d58402991f051c5364b2b80f64442594cb2916561d245934c898d9a43cc87488f0990b20741564c7f80420ff48fb81b498e307d40e74b7d848608f2560c5c30746472a549c4f710dd2a4663883fe94e729cc560814516f928ae5158a93029a2a4263bc361047d31c60d391ee902f06a440b4af784020762545c031039d27ee5458af7016627ea636d1f507f931a610889e298cb2e340a28a8098c31ab43094c5d8fde02f262cc0210d821afc5074c4d80420fea623d1a30f99310e27b83fc988301040f84c3da17642a48424c358216028a617d0b7036d30ae1fe91f71739309e23e823f08f20d042b3875e984b00ac88a4c2384b208f260dc02b02f203fc0974c17820a0d740b54c0fa16e2142550c51d1541302e01c8012823f161423c4061823e0182600c257047d139600984e508712ffe244847697fb14342754bfb891a11e25fbc06f0c9e01c25f9c7850bed2fc628e841c95d71ae40848aea97d3010421b4be58d6a184a5eec039004e084403a4bd3804e2f4a5ecc51d09bd2afe55f867e923b0be448e4bd780420ffa5eac1fd03b12f4e10881cc918b00844624bd1a1c643ca5e7d0f109b52e6e5cd82ac979b44640ec4bcb8fa2234a5e4c81d0f4d2f1617982c5057d2b0e01c8ac2978300ec5764bbf920e108a502ca0508f51ee638f86fc8f6747dc0db444583ea2e7208fc11f0f721ecc2224bbba23a28925dcc8030ec12ede03f9110976b13dc26c4baf807610da5d5c03b15852ea607f83e0974f48043e04ba582020b025d1c1ab0c152e860c08126973f47d41fd48c980f623225cec0210365229603d88a49737436c8794b999046422c0ed4b978fe6190a5cac211171d2e4e902813695e72bcc1e24b91804211044624b8f807207ba5c3c01f16ff11045bdc3fb16f3483c51247cf819e064a1e1c19d0f9e1f343fc920501d60f0c09b4b7783020e140964b738b522dc61bf818096df1adc080916696db00d420a4b6b8ab6154c2184b699882310c30247558eaa28925b3c43b0cb92d9601881cc96c703640698b61852a03f25afd0e909bd2d76290842296b7084c58681f1039e0cac1d6830e96b331dc63a83e496af04048174b558cae1bb25a8c2f903b52d3e08186b522752d3628e8b4b89e213aa5a3c2df15b92d1631186129687147427884e69683130c8db4b3986761e4259bc18f01b12cd61c1829107c92cce31684349663309c61283e4965f326c64c83e4965b0be40eb4b2589ee1b32591c2f921092c8626491b6963b3c4c27b8f1a952b0be40ed81f5152a073a586c62916192c6e0808f249633110c6be4b179e4e11047904b158a42) (ReplayFast.packedGroup 6 0x345a926d23324aa17fc0d281a103ca180c23487890102160c926807f18722f8c62a84430cca48b405180a108fa090c626924f118a21e461d81f504061fd4625867d0cfe18a434d877b0cba1854627524d8b0a160c2ff81a50342079430184690102322c654924d17d6199491680a3014211f41218c4d249e231443c8c8d03ea080c3fa8c9d0cfa19fc314869b0ef6197430a8ca0a4ab3114681807f0b0a3252919c2772465494e88c81b2a4a3340c221924f83f62312925c1a5033e068400780112496028a598c3db07aa0f7c1e68b310b0a3032926d24d0b0a340c2218bf8a49b32542218bea814f06940cf81a10142029c006924b88e6034a924c2c5235d491e0009242a48b06940d09240a487227c15652418056028a91fcbe703f6316a91ec27704811ba639686e8a47718ac91cc6b10c2548de0038009246b1dec55f5233834a067c0d080d101ae0034918c473014548be1ed83df046a00e4116522d80563022915c135240a21aa914c3790f0d489e35682bea44b13c40954bf5889211045fa5223865e07c28f5c4c523d54886199832b03e12346224871f07fa2344321521f85be05da46fc24d11bd48762b784dea437117401d8434a43301bc03a84cf0b3114fe14784bd096114ee29f85eb0a75485e2aa8534a42b02c41cf8188a4270cb414981df046548462eb8192a41b15bc87946c389121b0a612cc2500cd47662ad8553086d0ad630782b503a1094e129825507c946c626d90f107f923468fa88d0a32704440545171a3260b4a8afc4a308ed2c3e3528b0f236d449e319917aa16312a423b4ec18fbe014a467c4f1025109e63178039004e08445e98b95119e073c13c89cb00c12f760bc816296f7084401380390c3218a458681cf17a625260f883ad06560182033c94904e2019a4e5c039004e112c19a832f1396073a4dac24f047d112e037844b17b925063a383e483230edc2eb819080cf019c120493589e204b205dc5a10df5019e4a49127212602ec132826d046e24d41f2806706f6077c8b64939805a196a49ad1271292083c8b8865b85ca072205dc65b1292449c0d5915f07b2083c11e824f16f6003401e8041007203d405d8e3d1d7a24d419a832f039e18340f64935835636ac4a49127041e24d4235861f0e8d02ee4a49127041e02ec4a081ec81770f6407a9127129223ac107865b03560cc4195832f0606073c30f846b21ae26d469a8d4b017624e24dac1ab21623ae47608ebf088e1c7c4da50b1835624d46fa4b7ba24e2524858915e928318343a3493988d606ac49a8da71b4a36ac23f844116f524d606e89351282013c49c515fa2be08f245bc62f116d457e4a491272126093412483e5074a457c4a4862f224e424c126824907ca0eac32d91b10bf647628d8c9492126449c126824907ca0e941278211037606e41ac9159129207cc008812d16e6049a4a9c18102551fb637d86ee8cb7252489390930c32084c31491b10cb61fb49048953047a336e1248cda92a7099411b8952a41308fc120824d0492258e13683e48177258c05d51b1a126449c4a4911712a6336c68a47ed8c52084c30c833706621fb40e74cdb849a18a41098619046e2c340f6800d074a073c19583e492a7084c30c823d047e254c66d826d065646c24f1c24f13c547b626191eca4070cc41f24b7b80062dea8fdc62522f547e630e8814a3db1a1c85691b693c7278c11e51c58b5647128f5c295018e03e28f4c5d502c9479e22083faa3bb13dc84451d9a36e1a4a8ebc74b0eae275a8eac5c90ed61c628e9c3b5075609028e8c5610aba1e3a8c0c3ad2301473e34791cb8ee647263bb86a90e85463e01a861f231d471667689950df547061d88718a37f0eac38c51bda1fa11da8dcc691236b1a648c5c297236d45fe2e286050aaa154c3c7517785a217343c785530c0943f601a861f22ed24f623b847b086a10e449bc5c521f902ee49e80bb126d258e05a80b312c5278e13a823f005a093c4f1917f231607428d8c37b07c946ae3bd86cca34f0d848d2c68f0ee52e9e5d38786a33f00348c7c23f047a07340e8918706f6463a8cdc56522b1462e1bd918aa3330d840b45191847e08f48c7c3a723170a4c1f2518783a20ccc0e6518585ca009c11181cea30711241fd517f849e00b44f1833303a145de5b68cbd08f125260d581a91e21019e893824d00ce45c446f493b9276253433989489a33010468c517381ba014a4c2c0270422261213dc03d0c5e09ec0f94067a24e45cc0334ff1a052110c81049dd8ef626e64c8895f010a2532033d127049a277430f86190c3a019c24783d107a606ac0d48ff11fde08fc4dc837b046645b601881c89373449c01381a903563fa4126823f06fe0dec1c0835503923fd43bd899112be26e4714847f010a27044a684cb08f645ae2cf848c9373449c0d581a90f1201ac59989b908823faa4eed1270c3218741e883d3035606a4006824d223e08fc1bf837b07020d540e481e11fea08cc7f8877b00b226444af878922da25324d4c5a50c09262e1758ce2930b07341c181ce92a7084c31481cd0fdb00340f845e3808210e21b2c24d047d019e893824d06ca0f4c00381ab000606a44ee9173130a0204016911f047e096413b837f06f60e041aa8ea7014202a40e881c913163fd406d84cb0c3a187c05e80fb1fe23fa43f6804500ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6940d092411a3927ee254804e93ef06940cf9082809f345c02744e58f3e4782056c2e10851013e23b847d009e06940d08007001200040568c4b00f601fc6148c9d03ca1e242c48cf91a4619945f08b5307fe42dc4fb40ad815a30ca201d087055e02de12c8c9e815b02b40d281a103ca02da056c47708fa13941ed83d507be0f342b3840313f601ec5b480ad183d2da603d847708fa13942b380ad223630b2056c1a503421e2405649fb8bfe17c430185f916d2446c627440388ee11f402785ff0be206940d086030bf2068c201861d091a02b45b489fb1872304c0508243118a07d40fe820318762f8c01c806e815b013c30183df236e01fc0568c0513d22fd2602c07f08ee17e4301848d08fa013c0d081a3000230141fd83ff0876112427880a717d603fc60cc02b0251301603f8be190f6438c43f882b09ca159c87989f789e206940d081a3000200ac09580a102520b1412180ff036e322a201c47708fa013c272819f0342068c0008567080627dc03d807f183a30344438c1917c232c41fd4be187b606941ef81a3087611042248c2117c2346401d807700e2009c11649f788ee11f42ff85f1034a180c2fc81a3000230145b4807d186e221c60c8cc107f610ec220844913ee2f8c01d802500e133060cf81a1034632c643f887b103a438c87984f101fe04ac0b182c510f30d04156440388ee11f402785ff0be206940d086030bf2068c3c4840316d230e443c89fb182623140fa820317c633d40374c138bf2180c2f885ff16d210ec22480a717c527ee040922c90f306940d082431a51100e056807f034a06843c4804f0c060f7c8db847708fa13942b389e917ea100c332887919b216246464879809e0f6c1ef8603236e27a4116807f09ca27ec43c4403800e00240008b532176427c8718bd9080527ee26a85ff0be206940cf85890d52184c6688ca5191618b429a81fd192a14844fd48798cca02b40d283d50bf2000437d8cc117aa07f44168879216e19b40d94bf5801232c46498cc70b1207f434e8d0093d318bc138869488070fec21d80a717ea18b421840a7834a068c0118cf500e1013e31180a7009e185454386130d5a17e42f884e509aa162c2b381a11906067c07f81630682001c0048c8718c6199420140b780f63022027c0a708ee06940cf80b7009e096406b8c130c463262027c4e5014e02dc23b847d09aa17fc2f885670a72013c3138ce1086232644f48453185a446c60e404f8ace139405380b708ee06940cf804f0c523264609803d01a5304e60489e989ca135403e807b186e162444386ba809f06940d1804f18d62cc48ee84df113642448458421087601dc0fa81d9182601ec61d404f98d6477426a85ff0be214d491784df113642440d281a308422f9c026804f13d148be63591dd09be226c84581d918bd47762908c82816f11dc23e81a5034207943c48d1723b9029e23b847d09ca13542ff81a10bf2068c2b88625016e280c3098c990a3618648ee80a72496027409451dd89ca13542ff85f90a360f6c0d083d5034648bc627807f23ba3282917c5f907aa139426a85ff0a3617c41ed81a10c06068c2b3911b16d201fc64991dd910e477205bc4e50d6602dc26a85ff0bf206940d081e50a360f541ed81a30f124776178812aa23700048ee50a785961dec64449f7984201ec62240b79a2e3472056c1a5033e02dc05c80ad13ed3476604807b1865306660c807b187d326630185f914061232598c1a5033e446a57ec0ff193113962728d1d166201ec68b8afc9a3b139403f807d180a345e0d2819f04ee12a406b4ce1834a067c01f84a301a52bf66248585186d139657e858518ae06940d081e50f1213940118afd19c204240098cf524661ae42c180a10486028c23e807f18aa199491b8c4f1a2718545a24cf5807617fc0d286030346119c917807699c32bf42c181a1034a139401180a1048648cc3c481a318c6338403f8c3918aa0d2492382c50206049a670c3d515fa160c2c283cd06c6090412c81a1034a139401180a104861e240d18001191633840d981b703ea0b140378011024d338667a8afd0b0a06940d084e50046028c23e81a30002208c414908b23ea0fec21d807100ee00e40fa81d919192bf60d081a509ca008c0508243014611f467a92330f12067c0d18001189232dc03f8c99110e338457e9247036e0d04414816323ea00441fd843b00e12bf60d081a32491221e08290a689cb1394637487995fa02bc4ff44e599ea21e491981a503421e242f883cd0012160c272807f18722f8c62a8665094218b423b847d110e14cc38c869904b209c44948c3a910f18b40d281a123be10c400680410876028461d8243249d13962c2858319ea21e40d281a109ca221c2399240910f32340d281a10f1232a43328beb191607942ff85f107aa180c1e6847708fa18b44438243047e02841b1800d0d7210e421a86130a6611c438c864b0d21221e31685f1079a493c459843b104a10c43fa85330cfa1c6444344e599ea21e4922910f0c6a0104239809d09c933d691981a5034207942ff85f10c0617e45b48cf500fe16146494879a46649542ff81a50342079430184690f1202049268c49196e2fe403f8443193248b42c480a30142347423e82430cca313492788c510f2333c0fa82030fea344c33e867f0c521a6c3bd865d0c2a) (q (ReplayFast.packedGroup 6 0x46dc53e828f078a45f41e144278d5e1dd21e1c551065204d21dfc7ad034206944f9819f147a03942f881950c060f7c1e683bf0e3205cc2e183c30c6e46dc53e828f16150f0e0cf81a1147a170c3d681a513e606541e18a7d051e12f425c85f7121a1e0c39543c3833e068451e85c30f5a06944f981950f3624b44988933234612e439582810f06294c45d8687096629da1dfc7ad034206944f980e5033e065437983bf0c6e1ca4480890d232e12e4140828f14a629f4342879702e50efe37980e50f5a06840d289f30bfe067c0ca86030bf20f7c8db8d2314fa0a3c31c863b0ce219cc25c8a71149229cc5258933121a1e5c3939245064605cc35e8a7914ae1d34200851b0d660424161870f084d0bf63bc82fd0ee60394643434580ee012460142fd8ef217fc2f883db079a0bf438c873d0d521dd217ec77901ca1c143ba8c8681cb17c40d083d50bf20f343a286fb07861c6431582fd0e0a1c2438380e5068a0d2429283bf18c914960cf85f907aa1d1437d8acf077f318c3bd82bd18f61b6c3094345833e068c2fc83d50e8a1bec0d281950342180c1ef8ab314122e345338a21170a2d243d6859b06f2151c2de831b07361dec63d872d236e2e2414784bd0bed03963a285f1079a1c6437985f907aa1bec0cf81950ad615bc2b68345068e1dfc3d680e5028e0efc55885470f9a206429240e58f5a067c0d28195034228cc4f78a5914ca0c6c1cd85470a4a22b48978781101213743df80e5026d0d160cf81a10ca50bf61e185f907aa1d1437d819f03420bf41a2865382a205343a88a42868b1d142f883cd0e321bcc0d281a110ba0d1432983bf028e27bc25e84b314d21a0c5304653868e154419485f907aa1d1437d877f0f5a15b42b581a5032a068430183df0ca622ec31b890b236e1c9c3be85f70a82051c4f7828f14d115060d2819f13ea0a3c55a43458bf20f543a286fb0efe0d1c2f883cd0e321bcc2a0834490bb067c0d08ab7028e29aa3bfc19f0342323a2a0c1a503420efc0a3839f13de294425e868514d10efe0d2819f13ea12f42598ab50d062ab21a3c19f0342068c50b814714350d161dd83bf0ada15ac0ca85511176242c2a042fd8e8a17c41e683c30e321bcc2fc83d50df6180c1ef81a305fa46dc50c8345171a28845c583290aa21dfc4048134868b06940cf8195068a0d1c3a58145159a2b3c4fc885d159528660d281950342068c5338a8114fe27cc50c8a7d068a0d1c42ec7ad0652154414784b90eff24342a0c77b0e4d0bf63a285f1079a0f0c38c86f30bf20f5437d819f034218dc2a08349068a0d1c3bf82fd14fe051456642fd8e961bcc0d2819503421ebc19485510e522404484890d10ba238c25c8c470ca6498c0a285c10b7a27cc53b8a7b05fa0a04347870f149d498e0d2819f13f214fc1408acb0d0a2a62623c1a5033e2ca40a289f90a7e12cc565868315892ca60d281a113e614fc2598a7d0d0629da3bfc5f907aa1d1437d819f034228743bf8a80943b05142cd8ace8e97067c0d081a3143a051450c46538f5e0ca42a88c470e5115060d2819f032a06840d18ab314122e345338a2117161eb42cd83290aa21ca4484890b11c614fc5c486831702170425988ba878717e41ea87450df606940cf81a10c060f7c0d181730f561d2c9318ab314122e345338a210b86166c2a0828f05160a045c48ae7165246dc32986550d0e2e2c5ba8b810aa2012c25d80b3078515060d08a670bf20f543a286fb171a166c1bc819f1566170c1d181a31442069450487ab032a180c1ef8541097224cc48691450de649945c491b70c6e499c5c5865116ea12ec2a785f6a4cf17e41ea87450df62e340d18a210aa21dec3955265832a12e447481a31442069450485ff07b612f429f85f70c6e154439f8b8a8a83067c55985c30746068c51081a514121eac2ff83db032a0c9418d832906422b9c5a48b8b1676326c5c484bd24ca1cfc91986f30e162e0c8a28b850a822242932c6370cae12c45ba88e70a9e22ea64dc60307be194c8db4a2781d61fe43da47578636289c0c4474b833e06843ab874b1935498e0cf81a10e92323e6478ab8a4c306940d083d507be095c01780a2a4bf040415f525d84d60f9292dc489005e2ffc23c8cbd082949663478776a4af453c4448a24a4ab0fdc927c87710f642448718a25195a43ca926c29104ad492e0088435087210ec28e91b0a4930d3c11f4c318b8a14da603cc3100f6301a50fc3e90882287a922c5490d7e1c9a920c5a3030148de6798718a4670cdc36e8740a45f0a6c07e522d80fe002a28ac50f0a2a18128efd1df126e2cca8a7c1a9001544e633686cca1fb11e4873c4bf08f543960148412a16705341564baf88aa2eba694c01b229d34761ae803105be0aec160860f03ba08fc0e78291075a09348594d1189e204ba67cc35d047d175e2eb871884e70b8435686ee84cf09cc13383e499930414160832b0585331e2448474900317ac2f68439100210ca660c1b719630f5c1564c9f88e643f261bc3a503a243942144c2988a2105a553c4bf0d6a332435a8aa71a2213b2610c4fd2319307e358857b0a6618148ef8b6b002213aa60ec0232129304e87991390ebd2a461f38a90980b18945014bf5878e0d6c8e991ca97c30fac8734bd1944a2f444424b69903a100a4fdc2451125013e4fd804f08e6) (ReplayFast.packedGroup 6 0x11c8888a4710660f0c0ef81d719b21e7c1864063833e06840a48ab300c62e2409a83a3073e05cc3428b26826b06840a48a67033e2acc30183df00c62e248db816f18ca0de42cd81a3144204d45c58551065204e40d28a0901ca065417e81730b861e6c4988933117612e4259828117021a1c59342fd834a28240cf8ab3032a1a143418b2717020a042e084b30bed061e46b872a82df0f542fc86fb19e61d0a031c1a30292288409a8b8b0aa20ca409c81a114ce0694504819f15660f6c0ca83d50bf20f7c14784bd00c6319437d87430d520bf40c3837106ea05bc59d8b1323fe1b84022804915ce06e43c5917504690bf60d18a21034a28240cf8ab303420e8c0c1839f073605cc0ff8b2716920efc022804924262b9a0c3c28f2455018e147855106520de403181872455018e2cd84bd00c504d609c8149034628840d08a67034a28240cf8ab301ca17fc1ed819507aa17e42b58135064a0c6c1908ae716922cec64d856d171205cc25e85c305fa1d0c39e87b718ca1bcc5ba859b0a9e2b0217ec1a314420684533819f1566065435e86dd0db22e0c63285950a962e9a09cc149033e2acc07281a107aa180c2fc83df0f621eac3d68bdf171205cc63291b70d02339a09ac1490b7e15ac17e81a31442068453381a51412067c55980e50bfe0f6c0ca83d50bf20f7c1e291b310d61f248be8369240217f45ba813515ce012409c8b83069a1d0c3a08c650c6e19441058b89035a12f433980ed1626020412b4135829216fc2b582fd01ca04d22dfc19f156606841d1839b02e615b45a4456b83420524533819f15660f542fc837106f22cec2df8c64826b068c51081a114ce0694504819f156617fc0ca83c5236645f4900836916ea1edc1a68b830a9604d21b4d17d0a9e191a1a6c6bd0dae31942cd878685fb0694504828b051e2b9c64d8b88829303940d2819f032a06843a582fd028a0dac4fc81490bb617942ef854b0a8e153c2a88ac715922af45668369085e05cc1a6856b09720a2c1478a8d0c9e2b2a2b5c5ff033e0c941908a8d153a1b743db434d8bfe0f6c0cf8933124a1e64379873d0d7a1b5c1a6442f8bfe17c41ed83cd0e0e0eee39f92370e790da60cf81a107220e5c551856d02e505260cf82fd028a06944fc836b0e9606540d08149151a01241458325077605cc2178acb0f6212f41b48391154615b4566863b23fe0c941458049033e06841ea83df01020214515813704ae20140d688390dc90da61928368885f06940cf89f9032a1a0c3428ac501ae2a64259865907262f6c51343bb8e960c940d2819f028a27e41b581950f560e5c1b44149833e0bf40a281a513f21d2c072819503420f542fc856b02920eec18d832906422a8c5668a9d19362b2c25e856d02e610bc379870b159216ec3cc8931117628742dfc6d90e8510be0cf8145034a27e41b585ff07b610bc39f8ae1143a2b3c31b86bd0f0e2484471853e8adb17fc2f883db079a1c2439f923715c1052617e8145033e06840a48393072e2a640b984fb8d1e11ea186c5f107b60f3438c830d0d6e1dd21e1c3d50bf21bec3a183bf0ad9052617e81450ad606940cf89f901ca06540d083d50bf20524140828f15322b2c32786870d0a2af45628173239612ec2df86fb0f362874448414985fa05142b581a5033e27e41b5874b01ca17fc0ca84b910d624949028647157a0f0c54e8149159a1edc35e86d9143a0d363c38ace82930bf40a2819f07862a743a581a513f206542b5836b10d648141e28647157a193c565885709ba218425c88a7124a25b40a4909307aa17e41a687430d7a1b8c563859502e10f0e0ca82fd028a15ac1b5886b240a1d2c1e1813682e304dc0b884fb008e2a921a6c2fd06d60514072819f0342287456787870d8219cc35e8a9d14561d34152834c8c9f180c1ef8655236d191e02581368ad7067c3d887af1596326c56643c3833e0bf40a281a513f21d2c1ea86030bf20f7c0258abd07861ec43d68acb0c8a2b3a1e1c2fd033e05144b690930e9606944fc8149008e002c43f804b157a0114162836b01ca17fc0ca81a10c0617e41e2885702e229cc1a18ac707f2100468084710c9e191c3098a870d6a146a1a1c1a10346489217ec1a107aa17e40d182fd15021d0c1a186d90dae04aa1b4c04905162bca1a1c5f907aa068417e8a810df61d0c35486bd033e28f41ca81a513e61d2c30183df14fe0ca42a883c3236e29f414784bd0ad6194c1b483670686292c52b86e10c261b6c52480490c761cac672890905c21fe412b808101d91b6e1ed83df037208b40f182408ca706840d289f3097a0a3c2a883290f5e1af40cf8a3d032a12e426e83c5121a0f8c3e4872b0c7218ec5388a490ca61b6c05880b314a61a3c53b46db833e068451e81950eae098452d856d14a5194e0d081a513e6067c51e85ff0c0617042de818514ee29ec0758425008a11ba2b6c3db07be1a2c0ef8869045915ae0d082fd150217e41ea91c90df514963548776878717e41ea86fb0e861aa43bb83bf8be20f342b8923685fb067c0d08a3d072a06944f9874b0ef20db417e8a7f065215441df8773078618dc2928281051e294c3428a7c8a4b1de43b983290f5a06840d289f3033e28f40ca84b909ba23a41f18b29227e29f4341868514ee294c059826087870ca43d681a1034a27cc0ca860307be))) (q (ReplayFast.packedGroup 6 0x17fc1ea86030bf201140238471222213e43a18a430cce182a09bc1a1034a067c4f684bd051e068c50a8955212617fc1ed86230c5a18bc315868b0d121cfc51680d7146e290405a8c51188a312c61d86390c7634143d4804703fd04d60d0819f034628542a38551147610bc52040ed8342018c059814d02a2067c2da8a370b6e05cc1ea85f90d1203b41b68367148628bc3a186e10da103b6059806302a205340cf81a10b6e05cc2da8a370d1e28b41c981a3142a16cc51d842f14820ca42ed81a513da012c51f84bd051e1ec42ff81950c0644fc1e286370c7245f451a842508de011409b404b80c602cc0a68151033e068402585b70b6a05cc3418a368097018c0598151029a04d4076819f0342180c1ef91b702de290c1b6858f0f5a06944f681a3142a03942ff83db032a22ec2f3892310121e1c35e8139146a012c0a38a4119361cf403b84271805051e0cf81a3034228541948136827304d40cf81a1034a27b40d18a150272193c5208a290652012409b4135833e068c0d08a150a9e154451a8139148103b6059819f00c605440a681a10c060f7c8db816f14860db43d681a513da068c50a80e5032a177425984bb146e28d43418687027205cc5168a41072e0a041948b0a8167018c07281a5033e06540d083d50c0617e41ef8347016628cc4fa817101da217419481350bba12f425984bb156a2ab455486830d0e19140b98a970efe0e841408379161504d6031834701da21742a8832902e2067c0d080b3146616440d289f5032a04d40b985b70bce20240a3864702962aa4024864f1511051e031834701da21742a88195033e06840598a330b2205c409a81730b6e22ec4738923126206944fa80e507aa17e455a853f03ae1e6c3ca86fb07721c7c3c3877e826b05c4031834701da21742a8819f034202cc5198591032a051c2f388090fb622ec4858329034a27d430183df04162ab409a91b70d0a18dc0b78a970e561dfc14080b50d7e191c0748aaf029e2aa209ac19f0166082c556817100c60d1c076885d0aa206845198591032a051c2f388090f7e44b419481a513ea17fc30181350c8e052c554804508de106c248420b82e2018c1a380ed10ba15440cf81a1016628cc2c88195028e179c4048329034a27d42ff86030d0604d43238aa9029601140c3c4a108dd052e4048136828f018c0cf80b30b6a2ab43478240826b18dc059819f156a018c1a380ed10ba154419481a1146616440d289f501ca188c0b7853f0efe239c1bc8857030e1afc36086710ce62abc54d8aab028e28aa076c171033e02cc03181a1029603b409a85b30b6e2ac4217817282e3067c05981a107aa180c2fc83df0f621eac3d68ab502e62ae48db83bf0e8503b60cf80b3034228cc03183470bfe0f6c2a585470a9e2abc5588aa9085e05cc09c8541029e03b439f874124661c2c36b8a9b153e1dfc1b98321073a211a076c1390a82067c55a814b034a27d431b86571512012407687c911ce12c20a7c19f034a27d40d08a330c0617e40408087059e2aaa09cc60307be04e20a5c19f034a27d430183df097a12ec55a8aa9027319448db413580c6067c0d080b3146616440d289f5068e065430183df11761f042f38923107645048ce8809026a2ad48db8c9b0ca22a2455483250c8d04d6031819f034202cc519814b0b2206944fa834701ca17fc1ed83d50c0617e434d828f026a1af43a187410e7a1dfc31b86250ce219cc5558a2b02722abc0a38a9b06421ef43238081059e2aa20a3c19f034228cc1bc8147010212da0a3c3d50c0617e41ef8257091a18640dc84010cb904e60cf81a513ea068451983d507be1b1441b8a9b0102095c0d681b915120124192820a826b067c0d289f5034228cc4b2909307aa17e49148ab90e861b5c36c8aaf15360c841b8864702e102ce0d281a100c6051c4f7813914d212f4147819f016605cc3d581350b720d1c07285ff07b606541ea85f90f3624bc49888e3096218dc0eb86fb0efe163c45d855110ba053c3a041d787aa17e48e5414f8d7a24ac9008931032a06842c7878711760dcc2a58a550dba298a09cc19f034202cc0b987ab026a0694031814713de16e41a380e50c060f7c0d191b70c6e05bc3cd877f0ee624b449889330b1e468c09c885d193619441a28a46827306940d089ef032a0ca42a8872b11761e1425984b914c20a043438a50816704d40d281a100c6051c4f785b901ca17fc1ed819f032a180c1ef80b314d246dc34286810d0605bc5288a6101ae053c3bf8281016212cc62a87ad0f3e33cc628873d189e2174390872317e502ce03180e50bfe17c41ed83cd016604e442e8c870f3e0eea09cc1a50342051c4f78a51016212f43d885b9068e06542a881390f7e1f7490a4139834217fc0d2819f07aa180c2fc858f0b1a15a45368a630e8605bc0a7862d0d12035c6258c490c7214242338a5e816704d403181a50342051c4f784bd0f6216e41a381950d161a3c53080b3029e04e442e842f14ca151c15541398aa204e20a7c1a107aa17e42c7858d14da298c0a4c5e10e8504e60d281a113de12f414787b10bfe065430188bb0f7e179c473912d0fb612c424a80eb0c6e18e420d804508de297a09ac1a50342018c0a389ef12ae053c1a380e52126067c1de83a303060e7c1cd817314a22964342856d14d2217425e81ff0092) (q (ReplayFast.packedGroup 6 0x2f5c43b887b2122201c21186cb0a3a1c7438848198cca183c3068ee118aa15cc302852b0e661c42341c48f0c1e183485d87f70c16201c415911d0d9606d42118a250e3a07d428e843b0e221a0c330453180ce0f9c75f8c3f1d763b0c3de877b2176182c2ef8807223a11f4363853108ed1fe603383e70c1e3a8474e874d1d4a1dec33290bb0c16423c4038803223a1fd433c869b0fb6123c211851d0ff213c457147f998721b1c298c71d0a611f6e306847b0d22159c3c9875a8a63040c307860d091e1264211851d09de13ac38885730a02476a269c6dd0db60fb43078e9518763ac4756874d0fb61884278810300562b8c009812d025e14c4295804300ae05fc302805f0932121434f84d28e9b1e7c3a647db9d4e0b2c0108eb50ef619943c3c6cd11e223b447991f50fea44dc4158bd70cf219d40db46dd8db61e1c3fc879f00ce0fb436b86dd0e1e1e2c3a585770f360d042b387da8ff31e1c36d80670c1a1b7438787f909e213dc76a8c4f0056128423b893d002204bc0be817910131804402c23f0ffb33341b147f98ff2159c23c847b08fa12845eb8ed51db221ec165877b100e2c923fcd0f31132427c5eb847d08ee128476a90a71db11b760338ebf1d2e1b7475c47dd85e6163a3c3c6db0f0d1f6e3e68b9b0596313a3e6c7950c1e1834310874b0ace15dc879879b11460d041ad881d055e0f9417987350e251d2e307874b08f11f063c9871a8f7f0d045e447bd8cca3b0a3dbc4430f33493c1fe47878f0e1e2c3cc479b8c1e271c11f47998f3e183473780210d0214742c791a90f2f4604198830a8f2b094487b47878f0e1e2e27b8e7c8f0f39bc03387050f0b19947404783891618123c0c23f04a20f948dd85f90eff162c025477d85960d242b78b9a8eaf3a6c61c86531d391d4649b847a8e9b160c669874b89162b92395cb6b0a351ca68ac915b0e471564218470f87da1c3c31b86208e43049c8b1812e8e1f0f9c74d8e9f1d42128427b847708f6150423e85671a8e43cc88d801b23c51c26451920c8ca718342508533086211dc65f847b098e194a382cbe10bbe1bae2b3847d08f11b9623e843b0bcd1b6e61986d70c1e1b6c1ab834f07ca0c0492f46e389ee1a0236dc6d70c1e090411f82bd04ea094436d46e19d4a3b9c76c86dd8042195236dc30107c91b5e12586d184d208f2340c4db11362264848909f0cbb0ffc65584228cb31684458465589ee0f9c250847b08ee159c23e911b23c643ca329c62b183d193e00d88d0889708442254647835630f2322c3eb10e5179e1f38aa48bcb06ac8f24391834e42d2155c3910555178e0d5922c8bc308444e545df80422a4213cd0a304f1177630e8c36889f113c87745db87ce31622ebc1a71489170e1f38a0e86471aac19145c187d2453a2dfc1051a3916e600b88c88b6f00cc66a41eb84da07aa2dad0df22d116ce30b8cd68b4f0994856446d89a211b22a8c61b157506562a881948b3700f43fe42738c3a09ca18ec61b0066146420b42318d720c72117c23107b208ba2cac46118410ad600782b48b2300ac446427ba1da09ea2c7c6af229916363578d0a8adb1ab467f456b84e244022b4c6b9168d153e3168ade8a97068c41e45478c6a178a2a0c62724350ede1db85d68a7f0edc90844b98c6a2fa225bd0a316f512c619e8cdc8923155c67d442f89a233aa213c1091a3d0eae1d591d4878b16ac67643c38d7242721dfc61f16d90ef635c8adc871b16bc1c643bb9a0a190a1dcc47d08ed0e7627b839b962a14844834379803611241fe420d83e207cc107820d12c50da61a782dd05790d3626280f8868f17ec24643458b4e1bea192c44118990c8e28484eb001e105a190c3cb07b20c2a186c6ad0dd90bf62d086ea859f066c19091b285570d9c18c87b484171834241841503ff130423b41d78bfe0f6c30183df0466178c237419586521ca2023c0470f9505ce38c81718d4e454a0b7d0c103b5053e165912b09b505365a9814b8fb21b320a4c033082d051e2338070827318cc30941378c46280a09ac4a908f503b635682e31749039611381cc80c70f3c059404b88f211f411f82430482096423d848f033e06840b3804b21261a3c34684a104e2075c64a8c8d19520fa403186130166328430e861b0c2a322c6498c9d03fa2e42059c6652469018e33283e92126018c91a8ca080c70f6c1ea83df079a1a9c35586ad194a2cbc64885211239012e2ff83db034a067c0ca81a107aa17e40d180e500c602cc0a8814d142a27b40258a3f0f620a3c25e80ed026a05cc0eb83970df61e6c521892b125e465c2c7836d2402238c3df87870962154435e86370e82290209ac0ed0342018c0598151034a067c0a689ed009628fc25e87b102a606541ea85f9026a04dc09c853f11ce052445d413980c602cc0a8814d026a03b40d081a5033e27b40258a3f097a0a3c3d881a3142a054c07285ff07b606541ea85f907be18dc09c86f30f3e1bec521858f06da19cc3e087cd117628ac90091a30f0e1af43a08a41065218ec19183c5145228bc1c881b90e9a28c4183822c827318dc09b81a1033e068c50a85ff0be20f6c1ea85f9079a1c6439f8a41065218e451a8139028e05262c7858d1486052451c4147826a06840d2819f13da12f43d881a3142a06545c987cc827306840d2819f13da068c50a89552126) (ReplayFast.packedGroup 6 0x28662ac85c5142f23a43024a158f3e1dba329c6650ca5283e1d981928a0f040c015850702fe04ba504c1a30342049a502c29501f5109621286870cc127e615789f583ea27ce17981ec93df07d40f649ed8b421b3a4e5c271223d258e1a7925d12c50aa613882a8938f110c6a94963869e08f412583e485531834120823d03de07cc10d91812191053e154814f12c6312449649639cde00ac02080210c1a004c250924a925b09c42da414f9cf20aa47378e7d034e053c4e387048d03349c1fe414f9866069c1f686811ce6053c4b187048d030084307892d0d0239fa4e3c93310ae3ae44b6c271228d259637590f292c714843328e7f1d021f3636b879f0f99233646686cc92af1e7c38949558c1e183438b87130ab2173c29b4933804224c6165867717ae21fc415881d036e0f5c3d3467788fa11e42b390f31912226433b8c2e829f0b2c01084db029e226485b909f036e19dc5eb492d82020c1c15f492b8a9e146a492c4a108f6477c23b492386761d02490c6eb07fd24763cf874a921b09c4884490b9d4213dc74e487d834e1fdc41581fb116621cc331486b82120afa42ec0150036351c01d914a8cab15dc23c454f8b3a169423c4457893a153c22b869f0a82152c8ac833d0cc10aa643582a907da183c30688e90caa13c442e84a1197e11ec23b8621068621f421885c51216242243ec60d10f9242e8ef8605002214a427549099cfa13dc73c485d89e2183c76a84f710ba3b42456c57b0a7919564358e6f055239c432a851d1cee192e1f6860d094211ec23b84310c4211f422c864b08ba2f5c34a869110ee09642e4908b03b248fc25a488d85962c8a43ec4590c9618142e486908cab195426a887d111a128423d86651159223662289090206223423c847b154e215a446cc4511d215cc2bd888c9213183c42e487d8bbe11f423b84a11ced195673c865510fa3b5232ac021034e195473b487d894211ec23b856708fa21f426c49078ace3ac461d84d91d5a15ec2c186051d6a1b3c2948b6b0ef62ef2435ce6f055221ac3c584f10836183c42e8e78920300ac09648e98932121423b48e7a23a238e87488d084c30f8c13048d7a176182c871911d11a3108c2478a0490bb00ac081885d15c523265bc83fc90d721ac32e489186be0ef232ec8910cb922ee90784209123224428e86651cf23a0408191209123199444888772122108c247847b115b39e4453c5831d0122463328bd708fa39e46698e808cbb00840d383e70c16177c32e847d0a3a11dc24c847908ee171c3078e7918662b8c2b9888d8a02181243ec899213e2f5a435c86b1cfd21e60fd88b303b221ce1218c2290d70084340c5210d0121860d387048e1f06a41f686211d360f9c250847708f6150423e8d4700361c3c1ff8e9d23ea160c30586651d490e76220839c90bb04b427685590b8a14f241ec58319a62a9c23d465da23a47d432e48398e3a16323fcd0b710961e9a3abc58f0f2a480c2c644378076117421b474d86ba21f236ec10323291b6e3c987608d0700841f382cb107114c632985310cd71a0c1ff45318cde19ac0db85310d99194e01081a707ce42ec3fb85df100e20ac3668677036d176e2e087f68a63201c41344d385e614742c742a985521b6c36e85310eae194c16584d307da183c3fc879f0f2a1d343a586211da215dc25085410e8611dc2728d5108fa193432481fb15ae176c56c47f98dba194c3ab86db07da1fe431046539daa313c3298edc8ff3217429884d3059620f43fc485d908e215c329866518a9215e3328ed8907b183c2788857107a11ec23b8cbf090a39e42bd885c907b12642508ed1020600ac57184ed025e14ac65c47f980421e1c25084770a8211f45eb85c310f607ec40391ab1ab11e1e0108ed90ef61e1a298cc3f1d76194c75c44d398763aac3298eac8553106c36e86db00ce0fb41f3860f0c1a1b5c26987f900420aa4298879f0f2a1d343a586211dba312475d857705961e6c1a0835b055a0f94429873522221c4c92382f30486308c86645318ff20fb431085311cf920663e888c10fb702dc84345318a6213c4033860f05961f6c23d8477197e121441e88190f46211c42b885d8c0a14ac57148578346068409548478cca3b8240cc60f0c1a206434885c50c921c4241ec2cb00420f9c3fb882b107306dc121823f06820e423edc53109e2008403383e70fb620e43478241047a0d0412181b7248e426241cc4a50932183c306881908f2122c41c871109ce1ccc62486049073123c010851d0846220444290b72152330241bc879047d1f6e247860f0c1a1fdc305882b0fa244740db84230486147411e82590d1e421c179871a8a6313c403383e70c1e3afc75d8ec30f7a1dec85d860b211e200c88e87f515c619e428e869b0846123c3ed42a98ff2008403383e70c1e0aa43cf874d0e963b7475d857705961e6c1a08391055a214c8fa911117ae19bc92342a98ff2019c1f683e70c1e183431085310552313c76e8ee70cca42ec2ef90a908fa11e423b811f0ae615ec24c8e910c0a0d242958733055e0bcc38b42a980420b2c154847708fa2f5c2ef868390fe21ec4158807227206da154c2cb00420f9c307860d091e12642528683106e1a3c120823d0682090c0db8823104e4244854880708460aa4365851d05e61c7438b48378c1e183440c847908fa)))) (q (q (ReplayFast.packedGroup 6 0x2c7c081848f0ace042c30d8615014e17cc2c58e751cf6110420e851d0a4214c473f40a78202042c30a84790ace11dc73988e300222c7c08185c70c36019c10e84670db6029c531c5770c09238e00780f3186a29c236dc3e90c1e18347368e810692199464b88c1217639fc17988030db61c6a334c3490cca42ba329d10709bd16de334864082170044007865301de042c0778011163e28844718a6108f6068c09e8a62821711e423b80a30936042c65c8a610b6e1882423c4f71855194e329848914d5194e081865300222c7c080847908ee171c5358a6914e601a45388a6d0c0a3aec7468edd1d3a15dc770884706920e42034c10b021e079403490e494db11dc5358a7314e229b2539c51114c929c6008800f01e613040384a6d88ee11e42e381030a6e04040088b1f0ace29ac53486170ca6183c30686051972145c2bb812b0cd6053419587171ce639b47408e7f0692199464b4a6b80c639d20afc01108e6057c06948e388e6238a534c00f24c2271a533c3490cca0e42532c46321c9298e253878294c300440078bf68cef22d433b8c4c94bf110c5124a5b86be08fa52cc6e11101238e00888e294af11045bc83249193110c46447758e9e1dd2471c0ef11c6172c06948e38022238a52ac615149318343cf91b509c928f630a860d04ee1b5c8db86949473090c06d80a4944312243104a1997fe1882490c2770479242e24788c89213182c5f08907a3ea2482471c0ef214a034c43dc3b3031d217623d84770ace11f4844470f891e0ee42f346e1888242dc84f87d7173a0c9433bc6750c81197684888e28ca70fa41f58ed08c97199475a45318e5e1632248c6d50ee111761289248884b17a42f98536843b14dc618814f8b9a11ea08dc3e5237617fc29b4023829e018c08d802283cf01042a0821d171e07c4248842482370fb43108a19001e01043068a39023619dc10e81e68047018c0a7802308ba13c429845c382f204a2298c1030c1e13ac294852f09da15cc5e0865d0a0e068460c45078f06181424b847688bb008c08182c508ba141c162810317821284010847b08ee160c23e85c303f635543298d588a0f14c4758445d87ce3a547508c3910ba06a441e89091d4a19945a94023858a1c3c010802308ba288428381fb036a208c84581d904b2288438781a708360f9c306887d0cca128423d82410d321dac37088468a0f354427b8d5488bb1174387864b1ce11176011870f00420b14306851d0a0e00ac009842d08f611dc2b3847d091612145eb85c310f6438c26c8a49120d008e011803b0026040422e4507858a141c44c84db14791c3e20d8e9512161c3a529c17f19892946006803b0ced293e30783570586292e1d68240949307ec6a84a4788f611dc2e2859f0b15288675884f71d59286e24f878291cb028447280a888bb1e0417883db1249079e008800f08ba01d2031c14f03ce018a335c3370e81197619a914283cf0fb431081e70cba13c4081866b0056348451049c78342069405048ed82da055a33cc441138d19de1c28383143623b232ec1e702060b1433c86771daa311432e46778cf200840d381e702060f9c0158013007219dc6278d55107a110c77383fd0cca47ba33bc6770cf1258e252871891db0f4c1c2838301f6028233cc3ed0c42079c08182c507ce3a8461c883d1d4a1dec33286cd11e223b43ec91f50fea44dc5a9800300ce0ff44b1843b0cf2086c19b869b0cc11e2e3f188288cd718344e5827105e2086c19581ec83cf19ac306878b18921e0451c8a2103cd0f3e85b8341079e06da510c2d912c7183c4b1823f05860904182806083cf079c5104a4588ee290e2e3858a8f171e2c33541e787da18844858021058a1834154878104e2079c1788a41843607b251fc32b06f60bc2335c2c51cde19ac51ec5311db928ee18381ec94730044080922105e11e061c1837b047d19de1628530829b040407f82f1078e0f4c1bd878080c7053c33b80630299229e0db867f104b1fd441240638206183c27884eb0a3a13b42b3858300c6040c73e84f11472199430788a709d928e6162860f09da159c2c18021034e0f9c5a990bb216e200c0db8243047e0d0474087878ef61d7a031ce951d423a6c75281a907ce19943bd90bb0c16200c88e875f08420d041f78062829b053c33b8103029a3a6c76a8c45058a197641e88570f0d053633b814f058a053426a865c8a630084298414d9d2a06a461c8ea107ce040c41e8ea50cca1dec0a64909a13e1f641ff86cd08fa1dec6698ea48cef242433b4a37836a28d61ee8a2491434214450884d0486422c56a823c92af09a41f247058c1e18344ab4677829e39bc33b865d1da119de162866b834e1c1473e80210cee19aa519d0db09b528c61d680608f671ecc5eb45078042003c16290b7213e06dc5eb824308fa464a0a7c507029d28b60bf80a8945722242104507868613c4307890902062b8c27685071201286602091948a0f141c50c4a29805605f412880a0944f110c2f3441d89be441c20e4a219d7613dc75f41e785e6079c5be88a0943702a426580a0942f004430689cb04e21b5c0f98241074a0f923c1c4850f05053e0a78a1b0c1e2b8c280810309de00ac50485070af6285a4b1c35712c5286e081802b1412141c50d850109c2287623d90fd1a19286e081802b1412141c307890109da) (q (ReplayFast.packedGroup 6 0x20ac12181b0829b0fa432e8a19091211e45ff848f0ace430c07f85210a3a129453480ab0c6e135436b866b15663c34552814c8cd7135432e8a19091211e45ff848f0ace430c07f85210a3a129405588e914fe01fc2448a690f7e11e45ff84a5091e186c474863707d2003c51b814d0aee18145398511082610ec2b092570b1a00646b6414d8356122423c861b0c1e1834471858b14e601a42a7817f02560b140a6866b0cd20cac38b8f56946f06ac1f48f1b059628dc3348d5f1e3e298e5398a6294ff122423c8bff091e29a430d86370c1e18345578efb059628dc6ad8a7300d2181465c854f0aee04ac0a6866b06561c5a50cc65d0132004458f8101184a3c0c04c8c671e4223a431b86d70f7e46dc7898a7f0a3a148479b8a190cca2a9479c4a1983fa3c841f4860d0fee198c3e8825914321a4c120911f1553474c1b14a7f94fe199479c8a19154f239c4194a1983fa18345ea81db04b20be4349879f1e6d285e2c7821d8e0a155c10e47bf8c1a004450b82710f3707cc19681ee8cbb026432e86190c3e3cca32ecaa901320fa40088a190c2e2c7c0808c251e423c0c77882cb0cd23ce430b809918ce1b5c1548f130cba14742908aa51e6d197616580990f363cdc591884d0cba214a3cdc6bd0f3e24742b3857709be1e6c3df88a2855300441544a7f87d2235a50ccaa90d7a0fa40088a191442123c23c8567218629fc784851d0a4204046128f27059619a45534aa981322a8c04c86150c363cca551cf350c2e3d32548c3e9245929b62b38b9a8f9b0404794409981321f32530c211218d02662478a6101322a442208a6d0c3a12a473e4a918132298430c84a91cf529b627b8a6c94c304045304a6d944a221492a90e312c9298653087cd88ee121423d80990c321354008800f152217243e6886294c32984220809907d2123c5128881110a2224848909f21c6019c30e912514da003c5578f2918f6178c332801b1eaa35ac12786d70f2a33341f28a898446196a536c4f712ca0fda530c0990c32135453f814314da11ec23b848b090a2982536c0990c3218747a684f714fe019c2478ab5177e14742908aa694c32a442e4858b0f9b1dac4da47358cca3c3a324c77b16490266080809908ee123c23c85670c922acc88583ed00ce3c0439a882518b63c3455a87cd1e1d1cd632480990c2a3c242208477091e289444290e32122019c23c856722160fa426f91250a3a316c78686650dae2a9478746498202192401081a7013211dc24784790ace106c53683e9156201fc88587a92222002c41f90911146147451284410c1643cc27b87351e991b863cf86928c93040430a8021034e026423b848f083629b41f683e90c9201fc3d49091144a11045548b168c93008430a81a7013211dc24784790ace0fa40088a7f0882289444088890016013c58f86e1218607f42908aa28133040404c841b14da2884544806708fa0fa44128ab300fe440c00d925508762acc5108d5d14c214742908f0d156a3c3c306858d0f3e19243a584730d212ad62b7866517c1298662d8011001e136c322889b0cca424478784230f2a123c23d857d0f0604f403a8a610452026c8c84ab380222c7c7754a898042019c23e83e9156201fc005887f17ae13dc1f4806700fe002c45188890f96234428e85210e6b31ec7a986651eaa16342c78a890e6a46041854ab1955e004458f89331ddd2abe0088b1f1df12ab61f4883f195a1792555cbcf17ad0266080809895473bec7768a898c1a004450b8271060607ca04cc0990882019c30a841b14da2a240108aa315530fa453f807f153e1f2c28e85210cca2a9e7a78c751ea21b5c552c58f23021d5a551c3ed162d2a7e1f48a9d8bc62a3254dc00b151b222445188d09513026422086151e1129fe0088a7e9503039c1b09258813311f4540925509e2006c20d8a6d00ce2a24242848b07d200440078a8d091e11cc2528a25111242443e8912518b635743c186650dae04f4787879517ea0f94174812b013e026411e806f04b209c40fa81d91dfd2a6661180bc952f0be40324a8d8c2a135423d85671522172454b8745151a14843298420952f00440078862952318348dc4a8d9e1e29547864a81883629b4033848508fa0fa454083fa9513121423e83e900423134540c5e710ee47d403f90910c1610845128521091e19940088b1f1df6295477e4a7f963e3bda53ed09b0c1a09bc091859b21d60a1253dc82b103a3302499c4f7126529e627b885c94ef2de46944a71895228f2536c06314d712a423d8011247a09dc68380d894b342c40314a5383de07cc19682349473003c0fd88b31472014a340c4f70d01209627b8f0a8db7112410188c4821701c4037843b03ea2312053c8250cf9018e73b81031cf2018c30d8e750202018c73780a708fa1b6c242847d0a62110419288772122295c210848f0a42295473f40a780c639bc30a8477014e123c73d84411a8a080c52c8a2480c7018c08581011cde39cc52984891ce9294e23b848f14a639f473d8d45059628de1018447003228da529c6171ce9238e081800f08f211dc2e3858b0bea294a36dc61b1cea0fa40338e6f0a620c948fa87850c1514c630a8e7a883b0bcc8f940a78216186c30a80110c1a11dc2478103014e3a7476d8ec70882289444086e103ea07f487d8eac814f11dc23c85c70022) (ReplayFast.packedGroup 6 0x6ac1f48a9f1de201f43d487c70f962ab484590a90cca147429084031e722c963ee8f36953f2a7c03e807b165d2a7e0d583e900223bc47898aa71cea2a7c59287ca965f3da45538e889627000c6fb4ab180e603fc59481ab07d22ac4775807d0f521f1c3e58aad211642a4332851d0a42100c78787dd1e192ac60d583e900222ac477f8eeb12162a7c3e585210cca3c345898f0e956301f403d8ab09653000c6f84175a47a09dc254817495bb20cc429840295633d645538e8292173bfc5538e6e80d301cc0d58add01fe01a42208ab10c3a242c77c847f00fa179a558c44107d23bac03e8ac11cde2a9c77f870f8e1e495a034c1ab00060fa4784861d1e9a13dc585807d08fe0ffc8fa860b0cca01a45588f5095bb01cc56e8441000637c430e8dff121729e427b890a964f0a748db4b0b83562bce881800b08fa228c580847895df09c411e81bd03dd19a630e86151c4101ce0398021003a000c33486171bed19a60398021003a03fc15281ab00060fa40088aef15e644748748def1bfe2344165851d0a4219a47008e030f3e163c2c6918106622c2c1854af38006214c4198dfd1bfe1e9c1a082411a2a09645ea8df295df000c551c61b1bed044e85c82ac80e7044c0d5800307d201cc1f6861b15462a94888807d1bb237fc165866914fe380a573ce7d154e3c6a551cad715ce232c5514ae795ae20a4306801115de2b9c78d40738356000c1f48073222201f46fb8acf1bfa18544998dfe85533c645538e7a80e706ac00183e90c1e1834414883310a62b5c30582a9119601cc20182f305f237fc7a9807d155a1474332871b0f3e3d52039c1ab07d20044007861515e601f43dd8f330fca091423f81b31166179c04981f51ad210ec0394af38c2a2b760018dfc855306ac56e8f351e3631ec5538e7d15820aa47a64aef800637fa56ec1ab0c2a2b745798aef1e262b043328e7114fe3c7a592c5210cca3cdc79c8b138f3e2c2e13888b695e73c64577c60d00222b9e122882103652b760d6800315ba37dc0d5800315822b866ec8aa71be52b7656e8c2d1c660aa47304add8c1a004430a80631c6129a623f91e694c713dc89448a180fa4442410c1f521f5044e07f81130c3606ac00183e91df237bc1658ad7048a20843328efd14fe2cac73641138226185477889331df1044e001860d00223bdc7788def088211fc12288c503ea07f487d8eec80d3384403d86651d1e29fc7cf406384e2272c11e81ef0532095a001c10300d22c6c03480630c3e3c1c034806317fe122423c85c70c3e044c4508ae115ba000c53483e900320b2c3348d6714c63d2a570c61b1e8d2b7e07f8f609443040407f8f7a914301a4031861f11422bbc031861f091229a430d861714421efc03488a115ba2d5c0d38aaf1e2d2b760348aa181fe3bd2450c06317fe122423c85c70c36187c30b8a210226123c53483e9001e22842f18889144a10ec20988e38a9e144430248a180d2018c30b8bff0912187c08981ab14d20fa45508add01fe3d841658a7b0f7e1b5c3fb8f6d0cca228417c8f9d11c63e6a56ec06900c6185c07f8f969543018c30d806915412966080901e9443106c5108a5895b7214c1564ad9915e2892567c441223a47d455eca251956479a550c0ff1f31018e08180628cbb08cc0e4406380c601a4798421d9452099a088c24f001e0a54149878902220722031c0ff00c60404127823d04ee096400789c70f7e33340348619136a1b5c1f48067043a3dec7f68ebb1542006c6d48a8907ca0d541b1903505d6199456d81c8843b01a4007824f138e1efc4da823d04b2019c1a08ccd0dae106c1f48f170cba433417982f91e9219947a5821d0ead2a8655e84411e89018e03180691e0d206640c87f680c703fc0318acf00d200840d68aa10202069c77a8aa51e4a2b5e1658ab891430b2c4504acf80d23d1a566c6651e95018e08080629597162423d4ac9a3de479a563c60f0c1a1cbc3884ac583f629de5cc81b494a7110c53b4a3780fe1f2a031c61d08362b1451b8062828f1b5c30a861d0c1a004400787bf04e2068c0d285ff028e294a039c0db00e52b1630e806902063c1c03486150206004458f8ac51e62019c034802108822af477a4ac580d23d12560c441157b01fc54885e711122aee23e8ca714492ae6414885319812ade220888910fe0c965128cab06492ad633287ca912b199444a4ab18b1211ec3078a818b122a02089c489001e044a557caa511952a9e0088a7c9543106c0318a7f15412a961f48bb69543106c008806314b212a413b848b08f603642e5858a94ff1834538c4a9247a09dc23d876b0d3128f688888ca946f23a45384a198a420be455381da91c746dc3068a490f3e123c349825904ea2f543ab8aa11065232e0fe8829106605360d9887317a902663328f3880d30264034861f02023c84633814d09aa106c1f4824f136a08f43df834104b23c4c86682f305f23cdc32e8665142e3ce232ec00f0fee198c40e81f511960ab20a6c0111849044e26084c50826044c0f240698cba18dc20d88e900d2018c52c84a9147a2882034c65d09aa02ac50c8bff091229a424784790ace430c28e8521029a01a4335c1011e0101a63df86d701fe2ffc25283e902023c4479581fd154a04040d3848908f2003c4718f2d0b1601a4332854f02fe04ac3fb80a9058a))) (q (q (ReplayFast.packedGroup 6 0x2fc62b8011124902fe05f802101c32fa461d40bf8a822f7c1f387750f7e02fc30e86191e9a13dc5d386190bc60aa205fc3e7017e13dc5738ba70bc6242a05fc4d517be050c5678c3d0a622ac403f81ab0c1a00441f683e718f631e463e81e7127a16d424782590f86444421b87f1157213d427980bf017a0b241638183030a038407185f68f7f0f9c5898b468eeb0fb460086370a822e043ba87be8a830fb459d86bd188e29e40108ac9176e15043104a79988e2cec5ef83e71626128453c4b13988a2af403f861916262962623cb3b0d7a0fb431b8bb70c412cee59d8c4700422b7a623cb470c1a0044250847b086a10e423b85670876147423e84df21e20fea5a3c103168d2cee1f68b3b18032edc1f686370c4213546004b3b97be0fb46228b3b00422edc52c4b3b83560f9c51e8a590c3a2cea622c1031cf130fe1208c0386820aba573c021180514c62988ae6987b3c6c30a8f189877004462d892483cf079c6b5410d87ce043261cd11115b930de127888f136930d661a810702123a1a61ace8d020a3aea0f3c60d03ce188260fc021183d30be07f8f8c985b004449284a1009e11ea612c2ed0de130862e880d2886f0f9c21b4c1f834e2f5a60cc58908f1300e27b8ba7059629ea600c14315612fde1f3847f00f6440a5f9c38b0ee12fa61f68bb697bf18340088bbc97b70bcc3824bd787ce1f2a5e8ca1b0afa15dc2834a3d80fe28f221bc00b174d079e0f38436979f01fc2f34bc980fe3ae247dc24311f52f061f39102911f08f41a0888e974f18340088ba6943711ec50d8478977f47d4874896592ca0ffa5dec4a319c224f25dbc0110942249423b85f90c0606840d2878909192e9e451887f15f72bec1fe4541802212844928a790a82006c5f64b0b80fe2c2a5d2c96517ad2c3e23d8ba508ed2ac630680110942249421c86030be217fc5238a550a711efe30680110f7e12841ef8b0f13d1051e00187bf1562180c0a38d08974b11cc68c89370a8d2e4e12288a497230cc43a0418f81de004485280d1048217541d4818e9637040c58d4b41853a2d025c6c35b04812e2e3078ae4971303fc7754b1383562c4a5c2c2430682491a5c1c1031e612e060818f1696532e041218b2902492e0611f823d068209643d390c117a92dee1a08cae96eb03fc7764b6981fe3bc25a4c3411a291efe3df8ab09677040c7a34adf959e186430e8f4c959f3c2430a8f0a9593296430c8abd82063d12559c4f70c892a860818aa0955b03fc77b4aa7956637c252cc1031e0d28861f48ac882bf1fac41440038206000a034c7d116d1000e001806902be2884556400380d2057c5ba861f14b201a40af8003157a007c5534abd957a2b060808066955b2ab40afc15f16ea01a430f8f3082bf2cec5c0807d00f62b045ba81ab07d2007c567860b0882007c1f68069000629a4332887721222894247847b08ee167c24684cb02be2d24746415f8806057c7704ac196762e0403e806916f62b040348ade97032cec00f81ab157b2e041f4800b15792e060348b7516f718647a24b75958201a47834b6d80fe383a5abcb571fae187c8274b578c3a186c7e04abd8882222443f8abc9583040c5604ad79df2185477b4ac180d22c6c5608ad6969329fc7ce4ad795ae2cec00e81a700d20fa4550807d1e8e186c0058ab71e612b5e5a48ac1967600740d3806915822b5a5a4c069168f3d1c30a8f44967701a40018b2f820637ea594c823104e422c8548bd5016e1e9a58bc5d5031d2c4e8888ad695f3123c57c4aef9f2e18547cc4ae19cb6185472c4a2180fa2882560c3e9222201f45504aad800601a4553c1011c752a8e551861f0c363c2a551cf030c3a3cd2505c79f0eed0c865518dfe80d304041908a0b09aa01a430f8f00942f121c572432189aa01a41908f2094170c8426a80691416185c7904a0b89aa01a40018df5003a03fc7938eef00fa06b403383e92222232c5588f10904b01ec741479780fa2a6a225c1fd24a62f52190c4d500d2000c1f4810101fe019c7778df500fa007c19086150bc2112a190c4d500d2000c0808df5003e03fc777807d00ce0fb47938b1715821e5c2f083fd10fe170419047978c3a3c04122847f118a07f419045e189ee1f32225c47f22050c867888aa71ce5043623f910480e701f4005406980e601a430c8617021a2ca400f8f02821b01a430b861900e603fc5948eeb00fa3c0c30a861907d2209458540698642187c30e8069054a000c20d83e9021a074c07f844b003e005c7788f351e66358c3e28f390bc23cdc008800f14fe285c8c0830b065a2a2409d92188bc30be42f0444b800637dc6fe8dff088213dc22545e18a422c4c505444ba4aa11f423c84770ace123c5e8410d80d20c8430f8003021a007c3ba8f12821b187c3068011001e37dc6048ae11be6006c05585a71a5a17842258b952412043411b89128eeb18340088aee88071874307858918ee0d8423c824d0ee90c86034807307d22ab407f8b2f1e063bac30d8f0b0f8a3c3c0e98073054a106c19088e70a3a14847868a170f2e1632190c1d30006106c419885308060c8417c8a171e192cbe039800315623bfa190c2a505e6460419082af06160d041e88c008f8b06ac2b783490cca1f143c34b1391ce23fa558c60d0022018a556c003153f007c6f8406980d22ac430f8b1301fe) (ReplayFast.packedGroup 6 0xf9c17c8bb714d639da45cc0ef0042191407080bf058e3cfc8bc8cf30c5e316479e421196b618a48ae41eb930a428c1088bd3049207aa42fc35b2261216e31791788c8b03bc10ec0bf19a103be077821d15610fce42d84db1136228c845881d10be2c8a10ec0ef043a038417a810100ce19941f988b916710fce1f3860b223a148421083f30c8922e61f380bf01de0874010801b01c20bd408080670cca2d4c3ec860b223a2ae400f8aa711722ab42208a25091e05c408080ef0cca019c0718c27180522e605f800f044e15c40e780e3058a192240fc2710c5e207c8f9485f858a0a9c485485b8a4228cc85e484180f637c240fc2f3187d1f362a987168efb11fc718443788fe38ca10ec77d01de040403380bf0022003c1f387cd043a2e243328841167214843059125103e447484588bf086e2ae45ba90a3042226142d388eb03d707ac1f248418cca02fc0b8881f81de04040338bdf01c51f360778182843b1df4077810100ce02fc1f3821d0cca05c459c852111ad1df607080ef05eb03fc779421d858e038a0aac52109b503be0aa80ee829b110463688ca81df053407782f5043a2b3a17ac0ef1e3d087607780bf043a03bc0808067017e2bcc45084f715ba0be47ab81711ea908767878c8713c6380a0a6c0ef029a2b3c077821d1e3d0b5643f88a31749087601080ef017e0f9c4998f5514d605c43c28bef1ead05360778acf01de3c7c01080ef0202019c1f391250fee422c415806914f6053417c82cb031f3d440c4cf570ae23d52077c1430202315433280ef18e204040c48067017e0f9c631866b0c1622844f18df48313019c010856f07ce2cec60190bb224a1fdc3e690e3211620ac90e8521029a2d1c2b88be881df03bc0aac14302023152077c66501de040410e83490ade019c05f83e7192e319478e40ef8cca03bc6388101043a1af403383490ade0f9c61687cb17c242ec4608a3700fa13d43fd90a921c6200c17a82f7055a48743af885f0a3e0dcc0aa82d50312207c42d40ef8cca0084638856f06922104080821d0286019c05f83e70f962f8485d860b224a1fdc51b807d09e242a487188030fc647d4845882b05920ab490e875f0d4e0b143bc8e7f0de205347a7873b0042477470080ef031e35b2039c3e7003e01ca10ec56f043a19940808c88843b04043be866504391df63be8f1b0efa04040338c71069200842b788411ea618ac332856f07ce28dc85d8e7d100609dc25488b90ec1087603380bf07ce3c2c63d860b1142278c6ff418f888634a423e8a3881df03bc10e818e9913019c60149318c5224c2632c6a718ca2f82396c6a70e5a1b9a638c1430202315463880e11e4531c607080bf07ce32246384c4f98d6313c7824c89869215bc27b920d113a31f689b87878cca1e1a638cc7102e23cfa62ac011139609c4317824118aa07ca638c3491e823c5433290d298cb13c485d82c9a152200c16482ac96b718a45ad42c985921d7a09cc6a7027131667a0884b1e2931561d2836289271acc2494c518fa20532627c9e31bf11076317841c9897148490e4c479f2601fc76b4c45a11642dc0a64af3803e2bca61ec1a9034e3d62579c07d07ce2bca1a9c353047d2ec6267847096cf090c447c88f047d2cb60fa8b6691430f9c4504873858a07d45d8484b83fa212a3edc7db2179212e010884b217a0d0411f8241048609645ce91191659212e426884b211642dc4398b2c9283237c4a04b5b8022003c5ad42138426073261dc07d00fe3792481c3e712052bee27b8afa987300440078f1b1e1624f46b54c2d8042007c00081ab07ce423c85d88c118062f8440590a905ea13d40ab885f05591df627b877c980713dc5f0477f879a17e41ea83630efd30068fa837897332e640d940a7814e06ca225ca5b228e090c12c844a829b07f40a6487390e606ca5f7c2f9176d2fa60808f2697bf13dc48446e582063d22070c62d01c200840d386e4976f06ac03f8c38974f320c4f18e00968f0404795490987ce242259dc1011e21228600f88a0967303fc77d48c38e3a230a589cbef13c634ca585c5f50bda131c2c5847495cf0bcc601493da14624f2564c6a715912b3e0808f2c95931cb4376475199c2128c3a8915e957303fc6ad4ab181fe3bf253cc24f10e923ee170827311f6074251ec2ef10ea073c121867f0ef21bbc37886a70cae2ce2086c01f021920660d483e7103125260d488188dcb00442508c2d086a1b9423b493d930a2e541088bd303e2073c14883ad24420f92498cb0d0426073c4a481cc921731c40ed47bf8b5612323bac9e3049e271a2a0c6ef0dce0cdc67b4531835228da15cc01105720ad4126820c85931de41644437a1a60be41a0864704820b1412c8ca3039d0b2616286ee828f0d1c29c4111895209dc67880d4817f000c05f82a902023c8c0888f050042051c79e86151e7e0b1e27b8930828f000c05f81111e0a0084080806701fe3bcc1f683e70c6e188435e81468223000c05f81011e4603fc7798c6b0552003c1f3861d1e7e0b1c00f801b1bf235941278a89199a08f408883e50f2a1f147a142c7800602fc15480ff1de6187479f84f702023c8c1f38a6b161639da154c1031e75051e0a38a6b1e2a28f473b41e79f9618648304185848631da0c1c0ff02023bba05fc101017e0044631892481c703fc77c40bf81fe)) (q (ReplayFast.packedGroup 6 0x7d4134899904fa069c0d4896b01620e7c12d8849108a1f242fe85b11d2a351c0758209040a2e3c25d8637064e18cc4d8879113a90136024804d12a116c61348999035225ac05885a71ce10136022804d22b626c2259c2df039112561e5818a81d30f4c03385e90b6217542e889c90462273c616818112b603a4134899881d312cc13e81a7035202d41d0825d1092206c3e4882f125e03a424a879d010a14844c482491d3930b6033826903b930361ae82388b7b273c23d85bd03523c722dec067035209c486b899912d60a041cf80b10b7a097c40d8d15125e45144ec85d3177d2fbe359915297d3188c59c4bdf854603e25e9c24f03912efe1ab835f0e3117762ee82c0977b1aac00884eb001a186c5a34bb78d5613b2062c0a3098a03146624ba78b1a33442c783310c2e1d025d2c6ab0a1213aa5cfc47909da13bc2d28b958aa628723aac4470ea92e4e2ce85530b8a18125a3cb47082d2e2647086ec96eb43f48ed847a96b724dc24382d108f52d1e20c893709d926a620b84150aa626a259dc489082929f61ae8a7c967318546304b2d844e487a591c4f703d52a065408aca962720cc23e8b9e88530bbc2144b0da1fa2c2e2d6848c95e7123428e84c708612b3e254885c957318c47ef4ab1834e2e4a3e2c3eb0f892abe2608b0a8573184415c4a69803e29a2556c3e9222117961f585e495570fa492b493d807224f222bc5fb08ad294601f8a5081df1854077472d8c2a1cb246fc03111bd2a2631791f293ef00c454443238c360c8a433c02910cd1546355855084f727dc13d40bd84b202f2553c6651fc12a763328f64953705e45b587230251286e1a0816a8a0f141c2bf8a1a8e47158c3914a9588b212d253ec179048217bc0b18a3984ea15fc0c94a3795961aa45404507943615e42834a33826624d24b2c039232924c6589861d1b3d21ce0e888730399243613890be9217129423d4909a3da1a4a374c63304e21ba43cf86930986235e88b91b69183128459948b78892080c8b941e9806207a2437c24f221d216e316814c909707f45cc482189ca1a64264918a8f2f183413b84a9047a1a5423b829d16411c3e01687748dd31e7c2b5466f8c52243201ec03d14f919ae121834104711786099812c889732ac1fd42f58c3224c216ad09911650b1e8ac85f3030108761138027039d07ae451887f12c907a60128d8a8307089c0bb414d807e2ef2086c041218903be35386e880d301a4086818281c7447455d4069821a02fc00880e3003e008400d8aa7157201a45ba874703d5038e08680ef017e003c0a68b890eea01a45ba81e909ee216c07141e981c2043417a80bf01de449c59c85210022003c1cd886f155a11f423f893118323032034c10d01c20bd407780bf001e087459c83f305f213dc03480e3111245e458a862308822ab20a6c10d01de02fc16380e322f205343178b74829b087459c884b0c462ab2086c10d024603bc05f814d034e424c033915d0d6e19ac1af81e9228d05360a688b7017e03bc08691270246003c1f38b470a421dd446b801f0f2d0a1629088c0829b048c51980bf01de0434335814d10b617820a6c8b7017e03bc086912702462d1c2908011177e242455588290cde2e743178820821b03bc45b8123167604342f0814d017e003c142877511ad0a160d4870f0882242a0a6c0ef024604342f08a330cd60534225890a829b19ac0d4828519e639cc5578be8821b06a409180bf001e043446b8775035203bc09180bf146619ac16a8a91029a0a145f48e730c464572519c0210cd5242e6798be883d348240f482d70579235e0808df4916f0384091885f82023c8a1cdc4410735207e4428889215219163e88a9487e714841f94211a122422c5128b2d03b1048e07780bf042245e43178123017e03bc45b86451172004400783ed07ce1dd440f8e710b36007c6f9481f895209dc23b847b01aa08f42bb84cb0fa5048e05f80ef042245e445b86451172048c3178efe842322dc32288b90a42048c0d5881f0422217c22088d711d713dc48848d7888202fc0078421111201cc3ba8dfe90bf148478c8f4d09ee136c44d909104e218bc45f8b951ad1084609188b70c8a148445c881f0de603bc05f885f042222dc32281ab09ee22e405f800f0eea04346f9485f916e191445c8521024603bc05f83e71e36242c314801b1871207e0088f0b1dfe13dc26d88a3103a207a322c123116e03bc32280bf22f206ac42f821d174e007c039847f10fe479c3118f4e8e1f007c03e870e8c8b048c0d580bf11d613dc08688d70c8a2e9a4c2cdfd18ea278a46bc0ef10bf02fc6688f0c8e1f0f9c387415382a6137a091c021035a22dc07780bf07ce235c45c812322f2166c31782851ce1166e2908a9c850b004413b84a9047a11dc06a809b19e1048e45b88d71172148401082c701de0f9c78d862f0356004454d807f1cfa426c13782850b36217c091490b835600443148a9b00fe39f484d826f050a166c11e835b0436432246bc0ef017e242c8bc88d7116e008432289851e9e0c9622088cb223a47d41924985817e03bc485862322f1242e01082c711d703bc05f8cd11ea5235e668862f1e39230601091b09173148417c8069151922de05f80e111723c14077801111823c54138862f161a22dc12087690c25230607086451e8222e405f8c4f003e) (ReplayFast.packedGroup 6 0xeac138862f0d660c1c0f681f30022433c19982be840f09c4033819d06ae0d3c849856b0c5e1a4c261911707ca0bfc102c1ed043646da07ac0490b92171c2f6819d01ea0f64102823701d1081610280f50092171c033819d08ee0b5c103925f040a424c033860f233e0a1a07ac19d00ce01242e38477040a081c1ab834f21260f94124919105be03d2103c06706ae0d3c84982b1040e0cb48649190840f17b42f482070c3e1f4c246802d0391081e2f685e90396073c01a87d28357019c1ab834f2126169c1f282ff00ce0d5c1a790930b4e0f9410782d70356183430882bf001e073a0d5c06706ae0d3c849820d001a06ac30782b3233e073c11b820f219d06ae8498067069e08340088357057e0b5c0d54205809206442e385c90ad506761208d15033a06420efc06705ae0bfc12e419d9582019c0ce82bb0582183c42a8a8a833b0b7c033419b8b16167c23b40e98d321a5c042c623236d01363bd90008093012491e804d010a01240339093069e0d5c0ce80e9033606ae2d383e4833b019c1ab834f21260c0413390ad07c903460688b1701a9066e042806706ae0c4c074c06706be06744cc819b07420e7c074419b810a0cb44bb819d133209fc197895103360cc44ea87af062e019c15889a106be012405581a904b606ec1f189d709ba0e341b8895a833b0214196806705620134075c23722d90136024827700ce02140ef82b113420d5c1a780490156424c0ce830107ca08f413e9093034e06a4864829b053a25dc4a389d3063e013425e820501d61f2441d419d9332019c04281df056226841ab819d009202ac0d381a91f620c4c0d381ab03520c5c198832d13aa25dc13f825f108a17f442c82070e3e0b4a0efd23d0091067613d8048810b012413d81a9010a069c77f41978d7221aa08bc3570481021603382df010903a60ce896a810b269c0428117108a03a208bc9a7010a204c08b8196833b0edc4ec4197934e02240d589a10632216403383570502424c0d383e5049206744c440e9809202ac0d4827704c62662042c049073209dc4cc404980ce03a4024808505ba0a02042c0e900ce0b7c02480850113064c0334085809203a4044808500ce424c1ab823707ca0b5c07a820f010a424c033835707ca03a40248089046e0b5c07a833b13aa0d7c87089a100ce06a4307861d0c3e0afc36f80bf13ae1b047fe40f58396072430780df801e0afa024c0e901120214033909303520eb414483e505fe0b5c198832f065a26844ea895112ee037c4d6835f046e072c0e4861d005a009c36f80f513ae251c36080491b3d037e0428089075a424c03380e905120f9419889d50f5e077c4b582d7065e25444d080df03560d9c1ca82cf032e20341a54289869e0d92143c10121890a061a7824d06d20ad415d425d80ce424c15e82b90575065e4b5819701120eb407480df010a019c84983e5062e0b5c198832d134227540dd89d704ba0d7c11b81cb0c3a1b7a12ec96b00ce305c4d689b5028a256c11cc5af0301077e1d68067212616fc0c541bb834e06ac1b986c122e106761b782cc81d30644138808881bf022413a80e9128e0a2c4bb8089050e262411b819d037626b404280672126069c0d4883507ca0e24128895b04720aec0ef8e9501be385a11cc067034e04140c5896b028a3a0c06f8e048377019c199832d0325067604480e9128e0a1c4c48237051e274c1458977010a019c0dc81bd077a0674196833b044a269c4ea91b70d0a2fbc2f685fb13b214e437b85bc833b03a44a38287131209340448085212609d41f240e9810a019c07489d305120a344c48977033a06ec12780f500b244520cec089046e019c849819103be09b441a819382020aea0c8c1a703523bfa074c0890d0e11ea044c99901120a0c14089d304ba251a044c999032202140339093034e06a40448947054225ac058825b108a17f440980e9069e0d5c1f28317022e269c196832f12ee25440248204822f0c5c0d581a905f503a64cc81a9032202244a382a112d602c412d8843101a0f8c0ce8085048e424c0d589ad0326256c08b838d13ae1eb41b684dd062e03a41f24117871208e2074c1ab13320644150896b035202244a380b104b6210c40689ad0326256c40d83e3033a091c07489a7135a0e344eb87ad06da0aac26e89a10636045c4a840e9935a26640448947054225ac0588067182e091c0d483b1060a27647428eb5028a03a48eb42a18482019c1ae91568323019c1d08393073e27644d6896b06ba064212ec085048e019c0d381a909a211b407c91b70c46447c11e8b39049e3ebc36f8fb30ef6275a123d14700cd02260339147010a08f404480f9013611e2104c35d020a05a20c9c14506d60d2a044c5f5099613444dd89d30ce233b44eb408580ce0f2c13e83d304d202144a382a305360a7c60689770112062c4b5408980ce30344c48999034e06a40cb839f04ba210c04491a10102091c52d837706ea275c074c38d12b502264e987b11312069c42183e3234202244ad837509ba091c18f8327011a19cc4d089d51376275c36c874e811306042d685af13790216134899907a609f403381a901d225dc14c82a1131230344e9849512d602c41cf825b10921f242568081010a02244ad89bb0b5a0602074c2690796019c104818b032614fc60689d9049603a2104c3d9009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbee1ea860307be0f3412080e90ed60eac1b18bef0c561a5402191b70c9a0bf2167c007033e06840b283ed0c0617e43e983e704860b3c04e813505f62fb45f18beb004201fc18bd097058a282217dc47d08f6128417d42fd8be20f541e6836305061c6217dc48f14a631aa16bc6af14290b4e31183d5079a33cc59c8362859f0fb430185f90fa60f541ef8256859b001c45242bd800e179a10ec02707da17fc0d281a10c06068c1778bad1412087403880e108cd0ae60038bc0856b0104460410b834a068c08542b3806204fc09642b18d660afa155c33b05430a64119429f8d5a2c2213ec20f05ae09f40e7860d0c1e07c400882be852f083c16b80f4851f185c32f428d8aba2382145c5190c360c32143c2df032d0a0e3198a3a85031cfc67b855d09d5085e36f80bb042e1bea13fc5590abe13aa13ec00d001e07c430882be84e70a7c07e426b837206f437742638ca21a92072c61901c9097e01c830a84bb00940ce4097812e166212dc249043e0732123c6ad05c2177210bc505176d081e1979142840b271c30287831459077e1f5911083770cac52d8a31228d06ae463908b2122148417c8701162906a618082d9057d069e3f191f500aa28cc1fe419d824e04b42d481808333148454b41918d5a0b020acc6270c25045e2ce85c90c09037e00c81fb179a06d2054c26b042e07b2046d0b321e5019e13a8956809b0d7c5b74007809a001c2b3806706be1adc3bb84fb048d021e31780a8809b01343178ac1011a037c033804d0112424c38c86b3060e021c15f40df80ce013404480070ace43f484980df022e0f9417f8271040a1a4a08bc9cb0099037e13280a9a22e1a4a046c0070ace242a044c3572311021e38c863304e207b441a823c809b022402680070ace019c84981a7035230f47d9856f010e3eaa044c0070ace019c8498c17011202a404683af01be018467c40df83ba019a054c06705b20226033810506ba001c2b38c1705760ebc0ee847b0baa1f3a026c067212616fc033808905ae045c02686ad167e0cec19880df16090136044806705ae0564026832d22d901360ac80890152013403382d7000e159c8498479231e43f424689e30c1e497a0acc06702020224054806705ae056407a804d067200d41e8824f1741056604480a9009a001c2b3847921ce1f4a07ac035238d02a60d581de809b02a4026806701120b5c003856708f2153c30081012195013608b806701120b5c0038567212606a423d8479231e153c11e848b0b5a03ac8f580f502b20134800411781120f440c8408980ce022408b834f03231bec00385670b5611e208bc089022e0d9436f408980ce424c2df8088811b019c08280070ace305c1ae90930576077411f83b300c1022604480672126045c1a783570119045e120861d00ce0b843569093022e06441608365001e0f9412481d08323019c08b9093069e08dc1f282930395045e1ab83ad0ad9022603390930322092412683e506ae045c1d682df0111045e08b80668323019c144819100ce424c2d383e506ae43520c8c0a9000e159c0339093035211e487e823f231e464411e835707ca0a5414b825f091a16b42a780eb01ea056471b9001127626e427b895d0ce6261a0acc1a90ade277470340f58352403c4ee8e2e81d71ae408484ec8153001c2b38067212606a480c8f710ade4034043c6b902122e7a024c54f1729001e0339093035201240ce835d069e0d5c0c880eb08e602a49208207000e327c04383e5049203d40ac8e331ffa11fc4de82a304c505660c88067033a0d5c1a79093010e02361f28249011903d60c88067033a0d5c1a79093010e0f94124835f00920bf4046d1910395021e033819d06be0d3c02480bb00ce06448498049033a0d741af80f501d6327c1038007069e02a49208473010e08dc13e408780ce0b5c18b81a9010e1ae412e819707560cb41988d07011a2cfc21b8ffc811b27044ac899f132e27144ba89bf12ce1eb40cc83a304fe06ea043c0670352162c2ce8273201a3ff4026c0692195001e033819d06be0d3c02486bd05fa0d74054924101d611cc0c88007009a26f426180870ef60234131842f02b22f7a046c04900ce06741af80eb08e6064484981a908fe46f4800408792be27040468990809b019c0c8819d06ae0d3c849824907ca001c024835d06be03ac23986bd05fa02a492091bd009a021c262922f069a05660808a06809b019c16b81a9009a11fc4cf86c1137e0404018833d024d021e4af89c1010e2532003c1910092019c0ce835d06be03ac1a786bd05fa02a492083570682424c00381a90c12304460a8e071c6e1e1c3bd8919121e257c40788d502b209f41218237049219ec4cd83e5073e0a0c18b82d713460dc43da881b04b602ac058834d129909f602480eb08e626f4343823c81530124033819d06ba0d7c07a80eb08e60644849824f005a02a405285a30b161ae4084801305be278c11e81c9057e186402c921284c726044a1895881d7064407a8067033a0d7c1ab834f06ba0124849819b04c60f9416b8197065a03ac033819d06ae0d3c849826307ca01241ae835f01ea066c0c882d7032e0cbc084823d049e490409380310321098e0c882490da1097e01684b284bb0b5c180819683970b8430e81ca8323081c0c8420d8c561a52103c20700ce06741ab80492126) (q (ReplayFast.packedGroup 6 0x142c0918c6f10a60fac15685e30682228c580804a8687022c27883e285f7070c8468c630116023408a8031033e06842f3856702c60d042de85b118dd070e3d8808300f6316c00e808d058a06dc41487eb0126022c09181bf88fe319a091c50b03be31ba045c08300f6023416286bd07b60f540458c5b05e20074690803318ce0f9c09183690fe22a62091cc5b003a01ec12183a2811702ac040808d0342068c04582430372070c846812918c6004407f81032432315c6378be707d6048c1668c6708fa220a045c083011601ec0d281a1034600c4094810318de03841f58c6710ce1e3c30f8be70876073400b81f50ded022e041808b18d60f6c0d281a107aa0f7c1e681a3211a00c409480ff0206000c63784fb023633448ee89f0811731ac04183db034a06841ea83df079a068c045908d006204a407f8103000631bc27d811b19a24774500408b98d6022c1f481a1034642340188c63025203fc081800318ae31bc27d8cd10b36320a041c08d0d7a17fc1ed81a503420f541ef83cd034603745f38025010604a4690801101fe040c63182f100de315c63784fb214606e40df812318be319c433887302362e9c3c840838106023408a84f101ba2f9c01282c50d7a17fc0d285f90346219c01d8c670a3601bc03883e7003e16c40fa843b18ae31fc3ce83fc81070234278807b058a31ac1f487a918ae0bec04187b1035a0d0c47986cd0cda0dc23d8c24518b50bee3d48c5718d60fa406e87b10a16319c00f847f05f51ec63d48c6b07d213c406e8be7004a01ec04682c50d7a17fc1ed83d50bf20f7c1e68c6f0a36046c3d68c5b2156423430f8c5f18c61ebe27d83f3174e320a3d6c01d07451ea6046811501ba2f9c012819f034216c4637816302ca0d042b385bd110e318a17dc08d022a13c45f3802505f60ffc3cec87f0687316c84685e318c50236046834318ce1e7423f8c088f3b023435e879c86871ea46198343011a319c1f386bd0f3a302400f807b07291ea61a1808d0d7a1ea4633801f0bfe06940cf81a10bf2068c095851b02062824006802501a62f9c2478ce1119231aa3d4c08d0d7a1e7460445b18b0a179a259c3e919c231aa0a8c43b0f1d042e247810a811b06840d18033025628248d784f10a16004462b8c6f07d6023430f81d10486054460485b100fa14fc879856708f2345c61981a5034611f420082cd096516c60d181a1006646bc095850b1412040404681511812187c07a81f5035a318c63784fb0022069400b8be72156219c0388c5f18d610ec0cc8cd1190505460d281a10f1102360198a090202318c0d181a10256142c63791af18ae00442788c5b059616c404681b1036a090c00e89c7181102360cf81a11052209c87490a921e602341568151145d16c662d83db034a0f340d181f500de2f9c91f820318be31d4314861703e216c4187479d8bfe06842fc81a3025600ac28d810314111e466418c5f05f2318a3bfc35f07851d568ee8c6e8e4f09dc073470183fa06c237bc0530db31f7c1b546d180fe077a352c4f1084d1a2e00684168d0b123c5f8467387d20764845836c8c130fac304464da1220c6a305c0210369182629f84de8bfb11f415e44bd87d212f2109c6190425179e0cf81a102c917760d081a30a1634922edc629140517461a08786813b02740da45058f4e006428245bd8342068c16288cf173516c68bd84fa8b5f0ca48f887268b3b005c18c456d868229b229fc00b1145141618c885289f717c43bf44dd80fe0c6225ec00b145512ee38f8bca896701c45f342d3944a002c444410b88762aaa04ec3191051013e23e86030bf20fb43e9804f0486042c169809d020601a45fc8069199e038492842d3813a06940cf908300d20b4c0818c4885a70084034810315fa03845fc8d0308860eda04ec0690139042e0348011001e042c04ec103196d013e1f686030bf21f4c121847d033e068404e804f0096059401283ed07ce0f6c1ea83df079a004c67a82d3096632ec50482f106be02cc66144b380420bee0d081a30965013e04e824308fa013c22282fa8967282409482c509e21eca222c02107ce06940d182bd06d610ec85b844500ed001e0038b2a83bf001c0ef44ad800e1d5224ac007156501ce003807288db001c4504467800e176a21bc00717ad10be0038c0287c7001c5fb43b7800e2f3a1d8c00724590ebe0038a208747001c84b439f800e2a921ccc00715210e5600391028727001c5564377800e287a023c007008d02ce00380b286eb001c55f4371800e1f2a1b7c00717c10db600387a886d7001c3dd4369800e1f0a1b3c0070f8d0d9600387f6869b001c85d434b800e2d4a193c007211d0c7e003860a8637001c8924319800e4442005c00700150c5e003883e85f70fb430185f90fa6316a04ec3ed0c0617e43e983d507be027412b42d58d161dc2167c00712050276167847307da180c2fc87d3048611f404e801305aa010402782fb18b6001c00d83e70f7642dc4598c5e85f7013c1f3831685ab013c1f38243034a067c17d9083062e001c00d82d506310bee17d8007009e090c18d801b05ab0c7c003801b07ce0b5218fca2719650c6e02783e704860c5e5f68021000e0c5a17dcbe7000e013c00d82fb0b12179c003801b009e0f9c2218ab51a1d0bee009804f063209c417d43198036332c17ec4430579) (ReplayFast.packedGroup 6 0x1cf62b2833d0e790e9e3838a1286f70dec1d381c2907742a48718803055a43cc41ac6c50ebd20be008800d036a0ff41628934904b09241ea81c8903713f40e548139596039c2c491a6901f169c0e18359089d0a5e17d824d0b4e022414b81c2901b43d42fc8cc68fef00343f8c47703ae11e23f7c489043919361f4864d16291f4e008800d0f9f13f42b1827f0c1e105a2ffc5090bfd1f2e03e88248f932ee41a647c78ac213040e547c39fe2111c224901c8f773c5478e85211e2d1ed63268a248dab096428e86d48f6319b420b449d893a072a339c1fb003219ca3d7c021036e47dc1fe46f7820600cc28586f68e9b2a0c3a6835d03ba0b643d4c23f075a01823cec5c710011e461ae824100c233e210cc0030c25085610a821903851e0e3578a0a8eaf0f44199819c8eab154c29a474188820fda37bc6f709d51b560ec8c530845193e474857703950b5e3cf858d158e1b540e5857705ad091e100864e8097012c12346f780962d1a033c04b00cd1b4e02589a88cdb012c471404980960122302c04b16e9180e0258a1c8bff012c5de41bb809606ea08bc04b022d17e60258b928be3012c5ad45e780962a52283c04b0a0d1776025894085eb012c17a45bf809624b22dec04b161d16d60258bd08b63012c41e459b80961e0a2b6c04b0ead1456025892489f7012c28a44b58096496a259c04b0b7d094e0258252889f012c90442678096099a222c04b193d0f96025893687bf012c66d43db8096433a1eac04b23210f3602590c8872b012c8bf43438096467a191c04b22ed0bee025918e85c3012c22742d1809616d210ec04b2379018602580608427012c25a420580960b420ebc04b1979073602588348397012c30241c380960f920d1c04b037e11dc23d8401172610c2085c04b037e068c08541bf890611da0d2c04b007e10cc0d1cb9308f5068604d922e833f0f9c0ccc3ff030f427c1a540f981f2166467e415f82be16e208dc61b0271042e313913481cb187c50640bd950a104a056c02701c9022e22082bc810700ac102406f8d72143417186ee809f199418f404b809e012c63d8519009631ec30d806f08fa45ba027c04f181206fc037c04f1812020c03d806e8107013c60480ad1866022c63383e701060b345f38445009e30240568c330116319c1f38083059a2f9c0258c7b18b6187410e4083809631ec12180bd18b618740b8804b18f61874041823d04e2046a05ec04f048a3022045c04f1812042c122818718be042c0568c33017a022c63740bd809e302405e804b18f60f6c0d283d507be0f340d183eb03be0dac16688330fca2f9c049886718d60c7421d846515562d6405a8bd4830f02b4619804b18f6186c0278c09017a06940d1862f0272184c3558c6f07d6002c09182cd17ce219c63587551519048e121910e8217012c63d861b0bfe17c43018c5b006a05c40858243039a074408d862f2146084c30986ab0da614e420b818703ad046e0258c7b03a20b846318c5f0f2221ca085c04b18f6186c62d8171190600d40568c33009e302405e81a50346042c62f811b17ce219c63585c11112228c0458c6f0eaa23bc58a411b87b60f341898035009631ec30d804f1812069406e82cd0b72181c1f5893f0fd631bc3c888db0a1223ea085c04f1812012c63d862f2156184c16686ab07d631ba056c1a5033e420c6708c6b009e302405e8083015902f60258c7b0342068c00f801d18ce316c1778519025502b662f81a5034602b401b8b31021601c2056c4b3063220cc62f804b18f606940cf8be7017a123c06b82590ce6421c0fa923f040202b463a85710f2102f60258c7b15560c5c256843b0886147463a8c670ae20c8c3aa408380de020c0128be68107005405e8083009e30241ed83d507be0f341f482cd048608f412c862f0c46317c5ac82010ce502f60278c09008a00540258c7b017a31ac1f482cd0632090c419823d04b209c462f8673210e07d491f81cb23f21e4205ec04f1812037400680150066319c1f382bd059a0db421d82430fde10d411e848f0179013e0d281a1009d02361718890810718b4635404b834a06840258c09009f00ac05189c7009e0794633404b809601be68b8c328097020c037804b091e01ec0468c6707ce0ee41ca408d810601bc025848f00f6022c63783eb0016228c61390f2810701bc025848f011a0b1435e81a5033e06840d18015003e005c00e8c6717ce42ac62d886718be4234631808b18de020c07f847b0ada058a045c1030bb9020e6318c6b0c3e17fc1ed83d507be0f34637811b0f5d01be041807b011a0b1435e85ff07b606940d083d507be0f340d184f1011631bc27b8c67006634840948c6305e2004407f81ad0f1e220c27d843b08fa048c00b8be721562934433806f18be1d04635811b03ea06642c68c82824731bc1f5836b06321f944298cb10125022e278804b091e023416286bd07b606841ea81a3020617740948c67002a00c401282f10d722f9c62d83e700f602042eb836b10521f7c0da88b7247e31d423b8c990c52317a025c1c3035a022c278808d0d7a17fc1ed81a5033e06841ea83df079a068c8468031022a318c025801f002e319c5f390ab0a16187c4338c5f18de31ac08d83f319062e9c27d816302ca0d042b385bc8097070c8468c6305f6315c045808d09e201ec162834318ce))) (q (ReplayFast.packedGroup 6 0xb94159427994c209e24e4c0ff139117c62c285f0910f040c44340a180560282509c1051425229635a88a4947700841fe41a9820206a2043c265010d0a2e171828a946700bc59d40a98c5202a212dc02704b524f6013893c9377185456441ef8c5e07ba14fc32d053d0a8e1c082a291c7041c471483d8ab620f23d9c27b21ad1e6e01087b289b7187451e446787d2119a06cc3eb09b5034e008800f01b2034c3cd8a3316c123864ec85f8899f133c07b479b802226ec5b141ef80222a24138910f03de1e6c14f82409167091445943298aa623820cac329032928d649287209467132c20a4a319e520be47a94a2f9e920be47924a2d87d6077c5d14a2b8afa11ea4e3c59f0b8a072a44fc295038522465018db703fa366224ec5c70aee12720cad1fd03291dfe318853308611d2e16582450f4e007444f408b803e022a1cac465149a060c113874a864708742418487072a0c8c23d41bb8efe06ec44846df86ba077436f823e86a305ec1a8816286130c2418181c2910f0b8c0c888870a1a05040958901138e168c5b848cd859623343d34a21a3ea43a457d4a0b8d6213ba3bad16f22261304336474b823a01da1d7c7750e963c4a071c3e708820ebc071831e8eeb13445108c1d1ce2009c1278013015a00ec78c8f150eea183c30e8f1b14163bb454088e31e3e3c5c33289d3213e298a505c4d10732282c5918f16941713441f3807f06e2282c513c6651e3d28863a58f1300d22e023a5c61f004e1dd2129c1c304a6087e10f81c889a31d2c0108eff09a20bac17289408e97008477f801f049e37ca268c0211dfe006c6af818307da008477f8f191442187451384d11e2e02fc00f8df30036357c1f38bab1e2a11045158f1f0c3a183c3a589b50dae2a044ba4a2b8cca013c1b7911d0ace2b62513c0bf0c1e007c6f9801b1abe0f9c2d88bab1e3e3c54332844106ee0c7c28e911d09d613bc51285010af6123c2cd84769443008477f801f1be6005487f4a1f85de432a50ec4471776125a50ac1050d661d32504c5ed1411284e1ae82ba91630104070801284e7068413984cf082902860bc80a0905f006c3ef90b7213e0154099882e8ee708fc3b985ab116128361f483709417334c2c1847d08f6123c5bf487b81a621ec06a49278fca427c04a83ff02da34422ddc5bb0f571eac4934a09894a46e2501cd891f8608047d34a019b6e01a46e245658aca0cf439f43a18f560e842dd85f693e33e9c7d684411f51278e2208d628ecb3a640fd8d4c89a32c7478b42a38eca02ea042c4d1054602124eec57d042527662f685fb0a6d275e24181ca93032ffc59d90f5098226024eac1fd14ed274e1f5834a939f01ec18b45f1820e00cc2f8449787d20c7a0dfc497037d0aae1778875128e0aac37649c982f2337a44bc47f048a225c1ff49c789c2057409549c58a06072a4e0c62d086220f423b49bf8b06050237bc6ab0c361bda4dec60d0c221bb24ddc4c1099e034a4dcc01f07c526c62b3836e897314b425c492d888224b448f49ad893611da4d4c6b90ded269e241866c9347232423b495d8006004a21ac03b175e257421a49a18b4a072a063c4c5018d16a62d4851a933f0b8c913499b820601a46ce499980422662137c02104de266600d8d5c92ab12c44aa47b588821ed232dc01b003e34b22eec633041e0c0c0f6426f8036007c6969207049e00542d3826d04de177447280bf02fa004c0e181e10cb5265e2208b1484fb0bfc13e496b8d6e25aa3c8c2d90f2108e61bf815d0471265612491d30385264614983d907960f6a4c4c3eb06d9261e2e686d28f9b18648ba453f8aba1f3226dc53f09b5260627d84010afa11e2370c62b0dc125de332834d10061e1a4bac60d08ee11ec590859f0d220eac3d1876b0b1525ae1af896785821ea4161474b805629fc47486d70f2a093c666823d03861a3c4fb874b01f6257e23980a482a313c40a8495d8b9a24ea295c6b109da13ac2b9852b0395256e008800d0be3142c89d860f08f217c420b49598baa15322f8c4010be213a20adc6ad0c361bb43778033063a04040968191025e0cf41c08239107e056a4abc47f1a51031e0638a0492a71c7c5cb831a8f530cac3d4824092a300c446f81cf03a20a640e148cf919e076203ac0f500ea04743c7494d8c6a31024a3c031085120863cf882084670ce4119480f8e8e237c4074943a30e2506033823c927f111c51a88b48f171e2c029493b8066105420b84bf0cd9245648a84411631245648a8f8e926f0914453493582ca43640b4492f8d2a21ac09044bb85f212ea496c51d16960ff2492c3d307b20bc2305c1fd0c15112e88e91f508962892487c589233123ee22088fa92073f2c165906291f711246de48c9801a2322471c60f0b0a238c27748f396ee04a2477c49908ed238e3078585009213b245dc441117629a2470c5590251233e05a8052919305e406248c19202254a452c58309d92286008800d08e6104c20c860f09d615cc10248878d562ff2118c231009203aa439c2bb039a08fa36fc10505823324030405b899e016c07d44ab89561b7a435c3b50e312166281916f0c1e2b4242ac62d0c250a7e1d283cc8097012c14f484986b6070a422c6ab0a1a2b8a400c461231912ae1c5899488d311a4255880090870cf48cd483f80be456a41ec5a5098e072a0d0c4cb0341) (q (ReplayFast.packedGroup 6 0x199440c4529894211dc23e8515007616f407b852f0c5a14a23bfc5c9141119060c084a10c5a0ad426485328a533c5c6b38f45003611248c1887721161fcc238caf71156190222cc5eb0b8a11c4218445385d2019a15ac181094218b434a812108a621aa07bc4a101ee116415a81bf0a521144369847a88b312843168b6b08f615ec27089c0856b0604250862d056a17b422c877f125e11da22cc4a1098e11da15ac52922920ad436984591e651b4e2bd8a908a53128431684310a5211ec4e38476856b10ec2508aa50af615cc29581cb1e6e14a422d8547084e13ac6b18f131e421aac25d8f3481ef128423b84a10c5a03dc21884c71e6211ec08582e10b9246e207bc1810d161284316885b1e9639e479881bf02162ffc4368f45237237ec15a8b330b9e1b4c78b803b0c3e186c23d80f71ace08bc7a389ed01ba08043bd89fe8e53271c23d452f894211dc0c08aa5094218b42978431098e11ec2bd85e7107a14ac299c729237114be0c084a10c5a14cc297852908f6271c497c4c9125d21b6316810b05c2173c504472990d61c6434a83cb1641058e2bf859f03022a942508b2917de07741ae886b02c604840bc84c9091906065528180830f0f9c0c383fa830312840c0847689bb007c54541a38346007400b8d888347386c00c8d3683031284565862d03021c8c394868b14de004c0d181290c0205b42da80410b620b145a382b305d20b641958337094211ec2b385b50bd61224474847d159618b442d823f06821dac3b691b90e26184c2f384310a3a2d2c4cc84dd1dea21b477c44dd89ba3c944368f2889bb0f9c156802309ba214a5a5cef116963cc45a98ecd00fe18225a9c60909be01fc8748eb710be3aa25a5c00102ae202c44e84df1e612d1e2508acb0c5a060439187290d1629bc00981a302521804528894090db13dc4368bb4967f008400d8d8c967707ec501464184021902537c62d09420604391872915961a2c0d1847b0aee23ca394c3350e511c8e01d851483031a2c0c081a3239a04ba0d1c62d0942068a0c0c68b094218b40c081a396d616c423d81a308ee153c2be851b138214e467988208d17003428a418189422b2c096812f0e4616d40c092410b5a11d2229c4a10b9211ea085c4a108a6185c085868b14dd042e250810a96633cfc27b8f3a83230b8c0c84b2b86660ce40954a3f87322a323d4ca3f0f512ca6001833112d6162a58ec54f0ab6072a58cc07f1bb92c5e306869312c61a5210fc0670d421a4a078c1c304ce03c2013c0270492087a078c03701e20342140c50d05012c4e1a781c28bef076c16282f3032d0f761ee8916850b13dc14245238a4617da1bdca330d250c1e134837a85472d9c425426d8006009c6054215825a049c8ec85a883e7000c00941f183e207cc13682148503000c30784ed0c2a0b04151828082b70b8c0ad42c3888623aa158c521092e43a490e428397de09c4001860f060e0a0c15882c306660d5c1ed4b0f820e16c2584c52115192aee41084768d0b11f427884770d0a13aa385c829106621e236fcc4d1956297a089c11310a10cc6001860f149e1b7a140c1090d7213ac0cb86f106621c2c14043f7a23a47d455d83f6960315644e34aff8996271a1bdc33306f5026e04d8afe87170e2c9264061866a0182106c20d07552bf61968333032d03de26580f6834304d485884a9247a09dc68380d7847a068406b48fb9b7a3f2c30f90430036079c47d83e70c3a418c30c8b0906822c048018201097641945878ed115fa393c01686d7049e23a411e80fb04b2029458981d8961f04d485884a90ace20844bb9066961336f47e5861f2086006c0f388fb07ce1874831861916122c0476890030976419485884a908fa20841fd906723ea013a584cdbd1f96187c821801b03ce2bf44da8e4e960336f47e5861f2086006c0f3827b1da22bf44378e4e95fb23ec5454a838ff22a0a57dc215171d2b66001860f065e0cd415f48c991922c7a564c3570352070a519c23d223e0a7459388e904ad285e60c8589142d12d600184b490bf0be456e47db800643d45198bff0a9e156c3bbc4a7039502fe17c87da80071ddc05f861f0006004428a8f048eef2a94001877710bd2b1e25281ca8db31b6402a4ac58032007469a4ac1803214c255fc3392445219e08788668eef07bc3bb8ac103fa2ca455f4ac180062a9478a47ad80fa1eb23bbcaa5017e185c0018f3c8cb31ddc32c8770957f02fc30d80030022145479f4ab5a116308c5ea4ab385f205ba05fc0bf0006004428a8f2e955b03fc7c14a7f8032358a536ca6d0bae20a24f0c82b18a105be0b789e091cb0be453f47ad848a1eb2132c26511c92a9600885148873004421c8c2110f52a66096812b01fe180254bc0350c3e0474172915b082d2a561ec83d104ae2012548c57303952a2e23f807b05792a0e1658a6c8777111c10087f3077529fe00c8ac4822f156c08b4469907a10043c6803f08d129de17485268e8311043a08b4d084129b61018019036901d6014807488d317b42344a618b421d0a169c3e905a512b61f484ac947b144c5c449c18942270244bc01d112d2086315882085fb006c17e4995849a2652412c3d91049069625181a48adb1b5c2b6459d87d20d3222ac3e90b390d4607f8350886b115421a415b8a32056a327c57d0c9d1d3607f874c8567) (ReplayFast.packedGroup 6 0xfa41f5902720ce103e080896a881b11ec0f1c4a503c50f96421812c8527142c0f041e387ce0fa425081e307d6410c08184a107ce078c1f483eb208611cc25f80a72242282c27784e92096412435585a5208e1b3c0e5877b0aba27444f286f90dea26ac29489e68457090c12282fb1f95078e25080a708e6116432084fd03c3040c274417384e207b20a4d1d302e5029e1f383eb01ee18e42418487014e08141f2847a814f029c205840d130e17e423d40a783c214b42448487014e11ec2c28b01006623ca053ca8f091207843c7847d0e5205241f583e90aae12840538fca83c314b43c783eb07d207840f181631f95078e2e684590aae122423e814903c610b4053c3eb07d200143038e4f20c2091429a869b164e029c4bf863f131d078e2ab81490c4616ca0f0c5cd0a5a11cc14941498c761a2c0a485cd03c208ac0f1848708e60814296829389da183c49d41e38c761a2c0a485cd03c208ac0f18555040a1b4c42c422b8aa627120f1ca5d0c7507860a4863b098212fc52e8149097e1a2c27084788293052431d868b0d3a15542a9847b03c62ffc30b85850a5a1e3c23b840f00260f3454a822b05260784116422b87b608f488f83cb04ad078e345863b0d3a17ec2aa855308f6138c2c2852d0f1e05242ba880d0052184c115822f03c60f3454a8ae907b508ae31d869d0aa61a2c2fd855508f615d42718585101a00a4296878f0292176c1e68a9504560f2c14983da8d3b18ec23b84830e5119c6338898c8d170fac0b18640885b10b42404651896a00bc009842d17fd19061f483eb1e7512762128489005e2ffc24e84788c7b12d4868463b894218e61f383e91e5d0f3635c83cc8bcf00b400943cd879a259a1eac1cb0a9e14aa1e6cafd069e0d5c1e683d48b9f02240e141a5834a25a21dbc3b7128914d629a89db136e18f44bd45358a6a25cc31c89788a6b18fc31d89b288a7070c03386a30d290ede4a586bf129d06964b786bf12e10526250814881fb06fc01f83c1094605343a881a50b8a16245ff860d14ea03f20a7c041090105260a48453076d05261db86b50292053c29a8ae48a7723b409745358b060ede1f383eb07d2410c01983e707d20fac8218149029e14d42f3853b0d5e285c57285cf11c230c400183b68bcf0fa41f583e72086121c32a45cf87d20fac2e283e7208615d466887548aeb10641f284168ab3117c0e5453587d20fac1f3904317fe122423c8655093b081447084128293053c1f383eb07d2181c28e87930b9e1e7c24e90430eaa418c8328535242e1e3c2ab8fcb0292185c830871f0f7226dc47c88f50fea42dc2ac841308fa1224727824510ca27ea2acc3e707d20fac019904282930fa41f583e70292410a296c00f0006105a24ec5b1000612745f244a187d6058a24ec5830d1211ea0a7c9bf0d520f9c1f583e9024212848218e4f09f2127431585350b8a053a250c3e707d60fa409090430c3600bc4c0449d87ce0fa41f590430c36001430385550aae154c20886e7137a1e3c23e8779058a24dc7e540fd90f603f45b083cb166d116624389d688af11dc24e847888a71ad42ba8ad088630f9c1f483410692259c80e43f98da611e20ffc1ff08210ede2ac88f2856b457c2cf83c083032a640e841478cca36c2090c4a108f611dc2cf819507da18b40908af3032a1a2c55280130076048432d84a108f6159c23b859f08fa0fb40b184d50c5a216c26f8a930c12226484f818100f601f46a28e7d1cda460c2bf8e7b0bce15c40a38430830306543458aa5002600ec32d84a108f611dc2cf847d07da34b46ff91831bfa15c424684c9056904863458aa50c5a12843208181094211dc8e288e908f6159c2cf847d0d162a94009803b032a0fb40b184d50c5a216c2c58a470b92116421886990242115c21d865113320edc1fc84f10de2294422943f9a1e643c41fc43b7a1120edc27b8ef8876f422415e84f700fe39f20cac3b702c613541f58181154a1a2c250862d10b6004c2df847b0336291c01d85ed0b92065434c812117fe09648c584570a5a1a7479c8d631e263c0c3328ac08d3b3b3c75487650d3914b67c58f691aee3d7433289288a2b01ec30444c78a5a22421dbc707094211ec2bc84770afe0edc24684a108f615e423b857f076e1c1c6fb85150076358c00b885b1cea01ec2b381630c5a132426382b50862285428e85e51e411c1e3458aa50c5a1284320ca9b0a0d14b65018b3b04063fea0cac4a10c5a065408584770efe121c1db45298e1a47021dbc4a10c5a06fc08582e1039610c42968640832b058c26a8181094218b42188aaf08f645ac23b4163894211ec29484a108ee167c07b83ed032a058c2f683b708ae12320b1c4a108ee167c29783ed0302216c2c581dd141e058a1dbc515007603dc2978b3f094211dc23e85bd0c5a216c2e2857f086210ec1db8c4d10ee21fc845882b1e2e21e46b341958a52128423b859f08fa145401d80f70a5e0fb41f3862d10b606542f685c50afe1234218845708762cfc1db8c4d10fe39e479285e31de90ede74e83b71ec1065625085bd0a5e065478b44578c321c3a0cac62d094214a423b85e7086206048e286370b3e145401d852f10b63d2c73c8d671e4a1fcc17c8a2f0ae214b47a3859b03962bfc3bd8dfb0992115c06e812113d61c1c0ca8a108fe7060407b852f1e96)))) (q (q (ReplayFast.packedGroup 6 0x1e00280068c7300144a44531800a14c2303c00515610ec600283b08c0b001444a43a3800a0e8a023c005008d178e00285e2816700140594375800a0dd22ebc0050bad0db6002836c86d700141b54369800a0da21b3c00506cd0d960028364869b00141a6434b800a0d2a193c005064d0c7e002831e8637001418d4319800a0c62005c00500150b3600282cc8bf300148694371800a0dc22a2c5190a890a2e2fc86ad0c3600cc28c83e505160b8c0808a3d14ee1cfa1dbc82b076d17e635681368b2700141b2882b03f600642c985db978a06d22e6c00510f90e46002839084772b5411d42bd88920af22d0c24510a1167e0fe852c8b2707ec29645758c5e13e21f9c3f310e1157629088be80db0bbc43a831d00da0fca2acc51905c604b20a8c0350c3e207c0a845518a42111c899891687e700d428c8a991105054601a861f07e6054458a43e5820200cc14582e30a320f9229ac8390c8514b6002881680d726ec03580ee85871484161404b8062012a0ccc00508fe0662295c2f916ce2e62142c443050913fe2218a3a89df001432344ed82062b0a272c61f1351138e2ff859289c31854355861289b70de447b8af682b318540ac44cd89fe0d12261c44109b911c62478470897f118c2ac44a18c561e7c2c6855d07cd126e23c90fd0f7d11d635a848d0a1213f43028ae488c312fc4d0445fa2de00cc001812e8863111c2248e4488232c9c3494407800a198a1fcc2c5124d012635884ed0092282a1f4c00510760d321f3c71117221c6a1dbc7d110f1001634584a100090d16358852b0af613b2102c47501631264563406b87020d12002c06b000a0f9c1f4847708f215cc797861b0a121544102841080d7001423c84770162130c3698687047a2c9c035861708c2036c20840b1816212ac00284790ae611dc1fc8157000a0f9c1f4904b208e1dec1db89c30cea277a0abc03302ad0fe600284790ae611dc1fc815700d506361a482ac82af06342858205082501ae05884ab000a047c03583e707d2412c7c190470ef6267411b8157135d0fe605884ab000a047c03583e707d2003c019904b1f06411c3bd899d046e26bc21883490d7240721f5c49b0eed0ede00289930ce2260a0d2c7db21a10636019850b0206106430784ea80d701ac31d41178ab61554213406b800a1284035811724160014250806b022e09640c68033081a104c20c860d0c1e000c27684eb0af6155410281cb099a1a520c6c005022e09641f583e920c611dc1208499068200cc002847908ee171c44183eb07d23f2c6de84130832185c830846f150617cc5949026822f146412c800507d60fa408b818d016236f48319027043a11e41208fcb06821db4541813720c106361f583e9031a142c831418d8a16045c278825907d60fa481390670ef600141f583e9043a09047e583411199045e00282590a16145c207847708f2077452140b1800a334a035c3f90942001403583b70162117c369847510b22b1a058c0050a164392035c00500d611e401484db000a04c43bf88ef000a19b4872406b8052136c00290b107d60fa4768813108c6117c08b861b080e418c0d2877f039616842bc857720ce1dec4be806b12460634058411788be00a426d800504b2106408b8475094a1dd208bc11703ae1a6226dc0050c1a13063f8841487f30014098802909420fac1f484db0c1a105420c855b08be0fe4830862f0982400a26dc4a104b207d45c7800502620fac1f4842d20064184260c1fd043a3f2a216c3b7070d10362b98858876f13f4532438788ee11e424c86d2834b001423c40b1876e02c40d243358b4a206a149c61101261cfc1e883370fd9024e30889bd01261b9a115c59f0b4a13a20f1c03f0865055e1a4901d028b1ae40848966800b001431d40f789962812002c3e707d603dc00240db89fa1b4a069c3c10b96034c85040a7878a1bec1c3887081270e1c37d4005814e078c002854d090e120c24480330526142c08186d30f9e23ca004c56311e5001624483eb07d2393c115840d0912121c24180050b1215fc22c803301fe19b4431800902ba05ec11f8241249a187c3c782b3101e118c1338042801300cc09781290f020cd409e8563152e0c7420b8b2905e1001623e81e309060fa41f584891c9e0514206815720ce15f422c80092152121c30380330cda200483080930cfa001434d84e520c9024e336803307d60fa446e882b01260aa4479409387d60fa4019880120c204f42b18dbd0f1e22d47e5400583c611f41f583e9000a181c33e869b13d2400c17c90bd111e421442583410c020b147e582410256093409f8066801300241f583e9000a181c41887e911b2024c33e80db0d3600cc336880120c213944f4906520060be45a88ad303ea36f4231813d00ed055e15283eb07d23e342b38e4f08fa002400286070e8a066c8e285eb098219fc3bd90630c36055c41387e9012a05b40198519063a136c7e58a95036e0b1437786f102561a9c42184650e7d055e1a4800907d60fa43fd90a902ae0ab40b682c5085913061a4800907d60fa400288db11ba23643f5881d10060254156878702da0b14831842d80661464154812e828b0fac1f48f8d081a159c24481e308fa181c813842d0e8a066c8e285cb098219fc4c9897111b218044018961028a1d7a260c3eb07d21dec0ad9062885b) (q (ReplayFast.packedGroup 6 0xf8c207802111062c241cc8e7290fb2c2450c82f9103a21f2435c39f10d5223e81085031d6d220e7398f2b073215c45918f2890fb06bc842453b89e2135c29d40bd85a6228c05e487b944a02f621d80bc82a71fb4584852105f2217c40e82af21d2054a411c62314e114ae2958e3c862f0c5c410c1a1102f29ac1f047c99b5e15c46d645598ace123c88543158b62000c18a85c11111151685884a9104114ae72085711c7d0c8608083e0862f0f8c18b840f0f921514295881706422cbc2d88dfa864337f443d81fd19a218ac19085590596208c42682ad07ae1c0243dcdfd03fa286470048179bea151603e801d0a561ed42e088890a8a21ec81788170eca1be483a487b8b62000c18a454580fa00742e0852b0a8a2c243da8f4f00fa0074436c5c1151a147418c88658fba2b722a2c07d003a1ed4793452b90ca185c8fd852b1bbe37ac17c8add223a0c546f28a1910da07ec0148d2a8a57219430b91fb00fe151443d887d0032220c72e852b1a81220e17c8add223a0c546fd487d8b821fb444483151cb921ee30b8e3b0a560c5456283b11111151603f88650c2e47ec6fa8545002a3804436c85f223a43a42d245458c2e47ec3f687650a8a399a432c07d003a185c8fd85c11112219418a8f250fda1d942a2907a862b160c35a8cd3068e0c52432c07d003a170458488650eca007430b91fb1ea6151601985190a8a0c74400843b13ba22bc16947658632214c16587650f4d219603e801d0b822c2430b91fb1e551f26207831710ca3adc6f0801d00fa1ed43f68ec91d9a15c43e48eca90cb0c5c4328df7003a001c435c8cb1e65219618b8df7003a103c18b83e310ca21ac40d886d0d5e18942b882190b621f24827486d8fd64142435c7eb203d219603f801d0b82001c5848f21151a14745928adc85ab0e2c16a483b8b062d3a3e7c319105116960aa89a5162914ae0988a4d068f120c2d2858308e90c5e1f183ed00420c5c40f88630f9e354c41882b91b8a28040ef896b073236ac29583468f9f0f8c43183170042103c41d87cf1aa234ac03e82b88f9f218c010807f057236a469d881b1b9215c43e7486380422166221844b0e1520ee41d8d4b1a5624cc0398b091aaa15c46ab483b80420e7c1cc8b23161220ec2b8852b1b5920ee6798dd28a2311fc6f2431780420f8c288840f103e20c415c8f450042207c41882b9062e0c642e0881f0a563c9a18bc81f106200843fc88168573160c35a8cd308f611f424782b916860c5a40bc817205d20c603e807f1bcd207e01083248ff300843da85c116123d3a288c7eb081e18dc1f185110d5e18942b891fb04321fe461d8021004a207c41882cb074609146fd483180420dac570824508fe0fe61fc83a2903f00841b58e3b048a11fc1fc86708ff31fe403e807f1bbe24cc6f447f98042170459183191e5214ae54684d389a62b72288c51118761444010852b1dbe1fb475d452b80423c9440d8f488a23144403e807f1bb1144601085c116462c24228ccf31ea50f8e09083e2886707ec29543479b56206c6e742b581fa0ad41a3915e85c300bc24484510a22104a07ec3c10afa128c8af803f01fa0b8421943e387c600646b283e3004200746fc8f2f0fe7122423c86550afa12fc87288e90cd915b62b691810b1d0f8e3f98a7107c6207a20ac06907c10f963fc81b687c71fcc1f283e314e220e420a81d71e5e24cc5e487f0882b20e454384d520563b5403f85e310761abc6029047166207aa0ebc02f09122ffc23c861703ae10523f8c00b16450f8e3f98a8707ca20e43f886af180a29c41f1883112660b2c3388e44906320c480e43e389aa394c76a904716620f8a3f8c7f310722a1c53887f110763c8c16586710fda3952418c831126613dc1f18eb8907741bc3f6902a90734574001896a9063394c4998e388fe71fcc418801d1bf120c63f98623106218ac91e8277095204d41aa83ab047a095c14e869690631fc43da8f3c8fe301f403f8de28d871834361802f0fe11fce418801500421fcc79748318c4620c4106c8e90dae12a409a923d04ee46dc10686969063188c40fcf3d0a0639da3f9c60d0fe5206e03f87ec8fe71b0c3f8c4890fe10f961f2862d0fe5206624f8a2a902f396483b880d80fa1fb23fad18323ea232a3f9c7eb1e751fb618c885e8fd7040c2d8469d8d3a076a3f4cc0f06951f3e00e8007105220cc43c8dc70f930b2c33847bf82423cea1f2c12107ca3cea281c07f0f690816205850304090f965f280030b61056e0ad83e489c718ac27147b9803a1ed618c88ca8f5b18bc7b744e38c5e3dca1c0c02909c50646084806f028206441c080ba8dcf1b9c52f4777a22e2c5a3b2c3d707451d5601c8d5a8e531ca426f475196be125a39fc2cb09dd0f761ee88b48e53438c1a6471180d225aa386c35515f51c1e510831e8df70c64429428185c60a0237cc61b02e11bd600e80068ab3422c848879f03b6076417982590b1e2be434c415b80521acc0d48101063a056c2ac883f23291b9e848831a8db30c6456d46cf8d6604da164d0e3150a0b2235fc6d708ba293c0e146a3a13e0d2a34ec31910651a2e005887e8cff0c6c622834a800b00143da4675800a1b6204ec005013919c600287ac8cc700145364647800a299a320c00512ed18fe00289528c7700143e4404f800a013a282c0050a09) (ReplayFast.packedGroup 6 0x3bbc4998ef9103e33cc77b41df82423de20d2c71d0e29015607e80bd00aa3baa04ac4ef035e14b202ac09500aa069453587d4834b068404a405581fa025405e80551c160694706806910c60f8469741a580d200841f5915f1c2211f41f087f51a5d06564158ab680ab015404a80bd10463bc403483e110c6207c6be4055803a025405e81a503be1bcc22d8f83032a3e3c03489e1119624cc0fe83e111a607ac3f18d79122a13cc02a85af0c85077e05e8095003a06940ef885b0129077e0ca8f8f1f260be415141a587d63e0c0ca806912663e441f085711af210cc7c941959f0601a40a9409581fa02f46f780fd032a025405e801d034a01ec73641a59172002c18c87b50eca2a3456e851d05e63bdc679858f1f41065607e801d012a02f40d2840f1d0e01ec00587b51efa185c8fd8194834b007404a80bd081e3ddc743881f00f63df40058b231efe15c40cacb091f01025605e809501fa04840b5ce0d1d16007403d87ed0eca1ed47c98f910ae23e3a04ac09501fb039c07e8c76812b02540b583ed032905be2078e0882d702f42078f78812b06945658589012a05ac7974095834a0254565858900d205ba04ac0211cee02546fc41a5817a06160908ef282d7127c07f816a82df127c0b5c36101ce283c0b5409580f601a460c847d159616241b487e702de24d40b68185012905be2ea841e82a725ac7bc40fd8716204a066c07b001502f60ef84d5017a054c0b785eb0bf60f8c08c848901fa00bc5ff81a50fb619b424780cd082610ec2b18901058a09041a082ad109a42445128f0483bf135405e815302323c0c0348c1d0341068e17c863882a7135405e8153056a0f8c2e081a282a7054c08c85b482a7077c26a83e3034602f408c81531e1a0ad63578c050a89077e0d1811903be37c47818d5d00fa0b5a0efc4d5017a046420a8f028347135405e8119056a068c07e8e1d002e362c088c0370221068e08c84d5017a0ad400a8f05214203840ef81a2856b02f408c82b501fa3c1215ac0bd07c60464782845b057a077e1e0857d08b6128c8af81df03c60ad429c42bd823214dc0a6915f07d611f43018fc71c4a364c15e84c48c07457c23e83eb0232180c3f6807d1c4234c442f91f52305180e4068e1a8a6f38744068fd088b718c40a641df88b6084a05ec7dd03be02f42448bff08f2123c2b3910b2186147408c856d1e1912861d58692817b180c0ef80bd0fba04640a184a1002e37c2250cd5d0d5e301400a841b19a21e7c31586f900062824250842513b214dc5c58a4908e629ca250c6af174e12842f986e1827a23ca301c7dd07c6170608c855391723c3205ec1df0fba0f8c08c8553005e12245ff8479091e159c88590c30a3a02f42b68ea2817b01fc2f180bc8aa70f8c3ee81190a0621b408c87ed1e19077e3ee83e30aa6077a2abccd10b1e1c142ab864f08f2122c30145538b8222e415281191e1a3c0c034879511d21b5c2a98cd1149246dc7848621091e1b84220825900ce24143988bda8aa71b5c3cf87950d5e47ec2b8891d14c2193c3b8873306b6163438281c30aa61ea429389988b8304640a98e6f023201fc1c985e3151a14744328f0c83bf04640ef85b5953e3c0a0efc1190a061f741f185c103be054c56e8a8d05e614742da858f1f8e38947ef844101161fce65582d28b6b163c7e38cf316463f8a170c2e10b69049640c81248fbb046436ac1211e09140e03e807f1bb5131655c8fcc894f125c22bd0e9223a148446844518886112a15ec07d05790fae313814c87c7046418bc40f1e01049622c845682330c5c092811885af110c17e820d99562aaa0b7c16f08ee11ec2be859a82df129c1f5859b0ca904663f5820d02320c5c1f1845105ae0064010841b1e623d1436181fd09f213147a3816f05e612742c744c5891211e436184f903fa193c5398dc715663722228c2d70042075c79842d785ae114476d881f11963b1c88e8bff091e289422387f31aa111462818f4485af39e403f881b0eca08b67a385711e91083608c87eb081e3c9208cc31702320496411820c82330c5c1f1888308a21fe43ee887d081e00ac20d81d305ae12245ff86c308f2195424784f90ace15f486187750a3a257402184890eea183c2b3802b03a629cc25f81cb0826131427881e5014a43cc08c8243049622648748077216e2b740fa822d12460cb4092871714610b5e79b8f3303fa23a436b862b19a21e7c8db862114aa282437082d7091e1b523eec4510056054c4358e7509122ffc3618479091e13e42b390c30a3a1fcc3ee870b223a43a443d47dd9cfe354c6aa82cb0fba2752435c15300fe21ac2818399073e1d943618a8d15ba13e428e82f30b1e41fa3fcc3e3062e220c22881d70ff2006443e8f371ac6189435782190ae247ec20787950dae1e7c48e8a610c9e1dc4399835b0b1a1c140e185530f52149a3fcc31703ae0f8c441845102a639d403f87651e6e15c479a4451903e114473d802100fe0e641cf8a8d15ba1474179858f0ff11146010815312661144448ce7d111f15c473f44518042054c4998399073e2a3456e851d05e6163c2284883862e0f8c441888f0032224420787f31ac122462078f208ab3156423c488f881e00ac44888951112228c447848917fe11e4247856710f522564f083991d7922460eb8f209107103c1f1881f1e4e))) (q (ReplayFast.packedGroup 6 0xe061c08f0488e3387460e8d8a87033c041c0847100062fbc18f84571e191366221801b089511c623884d91e1a3c2418f911d132e3c0a26cc31f17de06a426c8fc3142a0a2c7b1846d1c4113660d48bef0c561acc4b3834f00ce28cc34a8621091e1af40028aa288e311c473787d5034111c6055831f223a43a4019801308e23c34359862b17de28540d489670a6e0a2c1348a330d261a543d1848f093219b4512843b0826121c22c88f3027a010a238c4d50a4219345ae843b091e11dc23d84870ace136427884170c1a1dfc5944301888e080400b88cf14490b6e18082da87030e047d28fb708e2040c7da8fb900aa0ddc28e8005091e0c7c22083f708ee11ec07184f10af6007c2758e190c221ac4474853288e30c7c081911d08e2133628580330f52256c20688a10af62ffc23b88f30fa61162238c5850a9a123c28584e908450ee64748049099a1b4a1c0c3811faa3eb402a8fe1069a200c0a282310682159c3af877900de20ba1c0c3b91f560e044f884711f4d18fe36983ed8a020d121c0c31f0f063614084896b07010ee61f68f0702121ae41dc8f028a831b5c29b4509863e44748fa874088e30ddc18f851d0d4a0fda1f6c3ed00aa3c1c1c0c14504620e041a085671e16190478743ed80aa06841f68e9d1d4a051411883410ace056c3208ea087db14246c6844704020fb431f831f06960d942388fd887db0fb47eb8b570d5a184c36180cf1c3d142602a814504620d042b38509063e447442f8447103621945f7854090bf19046ca454180aa19047f34509846205141a781090d720fb402a885f10c6219c284861b174a02ec2a0486790363642238d11d0fae1f443158471144921962108a250a3a123c213840b08ed218e0ad8fe290bf2a8c5f7482f8c823f72412c47d0165208e03e801706e11e0e223911d0f06108240dc3bb06352066221801b10190ee618d831f000a42448fa848f07721d02409c917223a013a406c44b063d1fe622384bc8feb13e478d47ed8c1a1bba3efc76520190e8e4298cb1074516a607f812d0b5246ba322c81d0c890c165178f16812b0254182441d883a0aba386c35b04e21c32335c1f50cd51f76010801f1c2d1f6e71082011a610b7613e82dc85b70b6c15f47c7805a43fa3d4c10309011e76585893482bf01ec0af46fb957e4562182c3490df50b7618282dc8f07147457547759f92007c71347718632013a37dc6fb217919ae4148853036619ac15747578cca0d923a8ca7b06c913a628e84e88e67080c224882e8e0b16140a0419187620d92046c08d03211bfe1a086408de73e9c00e8e2a83e707cc38746bf94fe22f232dc5b71b32005c71545af93fa16ba328cf37003635b2268c4d11e25180e32d8df7002e358a2eacd5f002e37ca2e1cd97002e38a22e0cda3002e38da2dbc01b003e09bc699409585f202522d7caf51f4d16ae71380171b29160600e8e4a8adb1dac12042a1839e0a840e84539849e06721fec6a307f905de172817689fb300418f43bd80463b3a16ec5a703860b741a783bc859f0b3c18f42d781fe0b5a067c07b019d081627e820483230a040c84199803e0662049c60d01251276328849c830300c40c04537869e2b2219cc3390ead14b600f88b68517000c35f415b82b60a2a279c0ff0b8507fe24181fe814f16ac05344698ab611a2277c3d31049139e2e2879c818b0034062406d80da251a262c61d1dd50f3608483cc881b121c206449f81fe2f7223ac01b230501be140806e8867000c527442b8202267a0d4c6b30351107e0d68054882b007c49341a78036069a155c61d05550f3e165834b079e0e421fcc6b90e990fae6c680171c3d0e861d086fe87cb040c1f043e38006219c53a43b38fbe0daa1c5c5210ea10d1e16583e4862b148479b4167848a059a170c01d004237da030d0e9005617bc5ee82e10ace0ecc879806109e2170a170cc1b160617ba0b3c47f02cd0b5e1b080e70bde2f742c08a0e830b1abc3cf8bf3030902fe3e8881d017d0af61e9892503390ae603382b5971a070a0c2c79f0d5e1e0c530877082df11242db918282d700ac29d416787f20daa0b1c24508fe231202ac7eb00a9057e00f8370823300dc0d040cf802e03742238201017b3b041b5405580aa3c1c05e80cf0fd6046402a8ef4819f162460c8acb019e03f205ec7eb00aa046405e81851de902f607e80bc824b09140af88b2817b046402a80bd0fd6383c746801d00f61d943f687b51f323e6c2b88f96817b058c08c805502de02f400e812502ce01ec61a85b082cf015405e840f062a3dda092c11902c6015405e8583081e16c423c8f771ef2003c0018347185204920b1c0fd023201540b181670fd600847078e8d00f6207c3f687651f2e3e6c57791fa82cf058c010811900aa05bc05e840f057201ec7434163823201540b381630b061ad42d8847b08f243f4001816b17ca10ac273854f08e9058e0b18f8c82cf046420781de817b103c7bd405580aa061405e40cf86c2039c63b80cf013e059a0c2cc1909161624565879506c2473c07341539832243c04f8c76817b02f477580bd00aa06140a98bff091211e42b3848f2216135420d849d0ada3bea0a9c48908f215f401786c309f22ffc32a81d705c23e3c7c881fd0eea23a432780030cda104c2aa87c70b1a3e4c5598152830b02f40c28ef10e22) (q (ReplayFast.packedGroup 6 0x19943bd9195005605e41328243114e11f4062847685e316fc02384cd07de0bc416589331f0600ac0bc806104c90bc61f78f91005605e41328061058a272460d855f125501861219243036e0d04414806104810996132823c82d719bc1a4807f07de0de43b285e307460d9c83181eb058a14b43fd856f02d61792089c0470b7e01441b68113061e161c27685bf008e13341878587095611ac2d682cb0666041c1788f82866716fc02384cd061e161c2d682cb08d612ac2f0843105e33e3c6bc89150ef6080c59e8af10f020ccc17845e1a08a36cc7c18a830b0a1ecc50d4587a0c209c40f7824112ca0d0434544cd891212d42c3811f09990c3e26a8587061e00e44b28069163e3e0a187c4d50b0e17844999045061e36ca2f0c4d50b0e16b683490470cd637022c3c48917fe12d42c388c90b59044e1b6807f0bc217fc30386470225058e0f789648227411c089802120d2040c0b146078c8e418a2ffc143096a13342d645e186da0d2403f814309aa15bc2d685e10f4e31f442745e1a0d2411c010806912ca058a2d6c48917fe12d42c3881b21a10db6838836d20da075c82580211266419c3b2807f1f2a041c218c11f0b0a1ecc88783b3813e05921b6c1ef12ca370c187cb491505069e7ca870520cd01461b68050822713b483140518b7e01446fc40a987b20c3c05440638b0a43f408f8107091a1ecc2d6816480a316fc028807b115618a4138910f0482090c18c83411052214c15789f51125014602885bf0766393c72884ed1a72080c2f08e450862018c13881ef221e00341208243068222d40898829058a069a2f0c8ab00c609c488785ff0482090c729841d86820d1a1d9c0510b7e0db403d83b3083a418482281030c0e018a20ec07b003a07bc88789cb04861f3c3868db287670ecc165841d0a0a418437b9068883b36f437b8dc0876701ec00e83a386320e8a028c5bf076601441b6c03900c718bc03140518cea2294138910f03de0904121834124860b140288e451ca210c410188b51052209c0d390a9001a1072028c27104820d04887824324860b140f7807b01ba175c005836d06d61f3c3f087e5208a17840f5800d00a122966d98d3900d201ec88789cb0e1b34e412b8299121a181e00681668767011c2df83b30e1a22ac452860703de09c4887824104860d049218347058a394c019861b0a3222bc18e460780f61d94282860720d211f451148af83fe04b42b1846e914b22ac69c807b0ee10ece72b906d114a412c03483b31586370a1d9c07b003a0eca452c5051b861c360f785868cef39ac4dd8e688cd7199422445e1804209c4544890d05e619aa128c07b183d020e12880828893080c224831f06ca0d2c8fa882b0fae19da282c01900f609143e743799b66141482341639b82058c10185e106f11a2e6de8a8320c50de63458378840b22bc2c18205114919d6010801d1c89178622482c5005613c42f0867482d3162460c8b0d02d11c266d480691b49011e02385bf1e45198e1d88b228a5b240c034904687df008400c8db2808f07bc02342ed80f601fc7064047808e0b5e2df8f0482df01ec5b641639b82198c834414f8c521382048c62f04e21c341204047808e053c048804702c605bc2ba8f3e82df39dc4128ef300fe1d9400c8d648123011c0a780470b0e007404887650102209479f8009806613e430d8519063a448c10584c108de121c004409180f601f429640478b62024402340bd85da338a023c5bf15860b5c7978021104a24cc02391951cee35947798f3f00fe448c1b587331e79011e0108de31a723834729807f0bc6448c43f88d31ca210c41018675017a05bc02342d7a0863b4472787091b7a00ac16b8f8d00fe0dac3b290630026448c399906082c725946fc413386fe049a048c5b10b7e058a028c4f1025e04b40b6813301220fbc028452d904a3a2a0b1c01d02c63b1403d8ac31b66175c3b28829208e448c822820313f50ece1d9852c82c722fc76889331daa2b0c8918d4f1da611241018162917f2b0c88782431aca11fc16648b788fe181a0b3c01d02cd22ce2208f508f871f0c512458180421602457c62f17c911d635184748f9f1f3c45a470980421c22455c01d003234e23f9c01d003234ea384c0191b691c0e5988f2e832b065445a44e780162c22234c5210e05101622187f305f9066e2908e00829b40bc80f8a691c75034e1d88708807f00fc251814d0782457c523860d0336078c23484e721ea10140694895802a302c137419183223d92441c485135921f608184cc90f7041c2c2804890db0e64584486b8a423c32433c31f09ee241c21747cb89ee0662281c5030f963812432c6170981218e0ee924d19f11dce356874c8a4b14943b947498e920b2242fd24d1073095c12083cb06c513ae03d84ea87af19041eb80b2834b0694364482f80f61152412c15301f9206e23c80c50b8e05fc2c5480d88ee11ec2bf845887fb110418d909108422d341fe47838886203235bc48f08fa294a2a8c243104913ae00b80dd18ba0db206cc52101b10e0624488c917fd0d7e100855085ab0e042758fa510363eac16a8fa700d225ac3c142d58f061adc41c835f228e296c36182d4903704242d887838cca3eca275c4eb07011d063328fbe8b4b228c2d246a585e6284a275c66500aa3c3a274c6b9021209fc28082d91181) (ReplayFast.packedGroup 6 0x9c43178047099a095c88b8299010e1a540f685d3091e14a449f81371e4d01866b08051811e002487c805100c2011c057836d0237199476740af8cca3562047c009011e15d451180330a3203fc138910f06f2090412183c50682491c16283330259018604780610e0a0022054c8e322c901861018009011e011c20d83cf0c5e09940f787b304e2272c887800d0482090c1a0835906d601ec08d823500c202bc30a85710152491c12b81c3058a23a414f873b043603ec05d815d0de2197c3c680a2815f09c41208265001a443c3d981ef1cb21b5c474829f164e03ec0ae923113d10186023808f00120dac138824106b20d04887824313961ecc0f7924300c20b1487480af0ae202a412b81c3053e1cec2b380bb150a1bc2057c0af023701ec13882410682443c12189cb0f6607bc1f78d3b099a23a414f8db50afe15e405d924701c6072c1628dc50e72144c37840af80f60c7c88e87e308ae1144057841d02363cca1f7c3ef0ae20c7c22b8d6c87df0c7c22b8d6d0236358c0718d68879f011c047836b00f60f3c2b8806107de114421884570cca414c2668e5e8863199482f84cd1cd50fbe218845707dd10c63328dd6879f011c047836b00f6018488e87e3079e11440578431083a115c72c84cd209910c637c866520b1107673184cd20ad0f3e1e783ef8cca372a1e7d11d008e115c1e786651ba10f3e13880471ada1be451989e9091e278c5124203a1f20022057c203088e014e02980af144908d649f88b50406111c057878a80a30d34854834b216e0142047c009011e018c11a42f188860bc462643cb848a02ca1d9c6b7023d0bc623e811e80c7041c0314235811e0024023823505e2355476e8ecb088601a41388061047a099412091f50632090c006834109fe313492384f108fa0b14097815d08f108d6178808f0012011c11a8d6b0796413c03087b304e207bc1d943cb811e08d46b5808f1e6a01a4004804700c21ecc13883b3847a099436b88e923ea0a7c120800d01f634a40ae915086db1144030436b8726018211ac2351e6a22dc6ff42359a7e01ec1bc40fd81fa30642458acb0b121e5407383610e864692047c23505e20024047836b070237fa1b5c07b0bae0182047c08f06d635546ac8665079d0dae047838106d60dc403d8d3f05960db21b5c6651a8637541b4c07b0ec9023e60c848901f90026004808f003235820cac63f0091053e03d8e08811f0024777808f001239ca06ec443111221fc36f408f808e023c06e814f0c5e0b5c0ca40dd86d2011c00480dd073e20a41b5862f04e2443c4e5824104860d8c0d9918113dd0dae1cc88890836448c3e1848f04e228cc4f440dd81ba36942b88399156e36aa1b4c575099a05b6138910f139620e206ecdaf10da36a2047c08f0012011c43e8d6100fe0e7c20287eb06d24092047c08f008e00246b0807f07320374202901e81bb002406e8b231e41037602384052045023e02380091ac200cc03f836b0fca03740478e3b048a16e4282847d10ca40ba047c3991146023c6fa40dd80fe2ffc0eb848f095a3c9a047c07f06d61f9406e82450b7219c4047847d058a05b423c8b0308bd0da63328496868f0e6459142058c5e1ad410c8204827300442d840098012008435f8019003a34b43178271099a122447481d7048211e446b86e909410026004813904ca00442d88235029e0656317827113960da41204009801204e4023910f048609c41208341068e018488e8e79048639d46a281950aba0e364488e7a801304e41328011001a011c20d8009046b0bc473e413984ca00441c681390b6218bc138910f13960904121836306820f241e5918103da08d40a7841c8273011c1c683ef0766443c12186bd00c244746ad8ef51de206542ae8ad7027110761a38ef8831b0b2c0c643ef84ca0044006804708360e3400483b385e23be21c6c38d008d002618e85190c361fdc87a848700122a5441f88f2871b0e7c0304379863201821b6c271221e2e14120436986c628cc8e98692827304e477d43679d1a01f46f242d78d6a08642d84047808e0b5a0d3c4a51269058e5548240808f16fc0238f2280c710c403140478b7e011c73b40c580720992030c853105201463178271221e0904121834113f206ca023c051018a018402385bf02c5030635580c082c713b408184cd07de3cbc0a781a702c60b14015850d025e04b41c6833390861bc20d3c3ef09aa412c6e181a720da1b7403f873306d5058e0a784310cca058c1d1807f0665058e6bc807f0745018602885bf008e13340b180610072259458f8f8300d23e32030c0470b7e01440308f3a82ff09042f78a39093d01862668f2f00560fbc034806100d200ac138910f13960904121834106c6490c1e491d3058a15ac39084a50c0205fc5d9433388923e3a14fc3b308f10996138910f1512243414f824080c305e41328061058a272460d855f09e22174464846108e647a20b1cf4302c607bc01583ef069201fc1d182c51e760c3e03f8369101615bc069853b0c1105ae0b289591269044e1ec8a34818b011c2df805106da1334062816b0226040c266816b07de10c47c882f184e2443c1208243083905ae0818964822701fc1f78770818b044c02385bf00a213341b6816b0cde011c2df84cd018a30bc0348aac818b16fc02384cd07de0bc48318f8d1206))))) (q (q (q (ReplayFast.packedGroup 6 0x105a06ec62b0f462822044c0391e0d021e043841b00720024044821f05aa18dc1418f010c561acc50a821912ce0d0406e8285153a0d1c2a0829e850b13dc18f90e91dd6483478740dd9f92037432042839f762b7c5f7421f8c56106c7db8fd71fb61acc332877b04320c9c89b896705aa0d041a7875d035214dc3c9821e8113021c20d800905aa185c2498f00810f022401c8f071e1a021c14182850e6a125a14fc6650ee90a16290911d21d22d746568bb4850706ec25340879f8a3f247da8091009e0ac488e8f5d010e2d7210dc48f08f611dc2b3847d07ad08460198483090e19b440081ca8113106c01c800901123e947d98fab1f620b540eb8665056206447ac40899e1a00e4004841b05aa185c01984c108fa022439a84a6837719947f24191820200241ae81dd19f209d4926879107a20c4c15d40898c463f5c7ed866501660f5c18d82430ace08f423d8259091e1a1c1084087891e33e42a88476807305cc01c4063888e12ea01cc0890fd61cd4781803900c61ac431582190092184c4718009010e3bfc31c82f3153e23a41a2853f0da5021e18f839f1dd5018e01c86b10c560864309852f00120b5431b85710092159c18f8327226e018c0438fbf1f760f5c1fa83f107ed021e043814480c700e4358862b0c2608640248567001214bc16a863706ca238c03183991eb5018e193913711c605141a08063032106ce0d4828a818b140447940918cca3f2201cc735007202447868365017e3c02048c735054a002429782d50c460c9c89b86b90c2618dc11881450ace021e1a08f0f00c71e1c56f40399dfe002601c8063010e00240d98f06811314bc782408780120a0c01c8e6f00723c34043803900120224062852101223bac45e8a3e81bb3d742b78fc881131b5401cc0090506022401c80dd001106ce4b680dc82e717c443e40dd8c5e0f3406e8172811300240dd803880c70a0c00440398012018c01c87bf12da0a0c3178021011209c488789cb15f6090c06e81ed03ea0f6c0d9821b105220ac2288ab71b89037613882411396022417f82b703861ddc8b2403980120a7c169803901ba0a0c73f40dd8f0a129a01cc2d300c60084004803901ba0a0c04883471df50376010828504ca02441a38754807318bc010826505060244887803904860c0c77d80dd1ad90c0e290886d1df2356c59c83dd1ded0b4e16981211ced0b4e14f806300120484317802104ca02448878f431de600e4121807f01a635943e78b3116723cf206ec39901b90a7e004871100c5024613881dc80c70244798809100c639d20b6c07d1d11018e004828301220024031810115861afa031c09100c600244b6800904e2077418a8a3f1f163e240aec457009d03f623d84770efe120c299409180120a0c043c00912da021a031c009050616fc0318f2f010f0024138824106ae443c4e584cd04ae445c043896313d1018e2078008808f005c70c400980123c0400480471cdd0186169848f0bfa11da023c047001209c4030809102da099412080391396018c1b191d30ad6123c7878f030cca1b9c6ae4061860603f41b6804700120c0c78382650072443c3d981ef1aba0a7c78685711e1605745918eeb00160184420429f888621b4290855d097a3bac442807b21c637c426f8567053d0db60238009060602447878f09061319940714303801205b478142d790fe222449640918122011c31782d681fb03141374091808e00240b6830301223c1c07e8069112a448c775815d868e3c2a048cfc1012203f47ae409182ba024445e415d8c5e09c443689cb04823f1c1ad879f010e0572181c16d008e002487c80910606459431084c500fe3c0c45e84051ab90c0e13882410c5e1da43b6869321fa235a102d1b713d105b6062830302da036e017848911d212d45ff84790026036c450416d860608142f8816c840b0c0c102804686070c24181836b805e12244748bff08f2331425285a30702162a184c30900123c1a199c66514390c261818047001200bc24488e905e22ffc23c85eb091e159c336910b082612742b0858d1e190c0e1818309002e00246f8430980123572181c309008e0024199807b1c4e0c0c85486650b390cce19980468613011c18483338726214c1814309801203f428143038c5e09c44e5910f0482095c1a0899113e60aba178c64f08f211ec252859a846b23f41a0846883e33cac4cb8f26829f18cc184803903e1051e03f807b1c1503f651b80fc815301fc0a74051801608d2004c0c50012014401086be8013014400490f90151048e3328d428153006400e84cd1a590186317827113961b5c120835902b90146004812300a21aac0544051808e014403081230d7a002487c8f21028e014479686650f06011a0a3cda9028e038c6d584a70f91048e03080510012011c1998303161e153408f848f08fa048c2218b7905e1048e8129023024602ca181c04700120144030833321f23c8431781ef221e09941388243001a3c9479684430cca19347958f29166a211c3bd88970f5e07d46fa82c503da05e41818720866736b41998b0f023e051c6d8847d0ef6048c1ba43339b5a36946d4870909ee20940a38db10ef6225c69a910f0f6609c414f82410ace0d04609423591121692101c6652081023e400845880c301841018051221e272c047415d861229040e1408f8486) (q (ReplayFast.packedGroup 6 0x1e603c835f072a3b0c05780df1dcd0e5600e807b000e1ed43858dd086bf390c6a180df1cd10c26019861704221302180c01d00fa119a0cdc3651dee0c046f741918026074c021417f820200ec0e983090faa08a40c8835f072a05fc1e783db07d600740cd88e7009d0fae33282b10a6239fa1edc1010faa074c114819107b60f3a1cac101142a1acc0d4862b12ce0d041a7806714661a4c3c983cf072a0f6a1f1c01d07c50f6e1ed801d1bdd0f6e33283da87c7001c46543db86ca278477b43cf9dfa0f141e7801d1c050f3e7a888cb073e1e121e2c31f1d02380c00e839e86bf04841af83c502fe0bb42b7866505430c7c1b2832706de20ac3e89137079e27845ea801d04b20a8472943cf9ca21bd47694191820200cc2448bff08f223a42608a73094a32e4336828b05b204ba0bfc35d02fe06421e2c1210202285404886b3035218ac4b38341069e019c51986930f260bb41cac56f06f3199431d42ed9f1e3a2c1768e0c86bf04847a142ed85da1ee2114c03302021f5430b862308ca04c436781d70432120c25280f908f6172434c827506be08a41898067069e21ca1afc65f0e7a01da184c12100660404182c01303a60c0e0d08042860300744f042ff85f219942cf42db86b2272409d81c280f30b6c0fe807885b717346e8407986ca101c41583b704b22df403c42a1847a09041218341106a1c02119c6650c99037e16581fb0032037c0da8259104e2dec1204227803a006469f40799b62375403c8dd081bb187c0198226807700cc01d8233019e0c240e9861f0066087446f848901ba040425982df05b6004c07a815180ba067206ec1d305420c2417d8243043a11f409082ff01663b5476e8ebf02a2037477242ff861204847708ec31db222e406e8ee885b7187c019810109660b7c113c22701e90a8603682ff043d089e19c82a080eb089c232803700e90696179804f21d21dec332864109be1d6c153851d0f26069214cc35714960aea119c0b5037f00cc067c1a114d6425201dc0ab016a187c1bc83cf0076237c067825b230a070c10e91d3072a2c84252818180ce1a5a067c1bf03a600cc10f821d05f611f424482430466199414c818105b6033c18088b900c6372a180c3031b85033e6eb8e6b019e41ca14cd02d1b62080c81d903f06be40d2119c61f046602cc18d8365063e42443f0908b05320f143228dd320de0c047334299a05640dc81e83bb1b5908ce30f830506360d940c090910fc2422c3228dd71cd60c0483941bf8c3e237c0e98033020212cc16f80f50f8e067419c82a100ba120201dc3cf06f202ac05a823300762eac31e81bf05f616641f1423383a608cc30f821f0d762152119c61f0066040425982df01ea1f1c19c82a112a210d41ab86110581087e43a8947043e0a6411943cf86f202ac06e80b4878b39846e6882f20d10efe1ca83bf22de145c25f43958066121c24184bf0f6106066e882cd1cc90376315861f11be00cc10e82fb01ba120c10c8459163a2c9c2b1818105ca019c4ca869286f302ac18480b486db019c4a18345848209241ac81c2861305dc30f88df00ce087417d8211090609244ca84a501d10c1630f8db1043a0bec387832708fa090c72187e70b710c0e1668e56815b04c4056809b07290bfe28c831d128e288c1778657014e1bc216dd0712102054483e42d380321f3a01fc52f007d0ade1e884e8853f0a9418242938a5e1caa023cac5008d0a163f983ea83e700b40f942838fba1bca11ac6b30a6d08be35382da843f0bbc1f9421b805613ca106c1bb1f5500e6055803882ef08940bb41bb84f600220d9c60d0525069e11881450ace17420afc47d136211e205ace6f007300e436a4047808e361a048c1b317dd020e3328198807300e478380091dfe0154041408785f206ac4cb884d1136221411a90bc8107021c00480830836154c16a86231672057a041c08708360024041857105a9020e05a808702e215c404888e90dae18ac2b880dd0e6a0c7c31c88e705e61474353871b0e2e474c39787310106070a048c5b5012201ec70d86690612389a048c00b145a21fc0488aa723ce110410640b58012021c37c841b016a0b5409b86ad02bf3ef43a084a6816b021c37c8552810f002477f8055010d022600d8404810f00e47838089016a021c7858f0300d213dc39a836f1e1e1f142b38eeb08f605e40d340b5811202d47e281bb02be388a05acf031be213dc4dc4089810e002404480b51dfe2ffc247848908f2159c88584a50d8600bc39a8f0d1e1e3c2c18f8327069a18e43bd911d226e201c179821e816b002477f808701123c2c25580b51e1e199410d861708ca2934278836f0ace11ec252893a843722e431c82f31e1e0d344038327226e0c7c88e80290ef63c34315821a816b02d4141822f0e6a0a12117c6170a0600cc11742858c2e0c7c2338455002a16ac26087c5042202e470242838c2e365469887c50cca01ec6b88467002a08be2608211017317ac252880c816b02d403d8e271a6238843ed8665080e02e450e40b5801208bc14182851c4e38843ed86650ef6111c2038a1d15e202d426789fe850b033c00b8aa714590a0e45c8d931b2a18ac332804f0ef6167431c8467223a201c40182f3002a086e06e821b043f108c512851d08760864307871b0e2e1e4c38e875b09ae1b1a10cc4c1134e) (ReplayFast.packedGroup 6 0x2d0434941d983a601a40bbc03122a905be3248f2c82db22cc7a1414d80620f4c1e882eb04aa1972054c2c70e4101363f5804c8117040c2868a1e80cb007c233404d809a022c032803b03a6407c0a680030c3240bc09087970152409c75d84c31c7505360458065029a0484813414d8076022c03280310e1e237c66889432066092415c8177230a40bc0a68da9077621da045c04d024200c40b68069011642540d0408b82da01a403281d303fe18740458eb9205613dc4dc80a91c71022e20186190c3a01a40e9808b0153093c11e879500620764009408b9bea007c0458ebd02de3afa045c47f003e02a40458f7d068e40da0ffc16d006201a400983430492237c0e982b9230a010a0d7c03b1e4105b601d80651e41036681b8e3d207213dc00f80d882d3007c00d8d3a80cb048403240cd828e05b46f0406580ca3cec03280cd010e3cf40b48795049e29e411e8b3104b2136c1338d6482d300c4032808700d200ec0d786a90c3a251c17788df02d106be5988df91372033c73b408780763cba032c1af128e07d453c808700763cc411381d300ca0a7c0ed8201106506be04381d3035e30dc1798557053d06be0ff8227010e074c0d7829f15ba08068fa8a691bf506be04380cd03fe089c032862b0402098c0d78d3a84c729a445d91f509a5089e06680871e8907fe043803b1e6101963578064810f00c401d80870d52187453c894705de237c0ff806902d328f4009854b033a0d840b441ff8076088430e8cd0810f033401d81ff044200c401d8263010e3d4c0b7801f0ca2089c700426793ee019a131c8b91e9d088645c8f3683ff033411081d30a8a01a40188cd10c1a07fc00941af95761e7c8f6869304ea06bc13490f7045327dc0e142278f2a093c4fb8940844300ec11085451ce90886055803103a63344306895d03ff2aec3cf91ed0d2606bc87b81d980ce27dc02141af846e06120d2c07b0115066e46f825b230a070a0b7c4f708821e620a4c3ad22c10196220862b0f3e0194179858f0e26147438e8d1b123d01960ed8065105a14743eb8534810f265c04388890c1e1912089c31509bd042e0348aa081bb00c486581270a7e146c25884250e2d034600f8b23000e11b474840cd82ee186446f80cd057100ee06e80d10076107c18b40dd8c3e1c3c0e9803b0c3e042c0b7872701b9034601d80550fde00ec0e980d102920152068c10b01a21c9c01d40d1854a042c01d819b04ee48f411e911f06b6095c01983d9053603c4068801102260af45b9860122b6104a0cdc10b0076074c30f816f01bb00cc30f88df04ee48f44a1835b04920ae48c282e501ea0374139801101a105be46f8177019a099c15a41498d5205240b7410b821600ec20f80af0169062e8c2836c82ff237c1b6416f8a3201b415541498c3e146418e894705de2d52091d18501fa17a42be88df04b62fd40e1410b8076107c05a82fb0492087430084830646187c46f82b907920b9407a8b2b0cda062c2be84a50f42176207ec61f077d037e0338698807705cc01d40478a7a08aa01dc047035a00ea066c24904422d92057c21d0906187c46f803301fe02e41b684590cda0aca023c04714464714243861b0a3207fc18e8121015e048c07e80478066033c023848917fe11e431e84b5019a0daa023c0df008e00ec6fd810b1bf601ec73c410b803a042a092c16f06cd042e3da877120f1037e01d804703ae00cc30b84c108fa042c06f812502920a1418484a50172188c23d85c90d3209640b783190ce6013c6e541259b7a3b440928e4e8293052477040df808e074c11480de82933b741e58de481bf0c2401d803303ae185c260847d094a02e423d85670292037c0b78edd1dc2191c7464149a0620f5c81a40df81be007472d8e5f0c8e383a06fc7651e8d011e0238a23238a121c18e861b0a3207fc09080df01fa048e23785eb0ac2052404986f10f020ba40338411047903f61848a23238a186c28c90f502b60c7425280b90c4611ec54a85c90d321a44134806704c6309206fca23090e0c7428c80af949a118c25f861b094a05c40d980fc808f00cc0678047015e12245ff84790c7a12d4066c5c7016e17d4079858b02f2079205bc5c714e600cc3368cb90826017c09440af824205fc01d80af01720c2405b80cd1bf2007433f9029003a3b4c1b49068819b02dc253831f06ca239c066801d000e278473d40cd864e44dc1a587d91c02380c6fe8dff1bea167c165877b034a135c36640af824205fc01d80af016e03341768f430ade0a82066c0b7094e066c1a58327078a1f6489b856f019a00747008dff1bea069430240cd86ca0dc44f08830816f01e4332878507c63d42057c17f152a011c01d81d3026e188c52683090d7613c425287a308f6291c34c856704b209d418587150e3a0dbc87988990fb2227489b889b2116228c0ec9087015e00740d786cb0cca39a2057c00b00f201ec03e87bd1d26069474840798cca380a023c36b02fe00ec090804702fe0dac01d8079152a074c09b862306121aec3d184a508f6291c8f086990ace1a8413a80b709e243cc451836f076e02bc091801d019902de019918d04c61ffa03cc12101720c24023c07901be19941b287d1076e0d7c00e8047044e34f41c880b717a90d7e1b283b713c2119c6a9807b1a79037e03c88ab0cca0d941db89e11b7d))) (q (ReplayFast.packedGroup 6 0x9ce0908f17069215bc13988a3123648743c387bb0df23c6a139c1211e2a020401980cf1ce20e6400e85d51dfe01b43e28f1a832b16c441d8003032909ae522847884d33acc03d8e3483c72f640f142639c5601ec754425f9c5a01ec755425ba02e21b4803425584aa3a1403d8e0684ab01f458c42539c1a001c74541a98d662fbc0018967069e10cc31581a9024a12642294235a16e080a114c03b1ac5089e60e8e76844713dc5674221816a006c00f8470813b1a745e2809c82d705e42c2816a840f10ac1108887108a0094103422181da0b8c080806f0a1a050411c812e836b042401081fd05ae20ac3e885f70369080e0fe85db0b3d0806244842c83b314341718281110e0c84421830c80af0d2402b41d18d520bec1268249043a121c24180350c3a0ae41738b0506761bb428784fb016228aa049c4fb012507264188e10811f120c27d808e835f068409a84a9247a09dc12d83ab017501661118b04809b1c3c30c824f047e00b402c804c832b160c35a8be508f6126c344876e8323120c19a8064809b0f443c0804c82eb000c47185b10ff9016638780030bce26d4127802d0f020dfc0e480590f11014e223911d0fc6014a08cc11902e9039e60c8acb0b120d8407381838d1e14920bfc57b1215057e307870e80e31004038407580ea02b20a5c15f033d04ce8d682ba81bf1dec332814b0695022e3bd8d6e80cb106420b846308b1015e2b782c8808f1a8c4ab402780ca011c2b482df032e0e94081808b0966009c0a48b12809b0f4c1be865c808f022c0328103009a011c1278aed13ee037c02b880481bf07640c14047808e0134032808b020600c447180c5026620140e281d1029215cc4ca860d0162037a099c03100260bac12681c9047e0174099417b838a0522023c08b00ca237c8c2825b033600c41b680c511be019408191d30a5e48ec03380bb070e129402380b0818b04f408185f301890536474812582060652045c1a1011503a61d9854c81a319947c540bb88ee03a42648696813319947ca408b80ca074c01881030a5e4552041c50d10ea251c0a0808b0d5609ac1c480ba80cb074c04181250c1e000c03284b305be0b0415f802702920342032c03b00ca3cc401d80651e42049401d804d00ca187404c81250006020c5d5803b00ca00c484a817b00760532092c0830336049416f81010531049601d80651e6201940d78065010605fc0908125007605c40a64083810609540418003024206420c5c2c5038a20da0b4d0250c82408a041c70f0342020a0a6c2211e5d0496026803b01333cd477887c51e71020e041803b00ca013404c40dd8cca4092054c6651c99020e032831f007639d46fb8603000d01960e9806509660b7c0808083004e0524054860f05820afc068c357046a0c4a054c03100ca040404182df096606f446f81cf16220672041c03100ca04040544065809a00c406e8065049e03440418003100a004c02bc98b00ae28a2068c065049e037402681d301a2020e3878065829a020c0268125159a0192092c0e1175501960a68125010600c484a8b2f154201f4032412581ba020c09280659e7601946fd414d83420374041812502d201340058acd06c903761008ba903a60764018820101fe2eac026803b0316187406e831103060b94111813b029a0cfa0c5c031040207640c54201824200c407f830483ff35443c18ed081530b7c0de84b303e2183c16082bf069e067419780a883e300c416f81bd0966237c06c80a881a31864068414d867a0a342d44083824201a4018808305be05340dec7c7049e117430786190392333411e82bf065a094c909414d81060b7c25980690062053430782c106ae0d3c0ce8ad909de070a0a6c03100d2020c16f84b311be073c06c819d162202a2068c14d1009020e018808300d2425406840a98152067206cc03105ca0ce40e740d18342020e034804d0062074c068861901b2020c1279195100a0bac0a6898b00ba072206cc1d90106093c0508591047a333414a822901ed020e068861d009a00ec06c8f430e06020c6fc416f8cca41ca06cc0d10c3218740b7804d037a07c403c87bd040601ec29088bb01b107c618d909103e106f645c8f571ea606f470041d9849a0d4a0a8cd4100f6355a068c1ff03b2237c034803100261c3c0688151039d07fe0bf81d883a311e423d8601094a118486541bd89ee020a0b7c0690062089c84a822700d2013401d816f01bb05ec0de81490c321874307860d0062004c06e8262829300c41e8813b0a7227da06ec149004e097c0e180dd049a459a0dec2eb038a20120bdc61d0062004c0e88027037a05ec111813b0a4e16a42fd855b00ee272407c417b8c321874307860d02f605261da814882f7186430e860f0c1a097c0e1817b01b906f601380310c3a273411e824104020b6c0de813b0a4e16a42fd855b01f201da0e8c2e505d6060e033820082df089c01888df03364614068818303fe0742068c22703360134177826904ea1c3c1628241068209cc068816e850b1994816416f82de37d4777846d11e103461568853103a034403c427386960d943ec881d055a05ba134c22702ff46140bf416f82de3ca2131c0310c32273411e8241049e0d8c1d289550339095630c8796844f06840ec4201868a08f20bfc03102fd0646018819083ff019c31587a501be) (q (ReplayFast.packedGroup 6 0x405480c85210e3e1ca45e18667178d01ce7b880b31ee901c6252857f08f5018e17d803680bb18ac01b860d00ba17b403181af10e21fbc01a859900e600440878071043901ce07a8035162221c43f78035024e0e24057819c80c7183401b85ed0fde00d408e8115212a0bec01a81b90b32486403b84010fed017607e803680a300dc028805d00c61e8407e40638c2200dc03180fc80db08dc072830710e1018e2f4857d15c90176311862f00b901460f48057006e18ac311862f0fde01447188e351a66148448b888521c618ac31787ef1c6a148401a86110c1a055426f84f10ace106424381d108f61a24572405183d2015c01b862b0c5e1844306821d006a018c0d78d491d66005c540805100fa3a12031c07b08fa1fbc17d8243059a368409184e680bb01b410f4057848e00ec01bc03700e63cc201bc03700e608ca01bc05d00ae01cc01b841f1e71015e0318057054a01cc06a40638c5a01cc79740578c5a018c01b8073013e057402e86110c1a015c06e82ff203903763a288b901b9015e1a6831b034a015c0d58f82834b3ddc158901c82bb18443a6809f00e600dc0138821016a0bfc790409f80e600dc013862d0c56188c308904d20ae41147e1841f20b2027c7c2874d1172408204fc0d3209901ce03986231e8a18b401b8073013e017420f881f20ce27843ab412b804e015204fc02700423c1a039c037004e00e401b809f00e618ac311881f1e9d027e0398069006e009c316862b0c4602747e8906b083e27840b7836480e700dc013805500e50276010822080e7018c01b80731042009c05a802100d218b4311861102ba02744f0809f06ca0bcc2158284813f00844f0887f0c56188c308860d13aa212c1628243047e08f4346847708f611f41ff84f1137a1bbc2b28901047204aa04ec027016a3b4c836902912ce1d3417183411f1e01fc187809d004a027a0aec02105f20a8c79e409f83f636fa039c03700c614840398441132e244444084f1216e1f5c02e860b03fa0b14321871d137901ce01b802700aa188c01b84a7004e2a9c3088623006e129c01080730e9a199445c903a80e7188c0ae80619f3e20844368ee280bb00dc02cc0270073208405a403783d20834031862b0c5e184401c80371ffe3da4540815d200100de317862b0c46184441080371d663a14757874d15023a9c75a839b09e21484308860d08ae01741bb885311fe1d4c3ac86fd11860ab201bc62b0c4618bc01b85670c22183402c847708fa018438780b5004201cc02e80e309c62a04332901a80e7184480987ad094e2a04332901480c301848098e310a42007c28a406180ba069471a405d8a42194c4cb40598ace123c8858f1c806f01a431586230c5e183423c847b08fa123c252868d14a608f488f803700ba2dfc5c380150fba16dc02c836d1c0d01768098e310a42007c4e7403788f6123c23c847d0c1a00dc04f8a57126a1eb201cc281041a01a4031862b0c4618bc30688210072404c759844100fe018400f8021003600dc71a40399ce2148403481430d7a21b45468073002a008400d8013007229e42148343126206e402e824d04b908363178ff900c60834317862d20063fe4311900b088218444108ead01c6018403f8f6d1502088e332900e841b007c0108e2f14f20832031c0630446091e3178f168447018c111824705010a363329000850318bc78942478c56188c317860d048e0a0478e85210dc50a06034801f0042006c01b8e31073a38d201bd1950e1e02d401b8d84848f18bc3068247003e0084719870f1f5d091e315862f202e188c8088441132e220484f83fb08fa18ac31790170ab211da111c06303d318b43178f1480c718b40318f2f00c618ac79880270c22088c82d8fc50a42107c82e81e9113648747c3874d1172408a0f4c22300c6009c7e2841f20ba188c82a862b20b63cc40d581e88447018c3118f31004e088c7e1841f20b2199431180271f86107c82c862b20ae18441b282b1103a3e14446874d2041088e03180271e06018c11182338c563cda111c1fd083e018c5598f3903d3018c79880d58c223c843a68ef101a7199415840638c46009c316806301a6418c83a881f1fad034e031862d1e7e009c315862301a6035402a8fe481ab107c7aa40d39e9a11041198027103e3f8a031c0d500c613dc0f4802103fa034c2208a63185621dc1218ab481a700843168247126618b430880d30e9a3c8a069c4f70c5a3bcc06982231ced091e20f8f4283d313dc03480270c5a18ac05a82811fa2091c6c581e921290a06013862b088221ac47540638c46009c06a862d0c5618bc1408299051a207c7ec8d8d00c60b5214cc81f004e2962146c025004e425440f80b4850318b479d40d581aa188c7a240d58c5a188c79e86230c563d3c31180690586035401380b507c2363a06ac52100421b8a05dc23d0d2e0a7405d4085834212a409a827714e200dc3b58697010a0352139c241234a11ea0c1c241030611ea091cdf3003a175477f861f024506fe0908f1481733c7c09081bf01723c441398df3091218f425a8bff11d211e405b804281733c7c78b866501723bb42b781211e2a1994080815b1e36129c78e86b304331bfc4b340b982423c5478b8a1501720cc478e864d006610ec10c4273810209cc7768119017239c403d8757001600742ea80fd1dfd) (ReplayFast.packedGroup 6 0x2a204cc14301820262068c5a7051209f42e740c1837609c488789cb02ce09048e9899504fa0d8a04cc09900a601440228121034205ac325807f011202a6029828c8133014c0a1809902e602e204cc1bb052e09c44e5816302cd014e01d805300a20614385809909b200640138055008a02a2029c66500a20614385809909b2014c01380550076034443d83f90b0a041c82f902501822394165905c81530684054409980a614bc013805500a201140d08857030a1c2c00c86650132060c7ca409980a614bc0c2802700aa014443d83f90b0a041c0b7902d01822394165907080a7009c02a8053024202643329066813301440c2870b00320c6433280530242009c02a8051008a068442b807b1cae0484029802700aa01440c280190e1601140d088570da202640e9818e80a700ec0298051008a06840c2870b09b20064013805501530e7c08d405380a201140d081850e16136420d8019004e01540e980530076046c00380a9031f010c58f405380a20614385801909b207ec013805501a219940288319004e0154749800700a638540eb8f9e830b009c0288045034202d206ec1ed038a03720c1c07f06310606843817b858a1a920b3c1bb221e09c412083df0c5e24242b540858cca3dd2028c08500a2059c51341758cca3fd20b5c6652011059e042815d8376169c887827102ba09042f684a507be08120aec1bb0c5e443c138824107be048c8e989950bba1c6207cc2310af605141a783cd01f217ec24c83870426132c2648077035204ec5df818081f308c407c81170da505261fc88e904621b4c0a2834f0dae0d5c0e18573056d045e35c83cd0212045c13f80768263001c69d40518cca014207acd39000e353a030c0290b2a1164098405180a202140b381491e5a009c0b38821016a00840ae832501ea135401b8069104202d40108085012229f47ab816b167201820b5c5210dc6139c773807f1f45059e0138821016a00840ae832502ce009c0428f2d1ea23d2c35c823107f22d142b980f511d20a2c15b86d282cf009c41080b50042057404283251ea23d2c31184e11eaa1d940818e8100f601fc701816b1df9057609080851e85052609080851e86009c4108085016a22e40288021064a24cc0c740f59042021433280f5016a380c6b78785004a01ec0a4810302cd052670180b51e9601a40b3413980e207744318a0f06a10476081854d0b0a047c24c879c81eb1994028c08500a1039605b8478810b02140dd808501ca035206cc0d5041e093c49c40d58b4e0352053c13903e60652042c0a7025604840738085047e09044da923d049a09d403382e501ea036400190c50292010a06cc19b01b2266c6cc40f5936a065401b861f043a060c309876701e9021605387eb006e02141ad835501ce04ac08e815d0336357a0aec0310242000c30c80130086048c11b82668247242405d411d8fd600dc0188085024204d43b5861308f6000c3478013047a010c0bd8994814f029c05a80852479029e07380a70256047423d87eb081e3c5c3cf8821006e1a3c12083411e2239c40df8eed1e3a2c24436881d00421e9c091411d814e1dac1208583026a04843cf8821006e1a3c30984770256160c78b85770b1215f46af8e71037e3bb43dd8025023a2a34268839882ab11e4347856c826b1da43b3876304e50476001848908161b8422c40a7823a029a093ca5b21ee08fc11e858302ea11ec3468be4818f091471940a7847e0d0452d812b124202d405381271e2602946f9874b1e210296019823d09122ffc17880a514e6031a093c0a70fd600dc091c12b0fea3c4a053c92114b631dc08a802118ee04ac52d87eb0d7a029c0108b23126639c41d88f66823b04ac3f5840f0242208407380b501fa3c4c0108f17022a24cc5918feb1ece0e647534115804204ac7888e71037e3bb478d85e319e62adc78c410f9ee2403412d8eb081fb1fac01b803301fa13e4307861706f608dc32c40fd8982120c07a847b0306129411b8211082103d6241857d08e608448dc40a7814e3db403f8eac81ab035422740e587a2083c132862f03de443c13890f9001a07b4127832b01bb0cbc0ce40d586aa2122059c2c50db1029e3ef8fec813f061411f40938c4a48e2032c465097e1e84504406390b602d202ec03b1d9d015e20f8021003200ec6dd405180763ce201bc037007618bc3168f15104218ac3178f1d006e014402b86c30c5e1844031805d09ce00746f9405d84aa129c332805c80c7148436186230c5e18347578ddd003a091401984e707ba09546a4820b00e219b4032405d80f62a0471b4051807200dc01a806300e2082c028866d0f1d014631780370c46014402b862b00ba1fbc0f4843b0126159c09a847b091e029c2908cb5013e424418d87ef0cca170475a807b1311029e8098da10666406a049c03700a2018c038803504160874243845923a2024c23e862b0c5e029c80b83d72035029e028805703d218bc513838a813f38c469988131c6d018e02e80370fde01440f480570c56188c317806309c635cc7b78f750a42204a031c0631b46406c80a85c11c6e148403e87f880c7034c3328da1104638d202ec03700a207a401a80570c56188c317860d00ba105c20c806508c611f424380a7094a06cc3928b0700e2018c121807308f6159c2e2809f01a602cc80b409fa036)))) (q (q (ReplayFast.packedGroup 6 0xb7c0de41378016129a09ac00b04a1049e0ab8476805305fc0148191098102ce1a4807f01660c3a091c00b0e7d046e16580210211043e165810980161d42083c2cb01090416005836481fb01ec02840fb80fa0142075c00b080d03a612c80e7801622a2044c00b183d01c6004808900e2039c02080890012187430f80030c1a03a4018821481d3010455f86fb22b612e206fc0410012187473e861f0006183400981c1038e037c4a68ae7047d01c604480090c3a39f430c861f01ce01c400580090c3e3b1c7688d5104de1e0a038c0711ce9039e2d3814f049a244a038c00b063e47d40384089801209b407380890012000c08640898016002430e8e7d0c32187c18f91f500e23b1476680891a9901c613784f7188619e403840e78016002430c861f000635447638edb04de11d428885e7008207fa044c00b0c3e186404440e380160b3a06fc00b0a5e3aec3838eb681b3002c0c340c780160c6a044c0890c9902be01b84f88153002c1a540a580160c7a035c6250c2a03b4171915d00d5027e0058860811f002c000808f00d22eac01380b5069642dc1b28e770d0622e44f0838c811f00040058027016a0c6c845834b216e0d943418e7d029621e44f08751034613c46a982c5137639fa041c00b0b9901763f5814300ba009c04f405d801239c405a808f00ba020c73e405d80160d2c85b87eb00b9020e00580b5001239c435580831a2619fc73d409f818239c204cc00b01c5023e0278e728107020c0048e71007602d40108e7480bb002c323868300b9014e0058300809f013c0298e7d0d72042411885670431013e027808f013239c401387eb00a61ae409b8b45077a03e204cc4b70011023e04c808f1ce1026602786b90f9a0022047c00b00a639f401380b50d7204242c98327226e1fac0d38d5880a7013c35c8d12809f013c029803b1ce102360058027016a164c1a582351aa5014e00484e5009f013c7388009050e013c73882dd0011013e0468e7d009e0bcc02980510016009c05a80210b3e3b22029c00b00021ae4084832700a644dc0d3404f9cfa074c35c8109009e065a044c443088e3b22041c7eb0105014e3f5852f1db21fac76780531dc5013e16287eb009e3b3c7388027016a0b1404282450fd614bc6f68027016a3b640da8ee300462d12042c00b0fd1013e005852f1ce2009c05a877b009e037c1a58365064e164c88e84f10fb21f4489b80eb084e1b242b3851d0a9219043ad8341072e0f0c17980851d8a10840ed90870812108c257844d03ee098444540858016037c27880eb0ace19041a083c305e60d2c1b287d1216e009c05a8851048608ea03cc00b141901c60058d4f1d8a13f4769405380160ff2028c00b06e10116714807b1d4d006e75c80071c71003673a807b1bed002e03880e7001a002c0dd80d900e1003600581bb0036000c862800b0376006c001860d00e2035410783d1001a09c406e910e8037002c0dd8071002f1d1c06a400b80a201140d0801b00e2014c02880e7001604842078ff71fd63aac7b5883b010a01fc01b8e2d09f2005c8038765011d002e00587eb00e1002e029807100f2006c0288045006e02247548f691ff2002c00a85af0cb621a44da815f049e1c3c30c82f111d21b5c4ba823d0be603ec347895f15c9002e03f801b00e2014c005831910da2a344298fff0a3a1abc8bd879f0b1a163c17982af0682124404f4089806e01c427c80850112023e05a803505f6187c10e8249049a121c15c806d044a073c19b828f0b662774058847a80db0bec126861f0c2604d427c821d0e9e120c8dc8123088a01b48d2408980a60954038807900a2106c00c8765021e031c3578c0505a64042042c0710fde02942448bff02aa03f203cc07900a2006c0388053008a103c7f480850032170c3f780b4810b014c00d8071081e3fa441d803709f23fb4273800b1fe62a34357917b0f3e027c602851d0c3e46a41bd835507ce1cdc033407980e2103c03880531d4e01fc0738f66803701c40298051008a103c09081a101ce006c7b38feb010a3a9a00dc07100f2014c0738051008a068409080690036022405a808f232a09542028eab116e38b2047c051008a06840908042811301c403c84d500a6039c01b80510242006c43480891ed604e47b8408980e201e426a803710d2014c02880450342048400d80891d56401c2f18b22811301c403c84d5006e21a40298051008a068400d808900fe04e4758407980e2014c028804502420684073808f00a201140d08071014e01e405a408fa0063ab47b6808580fe022203cc12100e2014c02885b10b061ad46698127000611ec5a2847d0486123c52986db200901c6029812102ba05ac04c808500a201c4074822280e3014c04c815d010a03fc082817500a204840b58071008a068432580af0236041c05a801902c601e403d8405074602a416280330c361464511831d011e22ba0b1c0ff00a201140159154820f014c04c815d010a03fc0908051008a06840bb40af80a2014c090815d02d6026404280450342041c05a80af0152006c09cc4f70f6d041e029815d020a05d402880450342192c04c808500321d94499807b01520e043328e36820b014c04c815d010a014402281a1020a29f4083411b82ba014c3329018820f014c04c815d010a014402281a1096604e2074c0e902e6) (q (ReplayFast.packedGroup 6 0x8404c89331e360e6448d81eb09e2019478f83490ade055c3bc8f190e5a3c72032c2a50229017e04080191e25016e0148030805f06b40dd80811e22006600184d5035a06ec0908821006e006400a80131be61b5c24484790ace030c209802f0caa0194021402f891211e402d81e50b46026c1354019803206b40dd802f00be1be409b8e3480bf06b40dd805e805f06b40dd8489005e130430d805f821e3c6a00cc121035a06ec0508003035a06ec26a88211ce23dac03f80370902017c78d82cb0eca19c400c8e2d1b362ffc474848901c9017e001848100663dac26a84f90c36288c18e85191e3e005c24388f30166017c4554071800600cc3d4840d12b6142c2f8857b11e61f4c22c81268063026c0184069804a031202ac5f3056d00a6201802c802f43d4244854f04d5004605b8f1a801f008425183c122be159c23e80d902d610ec87181e28013422c063400383de000c00480171e361bdc05780b88007048402a81ef00d2000c0df802705f2048c782400383de01a40018027026e2e02001c1ef00d201540828009096a0044001800f019e04dc05a82cb024629ec14f82f900521752034c011001200ec78e4055801212d4090810100063c8c6fa819f002e3c440dd827b04f239cc4178d608023015400480110f51015600b800319a200240ae80b8802f00ec004c01700122da200bc10b001301c4004806901c20aa2004c00900e204047908f131e5e009c02a8f390692005c22d814f1e6d005e0808f2100123c4c01380551e720d2478180711e5e05d479a80031cea01fc04a8f370c622052004c143018202ac00b8008818301c40a180030022003c0608e751e5e128c31a85471a3206ec21c893d0aaa0bd45d840c180e2003c03488b10551029e2978f2280e301c45c180a7001e029406084d1073e033c73840c1814a11b40388003037603041378c69165d0306008800f03760bd4052846d000602644c240a780e22c6c0388b83004e0154082881d014e040c7a540a7804e000c1a490bd014e3c1c91d8f0c814f0d2485e800300421e9c37281c5157a024c11640718202000c0348f2100e23c4c01380551e72059c052816b0ade0d2489b90e9034e044c0aa81571e6a1a9c0d540718286013600b81ba8083026c141403d904239c200bc0c1002e00b6001861f009a00f4064802d01a2029c06a8041021a3e0c03f80dd00a101063068ec500e2010491040d181820132016c04d01ae0134060804d01a2032430f80a5020a00f406a820f01ba00b47bb83991d6d00b640e803d005a062c038402d903a187c1c98147031600b45e940dd809a035400a820f07a2000c306910f10de09c406e40c9809a032406bc0a70181032e03f805081930134136803d0c32000c0d680c90196035c0f38edb1b8a01042de82d10bce123c12c84eb1cb1035e06580c9009a09b413780d1007a187430c800301ae2c8c40e80f301be3b4a079c04d01921864136826f0006187406580d70cc6000c30c861d009a00f413680c90196035c27b826f1f1e01042f387f11372072206bc10d20d1032e06481ad15be0134064826d019600f430c8edb1b8a110c26e886f1cb10326026826d04de0264064861d02423cfa065c04d04da09bc0e040c9809a09b413781c1009a09b406881ad024223ec813404d804e048406480cb01ae013480180270c3a3c6c27b81b5035e38b41d78d9a809b035c06580c9004e187478d8441014a47d41fb84f7009a00c45348e2e81af032c06480270c3a3c6c30c900b1ede035c026901481af15bc0c740cb804e186478c81210192009c78a80030c1e110405281a9223a1a141fb40c98c3e009c789404d8242009c30f8f13004e186430e8f1b0fd63c54026800101320704805404d804e187c2688190806300c4026824f02722012061c4f102e502de27b819a8147063c78d40a19c5a026e0bc80ff0186026c2f7816508f60ea486e409b818615fc04d8161141e090204dc49f06b203fc886857901864654050823d0486093c12580b50012070c04d804313460e042838473027e086c4e4851305260b1431381b08137127c1ac80ff221a028411e824b0386030c12780b502a6090c1a0857f0ace46540e7817900560b6c09d82c5039a0ba410d809b08ee028c07980b7010a032204dc09b107a01da050c49f06b20d0407f910d0afe159c0618153039e08dc0508591052a11f4244859b01ee070c09e82db05d227dc10d82c5016a13c40bb80c9820a32140b440c381fe46540bc802b212a268c06584730192127c06b80c3238503260648d070481032e0b280cb08f506c6082882b10a2131c0d841cf82f203fc1ae8209093e172c12091950192283a0c2c79b20021dec0c241c7803a0142005c00b04050716005867e8383002c43341bd80161a0a0a5c00b0295011e00580468373002c40c41a38016068a0dac00b0f9506ce0058448835f002c27e41ab80161d220d4c00b0a11025600580948333002c0cc41a780160fa2002c00b0009069600589d2833f002c24b419d801619320cdc00b033d065e0058638832b002c24a4191801610da0c7c00b085d061e0058530830b002c453418380160dd20bbc00b0bbd05d6005839082e7002c1b7416f801644f20b5c00b0699059e005832682c7002c33e415f801619ea0abc00b0ebd05560058760829f002c2fc41398202) (ReplayFast.packedGroup 6 0x344c05280210112072441880071d1d008e01181410b0a15ec152800502560024422802b0a3a031c8488423091e11dc242859b1602010402f88088047041440e8023059632c4083402381360154002812b004e018409280931106008c044807f1df1018615280051eaa28c43028ef880ab00240108005064a046c7a6404b838a0012021c03b0009002602180090d721d3400280270a5e00ec00b804f020a00b40a4800f0cea0ec46bc4043801205141a082310ace001409580270a5e02d47e981d90c823f3a004c17f0012153424c85f1013614bc08f887b091a17cc0254009801208fc1a0804300d2029a021c23d04b20014013805b016a14bc0214009800a009c02d80b50a5e01c412082590012010e021810501d607f402a8e771de637e400e85e280ab05fc297805500c240a2021c005004e02d429788ab014a03ac0fd80f4801301c41208259000a010c100805500ce0be4004404380b614bc00281d3008618f402a81a300cd01c6002802700b604ac0e9852f06820df442f8071008618f402a806980d20012038c00504020154034c14f00cf14bc0a68f4080ab0014013805b016a14bc02a81df0102407202dc0050256009c490923d04ee046425481a106fa429442f40558a5e013c75c40479bae15c46e840098012421a018c0050f020d3c88f819305e603a2017c021015242dc122847f033206dc3628182805b020c0024019858a016a00bc1a100660442007c11101f1001600780050a5e00bc0388017034239c402a8585008e196c0528105003200b42f18030808f01542b38005005e003c3f58f1f028a081c023405588f20014017807121fa12340bf85f300a9011e1a086411e3500c67b584d91ae500b67148feb008e365a00ccf690bc63fa200bc00f005e00141f2801704aa00c4738802500e21fac78f817f01f20e1c23e8055093243f4264856700d248ec31591e1005a1a543c98283016a2a54033878100ea08fc1218601003213c42868f1b030a0b2c71489b91fd101d61a0815506322462034c00f000a00bc018808d1e361fac0bf838700aa43f42b3847d07ae3c7a02ac52f024a072c025c53d0095005e1f28071002e0472018c3e500e217ac08e8068805f026400780050fd600ac018807507ca02d404d80db013a1404014802f070a028411e8ccd100a045c02a889e81430b140078243010a3c4a04ec095000902660028075027a02560bf859b070d02362978141115a211203ac1a1000a003c36e852f00850016002800f1e2d000e00180b280e7000c046400b8006002a036c00301390196001822680bf000c05e405d80060ee202dc0030a7501260018048809b000c1ea404b800608aa022c00314ed01060018328807b000c20a40358006085a019c003183900be001812c8053000c0944019800604ba00bc5e90bda15fc5fd4013800617ec1f6401180ba3a3a002c005001f06ec007802902b9003e0dd880f0099001600180110072005c010800500260d740d280a50032003c0178bab1ae6027c2eb84f704aa3c6c8ca86ad02b21ccc7b7402f8da239c200cc003002625ac78f8017014a43a40828005069e0d5c1ae80110072008426a809f09ee3c6c776921d0f7615c4117801903720e646af83e11ce100660109005076239c407881b31b3500160088039002e0084002801902423fac0e08f1b026e3fcc2b880991fdd0066001801712ce1ab478d84f70022027c01c401780323c4c001896b1e3e004401c84d502b63c6c017801706820d741ab834f0066381c12286410dd601ca019c00312d613545ff84890dae23a4252847904d6070c33685a305b2117a00bc00312d6259c11f82410c1e0a4401982570136005a019c003078e0f441c18132805f000c4b58f1f0ade056c78d802f0682190478f402f800625ac78f856f028600cc00884d512ce08fc120860f0522005c12b817307060e246884019800a3fa40088039104200140178e29008a071a008c0111e26048478a8003002625ac78f80190c32124c0dc803d01a612cc01a403d965a368201acb2d1ae5006678c80030026110405283f709ee012c78d4013800a3c42008c4d50082000c30f807503e201d417d8243043a11f430f870f000a38a46cb82cd007900160028011037d001600c847d08ee087424781211e26004c00280350e1d00163be800500b5004e00c86190e1e11f410e8f13024211e42b38477091e016c88580130b6e11fc6998e35088615c43408f1a80b711fc716403580b60062009c019002211f410e8f1308f2159c05180030032281c008847d08ee123c23c85672216087478980050836135453c877d0ae21eec71a8269003e1792008c003003213540088f1300261f5405680408027000c00c80111e2600d4009841b0605004602f88210021017e00c8065000600645038e711be6007c03d81908023006402f806d0b6e004430e817080db019400c405f8032017c032c05b0e1d017e09b826905fa3682020c03700da02e200cc03900be006402088211ce20484032807b0136098c12f8933013204dc78d8e310ae209a2032c03900be0064020805080332084738801900f6071a02fc82100ca017c12a8095038e006204ac82100ca017c738828301963da2032c8211ce204840328f6b010301fc044406592663c6c0108099026e01947b985711edd01964108e71026e))) (q (q (ReplayFast.packedGroup 6 0x2c2b88043000e3bc400d80070086026c79982e10095002e002803b0016001401380071e05002e003800b000a00ec0088f20802f002c002803b000e3c82008c0050346001401d80071f12001c002803b01361604725801101fa3b32008c007000a205c016801680170484004800700863cc40058003000e010c09b80911e6d002e0018821000e010c00580cd00f200140038043004e208405a801d1bed002e0018031000a009c4314007803e001c0058005004e205c05a8021000a009c0058817016a1c8c001832500221dcc0828be91dee0e6473d40118016004440b87230006008c0048005020a00940c38e78804b0e642b7818f1cf9008e0058005004e205c05a87230006008c01281c11df100960028027102e02d439180030046002477a4011800a009c40b80b50e46000c0118005102e103c00881871d0100462078efc80172084004800b000a009c0828b3f002235ec1d88d50802300240028027001636341ae809b01da34ec0178dc6801704840028027104202d405290e9020a00842078003001600440118d810012000c290819d122a065401b8b391afd008e0028cf903ba090c12c808502f6039a008c3991ab2312c6ab400b942a356c0028821004e02d401086b3142a002c0018105073207040358e7c801702a485b8027016a002c05280730da235f2003c01f0046006c41080290242001c00481050042004473c809b0bc63bd2008c003000a0294010844b087a10fc025841f1266052c45c88e7032e042427a851f09ae0bdc15382c5002206240b3913706f2055c3d58779190203bc63c4011800610f421f816d18e616ec1bc4007804200140908003009602a4052844b087e10f40088089126622e404f88e709e213d426b80071bfa01ec0474007800a04241628197054e0bdc20f80a5180e22442dd800706f219da008c009216e009473c8dfb00f6091400840299042008c01480090036029401080370242000c01581311aa100ae010800500960414052841f011202fc499809f11ce04240cb84d70a3a0bcc15381510056011c35387c106f100ae73e80071a7d00a6011801b014a041441080210242000c025844b0136008408d8009000600a42f18d511aa639f409b888e8053001448a8d7f017e15c46c04023800a009c01c88211ce6022403d807f0046001409080030042071409b81c10a56026c77740238012008475d8023026a38ea011c00900a201fc04d8f7a803f06e40018005004e00b4031401b80b20012009c6a70fda1c6a008c47f0b420b1401e4003806a006c0018033000a009c6b280831e09000e0528023000a009c036801b016a00b400f80110da2004c0028027016a0414011806d003600b400f8011014a1b4409589330112001401380b513c2026c7bc8f8f017e000a00fc01b000a009c05a802300da012404f84f109ee001401380b5005a04140e989e1003e3e3c7c88d7900d603b4215804506ae0c4a00fc1870021006e0118005004e00ac00d8e391c3a0084024802d1c1a34e40c383211bc5006e00f802b008200a4024802d014a369c5d4801a809300a40028cf903ba090c12c8105010a1f440c04041800a009c02080b51ebe205c03e80e31b15010600f802d0082029407d82528083205c07d8d78806b002479d402b80520084052802b1cee001c6fc402b854a016a014c005004e3c12011c0870009005e01d8db88007026c0018571188d000e04d802b20e23e440018e7c8027026c7bc401180ca353a007c00500763cd2006ce7f102e35b2004c005004e00e4002803b001e00347908013001a003c02d80050012008402a83251efa061c0084013801a003c05291f502fe00140958009004e188c27080170d6221ec024857300460084225843b0026013404a838701621a7c54a847d23c21a541ff825909e203ac57181f5074e1982009c013002d008e0248567000a04ac812902307ae11f40098386802f00340078f21001a003c016805b000a00240108055002e35d40c38d4a802f0014006800f00b600840048055014a112c21d801701ce05fc082882b0152235431184e1004607d40958a31005e009401a88e9012a140409e802900ee05f404b8804806b377c1d88e08802f0014004800d02fe003c082882b0152235431184e1004607e40fb80c7212204ac12c81d5047a090488f8243237e02ec349848f0d36108c5128543002e008402a843d10a20d8c1c780a911aa031c463816f02be058c1b98597006a33a4291903c806b0dcc3bd86c119de0e848204017a04a005c8114023800a04ac0758259047a090412191bf173a1a4c81290230d36005e3bd815e801f05141a78005025600d401383410462159c00b814900de003c0b5802d1006055c6b580050256022a00bc149000a009c00b804f0d721d34095800f00ae020c0c38d82801b010437b8023000a041400680bf00ba3cda020c0050076008c02f800d8082008c00480a5001a0b841c9405f800a04ac082881d1e723cd404d818d1de10106011802d102e08a40024023800a002401088590046010402f881700aa018408d8d7e80c300140108859020a20ac02981bd1a7d017e02080230012008402a8105105602940108089037a39f403f80071c25015606390910a9a047c2c2848f08fa108c0cd851d09e20782020c1410b0a1aac0118009000a008419282a500b6) (ReplayFast.packedGroup 2 0x147479c82c5054e017c2b7920d06f2055c27887930ef2004c006400f9c9639242b88e468003001401d8005083e001c79c80150002002400b800b0ade0d2408280a502e6204440e90e9055a006426f4009800a00ec00480071e61002e00d8017001e0b2c00580070086042402f82e0801f002c003800e8017)) (q (ReplayFast.packedGroup 1 0x107c0a180070e4600b401f8d4c8013002400b800502ce44dc05290e9020a002c00081870086107c0038053021e04dc0cb88e7005a04244f0800f05e6) (ReplayFast.packedGroup 0 0x5004e00e40048003000a002c00081870086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43268 : (runProg 6 (evenMask 217) (s43268,get4 s43268 0) p43268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h54 h57 h69 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s43268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,Z7596,(R u1 Z4 1)⟩,⟨Z999,Z4807,Z999,Z999⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R (R Z6930 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z247,Z3642,Z7852,Z247⟩,⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1946 u37 37),(R (R Z6285 u11 11) u75 75),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u119 Z2818 119),(R (R Z7067 u11 11) u75 75),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3858,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1390,Z5405,Z1390,Z1390⟩,⟨(R u74 Z2166 74),Z6566,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7309 u11 11) u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z721,Z4333,Z721,Z721⟩,⟨(R u96 Z1549 96),Z5727,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,Z6791,Z2337,Z2337⟩,⟨(R u54 Z3167 54),Z7442,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z7691,(R u1 Z45 1)⟩,⟨Z1028,Z5007,Z1028,Z1028⟩,⟨(R (R Z1789 u3 3) u51 51),Z6066,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2574 u118 118),Z6953,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3704,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5252,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6338,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R u119 Z2873 119),Z7092,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 Z503 74),Z3877,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1425 32),Z5508,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z6668,Z2203,Z2203⟩,⟨Z3055,(R (R Z7343 u11 11) u75 75),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4449,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5775,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6816,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u119 Z3251 119),Z7486,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7732,(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5070,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1821,Z6130,Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),Z6990,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨(R Z1305 u81 81),Z5280,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2061 112),Z6398,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7126,Z2959,Z2959⟩⟩,⟨⟨(R Z616 u75 75),Z4009,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6729,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R (R Z7368 u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨Z925,Z4613,Z925,Z925⟩,⟨(R u32 Z1633 32),Z5852,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z6853,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,Z7524,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z177,Z3589,Z7776,Z177⟩,⟨(R (R Z1172 u21 21) u55 55),Z5140,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1858,(R (R Z6244 u11 11) u75 75),Z1858,Z1858⟩,⟨Z2679,Z7024,Z2679,Z2679⟩⟩,⟨⟨Z359,Z3828,Z359,Z359⟩,⟨Z1342,Z5360,Z1342,Z1342⟩,⟨Z2110,Z6506,Z2110,Z2110⟩,⟨Z2990,Z7157,Z2990,Z2990⟩⟩,⟨⟨Z660,Z4183,Z660,Z660⟩,⟨(R u85 Z1512 85),Z5695,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),(R (R Z6768 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z7404,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z968,Z4717,Z968,Z968⟩,⟨(R u96 Z1656 96),Z5954,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),Z6891,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3352,Z7556,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3439,Z7604,(R u1 Z14 1)⟩,⟨Z1012,Z4854,Z1012,Z1012⟩,⟨Z1753,(R (R Z6038 u11 11) u75 75),Z1753,Z1753⟩,⟨(R u49 Z2501 49),Z6935,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨(R u32 Z1216 32),Z5197,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z1957 101),(R (R Z6292 u11 11) u75 75),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u119 Z2830 119),Z7072,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u65 Z452 65),Z3862,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5415,Z1404,Z1404⟩,⟨Z2170,Z6590,Z2170,Z2170⟩,⟨Z3032,(R (R Z7314 u11 11) u75 75),Z3032,Z3032⟩⟩,⟨⟨(R Z749 u11 11),Z4349,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1559 96),Z5743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2341 101),Z6796,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3205 u118 118),Z7451,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7699,(R u65 Z65 65)⟩,⟨Z1035,Z5057,Z1035,Z1035⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6960,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3716,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1275 u9 9),Z5258,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6346,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u113 Z2924 113),Z7097,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z507 74),Z3881,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1432 32),Z5540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z6712,Z2217,Z2217⟩,⟨Z3077,(R (R Z7350 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4505,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1601 96),Z5787,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6832,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3542,Z7739,Z158⟩,⟨(R u85 Z1122 85),Z5083,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨Z2665,Z6998,Z2665,Z2665⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨Z1312,Z5298,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z6412,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7131,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z626,Z4033,Z626,Z626⟩,⟨Z1485,Z5658,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6735,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R (R Z7381 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z930 u81 81),Z4629,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1644 96),Z5861,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6867,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,Z7530,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z7784,Z185⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5144,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1866,(R (R Z6256 u11 11) u75 75),Z1866,Z1866⟩,⟨(R u54 Z2737 54),Z7035,(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z377,Z3832,Z377,Z377⟩,⟨(R u74 Z1349 74),Z5369,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2131 u97 97),Z6521,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2994,Z7172,Z2994,Z2994⟩⟩,⟨⟨(R Z669 u69 69),Z4227,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1521 32),Z5700,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,(R (R Z6773 u11 11) u75 75),Z2302,Z2302⟩,⟨Z3144,Z7413,Z3144,Z3144⟩⟩,⟨⟨Z980,Z4745,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5968 u11 11) u75 75),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2472 112),Z6898,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3376,Z7578,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,Z7620,(R u65 Z25 65)⟩,⟨Z1018,Z4901,Z1018,Z1018⟩,⟨(R Z1759 u97 97),Z6049,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),Z6940,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3660,Z269,Z269⟩,⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1998 u37 37) u55 55),Z6306,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7079,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z491 74),Z3866,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1410 u75 75),Z5453,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u74 Z2177 74),Z6600,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3046,(R (R Z7321 u11 11) u75 75),Z3046,Z3046⟩⟩,⟨⟨Z774,Z4361,Z774,Z774⟩,⟨(R u32 Z1573 32),Z5747,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6803,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3210 u118 118),Z7458,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3503,Z7715,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1039,Z5061,Z1039,Z1039⟩,⟨(R Z1812 u97 97),(R (R Z6105 u11 11) u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2615 113),Z6965,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨Z1281,Z5262,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z6362,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),Z7104,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z511 74),Z3885,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z6717,Z2227,Z2227⟩,⟨Z3082,(R (R Z7355 u11 11) u75 75),Z3082,Z3082⟩⟩,⟨⟨(R Z905 u50 50),Z4569,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1605 96),Z5813,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z6838,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7499,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3559,Z7752,(R Z163 u3 3)⟩,⟨(R u85 Z1129 85),Z5104,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1846,Z6162,Z1846,Z1846⟩,⟨Z2671,Z7003,Z2671,Z2671⟩⟩,⟨⟨(R Z347 u69 69),Z3799,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1330 u10 10),Z5306,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2076 112),Z6424,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7138,Z2979,Z2979⟩⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,⟨Z1498,Z5669,Z1498,Z1498⟩,⟨(R u48 Z2261 48),Z6741,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R (R Z7387 u11 11) u75 75),Z3115,Z3115⟩⟩,⟨⟨(R Z934 u81 81),Z4687,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1648 96),Z5868,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z6873,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,Z7537,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z189,Z3619,Z7795,Z189⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5152,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1870,(R (R Z6268 u11 11) u75 75),Z1870,Z1870⟩,⟨(R u54 Z2748 54),(R (R Z7055 u11 11) u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z385,Z3848,Z385,Z385⟩,⟨Z1355,Z5380,Z1355,Z1355⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,⟨Z2998,(R (R Z7297 u11 11) u75 75),Z2998,Z2998⟩⟩,⟨⟨(R Z693 u10 10),Z4247,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1531 32),Z5706,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2317 u37 37),Z6779,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R Z3153 u117 117),Z7420,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z986 u81 81),Z4762,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1725,Z5980,Z1725,Z1725⟩,⟨(R u112 Z2476 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3385,Z7585,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,Z7631,(R u1 Z38 1)⟩,⟨Z1023,Z4916,Z1023,Z1023⟩,⟨(R Z1763 u97 97),Z6058,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z288,Z3697,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z6322,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7085,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z498 74),Z3871,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1414 32),Z5496,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2182 74),Z6644,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3050,(R (R Z7326 u11 11) u75 75),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4401,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5752,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6808,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,Z7471,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,Z7721,(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5066,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1817 u97 97),Z6114,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,Z6983,Z2645,Z2645⟩⟩,⟨⟨Z316,Z3761,Z316,Z316⟩,⟨Z1296,Z5266,Z1296,Z1296⟩,⟨(R u48 Z2047 48),Z6380,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),Z7119,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z591 u10 10),Z3985,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5597,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2238 u75 75),Z6722,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3092,(R (R Z7361 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z920,Z4581,Z920,Z920⟩,⟨(R u32 Z1627 32),Z5834,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6846,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7516,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3566,Z7758,Z173⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z1852,(R (R Z6236 u11 11) u75 75),Z1852,Z1852⟩,⟨Z2675,Z7016,Z2675,Z2675⟩⟩,⟨⟨(R Z352 u69 69),Z3814,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u74 Z1336 74),Z5350,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2105 u9 9),Z6446,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2985,Z7144,Z2985,Z2985⟩⟩,⟨⟨(R Z644 u9 9),Z4153,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1506 85),Z5681,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),Z6747,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3125,Z7398,Z3125,Z3125⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4705,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5872,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2453,(R (R Z6885 u11 11) u75 75),Z2453,Z2453⟩,⟨Z3337,Z7550,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z193,Z3635,Z7822,Z193⟩,⟨(R u119 Z1192 119),Z5173,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R Z6281 u11 11) u75 75),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7061 u11 11) u75 75),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z403,Z3853,Z403,Z403⟩,⟨Z1375,Z5393,Z1375,Z1375⟩,⟨(R Z2159 u10 10),Z6546,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3009,(R (R Z7304 u11 11) u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z702 74),Z4299,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1535 32),Z5714,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2330 101),Z6784,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3158,Z7435,Z3158,Z3158⟩⟩,⟨⟨Z991,Z4779,Z991,Z991⟩,⟨Z1734,Z6002,Z1734,Z1734⟩,⟨(R u112 Z2480 112),(R (R Z6923 u11 11) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3395,Z7590,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,Z7598,(R u1 Z6 1)⟩,⟨Z1005,Z4843,Z1005,Z1005⟩,⟨Z1750,Z6026,Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R (R Z6931 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z259,Z3644,Z259,Z259⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z1951 101),(R (R Z6286 u11 11) u75 75),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u119 Z2821 119),Z7068,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3859,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨Z2167,Z6574,Z2167,Z2167⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7310 u11 11) u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4335,Z738,Z738⟩,⟨(R u96 Z1556 96),Z5733,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2338 101),Z6792,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u54 Z3175 54),Z7444,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7694,(R u65 Z62 65)⟩,⟨Z1029,Z5028,Z1029,Z1029⟩,⟨(R (R Z1791 u3 3) u51 51),Z6068,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6956,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z295 u69 69),Z3706,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u101 Z2016 101),Z6340,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u119 Z2876 119),Z7093,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u74 Z504 74),Z3878,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z5526,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2206,Z6670,Z2206,Z2206⟩,⟨Z3056,(R (R Z7344 u11 11) u75 75),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4461,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5776,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6817,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u119 Z3254 119),Z7487,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3538,Z7734,(R Z139 u75 75)⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨(R (R Z2652 u50 50) u51 51),Z6991,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3767,Z332,Z332⟩,⟨(R Z1306 u81 81),Z5284,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2064 112),Z6400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7127,Z2962,Z2962⟩⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,⟨Z1472,Z5652,Z1472,Z1472⟩,⟨(R u48 Z2247 48),Z6730,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,(R (R Z7369 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z926,Z4615,Z926,Z926⟩,⟨(R u32 Z1636 32),Z5857,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6855,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,Z7525,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z180,Z3591,Z7779,Z180⟩,⟨(R (R Z1174 u21 21) u55 55),Z5141,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1859,(R (R Z6250 u11 11) u75 75),Z1859,Z1859⟩,⟨Z2680,Z7025,Z2680,Z2680⟩⟩,⟨⟨Z360,Z3829,Z360,Z360⟩,⟨(R u74 Z1343 74),Z5362,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2121,Z6508,Z2121,Z2121⟩,⟨Z2991,Z7162,Z2991,Z2991⟩⟩,⟨⟨(R Z665 u69 69),Z4197,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,Z5696,Z1515,Z1515⟩,⟨(R u112 Z2286 112),(R (R Z6769 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,Z7405,Z3132,Z3132⟩⟩,⟨⟨Z969,Z4719,Z969,Z969⟩,⟨(R u96 Z1657 96),Z5958,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),Z6892,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3357,Z7564,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3445,Z7612,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1015,Z4865,Z1015,Z1015⟩,⟨Z1755,(R (R Z6040 u11 11) u75 75),Z1755,Z1755⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6936,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z264,Z3652,Z264,Z264⟩,⟨(R u32 Z1218 32),Z5202,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z1959 101),Z6294,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u119 Z2831 119),Z7073,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u74 Z486 74),Z3863,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1407 u75 75),Z5416,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u74 Z2171 74),Z6592,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3035,(R (R Z7317 u11 11) u75 75),Z3035,Z3035⟩⟩,⟨⟨(R Z771 u75 75),Z4353,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1560 96),Z5744,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,Z6797,Z2344,Z2344⟩,⟨(R Z3206 u118 118),Z7452,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3496,Z7702,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6961,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R (R Z1278 u9 9) u57 57),Z5259,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2021,Z6348,Z2021,Z2021⟩,⟨(R u113 Z2927 113),Z7098,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z508 74),Z3882,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1440 96),Z5541,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6713,Z2218,Z2218⟩,⟨Z3078,(R (R Z7351 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4507,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1602 96),Z5788,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6833,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7494,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3553,Z7740,Z159⟩,⟨(R u85 Z1124 85),Z5097,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1843,Z6146,Z1843,Z1843⟩,⟨Z2666,Z6999,Z2666,Z2666⟩⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6414,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7134,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z627,Z4039,Z627,Z627⟩,⟨(R Z1487 u21 21),Z5660,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2255 48),Z6737,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,(R (R Z7382 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z931 u81 81),Z4633,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1645 96),Z5862,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6868,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3325,Z7532,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z186,Z3616,Z7785,Z186⟩,⟨(R u119 Z1181 119),Z5145,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1867,(R (R Z6258 u11 11) u75 75),Z1867,Z1867⟩,⟨(R u54 Z2742 54),Z7036,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z378,Z3842,Z378,Z378⟩,⟨(R u74 Z1350 74),Z5370,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2133 u97 97),Z6524,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2995,(R (R Z7293 u11 11) u75 75),Z2995,Z2995⟩⟩,⟨⟨(R Z670 u69 69),Z4233,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1522 32),Z5702,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,(R (R Z6776 u11 11) u75 75),Z2305,Z2305⟩,⟨Z3147,Z7414,Z3147,Z3147⟩⟩,⟨⟨(R Z983 u81 81),Z4749,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5970,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),Z6899,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3378,Z7579,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3451,Z7621,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1019,Z4903,Z1019,Z1019⟩,⟨(R Z1760 u97 97),Z6050,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6943,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨Z270,Z3672,Z270,Z270⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6310,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7081,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z492 74),Z3868,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1411 u75 75),Z5459,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2178 74),Z6630,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3047,(R (R Z7322 u11 11) u75 75),Z3047,Z3047⟩⟩,⟨⟨(R Z775 u75 75),Z4363,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1574 32),Z5749,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6804,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7459,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3505,Z7716,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1040,Z5062,Z1040,Z1040⟩,⟨(R Z1813 u97 97),(R (R Z6106 u11 11) u75 75),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2616 113),Z6968,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨Z1287,Z5263,Z1287,Z1287⟩,⟨(R u48 Z2039 48),Z6366,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2934 113),Z7105,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5583,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z6718,Z2229,Z2229⟩,⟨Z3086,(R (R Z7356 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R Z906 u50 50),Z4575,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1606 96),Z5815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6839,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7500,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3560,Z7753,(R Z164 u3 3)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨Z1847,Z6164,Z1847,Z1847⟩,⟨Z2672,Z7006,Z2672,Z2672⟩⟩,⟨⟨(R Z348 u69 69),Z3800,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1331 u10 10),Z5309,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2079,Z6428,Z2079,Z2079⟩,⟨Z2982,Z7139,Z2982,Z2982⟩⟩,⟨⟨Z638,Z4113,Z638,Z638⟩,⟨(R u85 Z1500 85),Z5671,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z6742,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3119,(R (R Z7395 u11 11) u75 75),Z3119,Z3119⟩⟩,⟨⟨Z936,Z4693,Z936,Z936⟩,⟨(R u96 Z1649 96),Z5869,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),Z6881,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,Z7538,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z190,Z3620,Z7796,Z190⟩,⟨(R u85 Z1188 85),Z5160,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1899 101),(R (R Z6269 u11 11) u75 75),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u54 Z2749 54),(R (R Z7057 u11 11) u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z392,Z3849,Z392,Z392⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨Z2138,Z6536,Z2138,Z2138⟩,⟨Z2999,(R (R Z7298 u11 11) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z694 u10 10),Z4275,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1532 32),Z5707,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2326 101),Z6780,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3155 u117 117),Z7421,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z988 u81 81),Z4763,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1727,Z5992,Z1727,Z1727⟩,⟨(R u112 Z2477 112),(R (R Z6919 u11 11) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3392,Z7586,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,Z7632,(R u1 Z39 1)⟩,⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6949,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3699,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2007 101),Z6324,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2840,Z7086,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z499 74),Z3872,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1419 32),Z5502,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,Z6648,Z2183,Z2183⟩,⟨Z3051,(R (R Z7329 u11 11) u75 75),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4413,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5760,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6809,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3235 u55 55),Z7472,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3514,Z7722,(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5067,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨Z2646,Z6985,Z2646,Z2646⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R Z1301 u81 81),Z5267,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2048 48),Z6390,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2942,Z7121,Z2942,Z2942⟩⟩,⟨⟨(R u74 Z605 74),Z3989,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1457 96),Z5603,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),Z6724,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3093,(R (R Z7363 u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨Z921,Z4601,Z921,Z921⟩,⟨(R u32 Z1628 32),Z5837,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6847,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3317,Z7519,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z174,Z3569,Z7766,Z174⟩,⟨(R Z1169 u21 21),Z5133,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1853,(R (R Z6238 u11 11) u75 75),Z1853,Z1853⟩,⟨Z2676,Z7019,Z2676,Z2676⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨Z1337,Z5353,Z1337,Z1337⟩,⟨(R (R Z2107 u9 9) u57 57),Z6448,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2987,Z7152,Z2987,Z2987⟩⟩,⟨⟨Z650,Z4169,Z650,Z650⟩,⟨(R u85 Z1507 85),Z5684,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),(R (R Z6764 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3126 u57 57),Z7400,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4711,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5883,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z6887,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,Z7551,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3637,Z7830,(R u1 Z195 1)⟩,⟨(R u119 Z1193 119),Z5178,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R Z6282 u11 11) u75 75),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7062 u11 11) u75 75),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨(R Z1381 u11 11),Z5394,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2162 u10 10),Z6548,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3018,(R (R Z7305 u11 11) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z703 74),Z4303,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1546 96),Z5716,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2332 101),Z6786,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u54 Z3163 54),Z7437,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z992,Z4793,Z992,Z992⟩,⟨(R Z1735 u50 50),Z6004,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6925 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3397,Z7591,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,Z7599,(R u1 Z7 1)⟩,⟨Z1010,Z4846,Z1010,Z1010⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u112 Z2487 112),Z6932,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z261,Z3647,Z261,Z261⟩,⟨(R u32 Z1212 32),Z5189,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u101 Z1954 101),(R (R Z6288 u11 11) u75 75),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u119 Z2822 119),Z7069,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5413,Z1397,Z1397⟩,⟨Z2168,Z6576,Z2168,Z2168⟩,⟨Z3026,(R (R Z7311 u11 11) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z739,Z4337,Z739,Z739⟩,⟨(R u96 Z1557 96),Z5738,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2339 101),Z6793,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u54 Z3176 54),Z7447,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3491,Z7696,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1030,Z5053,Z1030,Z1030⟩,⟨Z1796,Z6074,Z1796,Z1796⟩,⟨(R u113 Z2603 113),Z6957,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3708,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1254,Z5255,Z1254,Z1254⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6342,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R Z2892 u118 118),Z7094,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3879,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1430 32),Z5529,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2212 u11 11),Z6672,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3074,(R (R Z7346 u11 11) u75 75),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4489,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5784,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6829,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u119 Z3255 119),Z7490,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z7735,Z141⟩,⟨(R u54 Z1114 54),Z5072,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1824,Z6134,Z1824,Z1824⟩,⟨Z2660,Z6992,Z2660,Z2660⟩⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,⟨Z1307,Z5287,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6408,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7128,Z2965,Z2965⟩⟩,⟨⟨Z621,Z4023,Z621,Z621⟩,⟨Z1476,Z5653,Z1476,Z1476⟩,⟨(R u48 Z2248 48),(R (R Z6732 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,(R (R Z7377 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z927,Z4617,Z927,Z927⟩,⟨(R u32 Z1642 32),Z5859,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6863,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,Z7528,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3613,Z7780,Z183⟩,⟨(R u85 Z1175 85),Z5142,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1860,(R (R Z6252 u11 11) u75 75),Z1860,Z1860⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7026,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨(R u74 Z1347 74),Z5363,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2122,Z6510,Z2122,Z2122⟩,⟨Z2992,Z7170,Z2992,Z2992⟩⟩,⟨⟨(R Z666 u69 69),Z4211,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1519,Z5697,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R (R Z6770 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,Z7410,Z3141,Z3141⟩⟩,⟨⟨Z972,Z4723,Z972,Z972⟩,⟨(R u96 Z1658 96),Z5960,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z6894,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,Z7565,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,Z7615,(R u65 Z19 65)⟩,⟨Z1016,Z4875,Z1016,Z1016⟩,⟨Z1756,Z6042,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6937,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3656,Z267,Z267⟩,⟨(R u32 Z1219 32),Z5203,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1976 u118 118),Z6298,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2832 119),Z7075,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u74 Z488 74),Z3864,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1408,Z5417,Z1408,Z1408⟩,⟨(R u74 Z2172 74),Z6596,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3038,(R (R Z7318 u11 11) u75 75),Z3038,Z3038⟩⟩,⟨⟨(R Z772 u75 75),Z4355,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1561 96),Z5745,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6799,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3207,Z7454,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7704,(R u65 Z67 65)⟩,⟨Z1037,Z5059,Z1037,Z1037⟩,⟨Z1809,Z6090,Z1809,Z1809⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6962,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z303,Z3724,Z303,Z303⟩,⟨(R (R Z1279 u9 9) u57 57),Z5260,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z6352,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2928 113),Z7100,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z509 74),Z3883,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R (R Z6715 u11 11) u75 75),Z2223,Z2223⟩,⟨Z3080,(R (R Z7352 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4533,Z883,Z883⟩,⟨(R u96 Z1603 96),Z5801,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6836,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7495,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3555,Z7748,Z160⟩,⟨(R u85 Z1126 85),Z5101,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨Z2667,Z7000,Z2667,Z2667⟩⟩,⟨⟨Z345,Z3793,Z345,Z345⟩,⟨(R Z1328 u10 10),Z5304,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2073 112),Z6416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7135,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z4041,Z628,Z628⟩,⟨(R Z1488 u21 21),Z5661,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2259 48),Z6738,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3113,(R (R Z7385 u11 11) u75 75),Z3113,Z3113⟩⟩,⟨⟨(R Z932 u81 81),Z4641,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1646 96),Z5864,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z6871,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3617,Z7786,Z187⟩,⟨(R u85 Z1185 85),Z5146,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1868,(R (R Z6260 u11 11) u75 75),Z1868,Z1868⟩,⟨(R u54 Z2743 54),(R (R Z7053 u11 11) u75 75),(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z379,Z3845,Z379,Z379⟩,⟨(R u74 Z1352 74),Z5374,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2134 u97 97),Z6528,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2996,(R (R Z7294 u11 11) u75 75),Z2996,Z2996⟩⟩,⟨⟨Z671,Z4235,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5704,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,(R (R Z6777 u11 11) u75 75),Z2311,Z2311⟩,⟨Z3150,Z7416,Z3150,Z3150⟩⟩,⟨⟨(R Z984 u81 81),Z4751,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z6900,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3452,Z7622,Z35⟩,⟨Z1021,Z4904,Z1021,Z1021⟩,⟨(R Z1761 u97 97),Z6051,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2550 113),Z6945,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z272,Z3680,Z272,Z272⟩,⟨(R u96 Z1235 96),Z5221,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u55 55),Z6314,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7082,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z495 74),Z3869,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1412 u75 75),Z5463,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2179,Z6632,Z2179,Z2179⟩,⟨Z3048,(R (R Z7323 u11 11) u75 75),Z3048,Z3048⟩⟩,⟨⟨Z777,Z4365,Z777,Z777⟩,⟨(R u32 Z1575 32),Z5750,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6805,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3232 u55 55),Z7460,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z7717,(R u65 Z71 65)⟩,⟨Z1041,Z5063,Z1041,Z1041⟩,⟨(R Z1814 u97 97),(R (R Z6108 u11 11) u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2617 113),Z6969,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨Z1290,Z5264,Z1290,Z1290⟩,⟨(R u48 Z2044 48),Z6368,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z7106,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3973,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1451 96),Z5585,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z6720,Z2236,Z2236⟩,⟨Z3087,(R (R Z7359 u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨(R Z907 u50 50),Z4577,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1607 96),Z5816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6841,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7512,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3561,Z7756,(R Z165 u3 3)⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨Z1848,Z6166,Z1848,Z1848⟩,⟨Z2673,Z7007,Z2673,Z2673⟩⟩,⟨⟨(R Z349 u69 69),Z3810,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1333 u10 10),Z5312,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2983,Z7142,Z2983,Z2983⟩⟩,⟨⟨(R Z641 u9 9),Z4123,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u85 Z1501 85),Z5674,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6745,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3120,(R (R Z7396 u11 11) u75 75),Z3120,Z3120⟩⟩,⟨⟨Z941,Z4697,Z941,Z941⟩,⟨(R u96 Z1650 96),Z5870,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z6882,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,Z7546,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z191,Z3632,Z7820,Z191⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5164,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6270 u11 11) u75 75),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u54 Z2750 54),(R (R Z7058 u11 11) u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z400,Z3850,Z400,Z400⟩,⟨Z1362,Z5389,Z1362,Z1362⟩,⟨Z2141,Z6542,Z2141,Z2141⟩,⟨Z3005,(R (R Z7300 u11 11) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z695,Z4277,Z695,Z695⟩,⟨(R u32 Z1533 32),Z5712,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6782,Z2327,Z2327⟩,⟨(R Z3156 u117 117),Z7422,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z989,Z4773,Z989,Z989⟩,⟨Z1730,Z5994,Z1730,Z1730⟩,⟨(R u112 Z2478 112),(R (R Z6921 u11 11) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3393,Z7587,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3460,Z7688,(R u1 Z41 1)⟩,⟨Z1025,Z4932,Z1025,Z1025⟩,⟨(R Z1787 u3 3),Z6062,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3701,Z292,Z292⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z6326,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2865 u55 55),Z7088,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z501 74),Z3874,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1420 32),Z5505,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6650,Z2189,Z2189⟩,⟨Z3052,(R (R Z7330 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4415,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5764,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6811,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3236 u55 55),Z7473,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,Z7730,(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5068,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1819,Z6120,Z1819,Z1819⟩,⟨Z2647,Z6986,Z2647,Z2647⟩⟩,⟨⟨(R Z323 u3 3),Z3763,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1302 u81 81),Z5272,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2050 48),Z6392,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7122,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z606 74),Z3993,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1458 96),Z5615,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u75 75),Z6725,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3099,(R (R Z7364 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨Z922,Z4605,Z922,Z922⟩,⟨(R u32 Z1629 32),Z5841,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6849,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,Z7520,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z175,Z3572,Z7767,Z175⟩,⟨(R (R Z1170 u21 21) u55 55),Z5137,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1854,(R (R Z6240 u11 11) u75 75),Z1854,Z1854⟩,⟨Z2677,Z7020,Z2677,Z2677⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1338,Z5357,Z1338,Z1338⟩,⟨(R (R Z2108 u9 9) u57 57),Z6496,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2988,Z7155,Z2988,Z2988⟩⟩,⟨⟨Z654,Z4173,Z654,Z654⟩,⟨(R u85 Z1509 85),Z5692,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2280 112),(R (R Z6765 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3127 u57 57),Z7401,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4713,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5942,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),Z6888,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3639,Z7831,(R u1 Z199 1)⟩,⟨Z1201,Z5183,Z1201,Z1201⟩,⟨Z1924,(R (R Z6283 u11 11) u75 75),Z1924,Z1924⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z7065 u11 11) u75 75),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z405,Z3855,Z405,Z405⟩,⟨(R Z1383 u11 11),Z5395,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2164,Z6560,Z2164,Z2164⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7306 u11 11) u75 75),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4307,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1547 96),Z5720,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2335 101),Z6787,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3165,Z7438,Z3165,Z3165⟩⟩,⟨⟨Z993,Z4796,Z993,Z993⟩,⟨(R Z1736 u50 50),Z6008,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6926 u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3399,Z7594,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3437,Z7602,(R u1 Z13 1)⟩,⟨Z1011,Z4848,Z1011,Z1011⟩,⟨Z1752,(R (R Z6037 u11 11) u75 75),Z1752,Z1752⟩,⟨(R u49 Z2500 49),Z6933,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z1955 101),(R (R Z6290 u11 11) u75 75),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u119 Z2823 119),Z7071,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z5414,Z1401,Z1401⟩,⟨(R u74 Z2169 74),Z6580,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,(R (R Z7313 u11 11) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z740,Z4341,Z740,Z740⟩,⟨(R u96 Z1558 96),Z5740,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z6795,Z2340,Z2340⟩,⟨Z3181,Z7450,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z7698,(R u65 Z64 65)⟩,⟨Z1031,Z5056,Z1031,Z1031⟩,⟨Z1798,Z6076,Z1798,Z1798⟩,⟨(R u113 Z2604 113),Z6958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3715,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1255,Z5257,Z1255,Z1255⟩,⟨(R u101 Z2018 101),Z6344,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 Z2921 113),Z7096,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z506 74),Z3880,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1431 32),Z5537,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2214 u11 11),Z6704,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3075,(R (R Z7347 u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4493,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1600 96),Z5785,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z6830,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z7738,Z152⟩,⟨(R Z1116 u21 21),Z5077,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨Z2664,Z6995,Z2664,Z2664⟩⟩,⟨⟨Z336,Z3771,Z336,Z336⟩,⟨Z1309,Z5293,Z1309,Z1309⟩,⟨(R u112 Z2067 112),Z6410,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7130,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,⟨Z1482,Z5657,Z1482,Z1482⟩,⟨(R u48 Z2249 48),Z6734,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3107,(R (R Z7380 u11 11) u75 75),Z3107,Z3107⟩⟩,⟨⟨Z928,Z4619,Z928,Z928⟩,⟨(R u96 Z1643 96),Z5860,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6866,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,Z7529,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z184,Z3614,Z7781,Z184⟩,⟨(R u85 Z1177 85),Z5143,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1865,(R (R Z6254 u11 11) u75 75),Z1865,Z1865⟩,⟨(R u54 Z2736 54),Z7034,(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z374,Z3831,Z374,Z374⟩,⟨Z1348,Z5368,Z1348,Z1348⟩,⟨(R Z2130 u97 97),Z6512,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2993,Z7171,Z2993,Z2993⟩⟩,⟨⟨(R Z668 u69 69),Z4217,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z5699,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R (R Z6772 u11 11) u75 75),Z2295,Z2295⟩,⟨Z3143,Z7412,Z3143,Z3143⟩⟩,⟨⟨Z979,Z4731,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5966 u11 11) u75 75),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),Z6895,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3375,Z7566,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,Z7617,(R u65 Z21 65)⟩,⟨Z1017,Z4900,Z1017,Z1017⟩,⟨Z1757,Z6048,Z1757,Z1757⟩,⟨(R u113 Z2508 113),Z6939,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3658,Z268,Z268⟩,⟨(R u32 Z1221 32),Z5205,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z6300,Z1977,Z1977⟩,⟨(R u119 Z2833 119),Z7076,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z489 74),Z3865,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1409 u75 75),Z5448,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2176,Z6598,Z2176,Z2176⟩,⟨Z3044,(R (R Z7319 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨(R Z773 u75 75),Z4359,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1572,Z5746,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z6800,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3208 u118 118),Z7455,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7712,(R u65 Z68 65)⟩,⟨Z1038,Z5060,Z1038,Z1038⟩,⟨Z1811,Z6092,Z1811,Z1811⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6964,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z304,Z3733,Z304,Z304⟩,⟨(R (R Z1280 u9 9) u57 57),Z5261,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z6360,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),Z7101,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z510 74),Z3884,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z6716,Z2226,Z2226⟩,⟨Z3081,(R (R Z7353 u11 11) u75 75),Z3081,Z3081⟩⟩,⟨⟨Z897,Z4547,Z897,Z897⟩,⟨(R u96 Z1604 96),Z5806,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6837,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7498,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3557,Z7751,Z161⟩,⟨(R u85 Z1127 85),Z5103,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1845,Z6158,Z1845,Z1845⟩,⟨Z2670,Z7002,Z2670,Z2670⟩⟩,⟨⟨Z346,Z3794,Z346,Z346⟩,⟨Z1329,Z5305,Z1329,Z1329⟩,⟨(R u112 Z2074 112),Z6422,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,Z7136,Z2978,Z2978⟩⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,⟨(R u85 Z1497 85),Z5668,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2260 48),Z6739,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3114,(R (R Z7386 u11 11) u75 75),Z3114,Z3114⟩⟩,⟨⟨(R Z933 u81 81),Z4673,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1647 96),Z5865,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z6872,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3327,Z7536,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z188,Z3618,Z7794,Z188⟩,⟨(R u85 Z1186 85),Z5147,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1869,(R (R Z6266 u11 11) u75 75),Z1869,Z1869⟩,⟨(R u54 Z2744 54),(R (R Z7054 u11 11) u75 75),(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R u74 Z1353 74),Z5376,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2135 u97 97),Z6529,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2997,(R (R Z7296 u11 11) u75 75),Z2997,Z2997⟩⟩,⟨⟨Z679,Z4243,Z679,Z679⟩,⟨(R u32 Z1530 32),Z5705,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R (R Z6778 u11 11) u75 75),Z2314,Z2314⟩,⟨(R Z3152 u117 117),Z7417,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z985 u81 81),Z4757,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z6917 u11 11) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3384,Z7582,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3454,Z7630,(R u1 Z36 1)⟩,⟨Z1022,Z4910,Z1022,Z1022⟩,⟨(R Z1762 u97 97),Z6052,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3686,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5224,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u101 Z2004 101),Z6316,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7084,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 Z497 74),Z3870,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1413,Z5480,Z1413,Z1413⟩,⟨(R u74 Z2180 74),Z6642,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3049,(R (R Z7325 u11 11) u75 75),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4385,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5751,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6807,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3233 u55 55),Z7468,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z7720,(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z5065,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1815 u97 97),Z6110,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,Z6970,Z2628,Z2628⟩⟩,⟨⟨Z314,Z3760,Z314,Z314⟩,⟨Z1293,Z5265,Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z6374,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2937 113),Z7118,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u11 11),Z3981,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1452 96),Z5586,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2237 u75 75),Z6721,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3088,(R (R Z7360 u11 11) u75 75),Z3088,Z3088⟩⟩,⟨⟨(R Z908 u50 50),Z4579,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1608 96),Z5832,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6842,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7515,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z172,Z3564,Z7757,Z172⟩,⟨(R Z1147 u118 118),Z5122,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1850,(R (R Z6234 u11 11) u75 75),Z1850,Z1850⟩,⟨Z2674,Z7008,Z2674,Z2674⟩⟩,⟨⟨(R Z350 u69 69),Z3813,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1335,Z5349,Z1335,Z1335⟩,⟨Z2084,Z6444,Z2084,Z2084⟩,⟨Z2984,Z7143,Z2984,Z2984⟩⟩,⟨⟨(R Z643 u9 9),Z4147,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u85 Z1503 85),Z5679,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2274 112),Z6746,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,(R (R Z7397 u11 11) u75 75),Z3121,Z3121⟩⟩,⟨⟨(R Z958 u51 51),Z4701,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1651 96),Z5871,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z6883,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,Z7549,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z192,Z3633,Z7821,Z192⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5167,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z6272 u11 11) u75 75),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u54 Z2754 54),(R (R Z7059 u11 11) u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z401,Z3852,Z401,Z401⟩,⟨Z1371,Z5391,Z1371,Z1371⟩,⟨Z2144,Z6544,Z2144,Z2144⟩,⟨Z3006,(R (R Z7301 u11 11) u75 75),Z3006,Z3006⟩⟩,⟨⟨(R Z697 u10 10),Z4293,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1534 32),Z5713,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2329 101),Z6783,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3157 u117 117),Z7434,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z990,Z4776,Z990,Z990⟩,⟨(R Z1733 u50 50),Z5996,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2479 112),(R (R Z6922 u11 11) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3394,Z7588,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3465,Z7690,(R u1 Z42 1)⟩,⟨Z1027,Z5001,Z1027,Z1027⟩,⟨(R (R Z1788 u3 3) u51 51),Z6064,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2558 113),Z6952,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3703,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z2014 101),Z6328,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u119 Z2872 119),Z7089,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 Z502 74),Z3875,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1424 32),Z5507,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,Z6664,Z2200,Z2200⟩,⟨Z3054,(R (R Z7331 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4433,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5765,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6815,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u119 Z3248 119),Z7478,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z7731,(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5069,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1820,Z6126,Z1820,Z1820⟩,⟨Z2648,Z6989,Z2648,Z2648⟩⟩,⟨⟨(R Z326 u3 3),Z3764,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1304 u81 81),Z5274,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2058 112),Z6396,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7125,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z607 74),Z4003,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1463,Z5624,Z1463,Z1463⟩,⟨(R Z2241 u75 75),Z6728,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3101,(R (R Z7367 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨Z924,Z4609,Z924,Z924⟩,⟨(R u32 Z1631 32),Z5849,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),Z6850,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,Z7521,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7768,Z176⟩,⟨(R (R Z1171 u21 21) u55 55),Z5138,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1857,(R (R Z6242 u11 11) u75 75),Z1857,Z1857⟩,⟨Z2678,Z7021,Z2678,Z2678⟩⟩,⟨⟨Z356,Z3823,Z356,Z356⟩,⟨(R u74 Z1341 74),Z5359,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6500,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2989,Z7156,Z2989,Z2989⟩⟩,⟨⟨Z657,Z4181,Z657,Z657⟩,⟨(R u85 Z1510 85),Z5694,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2281 112),(R (R Z6766 u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),Z7402,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z967,Z4715,Z967,Z967⟩,⟨(R u96 Z1655 96),Z5951,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),Z6890,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,Z7555,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3641,Z7840,(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z5184,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u54 Z1943 54),(R (R Z6284 u11 11) u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7066 u11 11) u75 75),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3856,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1388,Z5404,Z1388,Z1388⟩,⟨Z2165,Z6564,Z2165,Z2165⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7307 u11 11) u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4331,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1548 96),Z5724,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2336 101),Z6790,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u54 Z3166 54),Z7441,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z996,Z4797,Z996,Z996⟩,⟨(R Z1737 u50 50),Z6020,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6929 u11 11) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3432,Z7595,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43268 ok43268)
