import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862900449926877265948) (lf 57349) (lf 57349)) (node (lf 7583703057) (lf 78068681310222) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3244315)) (node (node (lf 43433863553039) (lf 7822194193255813709854) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 127551268519986) (lf 16980091037) (lf 16980091037)) (lf 1056857) (lf 3539285)) (node (node (lf 84122774184073) (lf 7822347338732888768584) (lf 84122774184073) (lf 84122774184073)) (lf 127007486189767) (lf 132507192058031) (lf 878288798956634136)) (node (node (lf 8191210140627843072142) (lf 108859570569249) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912858300559) (lf 139654822838458) (lf 6346391609265000529936))) (node (node (node (lf 1006706695) (lf 8043537106642709839900) (lf 1006706695) (lf 1006706695)) (node (lf 29140480991253) (lf 909808496508747796) (lf 29140480991253) (lf 29140480991253)) (lf 138003676356763) (lf 3424553)) (node (node (lf 82209907429036952849055752) (lf 7527109338470707314718) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226783) (lf 127551268520018) (lf 12819226783) (lf 12819226783)) (lf 1892547) (lf 3309933)) (node (node (lf 87421711769747) (lf 74772293885960) (lf 87421711769747) (lf 87421711769747)) (lf 128106595131529) (lf 111225898279995991730552880) (lf 927848736091652124)) (node (node (lf 12215238824) (lf 137449758998646) (lf 12215238824) (lf 12215238824)) (lf 14027448525) (lf 140204578824383) (lf 8043618164838932889616))) (node (node (node (lf 110512261243017) (lf 8855274910680699322396) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 107756703334436) (lf 16711622839) (lf 16711622839)) (lf 14832853197) (lf 3375425)) (node (node (lf 46732801155093) (lf 9150566932148176764958) (lf 46732801155093) (lf 46732801155093)) (lf 1564833) (lf 136905372803273) (lf 3449251)) (node (node (lf 33537051025421) (lf 909808493555621908) (lf 33537051025421) (lf 33537051025421)) (lf 1679437) (lf 679987) (lf 981891931754414110)) (node (node (lf 3959808045) (lf 1062924286098292744) (lf 3959808045) (lf 3959808045)) (lf 46734814781461) (lf 3252619) (lf 7895909108658213191704))) (node (node (node (lf 24740957921293) (lf 8855401011470265925660) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124077) (lf 1044943972181000242) (lf 4094124077) (lf 4094124077)) (lf 14967070935) (lf 3490121)) (node (node (lf 47830836387863) (lf 8043618181331607306286) (lf 47830836387863) (lf 47830836387863)) (lf 1459212463588810756) (lf 132507057627309) (lf 3473791)) (node (node (lf 8117414157133615939724) (lf 130849265975329) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 130306155323589) (lf 16712016089) (lf 6346364587667236257808)) (node (node (lf 129754989961356) (lf 8707556834106585333772) (lf 129754989961356) (lf 129754989961356)) (lf 118761685827734) (lf 3408145) (lf 7600959361861928157208)))) (node (node (node (node (lf 1597587) (lf 7822131141761518780444) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 78070828908558) (lf 16174686383) (lf 16174686383)) (lf 67626072694859) (lf 3490077)) (node (node (lf 81605370723245044522893318) (lf 6641611579735509680158) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228341791) (lf 137447141720114) (lf 4228341791) (lf 4228341791)) (lf 106390194915959185433296928) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 9298113886230101524552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 48933166964805) (lf 140203773452495) (lf 878300893584719896)) (node (node (lf 270361) (lf 129749620506657) (lf 270361) (lf 270361)) (lf 8191291231262545068174) (lf 14020102025499227422780) (lf 7379409277394614468624))) (node (node (node (lf 4764917767) (lf 8855211860285916020764) (lf 4764917767) (lf 4764917767)) (node (lf 12685058197) (lf 81371779973140) (lf 12685058197) (lf 12685058197)) (lf 1810525) (lf 3195179)) (node (node (lf 97316510998665) (lf 8855274911780210950174) (lf 97316510998665) (lf 97316510998665)) (node (lf 516129) (lf 1126029657402867794) (lf 516129) (lf 516129)) (lf 16040911047) (lf 3285391)) (node (node (lf 120407060603027) (lf 1125988426656464904) (lf 120407060603027) (lf 120407060603027)) (lf 8560262142083443769480) (lf 132507057856721) (lf 1080971123422527516)) (node (node (lf 1384489) (lf 639585917232857096) (lf 1384489) (lf 1384489)) (lf 14027432137) (lf 1153061708313116862) (lf 8043681215233716191248))) (node (node (node (lf 109962438312073) (lf 7600959364060951412764) (lf 109962438312073) (lf 109962438312073)) (node (lf 1531963) (lf 129749620506660) (lf 1531963) (lf 1531963)) (lf 14832738461) (lf 3506497)) (node (node (lf 86321931657363) (lf 7600959370658021179432) (lf 86321931657363) (lf 86321931657363)) (lf 1515697) (lf 1117024664621465768) (lf 3219847)) (node (node (lf 85837127663781805736230924) (lf 882787994900373526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 59929625469003) (lf 16980287669) (lf 1135014320964337722)) (node (node (lf 163831125229578) (lf 9224254817156718952456) (lf 163831125229578) (lf 163831125229578)) (lf 14564368533) (lf 3326211) (lf 6198817661073102192664))) (node (node (node (lf 95118293082253) (lf 9371927859933582409756) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107765) (lf 1044946171204288562) (lf 8389107765) (lf 8389107765)) (lf 14967038159) (lf 3293515)) (node (node (lf 100615985504407) (lf 9298239972726016966702) (lf 100615985504407) (lf 100615985504407)) (lf 112163609419970) (lf 131957301805228) (lf 878287698908119056)) (node (node (lf 52228882915351) (lf 111055640870945) (lf 52228882915351) (lf 52228882915351)) (lf 8707854109071898132676) (lf 69827377979483) (lf 7379382255796850196496)) (node (node (lf 11142328850567662002190) (lf 1071933684510507020) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 5973401673) (lf 3522833) (lf 9298059816646293913624)))) (node (node (node (node (lf 2483101701) (lf 9150296715071022415900) (lf 2483101701) (lf 2483101701)) (node (lf 11879653521) (lf 693635711978651668) (lf 11879653521) (lf 11879653521)) (lf 104576584825608357357961290) (lf 3178789)) (node (node (lf 113260302041231) (lf 8043564129339985739806) (lf 113260302041231) (lf 113260302041231)) (node (lf 8523341855) (lf 9224444001326417690692) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 3473761)) (node (node (lf 32437539397643) (lf 9298239990318203011150) (lf 32437539397643) (lf 32437539397643)) (lf 48933166964745) (lf 1144046262788341966) (lf 963877532842246168)) (node (node (lf 1319065) (lf 17247944786) (lf 1319065) (lf 1319065)) (lf 5436465225) (lf 16980599005) (lf 8043492064049366286352))) (node (node (node (lf 40133315338245) (lf 6862999529118679597084) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819292311) (lf 82471291338774) (lf 12819292311) (lf 12819292311)) (lf 6241869853) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 7600959365160463040542) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 466993) (lf 66528037642313) (lf 3441009)) (node (node (lf 120409073868947) (lf 76968230133772) (lf 120409073868947) (lf 120409073868947)) (lf 1486230763086635018) (lf 9445818464107209818288) (lf 878296495940796446)) (node (node (lf 10920724719606218129416) (lf 666607517144612872) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14027399313) (lf 1056881) (lf 5829873772398985314328))) (node (node (node (lf 5033271307) (lf 8855337961075482624028) (lf 5033271307) (lf 5033271307)) (node (lf 3959840795) (lf 107757643006002) (lf 3959840795) (lf 3959840795)) (lf 6376087631) (lf 3227973)) (node (node (lf 99516339658901) (lf 8855364989270316662824) (lf 99516339658901) (lf 99516339658901)) (lf 1614019) (lf 68727060930605) (lf 3441021)) (node (node (lf 121508719730843) (lf 88521021767706) (lf 121508719730843) (lf 121508719730843)) (lf 100344827939109294114897932) (lf 16913170612) (lf 1135020368882270286)) (node (node (lf 7315234829) (lf 1062924286098554888) (lf 7315234829) (lf 7315234829)) (lf 990910679573102740) (lf 3514795) (lf 6862900447727854010392))) (node (node (node (lf 94568470151309) (lf 7379454321087469649950) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107381) (lf 1126010965704917042) (lf 12685107381) (lf 12685107381)) (lf 14966972575) (lf 3457359)) (node (node (lf 963857191877664914) (lf 8043681238323460374586) (lf 963857191877664914) (lf 963857191877664914)) (lf 47834058006599) (lf 69826572574799) (lf 878297594512916496)) (node (node (lf 86441664369572614550798358) (lf 17247649842) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 44535523106831) (lf 8523833403) (lf 9297843639466133225488)) (node (node (lf 1071961176731410574) (lf 909804096046317580) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8120901657) (lf 3227927) (lf 8855392002071987912728)))) (node (node (node (node (lf 4630618117) (lf 7379454319987958022172) (lf 4630618117) (lf 4630618117)) (node (lf 3959857203) (lf 81371779710996) (lf 3959857203) (lf 3959857203)) (lf 138003542139083) (lf 3309861)) (node (node (lf 9346855575561) (lf 7896017198347805163550) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325179) (lf 111058593923146) (lf 17114325179) (lf 17114325179)) (lf 1777873) (lf 3178857)) (node (node (lf 50029859659787) (lf 88520082333708) (lf 50029859659787) (lf 50029859659787)) (lf 99135754527527676485861384) (lf 1974385) (lf 878297595318222876)) (node (node (lf 1315079681179164676) (lf 1071984262045827105) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 5436448785) (lf 69826975227999) (lf 7600815242275805528080))) (node (node (node (lf 40134926082057) (lf 7379535384781250838556) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639513) (lf 882790194863439898) (lf 8120639513) (lf 8120639513)) (lf 8389369933) (lf 3506479)) (node (node (lf 84672462880915) (lf 8043699237328807100446) (lf 84672462880915) (lf 84672462880915)) (lf 1056817) (lf 1621357445551554600) (lf 3539313)) (node (node (lf 981886983952621714) (lf 891789696731193356) (lf 981886983952621714) (lf 981886983952621714)) (lf 981897982156300482) (lf 974931) (lf 900827138461597726)) (node (node (lf 12416524425) (lf 891787497708077064) (lf 12416524425) (lf 12416524425)) (lf 6107603027) (lf 2105585) (lf 6862891440528599253016))) (node (node (node (lf 221195) (lf 8855364982673246896156) (lf 221195) (lf 221195)) (node (lf 138001528610971) (lf 107760058925106) (lf 138001528610971) (lf 138001528610971)) (lf 6376054815) (lf 3162439)) (node (node (lf 954862087519248530) (lf 9298122875837170237480) (lf 954862087519248530) (lf 954862087519248530)) (lf 46734412161093) (lf 1639371844329504812) (lf 3359103)) (node (node (lf 121508719730829) (lf 108856349065249) (lf 121508719730829) (lf 121508719730829)) (lf 130305886871749) (lf 69827109511223) (lf 1135039060579942512)) (node (node (lf 130304812884109) (lf 1044909888260341768) (lf 130304812884109) (lf 130304812884109)) (lf 65426781003799) (lf 3326221) (lf 8855148807692109463576))) (node (node (node (lf 918828892453732493) (lf 9297915704756752678942) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058221) (lf 7919517746) (lf 12685058221) (lf 12685058221)) (lf 778273) (lf 3375445)) (node (node (lf 1253401) (lf 8855419042361449857082) (lf 1253401) (lf 1253401)) (lf 1468216364308684806) (lf 1648379043718479918) (lf 963877532305375248)) (node (node (lf 122606218043535) (lf 107757643005985) (lf 122606218043535) (lf 122606218043535)) (lf 52232104501263) (lf 139654890217690) (lf 7379400270195359711248)) (node (node (lf 3288702993) (lf 1044912087283597324) (lf 3288702993) (lf 3288702993)) (lf 16711885013) (lf 3424537) (lf 6198817663272125448220))))) (node (node (node (node (node (lf 90117) (lf 7379409283991684235292) (lf 90117) (lf 90117)) (node (lf 11879702701) (lf 882783596854001678) (lf 11879702701) (lf 11879702701)) (lf 1794139) (lf 3277083)) (node (node (lf 43433863667727) (lf 7895981169550786134046) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1126027458379579442) (lf 1564735) (lf 1564735)) (lf 729121) (lf 3359067)) (node (node (lf 119307280490633) (lf 8855365006862502707272) (lf 119307280490633) (lf 119307280490633)) (lf 963883583378350274) (lf 140203907735759) (lf 878294296514854936)) (node (node (lf 1318945) (lf 1126008766681628705) (lf 1318945) (lf 1318945)) (lf 131405532717255) (lf 2072701) (lf 6420178585559972954128))) (node (node (node (lf 4764803079) (lf 9297915703657241051164) (lf 4764803079) (lf 4764803079)) (node (lf 33538661720085) (lf 1044916484390404116) (lf 33538661720085) (lf 33538661720085)) (lf 138003407790235) (lf 3506473)) (node (node (lf 79724190736521) (lf 7600896314765679738910) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 1126027458379579474) (lf 17114325167) (lf 17114325167)) (lf 1884354) (lf 3342701)) (node (node (lf 102815008792731) (lf 74775448403976) (lf 102815008792731) (lf 102815008792731)) (lf 128107132035209) (lf 111225898279994892218925104) (lf 954870333855924252)) (node (node (lf 15436464296) (lf 630578720125583368) (lf 15436464296) (lf 15436464296)) (lf 14027448521) (lf 140204578693311) (lf 7600959357463881646096))) (node (node (node (lf 92369178460297) (lf 9150422815860589019164) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622761) (lf 5503336484) (lf 12416622761) (lf 12416622761)) (lf 14832853149) (lf 3408193)) (node (node (lf 10182836931263069331460) (lf 9298140884738121613342) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1548473) (lf 136905372803241) (lf 3506553)) (node (node (lf 51129237069837) (lf 909815645347594260) (lf 51129237069837) (lf 51129237069837)) (lf 59928820162635) (lf 16980582613) (lf 1135014319085289502)) (node (node (lf 3154485259) (lf 1071931485487251464) (lf 3154485259) (lf 3154485259)) (lf 12544200349672429731860) (lf 3260675) (lf 8043483061248158040088))) (node (node (node (lf 42333143965709) (lf 8855419025868775440412) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124061) (lf 1071965570347876402) (lf 4094124061) (lf 4094124061)) (lf 14967070927) (lf 3162443)) (node (node (lf 47832447049751) (lf 7600959373956556062766) (lf 47832447049751) (lf 47832447049751)) (lf 1459212463857246212) (lf 139104127393965) (lf 3506559)) (node (node (lf 8117414157133615890572) (lf 137447141048353) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 130306155323533) (lf 1153058409375531192) (lf 6420151563962208682000)) (node (node (lf 1062952877965025420) (lf 76971317166092) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 122060220711062) (lf 3440913) (lf 7822320290746845429784)))) (node (node (node (node (lf 1589394) (lf 7895918118056491204636) (lf 1589394) (lf 1589394)) (node (lf 11879686313) (lf 1071934784022134798) (lf 11879686313) (lf 11879686313)) (lf 50033349713947) (lf 3359007)) (node (node (lf 96217938927759) (lf 7379481342685233922078) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341883) (lf 909834882371895364) (lf 8523341883) (lf 8523341883)) (lf 1827037) (lf 3375457)) (node (node (lf 1269787) (lf 8855401035659521736776) (lf 1269787) (lf 1269787)) (lf 57729259987013) (lf 140203773452463) (lf 878304192119652376)) (node (node (lf 270353) (lf 129751030005842) (lf 270353) (lf 270353)) (lf 8781587041621250719886) (lf 114852675792889672121417788) (lf 7526983229984559317008))) (node (node (node (lf 1122313) (lf 9297933718055750565916) (lf 1122313) (lf 1122313)) (node (lf 103366442524820) (lf 891795194289356822) (lf 103366442524820) (lf 103366442524820)) (lf 6241869909) (lf 3244331)) (node (node (lf 114908697043081) (lf 9150422816960100646942) (lf 114908697043081) (lf 114908697043081)) (node (lf 499769) (lf 130849803452498) (lf 499769) (lf 499769)) (lf 1958119) (lf 3309935)) (node (node (lf 120409073885339) (lf 639588115115261964) (lf 120409073885339) (lf 120409073885339)) (lf 8560262142083443753096) (lf 132507057856689) (lf 1135014318951071772)) (node (node (lf 57727649128485) (lf 639585919380340744) (lf 57727649128485) (lf 57727649128485)) (lf 16174948557) (lf 1056895) (lf 8855337954478412857360))) (node (node (node (lf 900812294652559497) (lf 7822320292945868685340) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124059) (lf 7919517732) (lf 4094124059) (lf 4094124059)) (lf 16980353181) (lf 3522881)) (node (node (lf 117108257235091) (lf 7896107275837910876200) (lf 117108257235091) (lf 117108257235091)) (lf 1515681) (lf 1080992019110232232) (lf 3375485)) (node (node (lf 86322065875085) (lf 909809593067249686) (lf 86322065875085) (lf 86322065875085)) (lf 59928551710733) (lf 16913465556) (lf 1135017070347386952)) (node (node (lf 1417261) (lf 909801897023062024) (lf 1417261) (lf 1417261)) (lf 14832804037) (lf 3350935) (lf 6346391613663047041048))) (node (node (node (lf 112710479126669) (lf 9298239962830412316700) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009373) (lf 1062960569982206002) (lf 4094009373) (lf 4094009373)) (lf 17114587351) (lf 3342667)) (node (node (lf 118209782161559) (lf 8043618184630142189620) (lf 118209782161559) (lf 118209782161559)) (lf 116561655931074) (lf 138554371571884) (lf 878288798419763216)) (node (node (lf 34636696870927) (lf 5503336481) (lf 34636696870927) (lf 34636696870927)) (lf 8117504253868195217548) (lf 69827377979451) (lf 7600743184681767469072)) (node (node (lf 11879702671) (lf 76973733199884) (lf 11879702671) (lf 11879702671)) (lf 5973385289) (lf 3178773) (lf 7822347312344609701912)))) (node (node (node (node (lf 4630585349) (lf 9297870667660967264284) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 693635714394570772) (lf 16174686377) (lf 16174686377)) (lf 104575551798932480008470554) (lf 3195173)) (node (node (lf 113261375783055) (lf 6862999530218191224862) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325111) (lf 108859570667590) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 3490145)) (node (node (lf 50029725442059) (lf 8855401042256591503444) (lf 50029725442059) (lf 50029725442059)) (lf 57729259986953) (lf 1144046262788341934) (lf 981891931351760920)) (node (node (lf 1319057) (lf 137447141425185) (lf 1319057) (lf 1319057)) (lf 7583965263) (lf 16980598973) (lf 8855148803294062952464))) (node (node (node (lf 22541666230281) (lf 8043591149838238384156) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465954168982) (lf 82471291600918) (lf 104465954168982) (lf 104465954168982)) (lf 6241820749) (lf 3506477)) (node (node (lf 10134659219) (lf 7822320294045380313118) (lf 10134659219) (lf 10134659219)) (lf 466977) (lf 66528037642281) (lf 3457393)) (node (node (lf 837756402579759250) (lf 882782497342234636) (lf 837756402579759250) (lf 837756402579759250)) (lf 1486237360156401674) (lf 9445818464106941382832) (lf 878297595452440606)) (node (node (lf 10920940896786848227336) (lf 693629114908885000) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 16174948497) (lf 2105599) (lf 6198808653873847435288))) (node (node (node (lf 1812062219) (lf 9298059818845317169180) (lf 1812062219) (lf 1812062219)) (node (lf 8254873651) (lf 1044942872669356082) (lf 8254873651) (lf 8254873651)) (lf 8523604059) (lf 3260741)) (node (node (lf 117108525703317) (lf 9298086847040151207976) (lf 117108525703317) (lf 117108525703317)) (lf 1630403) (lf 62129722466349) (lf 3473789)) (node (node (lf 103914386137229) (lf 1125988427864424474) (lf 103914386137229) (lf 103914386137229)) (lf 114912724082885) (lf 8523817079) (lf 963886881576763476)) (node (node (lf 59926403915789) (lf 1071931485487513608) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 3547567) (lf 7526983234382605828120))) (node (node (node (lf 112160656195725) (lf 7600815249972386922526) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107373) (lf 127550328815666) (lf 12685107373) (lf 12685107373)) (lf 17114587295) (lf 3227987)) (node (node (lf 963870386017198226) (lf 8043699252721969889338) (lf 963870386017198226) (lf 963870386017198226)) (lf 43435608825863) (lf 69826572574767) (lf 878300893047848976)) (node (node (lf 86441664369572614550765582) (lf 10805493810) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 61028197556295) (lf 69827243499579) (lf 5829873768000938803216)) (node (node (lf 1450033) (lf 1044912086343893004) (lf 1450033) (lf 1450033)) (lf 16711885015) (lf 3277079) (lf 9298113859841822457880)))) (node (node (node (node (lf 2483200005) (lf 7600815248872875294748) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 882786896328556564) (lf 3959873587) (lf 3959873587)) (lf 138003542139035) (lf 3326245)) (node (node (lf 44531361882121) (lf 8043591150937750011934) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292335) (lf 1126010965705277514) (lf 12819292335) (lf 12819292335)) (lf 1777825) (lf 3211625)) (node (node (lf 50031738740763) (lf 88520216551438) (lf 50031738740763) (lf 50031738740763)) (lf 119310502125765) (lf 62129856946281) (lf 878301993364799516)) (node (node (lf 1315079681447600132) (lf 1126027460996972648) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 7583965257) (lf 115457138711704186634616894) (lf 7895963147455695224848))) (node (node (node (lf 79791760533807327459983364) (lf 7527109337371195686940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416639157) (lf 1044919782925287450) (lf 12416639157) (lf 12416639157)) (lf 6241755165) (lf 3309875)) (node (node (lf 1220629) (lf 8043708244528061857822) (lf 1220629) (lf 1220629)) (lf 96718788214909369626001440) (lf 136905372803303) (lf 3252619)) (node (node (lf 15944730714125) (lf 1071933684510367756) (lf 15944730714125) (lf 15944730714125)) (lf 113263389532354) (lf 974899) (lf 918841536971112478)) (node (node (lf 15637881001) (lf 909801896485994504) (lf 15637881001) (lf 15637881001)) (lf 6107619411) (lf 3162371) (lf 7526974227183351070744))) (node (node (node (lf 5033385995) (lf 8043735265026314502172) (lf 5033385995) (lf 5033385995)) (node (lf 104466222637210) (lf 1126007667169984562) (lf 104466222637210) (lf 104466222637210)) (lf 8523604047) (lf 3211591)) (node (node (lf 954862087519273109) (lf 9298239969427482083368) (lf 954862087519273109) (lf 954862087519273109)) (lf 42336097181701) (lf 1639378441399271468) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 111055640756257) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 112713566560397) (lf 8523800663) (lf 5756068777307456864272)) (node (node (lf 103365905588364) (lf 9224443968341068857352) (lf 103365905588364) (lf 103365905588364)) (lf 65426780905495) (lf 3211535) (lf 9297870665461944008728))) (node (node (node (lf 1171471) (lf 6862963501421172195358) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 137447141425202) (lf 12685058205) (lf 12685058205)) (lf 761945) (lf 3391829)) (node (node (lf 84628054252200188107210772) (lf 9150566947541339553850) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1468220762355195910) (lf 1648386740299874350) (lf 981891930814890000)) (node (node (lf 7010483411371519295630) (lf 107760058925089) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 61028197523471) (lf 139654890217658) (lf 7895909104260166680592)) (node (node (lf 7583703085) (lf 1062926485793112076) (lf 7583703085) (lf 7583703085)) (lf 14564368537) (lf 3473689) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 90119) (lf 7526983236581629083676) (lf 90119) (lf 90119)) (node (lf 11879702697) (lf 891790796242960398) (lf 11879702697) (lf 11879702697)) (lf 51133398278171) (lf 3375389)) (node (node (lf 81604190059559036492267526) (lf 8043555122140730982430) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228341815) (lf 129750291808306) (lf 4228341815) (lf 4228341815)) (lf 1056849) (lf 3391835)) (node (node (lf 6789122479188201341064) (lf 7896161336625625464904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1035945575865442498) (lf 140203907735727) (lf 878296495538143256)) (node (node (lf 270367) (lf 111056177938465) (lf 270367) (lf 270367)) (lf 122609439694991) (lf 14020102025499227553884) (lf 6641539514444890226704))) (node (node (node (lf 1543626759) (lf 6862963500321660567580) (lf 1543626759) (lf 1543626759)) (node (lf 11363464596172608782356) (lf 1062930883168321556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 999920078253801626) (lf 3522857)) (node (node (lf 97316511015049) (lf 7822257243650597011486) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325151) (lf 1071986461069115474) (lf 17114325151) (lf 17114325151)) (lf 16040927463) (lf 3211631)) (node (node (lf 120407194837147) (lf 1071945231127920648) (lf 120407194837147) (lf 120407194837147)) (lf 8560262142083443769540) (lf 132507192107241) (lf 963877533110681628)) (node (node (lf 15436529832) (lf 630578722541502472) (lf 15436529832) (lf 15436529832)) (lf 16174948559) (lf 1153061709118423230) (lf 7822320286348798918672))) (node (node (node (lf 109961364504713) (lf 9297996768450533867548) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622837) (lf 7919255588) (lf 16711622837) (lf 16711622837)) (lf 14832804045) (lf 3440961)) (node (node (lf 10182981059645284720644) (lf 9371927861033094037534) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1548465) (lf 132506789159081) (lf 3539321)) (node (node (lf 85837127663781805736280084) (lf 1125988427461771284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 59928551710789) (lf 16980582581) (lf 1135014320695902262)) (node (node (lf 163830319906826) (lf 74774709944328) (lf 163830319906826) (lf 163830319906826)) (lf 12544200349672429617172) (lf 3293443) (lf 8855139800492854706200))) (node (node (node (lf 81000834017446539126980612) (lf 9150566931048665137180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389107771) (lf 108859570569266) (lf 8389107771) (lf 8389107771)) (lf 17114587355) (lf 3195211)) (node (node (lf 10256632915856673923078) (lf 7822320302841473335342) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 117111747322053) (lf 138554573168844) (lf 3539327)) (node (node (lf 17044242358287) (lf 107756703334433) (lf 17044242358287) (lf 17044242358287)) (lf 130305886822541) (lf 2056315) (lf 6641512492847125954576)) (node (node (lf 1433647) (lf 76971317280780) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3457297) (lf 7896107267041817853976)))) (node (node (node (node (lf 872488965) (lf 8043492070646436053020) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 78073244827662) (lf 11879686289) (lf 11879686289)) (lf 67626072694811) (lf 3490079)) (node (node (lf 113811198713999) (lf 7527055295275178770462) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309023) (lf 1062957271447388228) (lf 4228309023) (lf 4228309023)) (lf 1827033) (lf 3408225)) (node (node (lf 32437673631771) (lf 9298239987019668127816) (lf 32437673631771) (lf 32437673631771)) (lf 40136939708425) (lf 131407143362735) (lf 918841536568459288)) (node (node (lf 1319071) (lf 7919517729) (lf 1319071) (lf 1319071)) (lf 8781650092566125265038) (lf 14020102025498287898684) (lf 7822131135164449013776))) (node (node (node (lf 13745036271623) (lf 6862972507520915324956) (lf 13745036271623) (lf 13745036271623)) (node (lf 1499191) (lf 82471291224086) (lf 1499191) (lf 1499191)) (lf 6241869901) (lf 3309867)) (node (node (lf 7674638256168252850316) (lf 9297996769550045495326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 499761) (lf 1126030756914511954) (lf 499761) (lf 499761)) (lf 1892551) (lf 3342703)) (node (node (lf 102815008776339) (lf 725160913262510092) (lf 102815008776339) (lf 102815008776339)) (lf 1663051) (lf 9445818464107210014928) (lf 1144021518205829148)) (node (node (lf 57728185999397) (lf 639585921796259848) (lf 57728185999397) (lf 57728185999397)) (lf 14027432081) (lf 1056893) (lf 8855391997673941401616))) (node (node (node (lf 1006739467) (lf 7896107269240841109532) (lf 1006739467) (lf 1006739467)) (node (lf 4228341811) (lf 891820483057057842) (lf 4228341811) (lf 4228341811)) (lf 1826911) (lf 3547567)) (node (node (lf 99516339626131) (lf 8855337967672552390696) (lf 99516339626131) (lf 99516339626131)) (lf 1450145) (lf 1941613) (lf 3391869)) (node (node (lf 121506572230805) (lf 84664811528218) (lf 121506572230805) (lf 121506572230805)) (lf 59928551661581) (lf 16913465524) (lf 963882483530252364)) (node (node (lf 3020201997) (lf 909801899438981128) (lf 3020201997) (lf 3020201997)) (lf 14832803989) (lf 3449251) (lf 6420178589958019465240))) (node (node (node (lf 112711552868493) (lf 6420223629252828135454) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107757) (lf 1071967769371164722) (lf 8389107757) (lf 8389107757)) (lf 14967038111) (lf 3457357)) (node (node (lf 100615985488019) (lf 8043618185729653817398) (lf 100615985488019) (lf 100615985488019)) (lf 116561924366530) (lf 1135039063399170220) (lf 878294295977984016)) (node (node (lf 52228882915343) (lf 10805198898) (lf 52228882915343) (lf 52228882915343)) (lf 8707854109071898083468) (lf 8389615707) (lf 7895891089861657165840)) (node (node (lf 12819226767) (lf 882782498282045452) (lf 12819226767) (lf 12819226767)) (lf 5973385241) (lf 3277077) (lf 8855364980474223640600)))) (node (node (node (node (lf 1409392645) (lf 9371657643955939688476) (lf 1409392645) (lf 1409392645)) (node (lf 16174686353) (lf 81367216193556) (lf 16174686353) (lf 16174686353)) (lf 104576584825608357357961242) (lf 3227941)) (node (node (lf 927837191354318991) (lf 7379508364282998194206) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325103) (lf 1062960569982271562) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 3514795)) (node (node (lf 50031738724379) (lf 9298239993616737894484) (lf 50031738724379) (lf 50031738724379)) (lf 57729259970569) (lf 1080995317645164718) (lf 1135014318682636312)) (node (node (lf 29140078370853) (lf 137449758998610) (lf 29140078370853) (lf 29140078370853)) (lf 5436465169) (lf 9445872513899808129212) (lf 9297870661063897497616))) (node (node (node (lf 40133852274697) (lf 6863008536317934354460) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639449) (lf 84667898675226) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3522861)) (node (node (lf 10403094675) (lf 8043681222930297585694) (lf 10403094675) (lf 10403094675)) (lf 1056825) (lf 62129453998121) (lf 3482023)) (node (node (lf 981886983952629915) (lf 882794047046451212) (lf 981886983952629915) (lf 981886983952629915)) (lf 1486237360290619402) (lf 9445818463007429755056) (lf 878300893987373086)) (node (node (lf 11879653513) (lf 74770146426888) (lf 11879653513) (lf 11879653513)) (lf 50033618231379) (lf 2105597) (lf 6346382606463792283672))) (node (node (node (lf 122891) (lf 8043699236229295472668) (lf 122891) (lf 122891)) (node (lf 8254873627) (lf 1062957271447273522) (lf 8254873627) (lf 8254873627)) (lf 6376087583) (lf 3293509)) (node (node (lf 954848893111279762) (lf 9298113868637915480104) (lf 954848893111279762) (lf 954848893111279762)) (lf 1663171) (lf 68726792233005) (lf 3506557)) (node (node (lf 121506572181645) (lf 3355738145) (lf 121506572181645) (lf 121506572181645)) (lf 130306155323595) (lf 8121147447) (lf 1135023667417153620)) (node (node (lf 90673421238059478307602444) (lf 74774710206472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426781003847) (lf 3211529) (lf 7600770210677578252312))) (node (node (node (lf 112161729937549) (lf 7895963155152276619294) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107357) (lf 129749620506674) (lf 12685107357) (lf 12685107357)) (lf 778333) (lf 3277139)) (node (node (lf 963870386419859607) (lf 8043708259921224646714) (lf 963870386419859607) (lf 963870386419859607)) (lf 47833655336967) (lf 62129856700463) (lf 878304191582781456)) (node (node (lf 87421577519247) (lf 17247944754) (lf 87421577519247) (lf 87421577519247)) (lf 43435743043599) (lf 140204713140443) (lf 6198808649475800924176)) (node (node (lf 3288719377) (lf 1062926485121810444) (lf 3288719377) (lf 3288719377)) (lf 14564384921) (lf 3375385) (lf 8855401009271242670104)))) (node (node (node (node (lf 4630683653) (lf 7822176177757792567324) (lf 4630683653) (lf 4630683653)) (node (lf 1378133375436881971) (lf 8781532965983954173972) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 138003676356811) (lf 3375401)) (node (node (lf 82209907429036952849072140) (lf 8043600158137004769310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 1062977062656868434) (lf 12819292319) (lf 12819292319)) (lf 1712289) (lf 3178861)) (node (node (lf 10404224882845128286218) (lf 88520619204628) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 114912455598217) (lf 111225898279995991999184944) (lf 878304192388087836)) (node (node (lf 12282355881) (lf 1126029660020228204) (lf 12282355881) (lf 12282355881)) (lf 5436416017) (lf 115457138711704186097745982) (lf 9297915697060171284496))) (node (node (node (lf 92919001391241) (lf 7822257242551085383708) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639145) (lf 1071941381092163610) (lf 12416639145) (lf 12416639145)) (lf 8389369885) (lf 3424565)) (node (node (lf 29139004497941) (lf 8043735266125826129950) (lf 29139004497941) (lf 29139004497941)) (lf 1564861) (lf 132506789404873) (lf 3408249)) (node (node (lf 33537051025429) (lf 78067741761550) (lf 33537051025429) (lf 33537051025429)) (lf 119860459299010) (lf 1007699) (lf 954870333990141982)) (node (node (lf 15637749897) (lf 74772294025224) (lf 15637749897) (lf 15637749897)) (lf 1522266157846528083) (lf 3195139) (lf 7600761203478323494936))) (node (node (node (lf 614411) (lf 8855392004271011168284) (lf 614411) (lf 614411)) (node (lf 1548349) (lf 909835981346619442) (lf 1548349) (lf 1548349)) (lf 6375989279) (lf 3227975)) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (lf 46734143692805) (lf 139104396091597) (lf 3408255)) (node (node (lf 8117288054694580748428) (lf 5503221793) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 130306960629963) (lf 13872528070710259286072) (lf 5829855753602429288464)) (node (node (lf 129754989985965) (lf 639588116256112652) (lf 129754989985965) (lf 129754989985965)) (lf 122060287959238) (lf 3244303) (lf 9371657641756916432920))) (node (node (node (lf 25840603766799) (lf 7379472335485979164702) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 1062977062656868402) (lf 12684992669) (lf 12684992669)) (lf 761937) (lf 3424597)) (node (node (lf 84628054252200188107210760) (lf 9298140900131284402234) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1468220762757849094) (lf 140203907735783) (lf 1135014318145765392)) (node (node (lf 8191210140627843104918) (lf 1126007669787672644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 61029271330831) (lf 1144052860663316666) (lf 8043483056850111528976)) (node (node (lf 3288670225) (lf 1071933685047869452) (lf 3288670225) (lf 3288670225)) (lf 16711885001) (lf 3490073) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 141837671120900) (lf 7600770212876601507868) (lf 141837671120900) (lf 141837671120900)) (node (lf 11879702673) (lf 909805195020877838) (lf 11879702673) (lf 11879702673)) (lf 67626206978075) (lf 3391773)) (node (node (lf 81605370723237347941498886) (lf 9297933719155262193694) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228341807) (lf 130849803452466) (lf 4228341807) (lf 4228341807)) (lf 663585) (lf 3490139)) (node (node (lf 7969822190145161576596) (lf 8855392028460266979400) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1646665) (lf 132507191861423) (lf 878297595049787416)) (node (node (lf 270365) (lf 1062960569982205985) (lf 270365) (lf 270365)) (lf 8781650092566125297862) (lf 14020102025499227553852) (lf 6862900443329807499280))) (node (node (node (lf 4764852231) (lf 8043555121041219354652) (lf 4764852231) (lf 4764852231)) (node (lf 11363464596172608667668) (lf 1071938082557280276) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1126021967399051418) (lf 3162411)) (node (node (lf 114908697059465) (lf 8043618172535514284062) (lf 114908697059465) (lf 114908697059465)) (node (lf 516145) (lf 129750291808338) (lf 516145) (lf 516145)) (lf 1908967) (lf 3244399)) (node (node (lf 102814874558611) (lf 88519813808136) (lf 102814874558611) (lf 102814874558611)) (lf 7969930299079227113608) (lf 132507192107185) (lf 981891931620196380)) (node (node (lf 15436529838) (lf 9224002615577585745928) (lf 15436529838) (lf 15436529838)) (lf 14027448465) (lf 9445881521099197104318) (lf 7896107262643771342864))) (node (node (node (lf 109962438246537) (lf 9371783744745506291740) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622809) (lf 1126007667169984548) (lf 16711622809) (lf 16711622809)) (lf 14832803997) (lf 3473729)) (node (node (lf 10182981059645553156100) (lf 8043618178033072422952) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1548449) (lf 136904835670185) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 82465788272662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 42336231399437) (lf 16711852213) (lf 981891933633462330)) (node (node (lf 163831125213194) (lf 882780299258789896) (lf 163831125213194) (lf 163831125213194)) (lf 14564368581) (lf 3318163) (lf 9371648634557661675544))) (node (node (node (lf 81000834017453136196747268) (lf 9298140883638609985564) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074909) (lf 111056177938482) (lf 4094074909) (lf 4094074909)) (lf 14967070879) (lf 3244363)) (node (node (lf 100615582834835) (lf 8855337970971087274030) (lf 100615582834835) (lf 100615582834835)) (lf 954875284611965122) (lf 138554573168812) (lf 878285499884830736)) (node (node (lf 34636696870935) (lf 108856349179937) (lf 34636696870935) (lf 34636696870935)) (lf 130306960629901) (lf 8523849851) (lf 6862873421732043227152)) (node (node (lf 7449468943) (lf 1062926485121548300) (lf 7449468943) (lf 7449468943)) (lf 5973401685) (lf 3490065) (lf 8855337958876459368472)))) (node (node (node (node (lf 1409359877) (lf 8855148809891132719132) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 78073245089806) (lf 16174686381) (lf 16174686381)) (lf 67626072629275) (lf 3522847)) (node (node (lf 95668115996815) (lf 7822203200455068467230) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228243487) (lf 107760059039812) (lf 4228243487) (lf 4228243487)) (lf 1827025) (lf 3440993)) (node (node (lf 50029859676187) (lf 8855392031758801862734) (lf 50029859676187) (lf 50029859676187)) (lf 44535120453641) (lf 140203773255855) (lf 927848735823216664)) (node (node (lf 1319069) (lf 10805493842) (lf 1319069) (lf 1319069)) (lf 8781650092016033906830) (lf 16980599021) (lf 7895918111459421437968))) (node (node (node (lf 13745036271621) (lf 8043564128240474112028) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416639127) (lf 82468875419670) (lf 12416639127) (lf 12416639127)) (lf 8389369947) (lf 3326251)) (node (node (lf 7674638256168252850312) (lf 9371783745845017919518) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 499745) (lf 137447141720146) (lf 499745) (lf 499745)) (lf 1908841) (lf 3375473)) (node (node (lf 120409073901723) (lf 693631310643806220) (lf 120409073901723) (lf 120409073901723)) (lf 50033081294923) (lf 9445818464107210014896) (lf 878294296917508126)) (node (node (lf 57727112224777) (lf 666607514997129224) (lf 57727112224777) (lf 57727112224777)) (lf 16174948553) (lf 1056889) (lf 9298239956233342550032))) (node (node (node (lf 106507) (lf 8043681221830785957916) (lf 106507) (lf 106507)) (node (lf 4228341787) (lf 909834881834975282) (lf 4228341787) (lf 4228341787)) (lf 6376087639) (lf 3178821)) (node (node (lf 117108525670547) (lf 9298059825442386935848) (lf 117108525670547) (lf 117108525670547)) (lf 9445588753034933305504) (lf 68727060930637) (lf 3416479)) (node (node (lf 103914386186381) (lf 88521021210650) (lf 103914386186381) (lf 103914386186381)) (lf 100344827939109294114947084) (lf 138555109834932) (lf 963883583041880142)) (node (node (lf 7315234853) (lf 1044909887320637448) (lf 7315234853) (lf 7315234853)) (lf 14295802005) (lf 3482023) (lf 6641539518842936737816))) (node (node (node (lf 112711552966797) (lf 6862945487022662680606) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 111058593857586) (lf 8389107741) (lf 8389107741)) (lf 17114587343) (lf 3490125)) (node (node (lf 118209782210711) (lf 7600959378354602573878) (lf 118209782210711) (lf 118209782210711)) (lf 1630279) (lf 1957999) (lf 878296495001272336)) (node (node (lf 52231030431771) (lf 8657715250) (lf 52231030431771) (lf 52231030431771)) (lf 1695823) (lf 68727731871803) (lf 8043465042451602014224)) (node (node (lf 16040452239) (lf 8781532961585907662860) (lf 16040452239) (lf 16040452239)) (lf 5973286937) (lf 3326229) (lf 7896161310237346398232)))) (node (node (node (node (lf 2483134469) (lf 6862945485923151052828) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 81369363791892) (lf 3691421747) (lf 3691421747)) (lf 104576584825608357357895706) (lf 3260709)) (node (node (lf 113261375897743) (lf 7600869293167915466782) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819325087) (lf 1071967769371230282) (lf 12819325087) (lf 12819325087)) (lf 1810593) (lf 3539297)) (node (node (lf 32437673615371) (lf 9298239994716249522262) (lf 32437673615371) (lf 32437673615371)) (lf 99135754527527676485877768) (lf 1144046262788145326) (lf 878288799225069596)) (node (node (lf 1315075283132653572) (lf 137447611514962) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 5436448841) (lf 69827243729007) (lf 7379454313390888255504))) (node (node (node (lf 40134926016521) (lf 8043600157037493141532) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541145) (lf 84670314594330) (lf 3825541145) (lf 3825541145)) (lf 6241820701) (lf 3359023)) (node (node (lf 10403111059) (lf 8855337962174994251806) (lf 10403111059) (lf 10403111059)) (lf 401441) (lf 66527500509225) (lf 3506545)) (node (node (lf 981886983818403986) (lf 1157532865769537548) (lf 981886983818403986) (lf 981886983818403986)) (lf 120410416455883) (lf 1007735) (lf 878304192522305566)) (node (node (lf 15637815465) (lf 882780298319118344) (lf 15637815465) (lf 15637815465)) (lf 5839167571) (lf 2105593) (lf 6420169582758764707864))) (node (node (node (lf 5033287691) (lf 8043708243428550230044) (lf 5033287691) (lf 5033287691)) (node (lf 138001394393243) (lf 1071964470836232242) (lf 138001394393243) (lf 138001394393243)) (lf 6376054863) (lf 3342661)) (node (node (lf 954862087250813074) (lf 8855401018067335692328) (lf 954862087250813074) (lf 954862087250813074)) (lf 1613893) (lf 1639378441600868396) (lf 3539325)) (node (node (lf 121508719730837) (lf 107756703219745) (lf 121508719730837) (lf 121508719730837)) (lf 114912724082829) (lf 69827109511255) (lf 1135024766928781398)) (node (node (lf 130304007577741) (lf 1125974681821265928) (lf 130304007577741) (lf 130304007577741)) (lf 47834326425623) (lf 3244301) (lf 8043492068447412797464))) (node (node (node (lf 112161730035853) (lf 8043537107742221467678) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091067) (lf 130849266352178) (lf 16980091067) (lf 16980091067)) (lf 778321) (lf 3342675)) (node (node (lf 963870386419851410) (lf 8043735281518988918842) (lf 963870386419851410) (lf 963870386419851410)) (lf 47834057990151) (lf 1648386740367253582) (lf 954870333050617872)) (node (node (lf 105014032031887) (lf 909834887673495620) (lf 105014032031887) (lf 105014032031887)) (lf 61028197556239) (lf 140204578660539) (lf 6862891436130552741904)) (node (node (lf 7583703087) (lf 76973733462028) (lf 7583703087) (lf 7583703087)) (lf 14564368585) (lf 3408153) (lf 9298239960631389061144)))) (node (node (node (node (lf 4630814725) (lf 7895963154052764991516) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 909808494092828692) (lf 1482805) (lf 1482805)) (lf 122610245001371) (lf 3408169)) (node (node (lf 82209907429036952849072136) (lf 7379535385880762466334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325175) (lf 1071984262045827154) (lf 17114325175) (lf 17114325175)) (lf 9445732885817342951584) (lf 3244397)) (node (node (lf 10404369013426501148682) (lf 137449759055994) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 119310502109321) (lf 111225898279995991998988336) (lf 900827138327379996)) (node (node (lf 15503581353) (lf 1126030759531855982) (lf 15503581353) (lf 15503581353)) (lf 7583965201) (lf 115457138711701987074490430) (lf 7379481334988652527632))) (node (node (node (lf 110511187435657) (lf 8043618171436002656284) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 84670314856474) (lf 12416639129) (lf 12416639129)) (lf 14832853205) (lf 3350935)) (node (node (lf 46731190542357) (lf 8855419026968287068190) (lf 46731190542357) (lf 46731190542357)) (lf 1564849) (lf 128108608430249) (lf 3424633)) (node (node (lf 51129237069845) (lf 88520216166414) (lf 51129237069845) (lf 51129237069845)) (lf 119860593516738) (lf 1007667) (lf 963877533244899358)) (node (node (lf 1044936280432255112) (lf 1044909887320375304) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 1744981) (lf 3227907) (lf 7822122132363240767512))) (node (node (node (lf 1155085) (lf 8043744272225569259548) (lf 1155085) (lf 1155085)) (node (lf 4094124085) (lf 108857154650162) (lf 4094124085) (lf 4094124085)) (lf 8523603999) (lf 3342663)) (node (node (lf 30238650343447) (lf 8855401020266358947884) (lf 30238650343447) (lf 30238650343447)) (lf 1459208065542299652) (lf 139104396091565) (lf 3441023)) (node (node (lf 8117414157133615939732) (lf 129749620129825) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 130305886871693) (lf 13872528070709319761976) (lf 6198790635077291409424)) (node (node (lf 129754184654988) (lf 8559982881516640485388) (lf 129754184654988) (lf 129754184654988)) (lf 999917878962077846) (lf 3293455) (lf 8043618169236979400728))) (node (node (node (lf 43432789811215) (lf 7527046288075924013086) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 1071984262045827122) (lf 16980091053) (lf 16980091053)) (lf 761889) (lf 3473749)) (node (node (lf 84628054252200188107194376) (lf 9371927876426256826426) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 118211393167559) (lf 132507192058063) (lf 878287699444989976)) (node (node (lf 8191210140627843104910) (lf 909835981346619425) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100948774286038799349235726) (lf 138555311210682) (lf 6198817656675055681552)) (node (node (lf 7583703081) (lf 666610813532012558) (lf 7583703081) (lf 7583703081)) (lf 14564270233) (lf 3522841) (lf 6641539521041959993372))))))
set_option maxRecDepth 524288 in
private def p17602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a36dc3310d9f0c1c1a082e88d9316cc55b82fa8d83009c3604137816a052c09b46c786960cc2360c37505f91aee28f86b58d661a2a354c3cf15fd1a7e0c38afc8d37061c43446998b5a2c22303c3ed0c0d1a5e0c388fe8d2b0fb459a46878b5a2caa326c24315d9157e2d7855e828f061c0a34145830e05120a4c1870291166e2d5859a8b3b16ac2ce455d8b5e15722c3c5ad0b0d02860c580a0813b062c04e451d8b621472291c5b10a4503fe0c480fe81f7062407d40fd831203f22c4c5ad0b1116362d6858c8b0b16b42c2458b8b5a162a28fc5b10a3d18d632686348cc31a54343463f8d2a1982306c6950c1916f631f85bc8bdf18fc2f745d98c7e1762338c6b50ce119b635a866c8c631ad4318467d8d8219f2342c6cf0d091a0e36d86828c071aa430145ed8d5217b2348c6bb0d3d175e35d85d68d1f1b2434d45d58d921752346c6c70d31122634b84888d171a4424446498d1e1222323c68d0911172634584888577192415d45bb8c8e0aea003c5bb000d16f62e480068b6716f40034171830a05c204fc18b013d05ce0c2817288d716cc23545b78b6e2bd258cc19316652c2e0c98b2c8c5f09a43174b0383162c62558c5b116150c6e1fb831a8b730ea458140b1832602c2057c193015d057e0c7815e85d30b4417440ad832602b20aec18f02b9056e0c7815a82c3063c0b0433b85aa0cea0c0c18d030105f60c6817c8a6716e429945318b7214c2297c5b90a5d14b62dc852c8b6b16c455842e785a20b9a181c2d306050cfe16a833e820f0644083433985aa0ce219ec2d5067916a62d985a88ac716dc2b1417f831a05fa2d3c5b30b4d16962d985a48b2b16d42ca4b2f83262cba592c19116491a4e13e86928c431b043104b478b0615fa35fc51906de1452325c2bb09121afc32546418c820aea557c2bb0c9a192a544c0a300e90e3e1c78b47151215045574b478a7a14fc53c438f8a7214ec29b8a7a87170e3c247838a8c6f1b6c31b4b45956e184a332c6650669170e2e1800696872c3c17c4689803e0b822efc6890bbd2d0655b86288d4f1aec3534b3f80b6103c19a4b3d87ae00a459c4b3b80520f6c59cc2fd0cb7001c32d86c90b791a9636486a48acf159c47e4ac980ba2b22567cacf038d2cde03f808111212cd60c380bf046e03fa599c20d01592cc627c83310cd21aaa235c4650b510f7623583dc965f0ecc10a80ae8a4316c42904b2d876202b20b1c18f02c52cae137858a964b03ac11f8b24962f122458b81729653062c031843b02912c9e0c3826b00c20522317c5ad086a163208ec0070c5e0472592c3f5020d181e05f84370c0d1ade35b85e78d2a179a58cc201073e0272434c43d163221a42c648ff887a09bc2c6814510d31b54304c6950c11211e47f8869108e046c40a48ff964a22bc08788fe8c1f0b941b645d38ba6183a571cae30a452c9608a810d1189181e0c486068c8b0aec07e86450bf31b042fc4b2381da002a590c0b500152c7e32282ba9603157c58082ba963b062407f80a1163717e436085e28bfb1a542fe4b1984de052258bc60b0d15179624485f90d821a3a2e7c5cf0bc92c56357860b8db6182a303c0ff0c0e0522589c4890abe173434746558caa06622f4c5d30bd1181e30386cf0bed1ace2e786b28c4b174c3124b11816e002a587c2e1161b193c32c4b0b84020e7c2914b0984de10f42af858d0d7a1b3636786cc8cab18643448654960f0b9419245ff8ba617fa582c057066120ae2d9846f093d09b6136826504c220aa136c82504da2112580c5cd0c890c16169830486370ea418d4afd95fa0522093c127001519ee244867b078924de0c7827505260b3a18dc2e5064d0bb616883a308c62c0418d849f066e0fdc1764935926a24dc1674b0385ca11141b544bf897e128a29ac5b90a692c0621f844105d9190e32182ba91c7146c27c431b87460c6c24f48b19162020403f888a916322c403e88e285d70b441754af995f20aea57fc2d105d90c6e18d83888d7f174c34b45cd8b9a1afa57ec4890c0e1b3c34640cf819e002a349c18f089201bc0b0467b8d1a19be367867a8ba3174434984888c6709b421c84d503aa0d4431986950cdd2bee0e0811c95f3190436cc6db0db12bde19b842495eb0ff42b146018d761802579c20b15e309e40ed463d8d8218f2577c4ad09452bb613c820b059d04160c8810482f706340bd4aeb8526096a574c2d100152b261988ac9038d04260c881088ce7199c33944a98952128a2eec6bb0bb9167e2d5859e95cf1b3c3034ae58b621484571c2bb0d661ad43234ae189121a0c36d868a8d3b1b1c34e4acf95922b3a2f9c6a90be52b4e56a83348b7f16fc003462f95a618022e5c5cb0c5d171e31685c5800e171c2e24adf8cca0be22edc6c90bb5199e35d86668c57007c0cd45c18c56065c2e086148c37172c30d4add85aa0d6c1764adb833618443134abb800e2aec0cd45eb8d8e17aa33ac6a90ce92b6618582f895af04ec00a80c68c231b1c30840cd819a002a56ac0070cce2b4e35d85be95a3028c0494acf80ba0cca566c01f032d2b2e3348334959318b4334c6890cd12b1e02d83348ccb2adc3324ac586662b0e1718ac18cc6193e363864e957f066455ec0071577184436385ba95730d141714ab78d92196a55ac6bb0c552ace1b982fc95630e6c0ff84b50a41) (ReplayFast.packedGroup 6 0x2abc13081dd104d160e24882c118050da60c6818f101a0a240c9877d182a12742c182651842219411c83f115f215f41b484af15ca07e40fa8201104e20bc431850516d92b961f882390b5a060c58043698b0608e41f88af90afa16b40c781930efa12440c1849d059a0b0429a886304020e7c557836915ca0e0e27785a886d31b5c2c1857d0ace161c0c782cd093a14d443184b1109e1b5c0c68567099e23cc2c4849b0922063c24e8497058210d442d82e50b520da41928383067d2be62d6818f03261df40c6880d0ace12440c1849d059a0b044ce85a5108e117c61184af0a6a218c100851b15f1308e0c785ad03261df40c18c2310c608045804c23831a063c406845f093a0b3429884ef0b3a173436f4c218b06305424d82cb184215f46118562984b151c42d4c238ace063c0c9877d0c1624a401a8033109e131c410460b8326064430584c7008530862c18491058215fc2d2456789220b042b285a50acd307e0c9818d0f0e08044544843831a063c455810f108521160c6818f108930760c6818f03221ee408787d098372c0c09d80fa9833219408688c0982f043421e88c2982b06340c781910fae04343e14c13893a0b3426185348acf06340c78567108d304604f85cf0b75159e24b82c70aca16546078c0d0acd303e0c6818f0ae615ac5d54c0d831a063c2b48845908a22b2065c0cb020d302e22085909813061c0c581850ee600fc40144f983ce13e2603c017003e0d42602c44302c1300e5b885a8816308340584c0180a616f25ffc3c70796127a5fec35906792fee02c85bc95b72b6c0e34bf984f208aa5fbc00102ca039213fc27f0406076a347c58f0afd12e618a81af165612e4309c68f0c250e9627f83a50a652f660098bd897eb19ac19a4ad786b60ce230bc1cd15ae066c2f6c5ed0c2d254e5da84630679182e0c98191008918164a9853712a105160a281710c1618125f9c5f9163d2fc613785888cab02fc05e8654811b0e9c0464243848608ec0d24bef83da096a0f0c44302c5077e0ef82c503c12fb60138375167101961a3806495b30dec56c4beb842208140494be984020e7c2904be785a60b5428183a5070d2c6e11c83f101fa0f8e58d809e87c30f8c24683e087130b4c16a83a30711157611c855c97cb11cc0c04afd89562bf25f1c4a7099508c611881a694c7118c1c64a05940a2976531837706f62972531ca6d06ea298a505c2a508e605fa502ca0b140a0dcc503408d840e02340564be188ca15dc2d24bdf8a3613625eec34716a60b8a2f7c44902c5031e32b85ef018d0ebe1d7853297b712ac0f781a694c329841868a5297b30c3416f4bd7898e06fa5eac1bd03452f4e3288667160903be14e80ef08da06025e8c20b04e60b3a5e7c0550b792f361a080729797064c0c8804297932f241d28533070e0e2c10a8471011d2f261d28507041214ca5e3c4eb09ce2f161d5853297870ebc2964bc1868a013214bc29708ce04bc0be4bbf81462a240398bbd84fa057a268c4d1176d2eee1f9856296d311ec24084830ad60a2c5b44147887a1b34573858b04aa051a5dcc0e9020d2ede0fd851e976b0d6419d4bb38802041a25ec535097a128a288c525094a145415185108a2b12942928514976301dc039820d015d2dbe29284e892e325c45b74b4d92e22d322c9c9710b25095e4b8825685db25c4176464d92e2193249bc971126d127e4b8849e859f25c41674baf804e0be25d6c34106de0cea5d5cb9d118521160878844975318440cb4ba7803e195632a82e0974b0a442ce48f390aa22e408688f297471fec442811510f52e860518044973f09bc21e81470c121b542c44b9d91fa04344334b9b803e0b7a567c05d159d2e6602a808681b3087c0a580b501b12e5e34884d8915f15a44574b9586b60cea5c9c1e7132125d61ba802715be2c124b8c9710a7225d25abc5530b352cd659a864692eb15044ba499180ba2d5a4b8c9910a7625c25abcb5706612e46370851e971f014c2e24b8d8d9a191a565cacb0c59013602e8330801b013400646e18d661b825c5c35f06752e2602781c4970f008c5be4b8586160b7c5c1cb0d05f12e0636a858c8d1709042b1464983161a2c32485cf0bf2027c15880fe96ff111c13a816096fb196c17c4b7b812e02445bcc20701612dde1b9833096eb0a6c1194b698b121b3432146a78d4e199c55a805d06ee079c5b481c496e7171c0e34b71894a128a5b7c27904060b3a5b6c20f0a6117362e6855e95c32b8420a46db804e1b6a57ccaf90b392dae10a809296af2d5c3354b698662134c27c4b678b961ab25b2c57f0af60a7c23546db86ea1b6c17c464f8c9e0b8a5b1c3af07ee0c925b0c64f05bd2d7e0a7813296bb146c25c4b5b836e068a2efc5df0c592d6619082ea80cb0b7c03285d98bb2195a5abc5cb03892d560f381c496a72b04198464f8c9e001a5a8c1cf03352d3e18982fa968f09245a34b4d84ae164a2f9c5f30b852d2e01085c482ef069c0d18177047a08ca12bc2571695164e2c0857f0b42164c1674b4b84b20b3a5a4c44b0502058a59ac6cd0b112cce0e78b2a965b00a417d4a2b87aa0f645154b2b835e00440cb4b098cce0cd257ec1ef0345175e0d381a503ca06a42e081c48b2316442bf400d8042026400685bf0bae019257ac1c515db06a40f281a291ff0b4425148698ba2)) (q (ReplayFast.packedGroup 6 0x12bc263886f006608dc05085e30c4206ca0f4c18d03261e1c0c78801093a125c02f80630c1e22820b3c49d059a059a0b5c18d03261e1c24e82cd073e0e74454889f02cf130429a4111817a06340c78095100210c40c98787183a060c24e82cd0ba2191c24486d515ce19bc2f485ff022222a429a8c13098221bc44f81fd046e2192088c0bd031a063c04a8801022610c40c98787183a159c100818d03261e1c0c7880117e222b42a18545114a224c11a826710ca2be204ac2c7092e025408885810b2904460888193031e02f4087877702ce21041cf818d012a211c2d58455183a159c0c188450afa10bc4ce899f0a36266c0b5884304720fc4589416b8326063c3bb860b125200d40198839098e205a088c193031e02f4087877702ce21041cf818d012a211c2d5811108aa30742b38183058e125c277859d0dc616042ca8845085e17441f888430dba1b343718183031e10bc2c485d104d20fb441885471079059e0c780bd021e1c740a4c49d059a092a04ac18f017a043c38e849d059a02541258840812b04440c780bd021e1c7424d849105960b040b5816f012a0524421409589de064c0c7810f0eee20b403e839f040216c422a8c1d03060fc404a85d10c7207a204ac193031a10140b38509012a24fa0b7c491058216a20b5c0bd09220b042d4810f0a16059e0c7871d094504460c9818f017a043c3bb871d183a0634153829102d6059c147828d108e20b441a8111050a2104421839f163600cc0ce8816817b02f43a3849d059a05bc47c824b8a622dc429a41dd88be2e920b7c191017a1f7c12588fb07e208e42aa818f107e064c3d0818d114e060c16382cd04020e7c0b7816904d6077446e416f83221f7c0c987a1031a229c0b58167051e0a3458d88e111da00cc0ce88c682d305a41cf82010c960aec09f81430bce17f4581816501f505a6100816f02da05a415d85e70bfa306a125c555017a1d1c0c887df031e064c3d0818d114e159c2e6824b046e08d446388eb18260a1447c8847073e117c0c887df031e20fc0c688a70306151c2a288f7173a10dc1f68b348aab02f43a3818d031e127416685b10b5623e44238531050f13f4251424b817a18242e6824b03221f7c0c7883f03261e840c688a70ace060c15d86430bfa1b342aa88c700661a5414388f68aab02f430485cd0496064c3d08567182615541cf88f88c131d1c0c688a7031e0a440f145cd831e02f441f818d114e099c13788eb0a8a2e722aac1910fbe063c41f818d114e060c15d86430bfa1b3414388f7086e0fb405f864b02d203ea240c5fd0bce0fbc43242878a862e7421e85888497064c3d081fd0402231c60988f8817b159c0c9818d03063054125810d04c61e4405e848108f60fb41f783f1117a22d4460828706d2152455781fd040221dc43388be8a93063411a854711350da60c686d70a862472143c18d0e82063c14581e3850a211a05ec18d049604340c987910e82098c60a8567031e02f443b803303fa08dc1b48847050e22fc1cf8285118212cc0f180a10b9a178a0f1c18d031e0b1c166805f00c2078c5d14477846e07f401982bb0aaa179c31b4287832606343c88183093a0b342988503022222ec04a8891072a2cdc143891b18210da660a823703260634086879103fa00cc1318183093a0b342d5828b0aaa2abc15d813b0dca179c0508477073e167445f84ef0a6102f60c6824b021a30542b38369017a08e411a88c11136304c45f845b831a063c0868741050a211c0c98791073e098c24d82cb030615142b18c17118615f425789a10b121b4c36a86b30ba216645f442858936124416582c10293300c2b140bd849604340c680bd050e0a14448819d1139044624e82cd0a0a14c205ec24b021a0da40c9818d0f22159c0c1818f058e127424b82cd017a07d41008891117e14c443384ef0a0e141445a88bb108e16041ce845b0b2a167460b8868817b092c086818d017a226c60a81930f22060c1b48263163e17e415d85e710ca182455786810dae04445728549117a10dc57c40bd8306092c086836904c62c7c2fc8c15017a052407f4af9817e03fc59483c5005a00bc5b04ae58496098c0868567031a305c48ec5891185219e24e82cd098a14d2432c035073a190607f8637827602821b4c18d0b6216bc45f8c13118105260c6824b021a064c3c88741182a12741668035116a05242d884bd117d0526125818d021a30540c98791006a22d401580bd0e82098c24d8183031e127455782bb0d02182459488f3029222f417284bf0655052624e8497086e052402f836d05ae0f12125cc150596064c0c68183031e0b340c8880d0efa0a241b48867049615142a1883301b6216c12f823501820fb448e85551042304c4318201163e17e407f802b006a2f5c4274555806607f45f980fe8497063c0c6880d0512305424e82cd10ca08e41f88ae50a6a218c125855504c2209c16382cd03b915560c781930efa08041f882390b5e060c55786410d8a18dc2af855d0966124416085a909de063c41081930efa08040c6880d0aaa20dc0ce882f00fa07a2125c18f03261df4166849d182a219411c83f115ca14d443182010b5e063440682890ace060c423845f04962abc3728b5695cb063c43285af058e0634406828903261df43938183093a0b342578b710abe14c436288630402) (ReplayFast.packedGroup 6 0x18e09a813d027e018c12780a080c7064c0c68135027a04343c88095031e16c42d685811186137426f88b900f2018c48c413f8326063409a813d021a1e44100858103ea22443a08497094502860c68135027a04343a08263182a060c0c780a108f60fb41f888bd0a620a142a48847155e0da42a18c0e8143063409a813d021a1d0460a818f014208e411a853111360a1442385450afa303c2a9845b0b0102860c9818d026a04f4086879104c6305404a84cd0936060c0c7849d0b762abc32182bb0c6219b435986d715ce17f424088b5028211dc0a180a10c96305c21d813f086e23cc07f88bd09ba00ac1728581065612bc2cb40a1826a04f4086818d10ee22d40c9879104c60254266849d059a11d40a3851f0b02131429981690a6a162c05085030a0a2cdc45d41698326063409a813d021a1e441318c15012a13340c784df09ba2e8c45c806103aa2c9c1a88c070ca9051e03d818d026a04f4086874109221274277837d11760e3418084a28287060c09e82630c86050455786d70b761acc2e78193031a04d40868791012a1334248818f0582050c04e847500c2018c5d188f309c6138429a85810b160fbc2b280a109de169a0a0c193031a04d409e810d0f22098c04a84cd031e0e641cf88f30b0213742708535174601840a3413d826a02540c9818d0306063c16681910e8e229c3ef87a1027a050413385310b5e0fc43478269108e0a440b488f904d612bc2ae88f50abf0e94251455d830604d40c688a703261e840c887df04ce14c42d783f1028204f40c780950d1e09a4423829102d223e422f84cd072a01fc0a181f911ba137c29a843d0ba22e020a1c5bb0c96173c0a1809c8a8f10f42c6426b8b5e133434c855f11fa1b1426f8aaf03f22372133c1350c12050409e81930f4206443ef818d114e02542668183031e1a3c13488470b56099c47c820102d22abc23d83ed0dae23dc2c6854311f9099e0c6818f026a025434782690aba211a0a0c13d03261e840c887df031a229c3a38135012a13340c1818f056a08e411a853111d60a14423845f0a8a151c29a88f7087a0fb405f858d0d361b5403080630ba22374479839f09c223e209ec135012a0aac156826b0282099c09e826f11ba23ac47e84df11f2178c0c987a1073e06443ef8b1d07da0fc447b85470a61178e0c987a103221f7c3a382cb059a00ac0198035118e23c425fc4bf037d17362c683991719165e100839f15c516560c781930efa20fc09a809503f2080441384df0b01160e26e8c0c81b70e7c35a8ab0813706340c78135012a1a3c2c18555021e09a442384530b56064c3c38431183a060c0c885430a8a036c452889307da02fc11a809a8aab04d42c18c1d012a1a3c2668193031a060c0c781910eee20041348455108e16ac2aa85430a8a036c41e883108560fb411a80c101372514207840d12860f0c14686810cde24b42ff8647013603fa2aac18d031e2004148845503261ddc60e849b059606444228c0d085e161436586d30db21acc2ce84ef0ac612bc5588841098613042aa88168b0702543478135099a126c1658193031a063c0c8811502361dcc3d88269108e15cc229828b0b06204c13285870d961b4c36c86b30b3a13bc2b184af1562203c26184c10aaa1fe22c1c18d0322063c3d885430a8a036c40487ff018225122c0c18d031e218c08688be8aa706340c7813509220b042d2884709360b2c2b18c15012a064c0c885250986130402585670aa600cc01c87a88acf06340c78821021a21da2aec49b0596158c0c987a103221f7c04a8525098613044638555809600cc2a9c929124e165c4924531826a14c447d4535826a06340c78baa8a6306340c78c188a17008c17d45018b02124416084a3095616a209ac0950d1e06340c781350c0912f629284a50a25125e24e82cd0a02105e253853287df080428f432984020e7c35d428d86be0cf2134c491058216920b7c5c71711059e217856f082d02560c6818f026a02544a8853b129d02f61bb8b92814302842b7856b1189028645788a6812b02f404a811b022a0284255818f031a04420a4c6cd0b1502860a4818f017a025408d8193031a04543b980a1101e0e7c10085b10e2e06443d885670306059c409842f04ca162436a85d107da0fc440488110a8e0a143ff8847046a2da20b3c497058e16540b78580829302f40c7818d09220b0422988470b52025405e811b022a06340c78453108e1144403850902231c5c25140a1812a063405e811b022a063c38b8148812b064c0c6849d059a025439b878701420e7c1ce88a9097a227a050c18d012a02f460e818f1002028442183f102ce10c40c18111108e114c125c5d10d86078e2a9855c8223124416085a902ce02f460e80a110860fc40c6818f012a2004218818303c617443618239093a0b340888535095e157a088c18d012a059c05e8c1d0142210c1f8818f100210c40c181e3091217fc2f4823903261e1c39b849b093a307c088886503d2227c01584a9065107a62ff85e90c81078e05e818d012a1cdc22888a302de05ae28484a2822302540c6873716e102860b3818d012a1cdc05e818f02d60284088845303c5059e0c680950e6e063c24e82cd0b6216ac45488470b0614d2050c18d012a02f460e849b05960fb41f788a5113e07a42b18167183e06340b581930f0e))) (q (q (ReplayFast.packedGroup 6 0x114c0168035073a028403e85d1055a07e436a858d1746137c422402d80c606340c78135012a1a3c04e810f04d2211c22981930f0e10c403c8c1d07e216bc0c1802d0732092a016c063026a0274087818d113e063c04a868f0e6e09a44238453022610c403c8c1d04720fc42d784cd0936127416688a1005a018416b807d09ba211434c84af064a12a4299407d831a064c3c381831152307c1cf809a80c306340c78135012a1a3c031809d021e09a442381930f0e10c403c8c1d04720fc416582c7059a0b0403e88a505ca25f42078c0d12ee138c1468ba300c224d203ec0bf01fe0f14017c66f0bed00b60c688a1113e064c3c383f10b5e126c24e802b006600bc016886f16c201f407e832b0d7a0b9433788a5017e0f1204ec0950d1e04d40318c1d032606340c787771002046404e8035005e00b441c80df085a10ac203883b16c2050c41e40df80c604d40c6818f1002064c3bb8c1d012a1a3c13488470522115403c823907e216bc0c180df01fa1b0c36285d1155e0e641cf883b1082138426e826c81fb0fc40f140df831e064c3bb813500c6307404e8033102e063440081f501fa20b204ec18d031e04d404a868f04d2211c031880108aa064c3bb8079183a08e41f885af099a060c08b813d1082027415681f9104a138426f883b0b9a211204ec18f030630740c98777031a200422a813d10820a4404e839901be160c41d413d84020e7c04e4117826a02543478063080e10144ca40fd831e018c09a810f0e3a067c251409d813a12242f4809e81bf064c0c78777099a060c23e83991076138426e826d108a2abc36b858a80fb06340c98787030612bc262807c814300d41ce809b83d2122203ec0db115101e60508063026a01e4087818d022a22ac2188095099a063c24e82cd0d1e09a404d8847108a114c606826f0b1a1b2c36c807d054e307c2ce84c309de14ca03ec079026a018c08a810f031a22ac04d884504de10c404a84cd0b1a1b4c35980a103261e1c24d82cb0ac612bc261807d0a4622a2050c063026a01e4087818d022a22ac0c887d103261e1c04a818f10de00cc34782690136211c6068bcb125101f61cf839d1152130444f407980c604d42aa818d031e210c08d881080c704d424d82cb0326063c031883f0efa01e40fe82011042160403e85310986158a03ec06300f204d40c7883f03261df4100858100fa07f441081f5105e0ac40c6880d03221f0c1f880a101fa037c0a340a180c601e42ca8535031e064c3be81f9104e025409a883f04021604270885508720ab426685f70d9a04f42c5409d82ca05b42f280fc80fb063c0c9877d03fa20840c887c305960b340158035109e13140df4079831a063c031880d03221f0c0c9877d107e1c9c09a82cb059a027408b816501420aac12f88330a8a14c41f8807903ba03f203cc095031e018c04e811700f6063440681930efa01f4417807f10ae099c41f80a104be20cc2a28531026a098441384df0b02211c0a0816d00f20a2426685f50bf61b6435981690a4612cc2b340a1831a063c09a8063013a045c03d880d03261df403e882f00fe215c13388470b56059441f828903221f0c0c1813f04d614c40508b1f0bf203f41f6854310b509ae1f882390c89099e16682c10a1e07c209fc18f00c6064c3be8191027e1f0a0eec02b006600d441084bf109d05a60c7859b0ab2051e0ce88368283063c031818d026a050441f4117831e018c41f8135031a045c0a0c56504d215c442341178322063c03187c303261df408b813f8066208401a884f00561c9c16582cd097d045e04e8079031e018c41f818d101a0a240c9877d012a060c04f85e7022e14c405085450d1e20cc48f825f0575045e0c7819300c61df403c818d101a06443e182cb05822c6c06e80df046620da050c191031e018c3e182350a8a20ca04ec079031e018c41f8135031a203408b81930efa14d40508439086a23cc42d813d013a15f40a08147027e027a0a3c191031e1f0c0c9877d006a00bc016884f16c2050e172897c827f04f40c78063107e14d41328095099a04fc2f04141831a063c031880d03261df416682c100f601f441781f100c6063c0c6880d03261df403f885700fa20bc09a809d108e04f403c883f012a1334277850703ba2e442c0413f8d9a161a04ec18f031a018c40681930efa1c9c24882c1013a215c09f807d105e143c28085a6827f018c0c7809d10ae14d4050843510b6063409a843911e611d441f82650b5a01e4406828903221f0c0c9877d0e4e060c1428531047216ec15d85cf0c1a027c0b9802b006a0384427885f05fe0c6a04ec18f00c614d4050843510b6063409a843911e611d441f82650b5a01e4406828903221f0c0c9877d0e4e060c03f82850a6208e42dd85cf0ce2027c04e802b006a017c42785b906360cb4177837e814314d4050813d8aca1244160818d031e04d429a8063107e15ac2d288468143063c031883f04ca16b403c818d101a0a240c887c30e4e04d404a84cd0306162c36a86d7155e08e411a853110660a14423845f0ba20fb46124079831e018c41f818d101a0a240c887c303261df43938135012a13340c182cd090a11f41cc839f072a23cc2c0885709c2137429a826d00f2162c36b8aaf046e08e441085310986157a03cc135092206340c782c10aca15ac42385030b4d) (ReplayFast.packedGroup 6 0x173600485c3894e128a2ddc05908f9099e1858b0f04cd16e65c5835f0b1e1394275820f074912b625685af8a82126a072c18503120392136c22d034306a40d0405b80b6102c1b9826c8b57163c27245a7803e29122d2c40b158d165e29c85668b2b163c347857b178e0afc23545938a4a132a1ccc541073115f62c7857c8b1b0a942d4457d8aa215340b6857c8aa7163c2a9868e8b0f163c2a845838a7e275a2c0c347039a2b3a2bec3f907a112b625685348a9315c42a484528ae315042af42398472065a2afc5390abd152629d8549146515ae51f80b51451059651980b31451047e029802502ca047c2e14567943202cc518455f946e02dc518455d8a8214e42abc557146d109e29c8a8687df125424783a9084e0ce2163c2c707dd15662e986e48aaf02d450c455594e214dc53745538af20a642d44549816e28fa2a2c2451775150e29d8aaa8a6b002425145318936297a297c5410a3f14ec549450f8816016c1a28ac4833f08bc0cf42b18a820ac2285c5410a1314ec54c45018a5e2f0c24444e3853e08ca130c36304c1137e0e781c489bb184c5ae44d996a62e6a264c341173513160f381c8897f14ec553421b84362b6a259c42306790b8e29c8a6e83a7074c00e834d00cf04ec03382e289630a84171449d8a821272254c5391419127629c8a36893714e45324497814601ca08fc603023d12460e7830485ef194432b86530cce19d41e0805b081616f41de82f70669122610a8213008d121602d837506522fd2136c66504d912061538341177d0876128821c8187061c0c480c2860b016418242678616099a23ec0290cb6099a198cadf066111ee3358b7688ef28bc0598a1680cf17640334475802e013c0e68aba84970734125845b957618b422ac219038d114e51780b714691146224815c888b14e450c443b80862c2c02444318cc21b52217c5ff0dad0d5e00d8a1a84d709ac19f42ad86ae0ab419d442b88460cfa203ca350a7628fa202c53f15590b3618682cc87e3008c5b043ef94860e6629d8a4a870714ec547437f839e18643168af515990df6185865f0cae0be45d6806286d3009c1bd8bcf0d5a13e21a9c69d0cb10d460138b8e8577006c15d432b834e08f40d14329804e300218dc05316f90c1612881c6860314e454042ff8a722a12166cb8317b10b2e29c8a58858f1504160c53914890aae01182aa847308e426c42bb84422d42156c0ab055a032403942b18a76283a156c0ab07460112144c0a3067a0a245df42ab861a0be2153c48b092a0e1a150cb970ca10a2e1858b8300c50a26221807284d7028c135846701210a1610382ce84db0f5c01482fc84d7028c5688091054205f2134c3c1061600741708b0d04cf0f5c596426587aa0bf2082c105020e0ffc023426186ce127a12fc315035e2e9a0fac27b04f207d4162827b04f202bc038424b8052171211cc6910c2907f65a282f883f30d8c055807483ef11ac2bd41f580ee0eb403841e985260b3a0f1c30d0a1507765de8074837f09d40af41b9852a069a0cfc1b90349064e11f81068323053c167418f83b2075c167418d837a01220b6c43f088a0cf20b4c2f10669051e02b86da81b716c406d414383160ca200ac0150c2d0196028806482830a4c119413f80ae2fb209ec26516d100b60168592826b09bc34d4079894a01e2030c1f700c1046e1ac89528233009c56c41178b5a1a5a08ac39f07dd032e1fd80ca82270f3c1754111847e2ee2087c43d0d0d03f6256830481bf11bc5f340a1854a2f9204ec2471765026e14c8be0812b0e9c056407d85a62bba03cc5250991018e1858b9a80c313d4290403586a60ba41d1833a805b06340c7813500c2211c031802d0236045403c803508a2201c0888491058214242d440798aca09a201ac135005a093c0c6818f026a0184423807900c600b408a819102361ec41f881930ee616bc04a84cd09220b0403e86b901362e8c13081f9006a11f4217842d1026201426e880f0706147a01ac6d7099a06340c1818f0912162c01a88128137063c0c9818d0ee6060c04d848907320e7c40284e1101d026e0c6818f013901f603c813500c600b408a818d0322063c08d87b10472064c3b985af012a060c04d8ba300fa0276217842d1026138c402407d826a063c0c68063005a046c0c180790b5e04540c9877303221ec411c809b1746018442383f1012a133424882c100fa204c26f880f07060ca204dc26103f22aba03ec079026a018c0168115031a06440c7811b0f6208e41f881930ee616bc04a84cd030609942c58aaf0daa08040fc85d1101e2e8c1cc84e11009018603c813500c600b408a818d0322063c08d87b104720fc40c987730b5e025426681830ae6114c1458061102610bc132858b0daa1b5c2e88aaf07320e7c0fc8805101e13845d14061805a0a2c03184530ae601e409a8115031a06440c7811b0f6208e40c987730b5e0254266849b03061274030842d0856201440484dd09c6203c5d1820104c2165c55784af09621b94401859d0b360b942788557064a201c17f880a80c3025409a8063005a045408d80350516114c2b98079031a06440c787b107e216bc0c185c90db22d5a01ac18f032606343b98399073e201426e880e805b01e42d78063026a02542668193031a060c0c78c1d07e208e4347809d021e10c43c38269108e)) (q (ReplayFast.packedGroup 6 0x24dc167829b01ca1cdc0e0873281cb061411380e5047e05640b383fb1622041a0acc3bf05b20b9c4bc854112c901d60c581850f021cc4441803f00d62c44005887d10fe04a4065888511020b9c2f2402d804a2c9411f818b030a01bc034878b0dd61e3c588810707fe0fec3c482e70f1a0b644a4897907b225ea012c18b030a00940168075019a056c051808f0f020794101827d02b1056e0168075019a08fc0c2815b02ba09f424987310a1903360c280c905b6055c13e820d00d2076a03ac02d004a06240c581850eba1f2c03480a500c900b60128189031606140e5802d04f601d4380875d014603340ad407584f603442dd815b08922a22016c1cb004a06240c58185005a028c544875d02ae112411f80e70192032c04e815f0502153a016c025045a01d40ae80c901a6055c053803f057a09a40164157831606141e24075845a111c22484950192055c15e8074892b11242238493045a08fc0c58185020e039c15e83c58dd6002a15ec185007e0b9c0e182bd078a0b6439d800a878b1cf400542bd8e72002a116c1850312174c3e881c10f9a1f3c0ce85070f91089e44f81c11115070e49981cd12ad059e45281c1111d039644681c1114102160e781d1126101d6241847f05660abc0c5818502b6058405d80d101a6112422587850f1a1e2c3ca84d50c5e1b4431e867d044e0f140ca82d90efe01043c4406584fa076a016c44902ba0dac06982ea804b01942688025007a00b406880d30192040401f8185045a0b6c03a82d10e7a1cbc39c8735032a253449e894712ae016416e80e480eb13440b3802d89a2009401f803d00ca08fc0c2802d00be02a4035893700ea021415e815f0926041c07381c303820b6e398800a83871cdc0054085847e24dc24382b70306061411682cf050209ec16d81c303821cdc450889f10de22b4042889285b708fc0c282da80eb009401680a909a2056413d807485b71cc400580e70196154203ac025005a1344054807502b308fc0c1818502be0b3c249829b020e1ccc2f1407589a20094016806b007e0a040ac8074810b002c0ca863301ce24f44a382db01c901d62a883fb05d20f42016c15b02ba0b1424a80ac804b0194268823f031606143c08075004a2c940ad815d0f1e0af416282750502111c22187870f2a1e343c881c1076a15bc3c18993005a07c2012c18b030a01943c084d1047e08b408080d1004a06743c181c10f0e06d449b4025830a062c3c287810312061c3bf8195129a24f44a38059004a03945fb85f10bba180457d808480eb062c0c286eb09a2059c0c5818500ea1e2c22480650f021bac268823f037e1e1c0e08783033a17840054225832a257203ac065068201d20aac4ed076a2622032c4d1047e062c0c281cb04fa1a4c26986eb0f160194112849302aa14362f18106844b062c0c286eb02be059e064800a80cb062c0c2815b180a058405d80d101a61e4422587850f1a1e540328aeb0f0d0196241847f05660abc23c818b0ade162436586d10d0618f433e8225078a094416c892f00ca059a268c189031606143ae84d109a709f403484d3092a0582268c18b030a06243ae8487056e0acc1548479030600ac3e585d30fa207043e6819d0536081c0f887c909de1434167828104f61f6c3e78195036218844a686df0d6209542ce84d10fba14143ec450d830a06243e5823b0f9e141e0ca894d04a22552269c069163107560c4818503aa07043e640d782b62dfc06b41d589a6062c0c281890eba081c046805f00d607543e944d3831606140c4875d074e0af4162827d04ea0a0413d80ad0f961f443ed87cf00d607043e987cd09aa06740f885070f9213b42f941d5890e0adc1578189030606140ce829b03e2141c28687c9059e13bc12187d90f9e134c5db81950d7218d40ea45f5814617d22fcc29d024a119c591817c8bef010c11e85d08beb0a74591817a8be706544af40e5804a03922f4c0e904650ece14e8232842b0ecc10a45e78316061422484430f161e442f2c2d9076a25e22f1c0e70015178607381048ba309f4167820b0ba1176609185d384ea2baa2e8c20d008503962f980e483d308ec0f4443f8b1e1a3c2bd8465087e10922e7c43f08ca127a2e6c44b02c116ee068815e842b085405645b98536082416745798aa2152c1fe82450ac5143e1898b8689932bcc26544b9847609042a644b186b60ba21f7c3a307dd036e0c580da828716c40a140658032019209ac5ad026901861c98060895b028c02343c1891a10921dec27304b50da62c7857885ef0c1c26442f385aa170a144c4a7037a0692134c2d5001505a62c784ea818f031c1348570818f14e42a08269018e0f042b340c782d214e4063854105e600742878a6e82d314e4063854105e60f040b484ac83a70c2c54041698176042c02c801d0012128c52281cf03a627ac25384ab15022a1c28d8369096212e4506834105122712063c4ad018e150429c82f3003a29bc17b83c1081601640b442f38a8209a42cb416985c205a45fd82f305ea169433983bc82d319dc33581690779031e256838f0a8209a400485390946159c1e084a7150a16e400e80bb05ae2a044f5857d061604ec10f80c705c1169e2c784e684d312b42d382690012128c29c85410abb129c540426984d215722d3c5410a72169c2e685390a8212b4540830b0b75) (ReplayFast.packedGroup 6 0x3a4077818102f61c942468b21022101063b980ef0ef500fe1e980fd005a00940c38185007e302440382f112ce14ec4c0403f87a603f4016823f004a061c0c1818b053a03a40c080a102f612342338111026e2c8439686e90e4e1c8401f80a90e3e0b3c12b82f104ee260c2b4872a805b00940c48187031606143d8875b053a00b407787c100ca0604050848f08ce11c43e187bd00ea01043da806d0f760ce4197894b00ee03f44bf407787ae2612020c189004a061c0c287b1005a0a74032817b01de1f040508181091e11c403a818b0eb602a423387c302161f1c24686ff08fe0adc15982a908f2072c03b80410f6e07c407e800b09de04b43dc85730b3a1b7436f86850c4210541da87bf033a00ac3d98049036612bc58340418312061c0c287b10dfe070402087b880eb061c0c487bd0f8e062c3ad8215015a2c643e282070f6a13c428b893b039a2582032c025030e06240c287b10dfe2c8a016c187031200940c287b10dfe2c8c0c38189004a06143d8829d0466061c0c4802503161d6c0c287b101161edc01687b503821ee437f82c315d60106096800a805b061c0c4818b004a1d6c051802d05860332016c187031200940c283b30f61009601680250082048414e80ed02fa122c0b082c304650106012829d008209ec0c1823b059e0194072820d0bb201d40814065804a176414e827b030608ec16780750312062c2e88043040a034a020c075005a009423f82b705660abc0c4818b0056034402082750502040403286e70eca1d843b3875f0ee202140ca85f903621dbc30f856f0291019606b804104ea0192080c04104ea034403a81890201035e0208275058a034403a818901ae04060ce810081af01d4016843a80cb034403a810500490106012810701a201d4016829d0312060c06b82cf0082019410382050085041e0688075005a009416482c3047a10ec08380d78246035a083c043020b022c081c18902030104032c0650015034e3b1876103821d9a068c075005a009414e818304fa1744066c2c903b5032616a82d109ce13ac22483ab06d501d60128069853a08fc2f4402d804a0a740c1802d047e03a403480a3015206440bd4069804a00b403480e9047e0a740c1818b00ea05f4091814f0296002c37a82cf020a082c10286ef03821bc203ac025005a01a4074823f053a060c0c5848d08ce11c4236819302960344069815302f60b3c0058ad10dee2fac37c86fb0de6080c1da86ed044a1bba034c0e9053a03240908111091a05f2016c025053a06240c5802d01461b9c021800b01da04840be8471033a2b42016c025053a060c0168069015201ac03a82cf029e0a040bf846708e20ce42fa81890e1a1c4c38287150e1e13ac26a832f130d01d6012802d00d203bc0c4823b047a01d4090800b05a61c4438287030e1206544ac895d045e0f5c5158a2c80eb0a74117817a80cb1c140e0870680831c2c005402d804a0a740c48183031617dc0218761033a1d8c0e085d90ecd00960c4802d030a062c3ae804100d61f4c03487cb014600940a5814f0e02060c09481270fae1f440e081d50f9a1f5419c80e5065e08ec4a089690f9e08844ad4041830a06240168701004a010403287cb010a033413a828104f61f443ed87cf03821f340ce87c9032a257c094807502b10336012802d030a06243808127004a00b40c28189008201943e5818b0eba1c040c187d103821f34072823b047a1f3c3e48195025204e44ae80b5018e058c2f781c3088e2bfa020c18b030a0624016875d041a081c3e587cd03821f440128185031200b43808126805b010401680c902ad010601680d3004a05340a580c9019a060c11f803f0206040415e83ad093e01040a081388083107c089804081cb0a6c1424041875a0daa016c02d169200b40728041047e06141fd8447020e058c073827d05b501060aa80e5008200fc016802505d62c940c2815102c609f413a87311106221c440887b025222140ad83b50ade0eb41b5836d0afa264a0a8cb250892110c0a8815b02bb08340ed415b830a220c43e887f110a17944404155847e0552072c23f01ca055613d822a81cb010401f803d005a2c9401281850056056c13a8155112a226444981c11112023444b830301c9056e020802d047e058c2f78493088e041c07382bc82ab02140c2827502aa1d0c43c88ad025206544af895504a60566347896282ab09d4042818502aa1cdc4378129032a229c4af868f0ada258a0aac08508fe0adc15982af038201d42c586d10c4205540ca81b082ab0614438886d10ea0234181887301cb0bc449c81cd12b101d60c282530ade25540ca872f025221da020c02d164a08fc012818b030a1e3c020878300ea09d4140878701ca0fec083818503161bac58840e5830a062c3ca86eb021611fc157878d02521e442b780e508621622094c1290015039623f84790ade0ed420a4075853606140c5878f0306058c2f781e10b720b3c223844b0f161e443c982030f1a1e542678154808300b4592818b030a05640728789008201d2072c163088e17bc18382e701c9056613e82750f0207043c340e5830a062c3c78163088e179c3c64075847e04140738156805b009411f8b25005a01d40c5818501ca1bac5888127020a1e1c0ce81c10f050396012823f164a00b403a814f0306061401f80a900d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac099404786d21a3c06f82710532025c048820701f900fe0b4858f09ce0eac2a58229007e14942b085530882040201fc09b094205a42c784e70756161c02382130a6600fc0d385050af5011e2c7854b02d2139c1d5809b05a60b440848047019104261fe8324808f011c0248215080204b2064c09b05a20b540b4858f09ce0eac2a58587048a042459780c908820dac21281f5046a08aa064c09b001205a42c784e70756152c2c3824506d21a3c1388299045603f406a85270192052c09842298b1e152c2c38245045212342b14229813612842c784e70a96130c0d2413986d21a3c2d18138825711042318af6813b100404e80f708ce0402068c457072216b40c3409b82d2163c27383ab0a96161c122809b01a21104095810108ca15ec138822a825705a42c784e70756152c2c3856102560b141388533050e15ea095c5870b1e152c04d82450455034612283690d1e0a6413880fd0a56149c2b1848d0aa5026e0688587045205a42c784e70756152c12384410202158420084a3013615ec09584ab026314cc15f825a825704c409580d48137163c273809b09fa1652123c5870452163c273854b048a0da4347829901fa149c2d440d1891a163c273854b0b0e091406884a2836f163c0db842108ca15ec121c27115d506de246868f026e1a2c29581b7099507ee0fd839b0a4508fe011830d06e62df211dc41f15ad08d60a5807082ff13242b140fb80aa137a076c58f05d205a407684e481eb079c5aa8b6711c503ce0088b4a818303d407980b702fd00be0608235078600bc07d42338e3e04d43a541b989420a4c0dc4193872e10cc0c942318802091c2b1421b8522166a10bc217043507065ca84b115ba0e8c0e0411b8236049c1c08bb4807f00fc0d38243031908be1a08168845b0e8c1d88090844f102c242422587020cea102c307022508060f6823083fb14e44d241e9965e02bc1d684e883c303f40888b5e83ab0c341f8413784e204da0e1c463074204020e0c12705ca107419e40cb85a20c845ac80cb001506fe1a384d8836b015426241b396aa0dec5a08bae83630d345ec417d862607f45954173854a05f2030c06101060a3c0b941a389ca09fc27441238526048a04fcbe90d6e027a0cec649056a0ae407fc3e301fd06561378546830f061c21e8b8d021d064e1f582d90cf5064626085b6831f1584080407f830a0e5403f845d162d04261238401021105f6239817c81630eb40584073951209f4039414588b2038c0a2409f873e027a0c6c271052a03f204acbb517fa041c04a4183835e13745994181894a164a0b9cb1502e505ee4e28539137905c64db830b137105be530816786260c545264163849a117c128825302e215642cd4161839e26420adc1cd002e05ba0acc0a31799055e20c833c82ab09cc12d8153857e076a0a8c1cd039e27820a7c4930ac5027e100809e829b05d407841498b82071a09cc27101f9021604285ce826f02140f4412d810a0982094c085031d049e0428bfe824702145e84121810a25c208ec085169904460428256820f02141764105810a20aa081c0850c990406042849e81fb021416740ef861603bc000800505c22b0419a40ef86160be45a1865d00062c22076c20f075d039e0138b8481970a240c680e7047e032a058c06d016101de013807681d701445ee40e986ea2c12072c35909c9035e1b78b3c81a7072c0b440d18976158a067c1cb16e503360f380ab8b8e0722054c0270b89029e02886c6814b007c0cc4085810a25b429c8972812b0d64174408d894e23fa042c53b0a82263a03bc65b175d01d656581c480d3008455e8b2a80cb017456a804c8083111c0df403f834a08140d3403d836a07ac0d1402d888e09f4067815e804b00b4034802d047e00940c381850e2e00f414d800b01ce08ca01ec187004a0614016818b0ee600f43fc803f014e0294604802b0082203c57e8417034501060c381850ffa0adc15984b5036612d431086b100c216d440384ef09e6205414f846f0b5100fe0168025090e0adc0c3818b030a00ac01f80410ee6302401e82150ff2203c25a8065100e0254046820d0ffa1fec03a86210d6216d429181e703a224aa03ac2b7056606ca032c4b5031606140c38773056e0acc0328815053e01d403085b50ffa13bc10381f080eb1ae431281b280cb12d424382b7055211e427880650a421abc36c85370b3d019624382b7055211e427885210dc21672020c069005900fe016803f00820a7407484710301010601f802d004a061c0c581850ee61c5c604803d015602a43fc8041095e12d4407853309fe128a020c187004a0614016818b0ee600f40558c09008200fc0158187030a1fe438b823f090e120c23f82b7056611e40d9861d0c46188436c86830c7e1ac418c831705de0bd4032838b071a0cb4231800b101a039c06580c708262024208805904aa0b7408e4065830e06143fc82a908f213bc2da880f0a0620542ad859e808300fc016823f004a121c24182b70566061c0c581850056010401e806518121fe4405807701d60fd423481b30c4618fc18b82ef07bd00fe0168025030e00fc0328c09007e061c0c28025005a062c0208065100e202c075803d015202ac11f8b7500e901de25784b71776204203ac187030a1fe43fe81a30956129c299880f09ea12d44cc4065853a) (ReplayFast.packedGroup 6 0x914107802b094612ec29984990ac5011613c81db17161092019c0330056170a01fc57f08ca15ea01cc3a1038604141b440338b1e13942c3802504f2152c12284cd0aca158c11885450af2126424683e500c20304036805f06be10ac349807f00662bcc03884ef02a616a2019c6930352012c0198045031200e4037807b0136020c22b8391007e02043d7408390b2020c48840818312115c01f886b11d210dc05f80810339026e430891701071a54217810e80f71eb442e89151226243c1ce85ad010501be01c807a808b06a4025806f073a01143df87f10fe61fbc3f585b10107115c0c34045873a062c04187f70fea01143f64083806e01ee25a89d90a72273a019c693006601bc3f187e90fca1f9c3f0818b00f501fe10680ad01fa0a9404b405f8b0e163c2a58245004a0bac24c849300be0dac14c812880670624349809b0066024c50540338066241c3d289051202242447288b30b6210f403f4033886e02fc01987ab1216243448188e7116e16b403fc28f01c201fa019c5b100661e7c3d1878907260a3c04187a70312115c0708b16806707fc11b803311620e7c07f409b8ef22144424884d10a6212c03dc39f008b115c0224071813601ec3cb88cf11962334464843d00e101ee04e807b073a16b40ca81870da61acc08a88d708ae234204ec79b0f3203443ce409b903620643ba881d103e208c22b8391031600fa03dc8d511b2234c46d843700e3115c0a1406f8eda1d6c3b5876901a21dc2036c58f0af2161c2a58231048a158c27280710afe0cdc02fc587004a09e42c7854b048a0bac036806f0456035405a805e80e301842c7854b0b0e09142b1848d00560a640b585a880c3161c2c7854b048a009427285630af615e4038807b0b0e163c2a58245004a13942b18493091a0da42bc807100c22bc2045c9e50276285a03dc2bf077901c61b4858f0af6161c012854b048a108c08882eb03ae01b2030c35f084901161f3803f8b5a10d4022402b8b0e009413c858f0a96091416a82d1005600fc02f8061041e075c272856300db124c24c836a80c3091407e829906d2158c24983c080bf15fc2bd8465029e1092021c20f0a6500fe2c785870a96091401282790086083c07e81b9007d011e2d683970872011632386cd0b0900fe2c3802504f2010c107858f0a9609140ed805f01fa0a0c26085290a4a13842b082d3099a15942bf857b16ca119406f83dd0b1a00fc5fc8429088602ec11980450e7e1d343ab87530e9e061422e85ad0325011611983e9008a1c5c0c280c8808b04d43a487450e86098c08681448087163c272854b0ac200ac16882d5094200942c3824500e201ec02284cb0646010c094836b091611042a940438b1e152c27282d30b0e0914012856100f6128402284cb0646011c0158693095e002413c84cd057e076c02f836700da04b4021844d0272168c23184670af604dc14a809d00c202ec09a87550eb21d5c37e83e70115011601580250b1e1394349854b0ac212bc00482d30942161c12284cd098e040c1058af300be0d9c1b1806d025a011c022844d0272168c23181b708ce02742bd80bb052a08cc03081350eaa1d6437e83eb011710dc06d40618e2e1ca438c87210e4a1c6c071806080f71394250807b0996040c579812d0372168c2bd407b85a20b4c1d4832680e3163c27280710252075c096851108c604e2038c58f09ca128413c81db15e60afc10184cb0a2614541d18105077a302a015c2d105a60b542508587004a09e42c7854b048a13342b2810b00d61394038808b018203c4050809b095e1584265812901fa0c9c1b5815d03e600ac214848b089216a4277851517f20e2405d807b013e161408b86d30e521acc28e409f8eb2027c37e40f184f2026c08140c185460482050c58f0a96161c122802504f201ac272807101160b4416a809b0252053c1b5409b80120afc14c82a503b601bc099408b85a20b542c7857b06d20964220812906d501c62c7854b0b0e0914012827900d61394250849906c60ea40bf406b8b1e083c08880fd0afe15ec2d085a3083600fc24c85290ac500fe0c78532804b163c2a58587048a13342b2816909ce0eac04d82d505a60b440048047007e01ac04580df08e60a94050857f18160dac080842500be0f9420083fd0216053409280c108d601c429381e901fa00ac012825d01922e7c3a587550ea21d5c38a8607086e115c1c880bf056a1a7a064c7230e561c9438f87210b5a10d42c2845707222e32050c03f02d2026c16a808b054a11cc2c784e70a96161c122827101fa149c2c6408b8b1e15ec1b4844108ce04bc212406b807e163c035857b052e0da2035c03f0136163c273854b0b0e091406f8173014201ac088820916d501ae2c3803f0b1e152c050816909ce0eac04d82d505a2302c1b581730afe0494250806b00e2022c0d3406b848a0eca01fc58f0a9605a427383ab01360b4c02380090942161c122806b007e0504271857a80d70eac2c780f701e21004035857b06d209c409b84410a56149c0808421026101ae122829f03221a2c0db85250b51011e1f9804707ba0da2023c44108c2040201fc5870b1e152c122816909ce026c01f82d305aa0eac2c7804700d615ec064846302560e1c29381108193025c0488207031901ae1d582d505a211041b5800901be11942bb8091084a)) (q (ReplayFast.packedGroup 6 0x299c1b9805d004a163c1df8ae914a2007c04e81b313ca0d040b485ab0396076402184a702ba175c575803e808700941df8a7706e629cc02180ef091e082a047c00b011e147a04bc92112461722047cae904d2002c163807b0a1201741c78025077e14ec0878aab003e0dcc04e81b313ee0d040b485ab0396083c0ec8217011e05fc064825117de2bac0d08148811f00940ae818315422d8c5e4830b11dd01ee00582c704d201ec53b8a5f14ce29d41b98ae914a2007c1a28bc1000a19a453984a7014102160e780170696029c33186690d3a02845ef84a714e501ee00582c704d2147c574850900ba14ec08d810f029e2aac1a2847a801709a4070800b009712ac0f7832b15fa2f6c1c780250b1e01ec0bb808f012e08441d38111023a15ec0588503010a036c02585a6801716bc2a08123058e0384134805d15d20e3c01283bf02c205fc064840b04920b2c00f80d30b0214e4562802313d60d044e28a89001606e41de4161871e00941df815d0596007c29c8a8715020dcc133809d146227ac0e881751389048e2a0826905c503862a0826901c20b8c57e81a9095623fc16082ff00ba14e40e78a59159a007c30d812282b714e454381410a72064c33186690d3a2a144f58017069602845ef855c81c3150424d8541058e09a41718539150e2ba429c80e082572f04334815a81c30dcc02e810f150a0d140e8800502c227140958a80816312f429280750aea139c05884e4807b00f410080e0807f2d9401f857b034e07b42d4415d8b1e129c0ae8183034e06940f681bb022207dc34741838b1e12e40888b6480f703242c7807b0486139c29280da82eb002c250803d02ea067c10081e082ef12ac0f7817681ef29cc4de83130305034601283c9079a03dc06840d5833607344f980d5134503960e9804301c9020e53f8a8713d2270c1ea81cd0105082e201855282ef05d40bb4209877e0512103c4ab11fd081654080cb1389080e02c85c70609060e53a818314e50576253815c8307060c4de41b5804e07a2079c02701e500c60f3837b03d209440da8629156e176c01840ad868202b2018c2f900622e620e2c5bd0cbe19ac0e2415582aa00920ffc05d00ca1b3c5be415581da055417284891789049e1e383cb024e03de07b841d067d07d602a807682670dec09941f386f613e208ac109012903ce1bd831a81a303dc08a833a80cf079c068402180220084079845a803b007402c8347039a019a0f5c255036907a612880cc83c7094c06641db8a7e14ec54d400f801e26bc0088a14801f006c00741d79402007c50141d5948e00444e4401383aa007c00989b483ab290400889b682430d145e982de8143073c30c862d032e2bb40504019803204820bec02302f9074e1ac84ea80db016403641d1802608fa0e4ca590a6e296a007c00f1369063e0c782fa838b0dcc5bb86cf05f1070e2228a1681f30d040d940d996e2295a062c3bf01b102965d084ad01f206a406285ed0149034e2e2862d0192009412483bf038e034c3274155819205542d341bf829629ba0dbc1690b4e0d0428c8b3083672b0c026419d8a3213e20ccc2e314cd026e370809a832b12a4504419386e616920c8c3750225063e1db8688831b14ec4e640b5816a2ba2066c0550199055e00f8356815f055c5df406f976201bc057418b83a61a220c4c20508f9061e29c89ea81fb0d6c11280fc820f0d6c5ca833d020e0ba20c2c01f14a1059e1b9816682ff12742034173879e00920b8c4ab147905ae1b280ec82cf01c41dd8b3882270f3c0898aff060e0d04198415f839e116a041c0831655048e1a2812282bb07ac5ad408183960794040400580c61944333837316ee0014145415b80ba0dfa0a9c011035e008455f414f839e186c2e584550c5505360c082f716dd034e1a080d282970f540f14145861a1a22096c31f0259050e18580448283073c0e689e682730d9435441378956128a09ac36908de154a099c02704c904c602e81c8825f0a042e640f7870203da019c03313ea0734524403383a200ca096c31d020104ae0f28074824b0d8418e82e8824719ac32b833307722ae2090c34d022d046e25f8a74822f0a8416f411586ba0d5408040d180420342087c0df0a820e0a086c22108e901ce051807282130d6408d8afe820b0f543604083968a020a022c02700ae0112081c30d16f903d628a8b6f06de03d207fc02906162df207ecadd09622e540b683f701ef0e1408040f586820132078c5df173103ae0758a7b081e299a075c40b081a29c2071cabb0b7e2ad422a40e1833e03f2060c1cf0181037e1658a5081b715342a883f90d1503560d7801103310346027815a819310fc01240c180aa03d2017c3ed005d014602881be817f004c0ea40ad80460b32055c16702e1028602e84de813f01540d9409d803203aa04dc45f0435024602a8b548107008c5a7408180ba071203fc05d066901ee11e812280eb129c5ea407180ba2b4a015c097012201c40158b7880e308b45bd406f858a057a036c251015501ae02e807480c3284c510840b1451012e1e48bf8808b0dd45be4033839e278a015c3ad05d100962c7854b004a00ac019820f008a128c25d83a4808b163c2a58033009614942c3802504f2091410780fd0b4201ac2b1849306d21234022405f935a14ec4d4404b804a00cc2c3858f0a96) (ReplayFast.packedGroup 6 0x22404d81fa80630364529402f805e00c41ba82ab14a2041452c4031844e26f2017ca67137606fc5274019820e2792006c00d002205fc02d800d007a0064030805d005e04e42a0800a805f00440188375005e09440e78491159218b41a0866915fe16941e7800a806300440c6402f8a82274200cc01f005e0064018835b15ba12c41f783cf079601bc0ee8bb08063004400b806a805f018400ac011002e070400a4019803214f40ea400d856200f4006817f06a218b40138c010cd6014c0f48251092200bc16b803103b604c41ba8049044e080c0f28051155200ec4eb4031807a00340bf802f06a218b424880271802195c32f805300620dd411380d3055601ca018c03d0a82272c54a8209004900be1a8862d0922094401381e9180219ac029802f006204c41ba8049044e080c0f28aa913ae2ab401dc1cb01ea143c551403183b600be1a8862d0922009c0f4802f06ea019411382030682072c0b48a8d040e2a92017c02703d215045458207152d00ae16a8136801b00f4006802b0a8228e44d982d5004e2f3c32f802f02e2128a017c37b055500ae01e802700a616cc2ea83510c7618b460086570cbe0034196802b0a820944248810f061a051405f82ab0d9210cc1bc837107ce00c411083c30cf219fc341866d069e026429f803b0822047c017403180fa0794036402b807a0b54013854103d204dc4e9400d807a00ac0188085079e2b7457f834106b2054402a800d00d20bcc4ef408580a60f3c56e8aff06b215040198020806300f401580310a822844110805502a60bcc51d407b804e01542d985db179e1ab432f837b03ce03340998b3d09f6058c0444031804e014c1a8863b0062150403681e500f601f610e826d157d01ee1108207144d00c6013803080e712444e8402b80560b5409b8072805706d401540738a82274a035c53f134d00560fe801480c3150400c405d8a82005202dc541135501464ed81031521013e2a085428097143c1be89c680930dd459f4043944e26c4511837b0a1d00f603e803d0a6101060e78090807f0ddc0f38055036e072c04880bd0c520d04352819d0b5500f603e852e807304942c780e4806b14ac0f8402d8682068a015c541136500a62e2815e8047008c0b782f8803b17141bf400580fa001200cc01f0139005600b80111345002e00d8011136100260e784da800b002c025803f001229dc52f8a4300160e3c53c801514ce01741b980290176006c59d8019145e114c29a8025016e129c1df80c9005629cc0208a510a1e007400289bd02b22792014c373142e11dc0148b3b0226061200cca7714be299c1b98a75010a279402e896f12d602ec00d8b3b145e114c05b8019094e29cc07b80a3005a19a45bb83350682100c5df80730b220a9c5f78092805b146c00d81cf00ba186431686a10d56065c0cd81c717be135c27b81ab035a088c12783490686166409e864a80330dcc04289e500ba028433485c516ee008c1a089bd00e600f200ac03f0012297c521838f05e629cc00a8109004a0344528857d077e05b4185821f174e0f4412f81a907ee0fec02489bc802b00fc004800b14be29e41c782f314e629dc5218a7501ee073c28d8501002a042c02c8019142e11dc05983db07c2237c0ef81c104d629440c2836f01fd00660858a4314ea073c53980bb003600b4528830b022e00641a080af13c900b60858a4314ea073c07e8035024e077c04582eb105204bc2bc4015946a114c21584b300520f6c1b7834100d60bf2004c00b009600fc00582c70a3e0054004838f0a762a64555805d06e600e40858043023614d401284a700562a84087830b003e0744002805100f627541a089f7005a125a021c25102162a6402e81cf09222b24316862706820d143348611151e0cd415d8aff079e018201cc37300ba14ec2a4856b0052010c00d822100ca07145be89f7021e0c1c18682d9014a2752015c02502d603b41e383cb02e605541b08101007202e40bc802a802b0e3c179853b1542016c0278aa702120344012857d021e055c51483bf02da0f4410f825f002a0fdc4ea80a513ed013e02d80590a76124431385cb0c220aec0b2802900860df402789f680b714ec2a4856b147e00a421584b3021a0dbc1a089f70516013e0e08a8e807f002c01f804b895614d201fc5af0a820b1c00580c7007e0b2c1c7804f0096023429c805a811b013c02c810b05c614e4543856700360714046802302d605544e2404f818e0454087403f8016031c087800b0a820b1c01f804b00b214e402d804e80d70d4c5ef405b94de016c543404f8a72042c543856714de2a1405d801b06e6102c0c9815b039e071403586630046079434e89c5040a2b442408bde8097157c014853914de2a1c2ab805d0036071201fc0c7021e0e3c07e81df007e042c02c804b01ba14e405c89eb002e0622025c59701fa00fc0858141017614e45438a8513d604ec1798a81006a146c093852d1052114457f403f8ae214e451b855713d610ac00d804f01ad002e134800b007e023c5338a4315fa06a40f7820714a2029c0258a74813b00444e3408f873200fc57e81a903de002c134808f013a029c025811a814f007c25581cf02560d1435f8238813b09a40058508811f081c087407b804a05a41df80f8808700a400b824a807f002c1638269071e01ec0478a7714be))) (q (q (ReplayFast.packedGroup 6 0x197c32b8a730616018c17c804506820dbc19d8a66802b0044003800d001e00f4013800b002a01542de86570032004c00e853d0aaa050c541401d804a0efc29c818a8033009c02a85bd0cd6293c1ba807f009a100c2048341006e296a00ac027021e01542de801306fa0c02009c5bd0cae06f414480750a4a060403c814d05360c1c1208b61025200b2008c00d007a0044007800b000e00541778a0500aa004a00ac027149e294452b805702cd004e00981bd051201d414d8077060e00d45f14013804e01dc1858a6914e6059c53f4011801a00f40058055021e009c2de865f00220bcc0254011804e16f432f830b02321b2453b83d5150d0036006800f0016001c01e80110a8214ec0878055004e02a42de862d0cae2a64022830b154206f403a808102990046006800f007a009c177838b0026150429d80550b7a197c00880270b7a19ac29f853b0a8213341c78a99131a128c2c7837515a603a409f80450ea2113c18480468023129c5558119154100360158055002200f402780270b7a197c16a81190a8214ec00684a28023003c01e800b000e0bbc02a80190022007400a826917160a341568a62803b015401381cd01c50066110802705de2aec0e5810d002a2e2c14681f914c500564f6807b13dd004650e807b1435003e007803d00160042009c00b021d00460088a5114ea01540e780270152007431684ab012229da008c10f00aa14e454280a90c5a009c00884ab003900460208a86801f00f402a80270a8200a408d400d894e2a82005c00b032a002c01e8011001a081c04a800f004e0bbc50281fe801f016c2aa400d840e00440058007007a0bbc0078a05001e009c065800d0b7a015c0cc400d8cbe19ac0a3800c801f003c56e84b107960c1c096823b06de07d2008c207007a001c008800b0026032c01c838e802300f40058011002705fc194803d0cd6197c0a38198802300ac01e800b020e003e02a80a9001e014453b400f815218b429c8a8702820242006ca6914d60304536400b856200f40058057004e16f4335865f028d002e158800b0a82041c284400b80160254285400b807a009c2a0803300aa038a004c37b0181001e003801100be001c0068009002602d40074009801201840034009807a00241ba8007000600042a081130015002600380110032004400a818c800f001c0048a090012001c2544009804200f4004837500ae009c003810302f50086017800701bd0026003800900560662004c009005e001c006803d02f6008c1868021071d008e52780430391008601382ef004a00ec1df8b42801300bc01e800700120dd402b802702f600840818a548043016406f4009800e0664010802f000e00f4006838f05aa13bc5b8842b09660dbc1a0800901ce26fc02a80be801326dc52a8009006100861c7802f000e003401e82ef007600fc0108a6d14ae02b42594021807a00840248a6a80430bbc01d82f3096605bc0118021068219640d780e70d1a2d7452a403f85de00ec4dd89c113860bcc06089be805f00f4003802f00a60b4409b8057004e0174168838f06ea128c253803f062605f40e5822f12e900fe01f8a7e80a7081c01e802f000e014a02ec9bd02ce270a029c057004e05ec0298167084d00be0068007005e0e3c02dc043033100be017838e80a729d40248a76809729fc540813314e500be003800d005e00f201dc36f08562972017c20702f6066417981c1085600841b7814102f9008653f804914f9002602a81cf00d1001e158803d001a0024003854106ea009c0858065005e01c2003c03d001a00242b2854106ea0154013810b00ca01c41a08403006e001c013837500ca01c42168bcf0cbe015409f8045089e0fa41cb84150d06025c1558021039e2a32003c02700aa0dd4032834100e2100c01b85bf0aca081c3548007144e1a9c5124007804e0dd40328071085a015400385eb0152186411082bb01862a944e8898b007500de34781690492033a004c03d001a00dc2a0802700aa2f3c0548619071e195c0048025077e010c54581451395010e211842b005604d2004c65700122a2c54a89cb0362073c15d814513e22aec0628a1e80131a8c1798423085612cc1b7834100962a740e78009168e2dca01bc03d0a82010c01b8207080900de01380550b66176c1bd81e7019a078c03b80870432275c01b8abe80870b4402a80a90c32081c02981730946129c0b5804304420352029c61900a22a5c4e98aa505e62ccc54f40518c5a079c07d811a8077009c02b85b3156e2acc022844f06220c3c570402f885a14fc09f804513ae265c4c9844f06220e5c57040198a82160a006c00d003200440bd401982fe00340ca803d001a0064194865f005e00ec0758485033100ee103803b14da089c53b403b86a218b401381e7019a03ec12480c900a5006601e800d00320144194865f05aa0bbc179816f01e604dc52b8a7702962a1a00cc38f00a20bcc0e08207003200ec0414019803229da028c02706a218b419486570cbe26f402889b700b60bcc4df405b85de02ac0c7405180a2024410389c280b30dd4186812080a729ac1138a748093073c048809f0092189c01b8ba880a3073c04a89c08093009c1bd81e701e2024200cc067003100ee01380590b66176c194865f0b8a1aac316837b03ce03cc0f5809103e604cc28780fb09f6) (ReplayFast.packedGroup 2 0xdd408981c28013001c00580170012041c0cc4009830e2792003c00b000e007c0874007800e002c00d8003000200f42a0853b1452064454c40078016007c087800b002e001c01e80cb022a041c103853b13fa27e400489fa8017002c0ca82b100170044003800f001a00f4013800b002a294402a8bcf0026)) (q (ReplayFast.packedGroup 1 0xe64000c03d0016000400180170036001c00481d713ba27fc1778107140e044c1038a0480130ac4003c00b003e043c003800b0036000c000803d0012) (ReplayFast.packedGroup 0 0x280010006290c00082c10007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17602 : (runProg 6 (evenMask 217) (s17602,get4 s17602 0) p17602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h114 h117 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s17602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1221 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3445⟩,⟨⟨Z310,Z5215,Z310,Z310⟩,⟨(R u96 Z1561 96),(R (R Z7721 u89 89) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2466 48),Z3715⟩,⟨⟨Z593,Z5761,Z593,Z593⟩,Z1797,Z2820,Z4056⟩,⟨⟨Z775,(R Z6593 u123 123),Z775,Z775⟩,Z2007,(R (R Z3157 u117 117) u121 121),Z4769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5083,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1315,(R Z7270 u123 123),Z1315,Z1315⟩,Z2337,Z3510⟩,⟨⟨Z379,Z5259,Z379,Z379⟩,⟨(R u96 Z1606 96),(R (R Z7821 u105 105) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2513 113),Z3816⟩,⟨⟨Z645,(R Z6001 u105 105),Z645,Z645⟩,Z1860,Z2865,Z4160⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R Z6710 u123 123),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,(R u112 Z2058 112),Z3252,Z4854⟩⟩,⟨⟨⟨Z187,Z5144,Z187,Z187⟩,⟨(R u96 Z1446 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2376 112),Z3614⟩,⟨⟨Z475,Z5304,Z475,Z475⟩,(R u96 Z1646 96),Z2671,Z3861⟩,⟨⟨Z679,Z6201,Z679,Z679⟩,Z1924,(R u57 (R u49 Z2913 49) 57),Z4236⟩,⟨⟨(R u21 Z1044 21),(R Z6834 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2145,Z3322,Z4915⟩⟩,⟨⟨⟨Z261,Z5179,Z261,Z261⟩,⟨(R u32 Z1521 32),(R Z7699 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2428 112),Z3658⟩,⟨⟨Z519,Z5537,Z519,Z519⟩,(R (R Z1736 u33 33) u50 50),Z2776,Z3884⟩,⟨⟨Z721,(R Z6385 u82 82),Z721,Z721⟩,Z1962,(R u122 Z3092 122),Z4736⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z6941,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R (R Z2239 u105 105) u123 123),Z3393,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5066,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1236 96),(R (R Z7121 u89 89) u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2312,Z3456⟩,⟨⟨Z326,Z5222,Z326,Z326⟩,⟨(R u32 Z1575 32),(R (R Z7732 u89 89) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2471 48),Z3756⟩,⟨⟨Z616,Z5772,Z616,Z616⟩,Z1820,Z2830,Z4072⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6633 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2025,(R Z3181 u58 58),Z4774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5098,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u122 Z1352 122),(R (R Z7276 u105 105) u123 123),(R u122 Z1352 122),(R u122 Z1352 122)⟩,Z2348,Z3519⟩,⟨⟨Z391,Z5264,Z391,Z391⟩,⟨(R u32 Z1630 32),(R Z7826 u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨Z651,Z6026,Z651,Z651⟩,Z1869,Z2878,Z4176⟩,⟨⟨Z989,(R Z6737 u89 89),Z989,Z989⟩,(R u112 Z2067 112),(R Z3262 u123 123),Z4863⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5149,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1466,(R (R Z7547 u82 82) u105 105),Z1466,Z1466⟩,(R u112 Z2389 112),Z3618⟩,⟨⟨Z486,Z5374,Z486,Z486⟩,(R u96 Z1652 96),(R Z2676 u114 114),Z3868⟩,⟨⟨Z697,Z6253,Z697,Z697⟩,Z1932,(R u122 Z2991 122),Z4548⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6847,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u122 Z2178 122),Z3327,Z4921⟩⟩,⟨⟨⟨Z287,Z5186,Z287,Z287⟩,⟨(R u32 Z1532 32),(R Z7706 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2432 112),Z3668⟩,⟨⟨Z544,Z5582,Z544,Z544⟩,(R (R Z1761 u66 66) u114 114),(R (R Z2783 u114 114) u117 117),Z3980⟩,⟨⟨Z737,(R Z6501 u89 89),Z737,Z737⟩,Z1971,Z3108,Z4741⟩,⟨⟨(R Z1173 u19 19),(R Z6988 u89 89),(R Z1173 u19 19),(R Z1173 u19 19)⟩,(R u48 Z2247 48),Z3399,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1244 96),(R Z7195 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2316,Z3488⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5230,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1582 32),Z7765,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z3761⟩,⟨⟨Z626,Z5833,Z626,Z626⟩,Z1827,(R Z2834 u117 117),Z4100⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6648 u105 105) u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2035 48),(R u122 Z3190 122),Z4779⟩⟩,⟨⟨⟨Z154,Z5116,Z154,Z154⟩,⟨(R u83 Z1403 83),(R (R Z7351 u89 89) u123 123),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u48 Z2352 48),Z3531⟩,⟨⟨Z405,Z5269,Z405,Z405⟩,(R u32 Z1636 32),Z2645,Z3828⟩,⟨⟨Z663,(R Z6045 u82 82),Z663,Z663⟩,(R (R Z1894 u33 33) u53 53),Z2890,Z4196⟩,⟨⟨(R Z1010 u19 19),(R Z6757 u105 105),(R Z1010 u19 19),(R Z1010 u19 19)⟩,(R u112 Z2074 112),(R u48 (R u32 Z3284 32) 48),Z4904⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5153,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u21 Z1483 21),(R (R Z7690 u89 89) u105 105),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2403 48),Z3635⟩,⟨⟨Z497,Z5393,Z497,Z497⟩,(R u113 (R u65 Z1695 65) 113),Z2749,Z3876⟩,⟨⟨Z707,(R Z6342 u123 123),Z707,Z707⟩,Z1950,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4644⟩,⟨⟨(R u21 Z1105 21),(R Z6864 u105 105),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2184 u105 105),Z3337,Z4926⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5198,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R Z7711 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2436 112),Z3684⟩,⟨⟨(R Z560 u67 67),Z5712,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1770,Z2795,Z3996⟩,⟨⟨Z747,(R (R Z6508 u89 89) u105 105),Z747,Z747⟩,Z1984,(R u57 Z3118 57),Z4749⟩,⟨⟨(R Z1198 u85 85),(R Z7009 u105 105),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2261 48),Z3425,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1261 57),(R (R Z7246 u89 89) u123 123),(R u57 Z1261 57),(R u57 Z1261 57)⟩,Z2329,Z3495⟩,⟨⟨Z354,Z5241,Z354,Z354⟩,⟨(R u96 Z1602 96),(R (R Z7801 u105 105) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2481 112),Z3793⟩,⟨⟨Z633,Z5879,Z633,Z633⟩,Z1844,Z2840,Z4136⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6657,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u48 Z2045 48),Z3228,Z4791⟩⟩,⟨⟨⟨Z161,Z5138,Z161,Z161⟩,⟨(R u32 Z1432 32),(R Z7446 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2362 48),Z3542⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z5280,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1640 32),(R (R Z2651 u50 50) u51 51),Z3832⟩,⟨⟨(R Z670 u69 69),Z6065,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1919 u69 69),(R u57 (R u49 Z2907 49) 57),Z4216⟩,⟨⟨(R u83 Z1023 83),(R Z6830 u89 89),(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R u57 Z2089 57),(R u112 (R u96 Z3310 96) 112),Z4910⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5168,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1508,(R (R Z7695 u89 89) u123 123),Z1508,Z1508⟩,(R u48 Z2408 48),Z3642⟩,⟨⟨(R Z510 u66 66),Z5406,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1723,(R (R Z2757 u50 50) u53 53),Z3880⟩,⟨⟨Z717,(R Z6365 u82 82),Z717,Z717⟩,Z1956,Z3006,Z4716⟩,⟨⟨Z1141,(R Z6872 u123 123),Z1141,Z1141⟩,Z2205,Z3380,Z4933⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5206,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1556 96),(R (R (R Z7716 u89 89) u105 105) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2460 48),Z3707⟩,⟨⟨Z565,Z5743,Z565,Z565⟩,(R (R Z1788 u33 33) u51 51),(R (R Z2810 u51 51) u53 53),Z4028⟩,⟨⟨Z768,(R Z6541 u105 105),Z768,Z768⟩,Z1995,(R (R Z3152 u117 117) u121 121),Z4758⟩,⟨⟨(R u32 Z1215 32),(R Z7025 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2280 112),Z3434,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5063,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1229 96),(R Z7118 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2295,Z3446⟩,⟨⟨Z320,Z5216,Z320,Z320⟩,⟨Z1572,(R Z7722 u89 89),Z1572,Z1572⟩,(R u48 Z2467 48),Z3733⟩,⟨⟨Z606,Z5764,Z606,Z606⟩,(R Z1813 u67 67),Z2821,Z4060⟩,⟨⟨Z777,Z6597,Z777,Z777⟩,Z2015,Z3158,Z4770⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5086,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1324,(R Z7272 u105 105),Z1324,Z1324⟩,Z2341,Z3514⟩,⟨⟨Z380,Z5260,Z380,Z380⟩,⟨(R u96 Z1607 96),(R Z7822 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117) u121 121),Z3817⟩,⟨⟨Z647,(R Z6003 u105 105),Z647,Z647⟩,Z1863,Z2866,Z4164⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),(R Z6724 u105 105),(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,(R u112 Z2061 112),Z3253,Z4860⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5145,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2378 112),Z3615⟩,⟨⟨(R Z480 u9 9),Z5305,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u96 Z1648 96),Z2672,Z3863⟩,⟨⟨Z680,Z6202,Z680,Z680⟩,Z1927,(R u122 Z2984 122),Z4248⟩,⟨⟨(R u21 Z1045 21),(R Z6835 u89 89),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R Z2159 u58 58),Z3323,Z4916⟩⟩,⟨⟨⟨Z262,Z5183,Z262,Z262⟩,⟨(R u32 Z1522 32),(R Z7701 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2429 112),Z3661⟩,⟨⟨Z531,Z5543,Z531,Z531⟩,(R (R Z1737 u33 33) u50 50),Z2780,Z3885⟩,⟨⟨Z723,(R Z6397 u82 82),Z723,Z723⟩,Z1966,(R Z3103 u123 123),Z4737⟩,⟨⟨(R Z1147 u82 82),(R (R Z6952 u82 82) u105 105),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R (R Z2241 u105 105) u123 123),Z3394,Z5014⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z5067,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨(R u96 Z1238 96),(R Z7124 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2313,Z3460⟩,⟨⟨Z334,Z5225,Z334,Z334⟩,⟨(R u32 Z1576 32),(R Z7741 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2472 112),Z3758⟩,⟨⟨Z618,Z5775,Z618,Z618⟩,Z1821,Z2831,Z4080⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6635 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2026,Z3182,Z4775⟩⟩,⟨⟨⟨Z141,Z5100,Z141,Z141⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z7311 u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2349 48),Z3521⟩,⟨⟨Z392,Z5265,Z392,Z392⟩,⟨(R u32 Z1632 32),(R (R Z7828 u105 105) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 (R u83 Z2614 83) 113),Z3824⟩,⟨⟨Z654,Z6029,Z654,Z654⟩,Z1870,Z2879,Z4184⟩,⟨⟨Z1002,(R Z6741 u105 105),Z1002,Z1002⟩,(R u112 Z2070 112),(R u48 (R u32 Z3274 32) 48),Z4864⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5150,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u21 Z1474 21),(R (R (R Z7550 u82 82) u105 105) u123 123),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2390 112),Z3619⟩,⟨⟨Z489,Z5376,Z489,Z489⟩,(R u96 Z1653 96),(R Z2677 u114 114),Z3873⟩,⟨⟨Z702,Z6261,Z702,Z702⟩,Z1934,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4584⟩,⟨⟨Z1095,(R Z6856 u105 105),Z1095,Z1095⟩,(R u122 Z2179 122),Z3328,Z4922⟩⟩,⟨⟨⟨Z288,Z5188,Z288,Z288⟩,⟨(R u32 Z1533 32),(R Z7707 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2433 112),Z3670⟩,⟨⟨Z548,Z5603,Z548,Z548⟩,(R (R Z1762 u66 66) u114 114),(R (R Z2785 u114 114) u117 117),Z3984⟩,⟨⟨Z738,(R (R Z6505 u89 89) u105 105),Z738,Z738⟩,Z1972,Z3109,Z4743⟩,⟨⟨(R u83 Z1180 83),(R (R Z6990 u89 89) u123 123),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u48 Z2253 48),Z3412,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1245 96),(R Z7200 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2317,Z3489⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5236,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7780 u105 105) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z3762⟩,⟨⟨Z627,Z5839,Z627,Z627⟩,Z1828,(R Z2835 u117 117),Z4104⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6649 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2038 48),(R u122 Z3191 122),Z4780⟩⟩,⟨⟨⟨Z158,Z5122,Z158,Z158⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z7381 u105 105) u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u48 Z2359 48),Z3533⟩,⟨⟨(R u65 Z434 65),Z5270,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1637 32),Z2646,Z3829⟩,⟨⟨(R Z665 u69 69),Z6061,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1896 u33 33) u53 53),Z2891,Z4200⟩,⟨⟨(R Z1014 u19 19),(R Z6786 u105 105),(R Z1014 u19 19),(R Z1014 u19 19)⟩,(R u112 Z2076 112),(R u112 (R u96 Z3300 96) 112),Z4905⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5155,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u21 Z1484 21),(R Z7691 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2404 48),Z3637⟩,⟨⟨Z498,Z5395,Z498,Z498⟩,(R u113 (R u65 Z1701 65) 113),Z2750,Z3877⟩,⟨⟨Z714,Z6346,Z714,Z714⟩,Z1951,(R u57 Z3000 57),Z4652⟩,⟨⟨Z1114,(R Z6865 u105 105),Z1114,Z1114⟩,Z2189,Z3339,Z4928⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5200,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z7712 u89 89) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2437 112),Z3701⟩,⟨⟨(R Z562 u67 67),Z5720,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1772,Z2796,Z4000⟩,⟨⟨Z749,(R (R Z6526 u89 89) u123 123),Z749,Z749⟩,Z1989,Z3121,Z4751⟩,⟨⟨Z1201,(R Z7016 u105 105),Z1201,Z1201⟩,(R u112 Z2274 112),Z3427,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1267 57),(R Z7250 u105 105),(R u57 Z1267 57),(R u57 Z1267 57)⟩,Z2331,Z3496⟩,⟨⟨Z366,Z5242,Z366,Z366⟩,⟨(R u96 Z1603 96),(R Z7817 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2483 112),Z3794⟩,⟨⟨Z634,Z5883,Z634,Z634⟩,Z1846,Z2841,Z4144⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6670,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u48 Z2047 48),Z3234,Z4793⟩⟩,⟨⟨⟨Z163,Z5139,Z163,Z163⟩,⟨(R u96 Z1440 96),(R Z7468 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2363 48),Z3560⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,(R u32 Z1642 32),Z2659,Z3854⟩,⟨⟨Z676,Z6085,Z676,Z676⟩,(R (R Z1920 u69 69) u117 117),(R u57 (R u49 Z2908 49) 57),Z4220⟩,⟨⟨(R u83 Z1024 83),(R Z6831 u89 89),(R u83 Z1024 83),(R u83 Z1024 83)⟩,(R u57 Z2095 57),Z3317,Z4912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5173,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7696 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2409 48),Z3644⟩,⟨⟨(R Z511 u66 66),Z5413,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1725,(R (R Z2759 u50 50) u53 53),Z3881⟩,⟨⟨Z718,(R Z6369 u82 82),Z718,Z718⟩,Z1957,(R u57 Z3011 57),Z4733⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6880,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2209,Z3384,Z4935⟩⟩,⟨⟨⟨Z300,Z5211,Z300,Z300⟩,⟨(R u96 Z1557 96),(R (R Z7717 u89 89) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2461 48),Z3708⟩,⟨⟨Z588,Z5744,Z588,Z588⟩,(R (R Z1789 u33 33) u51 51),(R (R Z2813 u51 51) u53 53),Z4032⟩,⟨⟨Z771,(R Z6561 u123 123),Z771,Z771⟩,Z1996,(R (R Z3153 u117 117) u121 121),Z4762⟩,⟨⟨(R u32 Z1216 32),(R Z7029 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2281 112),Z3436,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5064,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1232 96),(R Z7119 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2302,Z3451⟩,⟨⟨Z321,Z5217,Z321,Z321⟩,⟨(R u32 Z1573 32),(R (R Z7725 u89 89) u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2468 48),Z3735⟩,⟨⟨Z612,Z5768,Z612,Z612⟩,(R Z1817 u67 67),Z2822,Z4064⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6601 u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2018,(R Z3179 u58 58),Z4771⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5091,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1330 u58 58),(R Z7273 u105 105),(R Z1330 u58 58),(R Z1330 u58 58)⟩,(R Z2343 u105 105),Z3515⟩,⟨⟨Z385,Z5261,Z385,Z385⟩,⟨(R u96 Z1608 96),(R Z7823 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2602 113),Z3820⟩,⟨⟨Z648,Z6014,Z648,Z648⟩,Z1865,Z2867,Z4168⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),(R Z6729 u123 123),(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,(R u112 Z2064 112),(R Z3260 u123 123),Z4861⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5146,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R (R Z7520 u82 82) u89 89) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2385 112),Z3616⟩,⟨⟨(R Z483 u9 9),Z5306,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1649 96),Z2673,Z3864⟩,⟨⟨Z694,Z6230,Z694,Z694⟩,Z1930,(R u122 Z2985 122),Z4508⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6837 u89 89) u123 123),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R Z2162 u58 58),Z3325,Z4917⟩⟩,⟨⟨⟨Z270,Z5184,Z270,Z270⟩,⟨(R u32 Z1523 32),(R (R Z7703 u89 89) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2430 112),Z3663⟩,⟨⟨(R Z533 u9 9),Z5544,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1749,(R (R Z2781 u114 114) u117 117),Z3886⟩,⟨⟨Z735,(R Z6493 u89 89),Z735,Z735⟩,Z1969,Z3105,Z4738⟩,⟨⟨Z1148,(R (R Z6985 u89 89) u105 105),Z1148,Z1148⟩,Z2242,Z3395,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5068,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1241 96),(R (R Z7126 u89 89) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2314,Z3465⟩,⟨⟨Z336,Z5226,Z336,Z336⟩,⟨(R u32 Z1578 32),(R Z7749 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2473 112),Z3759⟩,⟨⟨Z621,Z5784,Z621,Z621⟩,Z1822,Z2832,Z4088⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6645 u105 105) u123 123),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2028,(R Z3184 u58 58),Z4777⟩⟩,⟨⟨⟨Z146,Z5104,Z146,Z146⟩,⟨Z1360,(R (R Z7318 u82 82) u123 123),Z1360,Z1360⟩,(R u48 Z2350 48),Z3524⟩,⟨⟨Z403,Z5266,Z403,Z403⟩,⟨(R u32 Z1633 32),(R Z7829 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 (R u83 Z2617 83) 113),Z3825⟩,⟨⟨Z656,Z6034,Z656,Z656⟩,Z1871,Z2887,Z4188⟩,⟨⟨Z1004,(R Z6746 u123 123),Z1004,Z1004⟩,(R u112 Z2071 112),(R u48 (R u32 Z3280 32) 48),Z4885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5151,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1477 21),(R Z7688 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2401,Z3620⟩,⟨⟨Z491,Z5378,Z491,Z491⟩,(R u96 Z1655 96),Z2734,Z3874⟩,⟨⟨Z704,(R Z6293 u82 82),Z704,Z704⟩,Z1943,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4600⟩,⟨⟨(R u21 Z1101 21),(R Z6861 u123 123),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u122 Z2181 122),Z3333,Z4923⟩⟩,⟨⟨⟨Z289,Z5194,Z289,Z289⟩,⟨(R u32 Z1534 32),(R Z7708 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2434 112),Z3675⟩,⟨⟨Z550,Z5658,Z550,Z550⟩,(R (R Z1763 u66 66) u114 114),(R Z2786 u114 114),Z3988⟩,⟨⟨Z739,(R (R Z6506 u89 89) u105 105),Z739,Z739⟩,Z1976,(R u57 Z3111 57),Z4745⟩,⟨⟨(R u83 Z1191 83),(R Z6994 u105 105),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R u48 Z2255 48),Z3417,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1247 96),(R (R Z7204 u82 82) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2318,Z3491⟩,⟨⟨(R Z351 u67 67),Z5237,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1600 96),(R Z7798 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z3763⟩,⟨⟨Z628,Z5848,Z628,Z628⟩,Z1834,(R Z2836 u117 117),Z4116⟩,⟨⟨Z894,(R Z6650 u105 105),Z894,Z894⟩,(R u48 Z2039 48),Z3208,Z4782⟩⟩,⟨⟨⟨Z159,Z5127,Z159,Z159⟩,⟨(R u32 Z1425 32),(R (R Z7437 u89 89) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2360 48),Z3534⟩,⟨⟨(R u65 Z437 65),Z5272,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1638 32),Z2647,Z3830⟩,⟨⟨(R Z668 u69 69),Z6062,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1897 u33 33) u53 53),Z2892,Z4204⟩,⟨⟨(R u83 Z1021 83),(R (R Z6795 u82 82) u89 89),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2084,(R u112 (R u96 Z3306 96) 112),Z4906⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5160,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1486 21),(R Z7692 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2405 48),Z3639⟩,⟨⟨(R Z507 u66 66),Z5401,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),Z2754,Z3878⟩,⟨⟨Z715,(R (R Z6357 u82 82) u89 89),Z715,Z715⟩,Z1953,(R u57 Z3003 57),Z4668⟩,⟨⟨Z1121,(R (R Z6867 u105 105) u123 123),Z1121,Z1121⟩,Z2203,Z3352,Z4929⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5202,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z7713 u89 89) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2456 48),Z3703⟩,⟨⟨(R Z563 u67 67),Z5727,(R Z563 u67 67),(R Z563 u67 67)⟩,Z1774,Z2797,Z4008⟩,⟨⟨Z761,(R (R Z6528 u89 89) u123 123),Z761,Z761⟩,Z1990,Z3134,Z4752⟩,⟨⟨(R u32 Z1209 32),(R Z7017 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2275 112),Z3432,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5081,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z7253,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2335,Z3508⟩,⟨⟨Z377,Z5253,Z377,Z377⟩,⟨(R u96 Z1604 96),(R Z7818 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2485 112),Z3810⟩,⟨⟨(R Z639 u9 9),Z5887,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1857,Z2862,Z4148⟩,⟨⟨(R u83 Z967 83),Z6686,(R u83 Z967 83),(R u83 Z967 83)⟩,(R u48 Z2048 48),Z3235,Z4797⟩⟩,⟨⟨⟨Z184,Z5141,Z184,Z184⟩,⟨(R u96 Z1444 96),(R Z7470 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2364 48),Z3566⟩,⟨⟨Z471,Z5293,Z471,Z471⟩,(R u96 Z1643 96),Z2660,Z3859⟩,⟨⟨Z677,(R Z6113 u82 82),Z677,Z677⟩,(R (R Z1922 u69 69) u117 117),(R u57 (R u49 Z2910 49) 57),Z4228⟩,⟨⟨(R u83 Z1025 83),(R (R Z6832 u89 89) u105 105),(R u83 Z1025 83),(R u83 Z1025 83)⟩,(R (R Z2105 u9 9) u33 33),Z3319,Z4913⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5174,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1519,(R Z7697 u89 89),Z1519,Z1519⟩,(R u48 Z2410 48),Z3645⟩,⟨⟨Z512,Z5459,Z512,Z512⟩,Z1727,Z2774,Z3882⟩,⟨⟨Z719,(R (R Z6373 u82 82) u105 105),Z719,Z719⟩,Z1958,(R Z3075 u58 58),Z4734⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6890 u89 89),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R (R Z2236 u105 105) u123 123),Z3385,Z4936⟩⟩,⟨⟨⟨Z308,Z5212,Z308,Z308⟩,⟨(R u96 Z1559 96),(R Z7718 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2462 48),Z3710⟩,⟨⟨Z590,Z5745,Z590,Z590⟩,(R (R Z1791 u33 33) u51 51),Z2818,Z4044⟩,⟨⟨Z773,Z6566,Z773,Z773⟩,Z1997,(R Z3154 u121 121),Z4763⟩,⟨⟨(R u32 Z1218 32),(R Z7032 u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2285 112),Z3437,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5065,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),(R Z7120 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2305,Z3452⟩,⟨⟨Z323,Z5220,Z323,Z323⟩,⟨(R u32 Z1574 32),(R (R Z7728 u89 89) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2469 48),Z3739⟩,⟨⟨Z614,Z5770,Z614,Z614⟩,Z1818,Z2823,Z4068⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6609,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2024,(R Z3180 u58 58),Z4773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5097,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1333 u58 58),(R Z7274 u105 105),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R Z2344 u105 105),Z3517⟩,⟨⟨Z386,Z5263,Z386,Z386⟩,⟨(R u32 Z1629 32),(R (R Z7825 u105 105) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 (R u83 Z2605 83) 113),Z3821⟩,⟨⟨Z650,(R Z6022 u123 123),Z650,Z650⟩,Z1866,Z2870,Z4172⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z6730,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,(R u112 Z2065 112),Z3261,Z4862⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5147,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),(R Z7530 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2387 112),Z3617⟩,⟨⟨(R Z484 u9 9),Z5368,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1650 96),Z2674,Z3866⟩,⟨⟨Z695,(R Z6237 u82 82),Z695,Z695⟩,Z1931,(R u122 Z2988 122),Z4536⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6841 u105 105),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R u122 Z2176 122),Z3326,Z4920⟩⟩,⟨⟨⟨Z272,Z5185,Z272,Z272⟩,⟨(R u32 Z1531 32),(R (R Z7705 u89 89) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2431 112),Z3665⟩,⟨⟨Z541,Z5547,Z541,Z541⟩,(R Z1759 u114 114),(R (R Z2782 u114 114) u117 117),Z3976⟩,⟨⟨Z736,(R Z6497 u89 89),Z736,Z736⟩,Z1970,(R u57 Z3106 57),Z4740⟩,⟨⟨(R u21 Z1164 21),(R Z6987 u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2243 48),Z3397,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5069,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1242 96),(R (R Z7156 u105 105) u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2315,Z3467⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5228,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z7752 u105 105) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2474 112),Z3760⟩,⟨⟨Z622,Z5819,Z622,Z622⟩,Z1825,Z2833,Z4092⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6646 u105 105) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2029,(R u122 Z3189 122),Z4778⟩⟩,⟨⟨⟨Z152,Z5110,Z152,Z152⟩,⟨(R u83 Z1394 83),(R (R Z7346 u89 89) u105 105),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u48 Z2351 48),Z3525⟩,⟨⟨Z404,Z5267,Z404,Z404⟩,⟨(R u32 Z1634 32),(R (R Z7832 u105 105) u123 123),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2628,Z3826⟩,⟨⟨Z660,Z6041,Z660,Z660⟩,Z1873,Z2888,Z4192⟩,⟨⟨Z1005,(R Z6753 u89 89),Z1005,Z1005⟩,(R u112 Z2073 112),(R u48 (R u32 Z3283 32) 48),Z4899⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5152,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1480 21),(R Z7689 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2402 48),Z3632⟩,⟨⟨Z492,Z5380,Z492,Z492⟩,(R u96 Z1658 96),Z2748,Z3875⟩,⟨⟨Z705,(R Z6306 u89 89),Z705,Z705⟩,Z1948,(R u122 (R Z2995 u121 121) 122),Z4628⟩,⟨⟨(R u21 Z1102 21),(R Z6863 u105 105),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u122 Z2182 122),Z3335,Z4924⟩⟩,⟨⟨⟨Z293,Z5197,Z293,Z293⟩,⟨(R u32 Z1535 32),(R (R Z7710 u89 89) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2435 112),Z3677⟩,⟨⟨Z557,Z5664,Z557,Z557⟩,Z1765,Z2787,Z3992⟩,⟨⟨Z740,(R (R Z6507 u89 89) u105 105),Z740,Z740⟩,Z1977,Z3115,Z4746⟩,⟨⟨(R u83 Z1193 83),Z6997,(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u48 Z2260 48),Z3420,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5077,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1258 57),(R (R Z7241 u89 89) u105 105),(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2319,Z3493⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5239,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),(R Z7799 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2480 112),Z3764⟩,⟨⟨Z632,Z5858,Z632,Z632⟩,Z1843,(R Z2837 u117 117),Z4124⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6651 u105 105),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u48 Z2041 48),Z3222,Z4789⟩⟩,⟨⟨⟨Z160,Z5133,Z160,Z160⟩,⟨(R u32 Z1430 32),(R (R Z7442 u89 89) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2361 48),Z3536⟩,⟨⟨(R u65 Z443 65),Z5273,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1639 32),Z2648,Z3831⟩,⟨⟨(R Z669 u69 69),Z6064,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1899,(R u57 (R u49 Z2904 49) 57),Z4212⟩,⟨⟨(R u83 Z1022 83),(R Z6829 u89 89),(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R u57 Z2086 57),(R u112 (R u96 Z3309 96) 112),Z4907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5167,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1502,(R Z7693 u89 89),Z1502,Z1502⟩,(R u48 Z2406 48),Z3641⟩,⟨⟨(R Z509 u66 66),Z5404,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1712,(R (R Z2756 u50 50) u53 53),Z3879⟩,⟨⟨Z716,(R Z6361 u82 82),Z716,Z716⟩,Z1954,Z3005,Z4688⟩,⟨⟨Z1137,(R Z6868 u105 105),Z1137,Z1137⟩,Z2204,Z3375,Z4932⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5203,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7714 u89 89) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2458 48),Z3706⟩,⟨⟨(R Z564 u67 67),Z5733,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1783,(R (R Z2808 u51 51) u53 53),Z4024⟩,⟨⟨Z764,Z6538,Z764,Z764⟩,Z1993,Z3147,Z4757⟩,⟨⟨(R u32 Z1210 32),(R (R Z7020 u105 105) u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2279 112),Z3433,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R Z7265 u105 105),Z1307,Z1307⟩,Z2336,Z3509⟩,⟨⟨Z378,Z5258,Z378,Z378⟩,⟨(R u96 Z1605 96),(R Z7819 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2487 112),Z3813⟩,⟨⟨(R Z644 u9 9),Z5951,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1859,Z2864,Z4152⟩,⟨⟨(R u83 Z969 83),Z6698,(R u83 Z969 83),(R u83 Z969 83)⟩,(R u48 Z2050 48),Z3236,Z4816⟩⟩,⟨⟨⟨Z185,Z5143,Z185,Z185⟩,⟨(R u96 Z1445 96),(R (R Z7472 u105 105) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2375 112),Z3613⟩,⟨⟨Z472,Z5303,Z472,Z472⟩,(R u96 Z1645 96),Z2664,Z3860⟩,⟨⟨Z678,(R Z6142 u105 105),Z678,Z678⟩,(R (R Z1923 u69 69) u117 117),(R u57 (R u49 Z2911 49) 57),Z4232⟩,⟨⟨(R Z1041 u82 82),(R Z6833 u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2136,Z3321,Z4914⟩⟩,⟨⟨⟨Z247,Z5178,Z247,Z247⟩,⟨(R u32 Z1520 32),(R (R Z7698 u89 89) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2411 48),Z3651⟩,⟨⟨Z518,Z5495,Z518,Z518⟩,(R (R Z1735 u33 33) u50 50),Z2775,Z3883⟩,⟨⟨Z720,(R Z6381 u82 82),Z720,Z720⟩,Z1960,(R Z3078 u58 58),Z4735⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z6940,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R Z2237 u105 105),Z3388,Z5007⟩⟩,⟨⟨⟨Z309,Z5213,Z309,Z309⟩,⟨(R u96 Z1560 96),(R Z7719 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2464 48),Z3712⟩,⟨⟨Z591,Z5746,Z591,Z591⟩,Z1796,Z2819,Z4052⟩,⟨⟨Z774,Z6569,Z774,Z774⟩,Z1999,(R (R Z3156 u117 117) u121 121),Z4768⟩,⟨⟨(R u32 Z1219 32),(R Z7042 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2286 112),Z3439,Z5060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17602 ok17602)
