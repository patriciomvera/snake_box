import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s41591 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3195179) (lf 9002920943954426413126) (lf 1106053)) (node (lf 100616656707719) (lf 9150341752166807830558) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 141303619682337) (lf 128106595147973) (lf 128106595147973)) (node (lf 1826977) (lf 7305550241306580729868) (lf 1826977) (lf 1826977))) (node (node (lf 1207006484530167821) (lf 3309929) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 385039) (lf 8855364989270316662824) (lf 385039) (lf 385039)) (node (lf 43435743043599) (lf 1157536164438687758) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517069) (lf 882783596853772302) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252850312) (lf 7526974222785304559632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 9371873826633658515502) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1157552658589745188) (lf 14295916741) (lf 14295916741)) (node (lf 69826975031351) (lf 1044925280483049494) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 8855365006862502707272) (lf 1564833) (lf 1564833)) (node (lf 6107586587) (lf 5682236760618164142088) (lf 6107586587) (lf 6107586587)) (node (lf 1056881) (lf 9076843004048964386842) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 9076897078030818508882) (lf 13221798021)) (node (lf 31338833158153) (lf 9371765731446508404766) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 891801246032773128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 6051225687487578062860) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3211639) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 9372080988917983051816) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 91268122460182) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 201219084517422) (lf 6125057700878335901710) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 116558702772356) (lf 7379481334988652527632) (lf 116558702772356) (lf 116558702772356)) (node (lf 1531963) (lf 9371846808334429126708) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1157560355305472038) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 909835981346619414) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915343) (lf 9371864807339775852568) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 1044909887320145928) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 7748524313849688014884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728962057) (lf 3162443) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104984289417) (lf 9371873817837565493278) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478226456770) (lf 1157515273583230988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577781959) (lf 9076536751577721241612) (lf 16577781959) (lf 16577781959))) (node (node (lf 113809185431691) (lf 3309947) (lf 113809185431691) (lf 113809185431691)) (node (lf 1491124) (lf 9371864818334892130348) (lf 1491124) (lf 1491124)) (node (lf 14027432137) (lf 141303753916438) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 7453367389375915655182) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301641) (lf 9371900831738748370960) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107381) (lf 9371900852629469298742) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568621101254) (lf 1157540566243360838) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854496202495295672) (lf 7305649328194964455450) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9372026966613175435342) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 9002749773083725561864) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793297612932) (lf 3539291) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 8855220874082240544808) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 1157559254048997388) (lf 13758980293) (lf 13758980293)) (node (lf 128108474212521) (lf 8560181039900245147660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842271574514024582) (lf 1080983770423492698) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 8043618181331607306286) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 1098966830100152346) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 9003056021156922195982) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107389979) (lf 6420178589958019465240) (lf 6107389979) (lf 6107389979)) (node (lf 12819325087) (lf 9371873833230728282170) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 1157559260223012968) (lf 14564368585) (lf 14564368585)) (node (lf 8389566525) (lf 8560172040397571784730) (lf 8389566525) (lf 8389566525))) (node (node (lf 125906229502117) (lf 7527172387765978988572) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9298239996915272777818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967038159) (lf 9002902895471056437256) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 9076897053841562697766) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 9076743949046417866822) (lf 1597575)) (node (lf 127005875364007) (lf 8043555122140730982430) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 725157614459142152) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810593) (lf 9002650696090946486284) (lf 1810593) (lf 1810593))) (node (node (lf 95118293049483) (lf 3260783) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780697969049742) (lf 8043744278822639026216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 1044923633766301710) (lf 5302181903) (lf 5302181903)) (node (lf 16980222125) (lf 1044913185855029262) (lf 16980222125) (lf 16980222125))) (node (node (lf 679963) (lf 7379409277394614468624) (lf 679963) (lf 679963)) (node (lf 8120639529) (lf 9150548926545760272430) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 1157532867514368038) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086116386258998) (lf 891803990382395414) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663781805736280076) (lf 7379517368183718068248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 8855392028460266979400) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 7305550239107557474312) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 7453232293481722200100) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 7600959365160463040542) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 945844441561317384) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443580645) (lf 7453178237092054122508) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3309943) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 7895990184446622285868) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 108862456250390) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 7748371179367729233934) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087519273092) (lf 9371729694952907980816) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 483355) (lf 9371927873127721943092) (lf 483355) (lf 483355)) (node (lf 65426780905495) (lf 1157536168062566468) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 1107994367903711254) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572614550798350) (lf 9371909843336049639448) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 9371927886321861476428) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241820701) (lf 6125012661583527231496) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 8560199067492894195748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3342667) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 9150566932148176764958) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8634058124478159274122) (lf 1157532865769537548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 7748380185467472363532) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325524299813) (lf 9372026947921477763116) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 882794047985975322) (lf 14027399313) (lf 14027399313)) (node (lf 66528306159669) (lf 7453376396575170412558) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12416393353) (lf 9372062961325334003728) (lf 12416393353) (lf 12416393353)) (node (lf 12685058221) (lf 9371927874227233570870) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 1157560357452955718) (lf 8120901719) (lf 8120901719)) (node (lf 8389550171) (lf 9002749782979330211866) (lf 8389550171) (lf 8389550171))) (node (node (lf 1319057) (lf 7600833263271384809500) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 9371927890719907987540) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087631) (lf 7748380183268449107976) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 7748524314949199642662) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 12684992677) (lf 9371765736944066543656) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 141296773808142) (lf 13758980237) (lf 13758980237)) (node (lf 8855486620552901755048) (lf 8560199054298754662412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 1144052856904466556) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 9371783754641110941742) (lf 16443154597) (lf 16443154597)) (node (lf 119861130453186) (lf 1107970179386490906) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135043461982748884) (lf 747682203089190934) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 102814874558603) (lf 7600770210677578252312) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 9371909862027747311674) (lf 17114325175) (lf 17114325175)) (node (lf 14564270233) (lf 630578716099051528) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 7748524308352129875994) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682362613892) (lf 9371864809538799108124) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 9372081016405773746266) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 9002920909869565952008) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 9076689904751377694788) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1122437) (lf 3506485) (lf 8560235117180634153034) (lf 1122437)) (node (lf 1035923583082487942) (lf 7600842271570151194654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912455598217) (lf 725164211529007112) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 747674506507763724) (lf 2105553) (lf 2105553))) (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697969049742) (lf 8855419032465845207080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 1107974028549603342) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063197843628) (lf 6125012664882062114830) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 12147957893) (lf 6420223621556246741008) (lf 12147957893) (lf 12147957893)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254355) (lf 1157536166049300518) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775308983) (lf 1098969576328445974) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121506572230797) (lf 7379535382582227583000) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 9150548940839411433544) (lf 2105529) (lf 2105529)) (node (lf 122610245001371) (lf 9076437670186895654920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 9076545771971115532324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 9371846796239801221150) (lf 128104447402149) (lf 128104447402149)) (node (lf 181425459019851) (lf 1157559253780561928) (lf 181425459019851) (lf 181425459019851)) (node (lf 1876165) (lf 9076491715581447454732) (lf 1876165) (lf 1876165))) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 115459526115350) (lf 5436448785) (lf 5436448785)) (node (lf 16175145137) (lf 7231871352502177021966) (lf 16175145137) (lf 16175145137))) (node (node (lf 30238650343447) (lf 9297996761853464100880) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 8043618185729653817398) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415315) (lf 1157552660737228868) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 1107996566926999574) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 999887088878043278) (lf 9372062965723380514840) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 112713432342661) (lf 8855401038958056620110) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 7748326140072920563720) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 9002956954059747770404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111941) (lf 3293523) (lf 110512261111941) (lf 110512261111941)) (node (lf 163831125229612) (lf 9372062969021915398174) (lf 163831125229612) (lf 163831125229612)) (node (lf 42336231399437) (lf 1157536164304470028) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 7305793435686459179020) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 981891931754414110) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515701) (lf 7822230230848925761582) (lf 1515701) (lf 1515701)) (node (lf 63227757764691) (lf 891797397272313882) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 9076689875064563744782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080612379) (lf 6346382606463792283672) (lf 2080612379) (lf 2080612379)) (node (lf 16980091037) (lf 8855337977568157040698) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 1157559258209747018) (lf 5973385241) (lf 5973385241)) (node (lf 8523767867) (lf 7453232287984164061210) (lf 8523767867) (lf 8523767867))) (node (node (lf 1315079681447624741) (lf 7600842270470639566876) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 9372081013107238862932) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604055) (lf 7305793433487435923464) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 8560199068592405823526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 3162467) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 9371783751342576058408) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1157515273717448718) (lf 13758931085) (lf 13758931085)) (node (lf 1925323) (lf 9002956940865608237068) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 6346364587667236257808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 9371846805035894243374) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230546) (lf 882795697723179044) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135041811574325428) (lf 945840589646282774) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120407194820747) (lf 9371657641756916432920) (lf 120407194820747) (lf 120407194820747)) (node (lf 499761) (lf 9371927876426256826426) (lf 499761) (lf 499761)) (node (lf 6241869907) (lf 7231754255613330292744) (lf 6241869907) (lf 6241869907)) (node (lf 140754603131102) (lf 7748542322750639390746) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 1324087980348211239) (lf 8855419025868775440412) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964745) (lf 9372081032898448162936) (lf 48933166964745) (lf 48933166964745)) (node (lf 761937) (lf 9076743914961557405704) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 8560235113882099269700) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11074117765) (lf 3440961) (lf 9076843030437243453514) (lf 11074117765)) (node (lf 31338833174565) (lf 8043591150937750011934) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 747686057956655112) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892581) (lf 945832893064855564) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 90170758299670) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751471) (lf 7748326143371455447054) (lf 8523751471) (lf 8523751471))) (node (node (lf 14295474309) (lf 7379472327789397770256) (lf 14295474309) (lf 14295474309)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470535) (lf 1157540564095877158) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371592886) (lf 945863679390810134) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615939724) (lf 8043681219631762702360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9298140907827865796680) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 999920078253867162) (lf 882780298318888968) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 8560172045895129923620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 9371864810638310735902) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314784459) (lf 88520081457164) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369543845) (lf 7453223273088327909388) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215997190170869775) (lf 3195259) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686377) (lf 8043681230626878980140) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 134151224066070) (lf 14027448525) (lf 14027448525)) (node (lf 7986913395) (lf 8560036925811680657422) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 9371846788543219826704) (lf 5838725143) (lf 5838725143)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 909835987185123398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 1108013059601661974) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 7379409283991684235292) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 9298140911126400680014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 9076897052742051069988) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 19998916654) (lf 7527055300772736909352) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082885) (lf 1157540562351046668) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 9002893890470824935436) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600770206283894702214) (lf 1144024269602144328) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 9150404811357684154414) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 945844442769276954) (lf 6107619411) (lf 6107619411)) (node (lf 13724918087124272185396) (lf 9076707889463073259534) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9371864826031473524794) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 1157552661676752978) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701030458) (lf 9076545766473557393434) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 99517413531813) (lf 7527109337371195686940) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 9372026971011221946454) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967070935) (lf 9002893888271801679880) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 9002956955159259398182) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 8855337967672552390696) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139655) (lf 1157532865903755278) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980467917) (lf 9076897039547911536652) (lf 16980467917) (lf 16980467917))) (node (node (lf 97316510998665) (lf 7895891089861657165840) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577454263) (lf 8043708253324154880046) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 1157536165915082788) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 882795691481792534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 6420241640352802766872) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96718788214909369626001440) (lf 9298276008120105762874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087627) (lf 8559919828922833928200) (lf 6376087627) (lf 6376087627)) (node (lf 2105473) (lf 8560235090792355086362) (lf 2105473) (lf 2105473))) (node (node (lf 161631833538599) (lf 9372026939125384740892) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 88521021857818) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827037) (lf 639588114377064460) (lf 1827037) (lf 1827037)) (node (lf 3408169) (lf 9076843027138708570180) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 1138821) (lf 3244331) (lf 9076707920249398837318) (lf 1138821)) (node (lf 127005875314855) (lf 6862963501421172195358) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 141303753916449) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810649) (lf 7453124193896525578252) (lf 1810649) (lf 1810649))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154436111) (lf 9150512894450206359592) (lf 3154436111) (lf 3154436111)) (node (lf 6375989323) (lf 945844441963970574) (lf 6375989323) (lf 6375989323)) (node (lf 16980517037) (lf 891790796242731022) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252833928) (lf 7600761199080276983824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 9150539919346505515054) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 1157559255659610148) (lf 16443416787) (lf 16443416787)) (node (lf 13798732086666477846614) (lf 1098968476816801814) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 51129237069837) (lf 7600842268271616311320) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 9150512912042392404040) (lf 2105535) (lf 2105535)) (node (lf 6107521051) (lf 6051171642093026263048) (lf 6107521051) (lf 6107521051)) (node (lf 2105599) (lf 9076897047244492931098) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 8043618172535514284062) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1157533965012746248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925315) (lf 6125012663782550487052) (lf 1925315) (lf 1925315))) (node (node (lf 6346382602072256233604) (lf 3228023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 6862972516317008347180) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 141298384551958) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 201218144714798) (lf 7231862345302922264590) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 116560313417880) (lf 7527055287578597376016) (lf 116560313417880) (lf 116560313417880)) (node (lf 499771) (lf 9371864822732938641460) (lf 499771) (lf 499771)) (node (lf 65426781003799) (lf 891820489163980868) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 945864778902454294) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 34636696838159) (lf 9371873814539030609944) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 9372081006510169096264) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 1098953083653898248) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 9002902910864219226148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 8043735266125826129950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 747686058225090572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781927) (lf 7231871351402665394188) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3342715) (lf 87420906365063) (lf 87420906365063)) (node (lf 1523892) (lf 8855364991469339918380) (lf 1523892) (lf 1523892)) (node (lf 16174948557) (lf 738678859909857306) (lf 16174948557) (lf 16174948557)) (node (lf 942163) (lf 7748515294555805351950) (lf 942163) (lf 942163))) (node (node (lf 10330573015638421454856) (lf 9298140877041540218896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685107373) (lf 8043744286519220420662) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568553951430) (lf 1044943976006484038) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523849843) (lf 7453223280784909303834) (lf 8523849843) (lf 8523849843))) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 9076536749378697986056) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 9002893904764476096550) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379454317793767399558) (lf 3318163) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 9150368779262130241576) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 1107974028415385612) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 9002902897670079692812) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 1144034165206794330) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 8855274920576303972398) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 1157559254988521498) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 9076842997451894620174) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421711769739) (lf 6862900447727854010392) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 16711885013) (lf 1157560359734657128) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 9002893898167406329882) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 810742502202318980) (lf 9371846795140289593372) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 9372026973210245202010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587351) (lf 9076689871766028861448) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 7453376426261984362564) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 9003056051943247773766) (lf 1597579)) (node (lf 127005875298439) (lf 6715398556030482104350) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125705) (lf 1157503178686709768) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 9076437672385918910476) (lf 1777873) (lf 1777873))) (node (node (lf 112710479093899) (lf 3285391) (lf 112710479093899) (lf 112710479093899)) (node (lf 104465417232550) (lf 8855401018067335692328) (lf 104465417232550) (lf 104465417232550)) (node (lf 6375989263) (lf 1044913187533422606) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063198040268) (lf 1098956382188781582) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 10537345157) (lf 7526983229984559317008) (lf 10537345157) (lf 10537345157)) (node (lf 8120639513) (lf 9298122879135705120814) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 891803996489564198) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 909818389160312854) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958028) (lf 7527091320773662916632) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 9371900862525073948744) (lf 2105533) (lf 2105533)) (node (lf 121510733373595) (lf 7453124191697502322696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 7748380198661611896868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 7896107270340352737310) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 1157540562082611208) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638241477) (lf 7748326142271943819276) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3342711) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 141300532297750) (lf 5436465169) (lf 5436465169)) (node (lf 7584161841) (lf 8560027918612425900046) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080579607) (lf 9371756716550672252944) (lf 2080579607) (lf 2080579607)) (node (lf 12685107355) (lf 9372026952319524274228) (lf 12685107355) (lf 12685107355)) (node (lf 103367511432038939215151126) (lf 945863684692525124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 945866977925742614) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 9298140881439586730008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521434181) (lf 9372026965513663807564) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369933) (lf 7231817306008113594376) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 9002920925262728740900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 9298140884738121613342) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 891801246301208588) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 8560036924712169029644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 1387172460931514421) (lf 9372062976718496792620) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948497) (lf 1157532866709061658) (lf 16174948497) (lf 16174948497)) (node (lf 68727329415253) (lf 7748524301755060109326) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563877001) (lf 9372080975723843518480) (lf 14563877001) (lf 14563877001)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 1157540566511796298) (lf 5973401625) (lf 5973401625)) (node (lf 8389550139) (lf 9076536759274302636058) (lf 8389550139) (lf 8389550139))) (node (node (lf 1351717) (lf 9371720694350722990108) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 9150666041026793046100) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604059) (lf 8560036922513145774088) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 9002902911963730853926) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 8043618178033072422952) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 725164211931660302) (lf 14027432133) (lf 14027432133)) (node (lf 9150634525732254580904) (lf 9002920912068589207564) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907356971112272592904) (lf 5756068777307456864272) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 7600959373956556062766) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157560354500165658) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748852) (lf 882790193923571734) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 120407060603019) (lf 7822131139562495524888) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 16711884953) (lf 5682227753418909384712) (lf 16711884953) (lf 16711884953)) (node (lf 1040503) (lf 8560181047596826542106) (lf 1040503) (lf 1040503))) (node (node (lf 1026919682631049348) (lf 7896134290838605381660) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 9298276037806919712880) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587295) (lf 9076707886164538376200) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 7748542345840383574084) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 11074084997) (lf 3424567) (lf 9002956974950468698186) (lf 11074084997)) (node (lf 1035927981128999046) (lf 8043564129339985739806) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906181) (lf 1157509775756574728) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 882782497342144524) (lf 1712289) (lf 1712289))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 104465350049934) (lf 9150566937645734903848) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609439695047) (lf 1157560353694859278) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135035764260307116) (lf 7231817309306648477710) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 14295441541) (lf 7379454313390888255504) (lf 14295441541) (lf 14295441541)) (node (lf 16711622839) (lf 9371927869829187059758) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 945847186716147745) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805189939383) (lf 1107976775717404694) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861581) (lf 8043618169236979400728) (lf 12684861581) (lf 12684861581)) (node (lf 1450145) (lf 9298122893429356281928) (lf 1450145) (lf 1450145)) (node (lf 120410684874907) (lf 693629111150755848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 7600977379558972555294) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 1157560353292206088) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876133) (lf 6125057699778824273932) (lf 1876133) (lf 1876133))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 8043618180232095678508) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 141301337702422) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 7305658328797149446158) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830836387863) (lf 9371783738148436525072) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 9371783759039157452854) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631495) (lf 1157559257807093828) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 1098993765584617494) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581619609754) (lf 9372080980121890029592) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111478853765) (lf 9150548944137946316878) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 8559982879317617229832) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 9076743930354720194596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125229612) (lf 9372080983420424912926) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493458500) (lf 945832893064945676) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621361844068098120) (lf 7453367388276404027404) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113810124955783) (lf 981891932828155950) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443187381) (lf 9371756733043346669614) (lf 16443187381) (lf 16443187381)) (node (lf 5839167571) (lf 1157533966220705818) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 7748542316153569624078) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9298059835337991585850) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 1107996569813041226) (lf 8120901705) (lf 8120901705)) (node (lf 8523571259) (lf 7748380193164053757978) (lf 8523571259) (lf 8523571259))) (node (node (lf 160531650773029) (lf 7895990175650529263644) (lf 160531650773029) (lf 160531650773029)) (node (lf 113812943986823) (lf 9298140915524447191126) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376054815) (lf 7453367386077380771848) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 9002920926362240368678) (lf 3473693) (lf 3473693)))) (node (node (node (lf 909811796654784651) (lf 3195235) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 401455) (lf 7600959370658021179432) (lf 401455) (lf 401455)) (node (lf 14832738445) (lf 747686058359308302) (lf 14832738445) (lf 14832738445)) (node (lf 16980517099) (lf 9076743917160580661260) (lf 16980517099) (lf 16980517099))) (node (node (lf 79724190736521) (lf 6420151563962208682000) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577405111) (lf 8855355985369596788782) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230532) (lf 1157532867380150308) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023543) (lf 1044919782924828694) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 6346436649659320827928) (lf 120409073901723) (lf 120409073901723)) (node (lf 499745) (lf 9150666026733141884986) (lf 499745) (lf 499745)) (node (lf 6241869899) (lf 7305541231908302716936) (lf 6241869899) (lf 6241869899)) (node (lf 140754603131070) (lf 8560199061995336056858) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1324087980348211239) (lf 9150566931048665137180) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 88520082333708) (lf 57729259986953) (lf 57729259986953)) (node (lf 729169) (lf 9003056017858387312648) (lf 729169) (lf 729169)) (node (lf 3260711) (lf 9002956971651933814852) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221601413) (lf 3473729) (lf 9076897073632771997770) (lf 13221601413)) (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1157516372826439688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 1044912086343401484) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3506545) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 9372026945722454507560) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728646) (lf 141298250317846) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7583948847) (lf 8559982882616152113166) (lf 7583948847) (lf 7583948847))) (node (node (lf 14295670941) (lf 7600833256674315042832) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 9372062977818008420398) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 1044926383820439590) (lf 65427317907539) (lf 65427317907539)) (node (lf 1117028512710705334) (lf 1044942872669356054) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9371927884122838220872) (lf 1614019) (lf 1614019)) (node (lf 999920078253801626) (lf 891787497707847688) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188972293469110281) (lf 3424585) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104447402121) (lf 7896134291938117009438) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410282221707) (lf 725164211797442572) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577798375) (lf 7748371178268217606156) (lf 16577798375) (lf 16577798375))) (node (node (lf 1216014783430656015) (lf 3219847) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 141303619682326) (lf 14027448521) (lf 14027448521)) (node (lf 958579) (lf 9002758783581515202574) (lf 958579) (lf 958579))) (node (node (lf 5838921751) (lf 7600977371862391160848) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 999917878962176198) (lf 1157536168196784198) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812360920) (lf 1108019656671526934) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 9371927887421373104206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 7231862342004387381256) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 7305793449980110340134) (lf 3408145) (lf 3408145)))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 7600842277067709333544) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 1044923633632083980) (lf 14027432139) (lf 14027432139)) (node (lf 132506789404873) (lf 9076680866765797359628) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842263877932630150) (lf 1144026468625399884) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482917) (lf 9371765740242601426990) (lf 1482917) (lf 1482917)) (node (lf 7718232147) (lf 1157540563290570778) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101522781667380) (lf 8560235084195285319694) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3959676955) (lf 8043483061248158040088) (lf 3959676955) (lf 3959676955)) (node (lf 8523341855) (lf 8043708259921224646714) (lf 8523341855) (lf 8523341855)) (node (lf 14564384969) (lf 1157559258746617938) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936029745210) (lf 7305793443383040573466) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 95119098552453) (lf 8043618171436002656284) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393151111) (lf 9372062999808240975958) (lf 118211393151111) (lf 118211393151111)) (node (lf 14967070927) (lf 9076680864566774104072) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 9076743931454231822374) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3342691) (lf 42334217707533) (lf 42334217707533)) (node (lf 385063) (lf 9298059825442386935848) (lf 385063) (lf 385063)) (node (lf 5436465167) (lf 891801246435426318) (lf 5436465167) (lf 5436465167)) (node (lf 16980467885) (lf 693632409685639182) (lf 16980467885) (lf 16980467885))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388711) (lf 8855364992568851546158) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 945846092506480676) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 891802890870751254) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 7379472332187444281368) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 9372062984415078187066) (lf 1564861) (lf 1564861)) (node (lf 52232909840411) (lf 9002641686692668473352) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056895) (lf 9002956948562189631514) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 9372062967922403770396) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 141300532297761) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827033) (lf 5682236762817187397644) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 9076897070334237114436) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1597573) (lf 3260715) (lf 8560235114981610897478) (lf 1597573)) (node (lf 127004935774343) (lf 7527046288075924013086) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 725156514947497992) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810641) (lf 7748272099076415275020) (lf 1810641) (lf 1810641))) (node (node (lf 95117487743115) (lf 3211631) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524477583) (lf 9371873823335123632168) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302214671) (lf 1157540562485264398) (lf 5302214671) (lf 5302214671)) (node (lf 16174915757) (lf 909805195020648462) (lf 16174915757) (lf 16174915757))) (node (node (lf 221207) (lf 9371648630159615164432) (lf 221207) (lf 221207)) (node (lf 3825639449) (lf 9298113871936450363438) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1157560355171254308) (lf 14564368581) (lf 14564368581)) (node (lf 13798732086666477846582) (lf 1107975676205760534) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10478020867438799962124) (lf 7895990173451506008088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548473) (lf 9298086864632337252424) (lf 1548473) (lf 1548473)) (node (lf 104575551798932480008470554) (lf 6124958618387998687240) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105597) (lf 7231871364596804927524) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 8855274911780210950174) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443753096) (lf 909815644542287880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128658297356482) (lf 7231817308207136849932) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 7527055302971760164908) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 107762944606230) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 201219084238894) (lf 7305649321597894688782) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 116560313385092) (lf 7895990169053459496976) (lf 116560313385092) (lf 116560313385092)) (node (lf 4228341787) (lf 9371873829932193398836) (lf 4228341787) (lf 4228341787)) (node (lf 52232641372183) (lf 1157533969039278148) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440393785) (lf 1044943972181000214) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52228882882575) (lf 9371900836136794882072) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 9371873843126332932172) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 1107960283042856968) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9076689887159191650340) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 8043744273325080887326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 1157516373094875148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 7305658327697637818380) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 1523894) (lf 9371873825534146887724) (lf 1523894) (lf 1523894)) (node (lf 14027432081) (lf 747686059164614682) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9002893891570336563214) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774806) (lf 9371927853336512643088) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 1157552660871446598) (lf 5973401685) (lf 5973401685)) (node (lf 8523849819) (lf 7748371185964799000602) (lf 8523849819) (lf 8523849819))) (node (node (lf 1319069) (lf 6420241642551826022428) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 9372081009808703979598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 9076680881059448520742) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 9297942731852075089960) (lf 11879686285) (lf 11879686285)) (node (lf 14832738507) (lf 1157560353560641548) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052579048063176) (lf 9076689873965052117004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9346855575561) (lf 1144046259834699888) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 9150422825756193669166) (lf 12685058213) (lf 12685058213)) (node (lf 117661972979906) (lf 1107970178647597082) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104664461525) (lf 9076897040647423164430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 102815008792731) (lf 7379409281792660979736) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 8855401027962940342330) (lf 12819292335) (lf 12819292335)) (node (lf 14564368537) (lf 1157560360539963508) (lf 14564368537) (lf 14564368537)) (node (lf 16980549853) (lf 9076680874462378754074) (lf 16980549853) (lf 16980549853))) (node (node (lf 1026919682631073957) (lf 7600977378459460927516) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 9298276025712291807322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967038111) (lf 7748542312855034740744) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 7748524331441874059332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 106661890015364) (lf 3391797) (lf 9076843028238220197958) (lf 106661890015364)) (node (lf 819750800968704134) (lf 6862972508620426952734) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595147913) (lf 88519813021704) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 693631310174011404) (lf 2105561) (lf 2105561))) (node (node (lf 112711552835723) (lf 3309935) (lf 112711552835723) (lf 112711552835723)) (node (lf 96768768655502) (lf 9150548923247225389096) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300615) (lf 1157552657113350158) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063198040236) (lf 1107963581577740302) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 12147990681) (lf 7895918111459421437968) (lf 12147990681) (lf 12147990681)) (node (lf 12416639157) (lf 9371909855430677545006) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 1157533967026012198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 945847186716147734) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537361549) (lf 7600878297068635340824) (lf 10537361549) (lf 10537361549)) (node (lf 1515697) (lf 8043744296414825070664) (lf 1515697) (lf 1515697)) (node (lf 122610245066955) (lf 7748272096877392019464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 8043681222930297585694) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 1044923633363648520) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638241445) (lf 8559982881516640485388) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582788) (lf 3408249) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 9371729710346070769708) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 111061479538710) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 9002749776382260445198) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3691192343) (lf 9371765723749927010320) (lf 3691192343) (lf 3691192343)) (node (lf 12819325083) (lf 9372062981116543303732) (lf 12819325083) (lf 12819325083)) (node (lf 103367511432038939215052822) (lf 1157540566109143108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 1044946171204288534) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 9371927857734559154200) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521466949) (lf 9372062994310682837068) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241755165) (lf 7305604282303086018568) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 9076707901557701165092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 9371927861033094037534) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 1157533965281181708) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 9002758782482003574796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 9372080991117006307372) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 891797393312587802) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 8560181040999756775438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320454280) (lf 5829873772398985314328) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 1044946175029739594) (lf 5973385289) (lf 5973385289)) (node (lf 8389353531) (lf 7231871359099246788634) (lf 8389353531) (lf 8389353531))) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 9372026969911710318676) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087583) (lf 9002758780282980319240) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 9076689888258703278118) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 12684992653) (lf 8855274917277769089064) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 1157509776159227918) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579047833768) (lf 9076707888363561631756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82209907429036952849072140) (lf 5829855753602429288464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 8855337970971087274030) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 747687708901818404) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 891797393312530454) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 1040479) (lf 9002902905366661087258) (lf 1040479) (lf 1040479))) (node (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9372063014101892137072) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 8560235080896750436360) (lf 778333) (lf 778333)) (node (lf 3162407) (lf 9002920942854914785348) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 13221568645) (lf 3350935) (lf 9076743951245441122378) (lf 13221568645)) (node (lf 1035927981531652230) (lf 8855220868584682405918) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 738678858701897736) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 891789696731103244) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 9298140890235679752232) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 88521021014038) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039062795190444) (lf 7305604285601620901902) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 14295670937) (lf 6420241635954756255760) (lf 14295670937) (lf 14295670937)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 945847192018108454) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371723990) (lf 891820483057057814) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832345229) (lf 8855274908481676066840) (lf 14832345229) (lf 14832345229)) (node (lf 2105521) (lf 9371909869724328706120) (lf 2105521) (lf 2105521)) (node (lf 999920078253867210) (lf 738665108095549448) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 7453367401470543560740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289447) (lf 7896125284738862252062) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509478091) (lf 725157614727577612) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443547845) (lf 7231862344203410636812) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3506553) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 7527172396562072010796) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 127554154201110) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 7453232281387094294542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 7527172381168909221904) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 7896107283534492270646) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068499) (lf 1157560357318737988) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775456441) (lf 1108000964973576214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104910) (lf 6346391615862070296604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 9371909873022863589454) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353243) (lf 9002704737087451774984) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 9003056033251550101540) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 19998818348) (lf 6862972514117985091624) (lf 19998818348) (lf 19998818348)) (node (lf 12249052440094493458444) (lf 945844441829752844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 7748515293456293724172) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198697607) (lf 1144021519950659638) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685058213) (lf 7600878309163263246382) (lf 12685058213) (lf 12685058213)) (node (lf 6107603027) (lf 909815645750247450) (lf 6107603027) (lf 6107603027)) (node (lf 13724936103172250681428) (lf 8560199055398266290190) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 50029859676187) (lf 7526974227183351070744) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9371846811632964010042) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 1157560357721391178) (lf 5973286937) (lf 5973286937)) (node (lf 7718264891) (lf 8560036932408750424090) (lf 7718264891) (lf 7718264891))) (node (node (lf 160532187643941) (lf 8043564128240474112028) (lf 160532187643941) (lf 160532187643941)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 7748515291257270468616) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 9076707902657212792870) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 7896107275837910876200) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1157516373229092878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161549) (lf 9003056020057410568204) (lf 16175161549) (lf 16175161549))) (node (node (lf 97316511015053) (lf 7379382255796850196496) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669479) (lf 9371864819434403758126) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 1157533966891794468) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440377431) (lf 1107970178647539734) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 120409073868939) (lf 6420223625954293252120) (lf 120409073868939) (lf 120409073868939)) (node (lf 466993) (lf 9298239979323086733370) (lf 466993) (lf 466993)) (node (lf 6376087635) (lf 7453115184498247565320) (lf 6376087635) (lf 6376087635)) (node (lf 140754602934462) (lf 9002920919765170602010) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 161631296618535) (lf 9298140883638609985564) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 141296773898254) (lf 57729259970569) (lf 57729259970569)) (node (lf 663585) (lf 9076842994153359736840) (lf 663585) (lf 663585)) (node (lf 3309863) (lf 9076743947946906239044) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1351813) (lf 3506497) (lf 9003056058540317540434) (lf 1351813)) (node (lf 57727112241189) (lf 7527091324072197799966) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 882794046778015752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 1098955282677153804) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3178869) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 9298275998224501112872) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 91262015512598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523472943) (lf 9002704740385986658318) (lf 8523472943) (lf 8523472943))) (node (node (lf 14295670917) (lf 8043555114444149587984) (lf 14295670917) (lf 14295670917)) (node (lf 16711622825) (lf 9372080992216517935150) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 1157552658723962918) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050110474928310) (lf 1098986069003108374) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 17044242358287) (lf 9371846792941266337816) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 9298239987019668127816) (lf 1630403) (lf 1630403)) (node (lf 990912328639266970) (lf 909801896485765128) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 9076680879959936892964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989885655154697) (lf 3457353) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318121808009) (lf 8043708244528061857822) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439435) (lf 1157509776025010188) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014783430770703) (lf 3244411) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12550856885) (lf 9371846803936382615596) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 135247849332758) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 9076545759876487626766) (lf 7852679251) (lf 7852679251))) (node (node (lf 47832447049751) (lf 9371864802941729341456) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9150512902146787754038) (lf 8389107757) (lf 8389107757)) (node (lf 1108007568621101266) (lf 945864784204152902) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812229816) (lf 6125057707475405668378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 7600770212876601507868) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 9150666037728258162766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 7453223270889304653832) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 7453367402570055188518) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 7895990182247599030312) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 1157552656979132428) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 7453376395475658784780) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842271574581174410) (lf 981897981551394894) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154597) (lf 7379535394676855488558) (lf 16443154597) (lf 16443154597)) (node (lf 7718264915) (lf 1044923634571608090) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028053) (lf 9002956941965119864846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107160603) (lf 6198817661073102192664) (lf 6107160603) (lf 6107160603)) (node (lf 12819325111) (lf 8855364999165921312826) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 1108000967859552338) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7453367395972985421850) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 9297996768450533867548) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044231) (lf 9372081014206750490710) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 9003056034351061729318) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243471) (lf 9371846801737359360040) (lf 4228243471) (lf 4228243471)) (node (lf 52232104534087) (lf 1157533965415399438) (lf 52232104534087) (lf 52232104534087)) (node (lf 15772262573) (lf 738668406630432782) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674566190327676371080) (lf 6420169578360718196752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 9150512897748741242926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804051) (lf 1157540563961659428) (lf 14832804051) (lf 14832804051)) (node (lf 69826975260727) (lf 909817289648668694) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 981886983818403978) (lf 7527046284777389129752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564857) (lf 8855355999663247949896) (lf 1564857) (lf 1564857)) (node (lf 6107586635) (lf 9076428662987640897544) (lf 6107586635) (lf 6107586635)) (node (lf 1056893) (lf 9076743924857162055706) (lf 1056893) (lf 1056893))) (node (node (lf 96218610196615) (lf 9372080982320913285148) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614661) (lf 141300800765985) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 6051171644292049518604) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 7748542346939895201862) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1138823) (lf 3309867) (lf 9002956972751445442630) (lf 1138823)) (node (lf 100617059360903) (lf 7600833264370896437278) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 1157502079175065608) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 8559928838321111941132) (lf 2105565) (lf 2105565))) (node (node (lf 112709673787531) (lf 3244399) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 8855392010868080934952) (lf 105015105872015) (lf 105015105872015)) (node (lf 6375989319) (lf 1044913185855119374) (lf 6375989319) (lf 6375989319)) (node (lf 15369609389) (lf 945833992576483342) (lf 15369609389) (lf 15369609389))) (node (node (lf 679959) (lf 6346391609265000529936) (lf 679959) (lf 679959)) (node (lf 8120639541) (lf 8855401021365870575662) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 882796797234806822) (lf 16443449557) (lf 16443449557)) (node (lf 13798705064518622036022) (lf 882796790993436694) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020239958042) (lf 9371729699350954491928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548465) (lf 9371873840927309676616) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 7231763262812585050120) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 7305658340891777351716) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 9371783745845017919518) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 1157536164036034568) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 7305604284502109274124) (lf 1908965) (lf 1908965))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 7600842279266732589100) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 141300398063638) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 7453223274187839537166) (lf 1974385) (lf 1974385))) (node (node (lf 116560313417860) (lf 8855220860888101011472) (lf 116560313417860) (lf 116560313417860)) (node (lf 516155) (lf 9371909858729212428340) (lf 516155) (lf 516155)) (node (lf 65427317907479) (lf 909834887673495620) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528306077785) (lf 1098987168514752534) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572614550798358) (lf 8043744270026546003992) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 9371900864724097204300) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 6051225685288554807304) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 7748542328248197529636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 8855419026968287068190) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058123378647646346) (lf 882794047046451212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1108013067185733798) (lf 7453232280287582666764) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 8855419034664868462636) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1157516374034399258) (lf 16174948553) (lf 16174948553)) (node (lf 66528306159701) (lf 9076680867865308987406) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028833030774792) (lf 9372026932528314974224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 9298140897932261146678) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 1157559257941311558) (lf 5973401673) (lf 5973401673)) (node (lf 8523849787) (lf 8560027925209495666714) (lf 8523849787) (lf 8523849787))) (node (node (lf 1319065) (lf 7379472334386467536924) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 9371909876321398472788) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 7453232278088559411208) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7453376409769309945894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9371729708147047514152) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 88520215674894) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063144) (lf 7748542315054057996300) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898509) (lf 1144050657881211000) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220149) (lf 9297996778346138517550) (lf 16443220149) (lf 16443220149)) (node (lf 119860996235458) (lf 1107974029354909722) (lf 119860996235458) (lf 119860996235458)) (node (lf 139104664330421) (lf 738675003700232214) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194837147) (lf 7526983234382605828120) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 9298122885732774887482) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 5239505895649074839560) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609204125884) (lf 7453376403172240179226) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026915284316102788) (lf 8043699236229295472668) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 9372063002007264231514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114587343) (lf 8560199052099731406856) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 9002902928456405270596) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9463472261) (lf 3424565) (lf 9076897071433748742214) (lf 9463472261)) (node (lf 1035927981531660455) (lf 7379481342685233922078) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035269) (lf 141296371154952) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 738667307118805004) (lf 1777825) (lf 1777825))) (node (node (lf 86321394720901) (lf 3342703) (lf 86321394720901) (lf 86321394720901)) (node (lf 104465417232526) (lf 9371909852132142661672) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300559) (lf 1157559254183215118) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080992568731861164) (lf 6051225688587089690638) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14295474329) (lf 8043492064049366286352) (lf 14295474329) (lf 14295474329)) (node (lf 12416639145) (lf 8855419035764380090414) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 909818394999078950) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 1044926379994693654) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14832345243) (lf 9371765728147973521432) (lf 14832345243) (lf 14832345243)) (node (lf 1515681) (lf 8855401035659521736776) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 8559928836122088685576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 9002758795676143108132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 891803995215036551) (lf 3211591) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 92919941079177) (lf 9150485867354883948574) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 1157552656710696968) (lf 181425459003467) (lf 181425459003467)) (node (lf 2007269) (lf 9002704739286475030540) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 7379508371979579588652) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 141300800765974) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 9076536752677232869390) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838675991) (lf 8043618164838932889616) (lf 5838675991) (lf 5838675991)) (node (lf 104466222637210) (lf 9372080995515052818484) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748167) (lf 1044942876494856260) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1098989367538040854) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 855771900802187406) (lf 9372026936926361485336) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 7453178234893030866952) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 8560235096289913225252) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499205) (lf 3277139) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959808045) (lf 9372026940224896368670) (lf 3959808045) (lf 3959808045)) (node (lf 51132458688581) (lf 909815644810723340) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 9076545758776975998988) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622757) (lf 7600869301964008489006) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 891801247240732698) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 9002902898769591320590) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 6198808653873847435288) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 1157552661139882058) (lf 8120901717) (lf 8120901717)) (node (lf 8523767899) (lf 7305658335394219212826) (lf 8523767899) (lf 8523767899))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 9372062998708729348180) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 9076545756577952743432) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 7748542329347709157414) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 9297996775047603634216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 738678859104550926) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 8560235083095773691916) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849072136) (lf 6198790635077291409424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437512784544570728486) (lf 9150485876150976970798) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544200349672429731908) (lf 1157516374705487908) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1117027413064843444) (lf 909811792090447894) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 102815008776331) (lf 8855148807692109463576) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278219) (lf 6124949611188743929864) (lf 51133398278219) (lf 51133398278219)) (node (lf 1040447) (lf 9076689881661633511450) (lf 1040447) (lf 1040447))) (node (node (lf 30239724216359) (lf 9371909845535072895004) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9372081028500401651824) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 9002956938666584981512) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 9076707919149887209540) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1155205) (lf 3408193) (lf 9003056054142271029322) (lf 1155205)) (node (lf 1384489) (lf 9371729702649489375262) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1157515273314795528) (lf 128106595131529) (lf 128106595131529)) (node (lf 2900082) (lf 909804095509020684) (lf 2900082) (lf 2900082))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 9150666016837537234984) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 141297579147286) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523751503) (lf 7453178238191565750286) (lf 8523751503) (lf 8523751503))) (node (node (lf 12147990661) (lf 6715389541134645952528) (lf 12147990661) (lf 12147990661)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 945847189870624806) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050661371723958) (lf 909834881834975254) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14832607389) (lf 7896107267041817853976) (lf 14832607389) (lf 14832607389)) (node (lf 2105505) (lf 8855419050058031251528) (lf 2105505) (lf 2105505)) (node (lf 8191345281055680184474) (lf 747672307484508168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 7748515306650433257508) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335497) (lf 8043699237328807100446) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813212455051) (lf 1157503178955145228) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547813) (lf 7305649320498383061004) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 7896107278036934131756) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 141302814277654) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 7748380186566983991310) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3691241495) (lf 7600959357463881646096) (lf 3691241495) (lf 3691241495)) (node (lf 4094074909) (lf 9371846809433940754486) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 909835981346619425) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 1099005860212703254) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999903581619609742) (lf 6862900449926877265948) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670172896167502018) (lf 8855419053356566134862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853149) (lf 9076491713382424199176) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 9076843009546522525732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 19998916652) (lf 7379481348182792060968) (lf 19998916652) (lf 19998916652)) (node (lf 12249052440094493409292) (lf 945832896219463692) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 8560172032700990390284) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 6420178585566483398790) (lf 981891933633462330) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548469) (lf 7896026214343152943150) (lf 1548469) (lf 1548469)) (node (lf 7718215763) (lf 1157536165243994138) (lf 7718215763) (lf 7718215763)) (node (lf 13724936103172250681396) (lf 9002920913168100835342) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107144219) (lf 7600761203478323494936) (lf 6107144219) (lf 6107144219)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 1044950573076250706) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701030490) (lf 9002758790178584969242) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 160532187676709) (lf 9371765730346996776988) (lf 160532187676709) (lf 160532187676709)) (node (lf 118210990497927) (lf 9150666042126304673878) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 8560172030501967134728) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 8560235097389424853030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3260771) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 8043681228427855724584) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 882794047180668942) (lf 1695823) (lf 1695823)) (node (lf 16175161517) (lf 9076842996352382992396) (lf 16175161517) (lf 16175161517))) (node (node (lf 97316511015049) (lf 7526956208386795044880) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 7896134300734210031662) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 909817295487451172) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 747687700647411734) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 7379454317788934766616) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 401441) (lf 9372026955618059157562) (lf 401441) (lf 401441)) (node (lf 52232909905947) (lf 7748263089678137262088) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708849987774) (lf 9076707896060143026202) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 161631833489447) (lf 9371927859933582409756) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877828) (lf 10805583894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106390194915959185433296928) (lf 9076897037348888281096) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 9003056050843736145988) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1613957) (lf 3522881) (lf 9076843034835289964626) (lf 1613957)) (node (lf 57727112241161) (lf 8043600158137004769310) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1157532865501102088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925351) (lf 1107962482066112524) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3162487) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 9372062974519473537064) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 91270269943830) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 201219084517454) (lf 9076491716680959082510) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 98966516727940) (lf 9371720687753653223440) (lf 98966516727940) (lf 98966516727940)) (node (lf 16711622809) (lf 9371765743541136310324) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 1157559255793827878) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1107993268392067094) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 7896125281440327368728) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 9372026963314640552008) (lf 1663171) (lf 1663171)) (node (lf 999919527894007962) (lf 945830694041600008) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 7453376408669798318116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728896521) (lf 3490121) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447385737) (lf 8855364983772758523934) (lf 128104447385737) (lf 128104447385737)) (node (lf 129207314768011) (lf 738678858970333196) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 3277179) (lf 96216999387275) (lf 96216999387275)) (node (lf 12483739828) (lf 7600977387255553949740) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 135248588226582) (lf 14027448465) (lf 14027448465)) (node (lf 974963) (lf 7305793436785970806798) (lf 974963) (lf 974963))) (node (node (lf 1253401) (lf 9371873810140984098832) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 1108004270019068102) (lf 945864782056669254) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302006923448) (lf 7231862351899992031258) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 9298239990318203011150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353229) (lf 7748371176069194350600) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 7748515307749944885286) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068316686594672459788) (lf 8043564134837543878696) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 1098966829160628236) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608430249) (lf 7748524300655548481548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842271574581174406) (lf 1144031966183538774) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 2007221) (lf 7600896323561772761134) (lf 2007221) (lf 2007221)) (node (lf 12470512453668972429395) (lf 1157552657918656538) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028021) (lf 9076743918260092289038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 6346391613663047041048) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 9298086856935755857978) (lf 12819325103) (lf 12819325103)) (node (lf 14564384921) (lf 1157560358258262098) (lf 14564384921) (lf 14564384921)) (node (lf 8389566557) (lf 7748515301152875118618) (lf 8389566557) (lf 8389566557))) (node (node (lf 99517413499013) (lf 9371783744745506291740) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 9150666044325327929434) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967070879) (lf 7748524298456525225992) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 9076843010646034153510) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1207006484530069517) (lf 3211625) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 516143) (lf 9371864816135868874792) (lf 516143) (lf 516143)) (node (lf 5302214727) (lf 909815644944941070) (lf 5302214727) (lf 5302214727)) (node (lf 16175112365) (lf 747675606019391502) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674638256168252850316) (lf 7379400270195359711248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9298086850338686091310) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 1044925284308811812) (lf 134704470319301) (lf 134704470319301)) (node (lf 65428660084791) (lf 945846087204503574) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 981886983952621706) (lf 6715398552731947221016) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564849) (lf 9371864833728054919240) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 639585915353808904) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 9003056027753991962650) (lf 1056889) (lf 1056889))) (node (node (lf 127005338443943) (lf 7379454321087469649950) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 141302814277665) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 6124958620587021942796) (lf 2105567) (lf 2105567)) (node (lf 3162411) (lf 8560199086184591867974) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p41591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c5a786070bfe0e2c1c181150236263c510832f0b362ccc3a68b48967f186c3c18787169a1e145a78611072e0e541c8838b07061b343678b41163e045408d811d058a263c4eb832f037e0c2c2ab85af067e053c0c387cf0f2e1f140a38031144245b4081824d125a00cc5344a218f061e1c5a68557061606fc3c28b4f13ae16bc19f814f030e1f3c3cb87c5028e00c44338789169623543bc8611072e0e54034800d22ee19f459c80a5095e04042fb80c701862cfc2ea8a20a2ef00c430d87890f0a1e0c308860d072a0e4434a8ab108e245be212824d166e00e45344ab1a2da01d432487830f0e2d343c28b4f0f121de4558868d0d2a0cf430f844b08e2199c332871707d245bc8ba86e90dd6045408d898f13ae06fc18585570b5e1cbc0c590fd115945d66b28d330d7e45ce1d491718c2e208445b8870a2df1e0c3c38b4d0f0a2d3c46a86110c1a0e5c1ca838b07061b343678b41163e046c162832f00d2445c0068057020200ac8a3516d8f061e1c5a68785169e1e243088607072a0e2c137868d0d2a187c338866508ea0ebc3748b410d9a459a8b5c7890f0a1844303863300421a3434a867108e945a63c18789169618442ff839507060a3c2508adb0d362cfa8b3cc610f060e541c58d0304de097455851658d7e185a8b1c63721014586036817ea2bf01a4006515d8c22183400d800f08491e8e45b87a2a19f1fdc86783caa2b70e541c1802d00560a228acc06d0019455e3c185e70c290d562db816b033105be1b0816f03690bfe1aa82ff06f1455615881d90485454e3bf85490b8e17da8a8c5490efe0c0c1aa86fb06f21cb455d881887cf0e741f351478982451a55bcab70315453e2ff84a2a29b0e0c2ff81b482d305a4006514b8c560efa895c5f7225613ca8a2c1c50b6e45128a4c62d03d1258605a80b312c1451e1d7841ca28b176c30a512f873612ec2ed913d225e18542198561077d450e6238c49073145062ff8601073144fe1d785b908e944f62d885b3077d44ee219849c92d325a40588982a273205c1bc50398c2e40e412a512f897644bc30a513780e21282514ca29016a02cc5074a29945202c457551358486093431f8214a2670e6c1de513183b20932883d1070e2d44be1ff849ca25b0e741e9800ca22f01a4051486f8f3e21ba55dc799115d2ade2fb87cf118e219a0c2d1170309147655b8abb0efe14722e0c1c50b8202840cc512b90ce44a64638852a24f092c0168422a24b33cc6788398a24718ac1de510185ee0b12405d101101531066208c3f07314486158834903b209ba88fc1c7221618341cc511d8c7e189288dc6270c4944661a482b10731445e3ea83790f3a20724aec1c3038e257288ac02d00190b86170822d03d1444e08f9111213543e61cd90f8a2231594885510f85b6047a886c42d20f2095a2b4c1c70ad20532885c1c7029944261af832e835f070c1b081ae8f631ec445d8842a20f18843218641005e0032460c863118142a630b90a903e9441605e87b3106143fe19f90fea20702f43f887b3914a1eca28ec51d0a2617da1efc39d07bd440644c87d2a1ff1df42d783790316205c87ec8c70f9d43ee1bc88971132206a87cc50109cd43de45288bca1eb0e6c20083dea1e741e421750f185d207aa877c7890f0a1e0c5e28699177d43b635d8616a1d70e541c1828aa19343241e4504990c620d23c7c78f209143a63908ce2a1cf09c412c50e584f20962871d05119c5438601180d8a1bf07d40ea90dda12a1fb284ec06721392f5e3c4878717ad1e563ca8808a1b71e5441550d9801a004c13750d78862435683c8258a0d741ac1e450d38f2a1fda868c7f7079a433e3ca8836a19b22ec3d850cb8f121e1c332866707d2085c1e481f5219320d443187f4a18f005400650c5803a00325ebc64f0ca22f5a861c01520a941fe83f8616a183229442250bf8f2a1faa853c7890f0a429a85ec39f0036118c1df50bb83ae42e684a87fea16f18ec31e8d650a3e351a85ac321207942ce08e800c90a3218c428484f9116213a858c4010cc942be12d90ad84f60952855c61721531fbc45d8872a14f118434550a5843a0752851c28303f1428623f8d48a13f0fb41e4509d8036003284dc01d024d426630c87890f0e1844306863d083a19ba84bc4ff0dd1425645b87e2a12722dc3d55091a0e610ba847d037108942363c387850a061ba2845c047020142260798023210f019c06d50858e022c6a841c6fb178542063c3878505ba1baa83fc87920fb41dc218507b90ea414283cc80720ef218c423507599f208746a75073908e185c3c98878952f1e243c38783153e2a5c34c8a62a0e3019c015800ca0df11fc836c431079a41ae8258842a0d310bc1d690679082419645b8820a0c71e1c3c185370e29418613d902d20bf20043c687ef03e941763c48783161e2c4c34b8430a0b70bb40fb5059801e188c82bc06720ab008c006505380ce0032828c6b90c2d413e30b83cd209b21cc825c8bb105d41264018256a08f185c81c8258a08b2294401503585d60c8481a50438f1e410643a8616959f1e1c3c28acf15fa1b3c57f503f9a8e11fc6a8503da05a40ee30b9039900640de4528874a06b09ec819d02d03f240c6400902f91761fba816c27b04b140ae13d81f8a0530bec813c6430e2d409613d8d18a0470e541c881fb0489) (ReplayFast.packedGroup 6 0x224c0a3918714fe0a9401986ad127a12a40428101174a4626063800ca30f1e0c3c28baf0f0e2eb43668ba707221e24348826b02361a5446d8611072e0e5412691550c4e1a2c338918300d200340529185805204028c1c7830f0a2ebc30385ff07160e0c197859b16b21d345d446958f0a1e24348801723051a4634a861b0d21460e00e9181872a0e2c137517f8f121e1c33380590cc919be31d863f1866306c1768c0e8cdb19bc30c866c983f308c60f83ed185d45f644c883ca2ef0114006516f872a0e44122824b20ab004c82a516d8f121e1c0f081d90cdd2d363cc87c7028d2d2e3148b458f0e1e143744b41802e003259bc199163f01c40064a69811600324ebc3cb131f0eac407d06510590dd63068391221509d63c18787169a1e145a7838b070645dc13a86190c4e18bc38b8bff1ac6358439286cd0d9e1c8c5a08b1f023604544eb82c5131e16bc19f8375028e1f143cb87cf030e053c19743758f061e145a78787169a09d431391770c5e35843668b410d9e2c7c318860d022a263c3198611072a0e44018916e84eb203c3c18787169a1e243c2860d0c0e1a2c13a83750a9e154c2ab8b41166e263c1d7850d022a1baa46ac2a70d590dd613a87890f0a203c34591770f061e1c5a68b4f0c1a181c2ff83750d8a1b343678b41163e143408a811b074611841d7898f13ae2cdc0df85af067e23543cb87cf030e053c2cb8b490b0224b62c18d4a91ab1e0c3c48b4b09661e1c5a6830b037e1de430685ff0f8a20e4456814507ee1cb429486f30a7a2d121bad1770f061e1c5a6878916961e145a787790c220e5c1ca88d513ae06f42d7833f11661d8c1ba8309061623144668a69131e1e5c3ce88930faa1ab40c584b3096e01d459b892d00b2040a46ac7890f0a203c345868d22ee1e0c3c38b4d16961de446a872f115a22bc45a87970f321e7446288950f9645b44c781bf028e00c48b3892d22eb0a9c25b86aca2db1e143c18b4f0ef2043c0868b41163e169c84cc3390ec523561858307131e043458f48b3867e16bc39787630fd722b446388c48beb40ec12b42758f061e1c5a6827514d20c2426687890f0a203c345868d22ee2d3c3bc908d16821fac45988d50e5e1b3c58f85f52132459c4968033022a263a8b3c611072e0e548b350998f121e1c61785012132199a2fac7830f122d2c1528787169a0c248bb8779006208a43fd87fd0f321e6c44a87c90d5a17d425984b7028e2cdc4968055131d23563bc87850f062d3c3c38b4d22ee133413a8a69061242343f58b410f122d2c152880f0d162354308860d0be615242a986ad168a2cdc44a83af0f3218943fd83d5045200c420e48b38f061e245a582a50f0e2d341848785101e1a2c34691770ef218441cb8395115e22cc3cc879b112a1ff43568229096e00c449691678132040a846c6cd0a9e169c39784f1225222b23f5c2750f121e14407868b08961a3412d91770f061e1c5a68b4f16821fac28185011ac234c4367878d8f1a0eb23f5c78316821e1c5a6844b0f0a2d3c3c486670c7619bc1f483af0fd60b1c36786eb22e91fae3f5908d1a6643b44388adb8f161f8c0eb47eb874e1e3641590bf03ad09d63c48785101e1a2c225868d04b645dc3c188d50f0e085c13a86e90dd6189427584ff058e076416283210fd618fc31d8adb0f19436e86e81f68f1b33bc3c68d0495b7073c3f187e90f161e4c3f68829075a07dc68448b98fd21e46431882884eb1e0c3c38b4d22ce2cdc2a98789042e1e14407868b08961a3412d9177169e235413a8b1f03b2189416283210f221b345a08501022a046c4c789d711721fae6808d3103a21fac86d83ac91731e143c18b4f067e16bc3c38b4d061606fc40787890d1a07641c8863f22aa00c40a387c50f2e1f3c0c5807522d91e466b0863f0c76347c6b2878d83ee1afc3f787f30f1a1e4445c88a70eb61c242b6850f09d109d63c18787169a2cdc2a98789169612cc3c29177169e1de41ca83830d9e0c1c6b0872f0cca18fc4578d1f0f322254356827505162b6a8b3c80f0f0623548b391698cbe18928b3c78311aa203c3c487850d1a1a2c8b391770f0e2d345a78d610d9e45a458f51678f0e1e14308860d0dd218941d7865f22cd45ee1d7841aa2f3191431251778f061e245a58787169a192c59b864d14d2192440788d50c2218341ca839107060b048b486190c6218cc21282450062015c0268059042a24b44c781c1054e12dc1858557028e1f1c3cc87bd01de02bc14751698f121e141ca83910d1a1a2c0ec824d009a0144006808d2241459e20d8b3f8f0e1e141ca83910c4a1bac32281d904892ce6026805100192cce65b85291a892886338861f0c361e243c387850c22199c33281d9227e1a52407c61b0f061e1c5a68785169e1de451081cb003a2ccc58f81eb0d9e0ce4183867d059a2ce440785ab0f3223243b14b3385b62882558c61b210128863c18787169a1e145a787791666288458f86cf06720c1c558867d167216ac3b188c90f32203c1654ab18f061e1c5a68785169e2ccc5108b1f0d9e186c37580170c3e1c5c3c48b4b0d2a2ac422584711ac2192c8ba4b338ce2186c3c487870f0a18443038395071609bc34a84751666142c3744b33967e459a510c6710c1a0e441c58383002e28841629169065e41640c6910b0241288600b86710f0a)) (q (ReplayFast.packedGroup 6 0x47060e8839b003e11841b984eb0c620ef48e087870f0618442ff91c917ce05c452885d5239f126c5e141718c1a0e440b88167001a0484025910aa3931e1c3c186110bfe17242e68bc314a2127406980cd001947063c387830c0e17fc8e0859b17cd47063c387830bfe0e5c1c185cd036629428bfc4a9096e23245e18949093a030400644cf8b4e1e1c3c1860d0c0e17fc433879710a613bc266859517ce133c29d8bda91931e0c3c3878917da18442ff84a9096e2f0c4a480c709390dce275863103a211c423083a30896169c3c387850ef21b342a784f310a621543cb879910ce23243b18373067e0cf437487791a8e3544630917f085a21043c587ab010145fe23c847d0bed074627581d10d970e6c8e341d1a3921e143c48691235a067c3c186110c1a17fc1ca8391071645fc30e86330c4e106c0e886cd1a8e34cc6b083a50c9a29f4122824d004a0044137800d00d6019c6a88c8f093a12045c341d18c22183420d825b0f0e1e0c1ca839107160e0c8e08ba11a6634c4892864f0d961b4c0e891cb8fc61e2c438c8710c2d45fe8d687850f121a440cf84eb0f0e1e0c30885ff0d16187c31186710936472c36686d317862cb48bf91c11a4a11fc694517f8f121e1c308860d0cce1994890841d001e45fc0268121239b022400651cb8c2217fc24d87830c1a351c6998d51074a11fc5c3841b083a423c68f827b219547268d6819f09d61e243c387830c2218341ca838311ca2fb436691c71a660e945cf841b083a189c8478d1f051609ec58c51c78c62470a8e2c72d0de615028e1c01f077d452e00f914aa3831e1c3c186110c1a0e8c1d2841b1741121e19e8763118a23243cb879910ce21542fb84f1090e14641e251bf8f0a1e1c8dec2df0dd946ee0a3918b031546e645d88a0a36f1e1c3c186410e2d46d6034914ca32b307c1fa9194a367075416386eaa363005c8d7c06b001946b616f89e8a357194454d519f8c6e07a257acaf50c5e467a8d4c64d14f9469e3c38785021e043437651a58c22183421287890f0e1e0c4d789b1232e26728d1c037185d46863c387850f062fc437d8bdca33f1e1c3c286eb02361ba28cecb1d0d362f1257ac00115ea0b7c0934af580021e1c3c1860d0bfe0e441c1850305be047c8cc8375004e14ec57a86190e2a466e17e82c0a3330e541c8838b0706009488f51978c96307c698919587de35128c9c7890f0e1834308841d0cda1e0c5d089b1153e00e460f51878f121e1c336878317da26bc54d8b9f0ca200e461751858c521e1c3c28b4b02361baa8c1c7890f0e184430683950722090c20e863f0cc901163088397072a0e44022918504854606367833905961cbc40688c71159449e20b83baa1e30eb445cc8b903a9423e3c487870c7e08ec3335053806630ba5d6c391049a09140128bab801e00325d3c19d19192e96826861696470a2c147802920a52bd63c387850dd529fe31b90f09443155c0a349a18c2218341ca8391009a449a49ec63705d200740f548db8c220e5c1ca805702051a5631687890f0e18fc118866683c3185c847842c833f1e243c2839507161a440cf81e122c609ba0f0c19f0f0a1e2434883950716236c13787830f0e2eb43c28baf0d9a2e9c34a819f0f121a445d58779072a0e0c0e581d903c229fc3458309054a19345108bff0ec2268401882290ff61e6440c889506f21ab413f84a9096e2bd45d2893d01920a3a4d0c19f0d2a1e243c2869103c21a2c51087870f062eb45d581d914fe19343088397072a040c617893d006604544d048db8d2a067c3c287890d221e0c3c38bad175646040ec81e114fe1a2c326861f0cce358234ac19f0d2a1e143c4878311b61e1c5d68baf0c220e5c1ca8b2313d21b3c63091810c661a2c0f486712306461c1178103186224f40728c8f232301b48c6c0290019461e3c1839507060a2c68f827b15e946063c2878923021a425bfc3a916b322e40e94b4d81e228e65a687bc93d31e1c3c2862f0dd5067e3c28789230e1e0c5d586110bfe0e541c1819f0c5e1a2c3389059051e128457a869b1749067e03a87850f121a448c38031231a2d6434a878311b61e1c5d68baf17560e5c6b08c010c9619345bf8a7f009a015c02c800d127a2684034806701120a9c185914d19c6323c4f490ff033e28e28c6c7870f062eb43c28baf0d9e1b345918ba7023604544f489a1037a16bc19f818b0aae0c2c0a3918b8f9e231c3e251878f0e1e0c5d68785175e1e245d5918d0d9e2c8c8c3918b0c9a29fa8c6c7850f121a4413587870f062eb45d5839507222d641268a7f0c9a3584317868b0ce21bac8c6806923052d663c287890d2201d43c18bab0ef218442ff839507061924313868b0ce22d644f48095127a070415384b70d5a226c3ce87c101da02bc14784a115ea02d45d24b598f061e145d787790c0e17fc1c58383037a16bc19f8763119a1e743ea8189029e0cbc2cd8b5902b22ea28c6c7850f121a443c38783175a2ebc5d5877906120a94326918d012a27a42d7833f11661d8c2f988cb0d5a463e3cd8896a31b1e1c3c18bad0f122eac32682a506121a543bc893d014a12dc35688950f3222bc397854f02362e9a8c5c7850f121a4403a86950f06236c3c38bad175e2eac3bc8611072e0e543668ba7023604544f489a1037a16bc19f818b0aae0c2c3e787970f8a) (q (ReplayFast.packedGroup 6 0x2f242728594852f1b3c84c41d18b42454a0b8d195183e34941f98d3082171e1c3c284eb03a205c408586cd06e60a5c8de860d0c2210743c48783072a0e446188d331a8e0fbc5cf84870f1629f412687938c4e460a3c5c7890f0e085c326866d1ac1121e3c188d9003a18cc3c5800c852f0dcc085854f0d9a05c40e8844b09d61e0c308860d00220a5c20d91bf180235846998d470f3e0fb446c800d090e340c319878b85b61844303838b024e07ac05091c90b81121e3c18789173e085c00885a709d61de41d4882110521e2c3c9882d0fd207540e982c7090e049425b805312710a5e3c387850c4e1ba4313908f089634cc6a382970c76239a14bd08f1a3e300432487890f0e199433383e9042e08fc68183a9104220a43c587930fda20b43f481f703ea0f2c0ea81d3052e0ce48a8437382161b340b884eb0f121e1c1b9802510a6189c5a288e70c76232433248e79a3e32ec1c8838305fa359417682749193013433348538c22183420d88530f3e46b46b04853804a00041ca8391009209142a2c2db02490dce1b9810b0d9a05c427587830c2218342ff8397072a0e441c1841d0202151425491bf186235846478d3307ea1e7c49c824b03fa453c0db8a288a8b18441ca839706e604040b8860d0216074427583910d0e442c2a2479f8f121e0c3cf864b23551e7e3c4878323522e7a2a2c60d0c22107400087890f0e04942a2866d22da460a2a2c60d0c2210743c191a50a3a461c8cb8939099e29f228ec395072244c2267c64d20a50dce000810b0d9a05c40e884eb0f121e1c3c186110c1a181c1cb839507220e2c1c180af004600a420e911f024204941b98475020619c42679155230e19b48cb893914fa193461780332349133e3068611083a1e243c28783072a0e44254868d049618bc31991871862347c6819197043629f21b9c39507060e2c1c8911f0c1a184420e878300ea028404b84a9234a092c8c39197127212dc1b944a98f121e1c3c286270cca187c34643738382153c36687890f060c2c1b980eb01da00d41538b9e86e707042d387870ef218342ff87bb0f7a1efc3cb87990f36214c46287c710d613c43b18147028a133419e80350a761472085c17103a2169c27587890f0e1e0c308860d17da239c267810b136215441b98001000e048409284a90f3e01d423480a1012e063456589490542232401180290a8a10748c9916f0c36187c33248c98f0e1e0c3bc86110bfe0e5c8a6849d14a22f0c2ea80b310cb17dc07691c110d51e7e25480070f0e1e0c47387790c22181c1cb8395071611d40cc8671029e15143cf80ff08922f0c4a4816702da29445bd85d501660d4c430c5f7035245fc432479f8c22453a2a2c0070f0e1e0c47387890f0a0e440118029232645bc8aa86270d1912a63c187870f122fb43088397072a12a425b88c91786252423480c701fd0dce0e88373002215143c1878711ce13ac308860708ea181c1cb838b166e04821b9c7830f0e26c43c481d109d61e14308860d0c0e0e5c1ca841d23262e842a28475020619c44a48035183e189c5a5868d230630c48b683728a8b1e1c3c188e703a2005c53484eb0241042e26787870f06239c0b881d10b4e18443038397021627ec19f85450da62cb4088879f001a304c52891d110c211d40468087222e019c8a651d18c22181c2ff8397070600c48e881b3239301c423a4c138f0e1e0c3088607072e0e54609803123a211d403891c9086e01bc6368bc301fe02cc4a451d18f061e1c3c48bed00ea0234043818b159625243e982a1096e03c48e0c79b0f7d304e3c187870f122fb43bc86110c1a181c2ff841d17421534259886108ea01d40338ab7093a17545e148618f0e1e0c3068611083a2e8403891c91996334c1f78c128f3f0e541c8838b0706447c3c187870fae294400389fb0c2217fc01191d117861274219846902f21e7a3ebc60d0bfe0e5c1c883832216008c0db479f8c22181c23a84270f0e1e0c8e08a5123a62f0c2198be702aa1734665818709da1f5c2c2879f10c1474e1ca839107160e0c88f91d18f061e1c3c48bed0086008c025804912922e8454f866d0166193c64651c18bfe0e5c1c181b28a8b1e1c3c181d102e2042c4fd833f099e239c2d384eb0f0a1de430886070ec623343ce87d50316061c03a8475238204448e4800d237a15128e4c14f0f0e1e0c1cb843b00de2f9c8a6815514a147063c387850f06184430686ed1a66351c0938011083a30c41f78ba082171e1c3c188e70c22181c1cb838b0216469c0868b2d0da61514006808b08ea01c40cc45459a8e34cc308860d0a8a012c20e45458f121e1c3c18ba107de0fb46188d61009219b2267c7870f0606f40df89fb1362469c0868c0106e71b4c596417183a213ac3c387830c220e5c1ca839b003e18c423883bd06e605c40df81c11362252402a810282e31e1c3c18373003e0e6c2758631077a074423884610b4e184430685ff072e0e441c584cf0bde15142a88bdb136247040a7853b2216012c02a84e7001a25240b8835502ea01b452889fb16f612741a9833f030e2f0c3e680b30f421f640d451c18f060dcc3c384cf0a8a2f6c1cd84eb03a2118430385ff0b3618342ff84e70a752246448917f919e1f62267c7870f060dcc3c48bed03a2118400f83a30736169c3bc86110bfe133c8e0917f0bed) (ReplayFast.packedGroup 6 0xe541c8838b0706447c00780750f121e0c3c28bef11ca1e1c5f68053001a012402587d70086008c54d866d0f3e293c4a3830917fe32dc64682a30346067487f8cdf031a27e2029c3970f0a1e0c3c485ff0706019c0db8a4f00a627e404580890d21014e0dd8067006201d43c287830f122fbc3c38bed0ef20e541c185af067e062c3e787970ff2205c0428ac900a62a6c184829d06f20d641ab8353163209d45bb828903da0af411281cd1655014e3c1878900b2014c5cf8947053e12d2042c7850f061e245f785af037601d40c587d50f3a23343e7879710721eec19f806b00d2019c018878717da1de430885ff072a0e0c042808d128e067c25880f101d60a6415180b316322a6c5e0828900b212740fd8b9f0782154c1fc8ab70ec6068439091b719d512d63c48783096a06f43dd860d072203c401880350f37442c4d7478b8f121e0c3088607072e0e541c58475087601bc038843717c603fc0cc914d1782251c4fc8a4f0166055463645cf9a8e32ec3c487830c1a17fc6ad853b0b4314845ec44a986161cac0a388b508a721b43e543f185361ab21b9c577018a0fb417fc27b1a39031613d8d0c808b1e243c387850f061de4308860d072a0e441c191ad008a107406286490c4e199433684a90c3e18fc31d868b22aa0a2c8b383f106e62fb44a48b2d163612cc0e082a706721ab444b879b10360bfc17e827486e71834308841d0c7e0fc41c1839505161e0c1b9855308a62b4c2bb83ef04f6306a2bbc27b1a11114e3248779060e46021f8c383072a0a2c3c3878317422c8457886cf04bf09ec68f40c58c1a1844022841d235a042c3c487870f060e5c1ca817111b22e7c5d08b8b07e22ffc6b086cf1642046c08a811d13c64694185825f14fa0a9426789390206040403a806721fe003406180c514620d64578425f808a05c43068611083a1e0c3c38ba1235a0fc46b086cf16421e243c283950722093428e863304be1a321f8c607008a46b430687830c2210740b88787174223643c48785072a0e443cf824d0496007431983f104be1a2c34691670a3a09ac49c8b2108ea1b3c63080e5191e0a86037918c84bf1e0c085860d0c22011420e8b8b0f0e2e848d685ff0ce2126c5c3825f16421b3c81f425f83961e0c3c48b9f0f0a1844303811b03b2278c3488abd037a16bc19f8475054201d412f880b03150fc63c38783174230c436782db164101163c487870f0618443068397072a0e441cd801f0c62011421183bb077a118423885010206114c5f68ba11292121c54f824b07e215dc61187870f0618442ff85a1239d15de3c387830c0e17fc1f98035189a350469d89b101ca466463e800d00da165c669857f17cd0fc61c883950f0e1e0c3c48bed0c2218342118ba1072e040c4a48487153e092c15381c109661de430385ff1a8a30bc6ac8c5d0d5a0fc407280351126225c64689b10f2e1e6c0148115021e1f3c435800d165a27ec03683390b5e061c2cb85f70aee2f9a243c64f2345114e318801f07361844306804508460eec23085ff093646b402286110c1a108c318801f07360ef41ca8397077611c4081848708c21e243c387830722114c12584a70b9e2e7c34d8af103fe07ec3c5847f1a8e1c8438b8d488f171e1c3c18d510e421c5c6aa45cf8f121e0c32589470b421e243c18d4718461b3c01a8b2b022a26ba2d0c3f308fe309a253cd4508fe353a243c7890f062e1c5e0893f0c9630bc6b080350d9e268c08a8b2488a7184430684230f061e7c6a28c2f1a9e11fc5c38a85006e24fa022c631003e0e6c8d687890f0e1e0c308860d0bfe0e541c88383008a0eec89186650cda12a423085010c7e18ec24d91550a720a2c0e8837306ee114c34d8b9f07862f62229c783176a2c9436790b71ab50dde5788b0107862c321b9c383072a0a2c3c18d471a1a1b3c13d8ad283a31e243c3878317da2f0c34d8b1a808b18c400f839b02161e243c387850f06184430686070bfe0e541c1804517da2f3c8a38501033e1a2c338849b0b2a2f0c5f384291a76352c2c084890d36335c6408b1b00da463414540458c92042c3c487830ef218443068397072a0e4402281d1033e11c48a38103179a2f1c4a084b7054e1ab444a8799115e0ddc229830b06e5114e3bc860d0bfe47121bbc7830c1a0e442ab8373a21626920e8c6490c620e8c1cd91ad0f121e1c3c286110c0e17fc1cb83950716112c348914b0d16140430f86710936199c2ca84a708a61e5c44981d106e6040c13791210d2a0ddc3678d471aa2347c13d847f21950dde3c487830ef224ac46a8b2a86e716ac3c187790c1a17fc03a8457109a1e6c3e988cb052e062c29d8b27023627ba0c5c33f0315074630885ff09361e243c1877906ee2fec5fe86ad08fe2f02022c10b0c9218c400f83a307361e243c387850c22183430385ff072e0e541b991470a02067c348868b0b56187c338849b0cce165425384530f2e219c44981d1020602141358045001907462a487890f061de40e885cf0bee07041bb86ad128d07465dd893f03820742229c4a70b561e0c3bc884b118a0a5c243845708a601d421491211649129e3c48783095e129c5e044878f121e0c5f18b29095e448403a845686e7143c1cd87890f061de430886070bfe0e5c1ca8bcd238e118423881031282070425b82a70d5a225c3cd886b03a2)))) (q (q (ReplayFast.packedGroup 6 0x1de4279411d837a0c2c085c1472316061a075c7830f0e1e245f6810b179a153c3c28bef0d9a03ac1668071029e0cfc2d781bd030223943bc8011030e003409087cf0092012c3cb8a9b0f3e22b4184872e821703ac16687890f06042c5f1859300e2062c3068607023a46b428644f3830e21643ea411d8f121e0c472860d0bfe0e5c1c18015001a008c01381b70a76293c5ec8133135e021428585ce81d71e243c182cd029e04740758bcc823b1e0c3c3878917da0e541c1838b0722447c4d7830b0aae18441cb80530206251c3c28bef067e16bc0de87790c1a1b3441c81870f2e1f443e288ad0f32051c3978855006a19242798b9f07461092075c7830f120e541c1838b0722062c88f89af0c220e5c0298103128e0b340858be30b2601c4472860d0bfe047400685850b4200cc54d89a1012a197c29d80eb17b204cc52745a18f061e243088395072e014c08189470c1a301c0458079228e067a2c2c7830f120e541c1838b0722447c4d78611072e014c08189470c1a17fc5cf9187006a0254615853b0b42308a08ec7830f120e541c1838b0722062c88f89af0c220e5c0298103128e0b340858be30b2604745cf8035020e30aa08ec7870f0a1844306860707661094286811d0c521baa085c2cd00e21e143c1878917de0cfc0c088e50f0e2fb43bc860d0bfe0e5c1ca839107160e0c2b685850bde17242e685c71782293c5ec81b701a612542a086f302fa00343fe8011223e26bc085830b0c9218ec3968717115a0af43cb8b2b101a1b3c165479d84de1a322c2c56d059a053c21387850f061e245f7833f0b5e06f40c387cd0faa1e843ce885f119a1614266881681d717fc1c18397036e1e243c387830c1a1f5c0158029135e14ec38a80ea9127007c0064817859a01c43c287830f122fbc19f85af11ca1e1c5f687790c1a181c3388763088e1b1436684610a1a2f32166c7830f120b3440b89af010a46b467148598f3a23343b1481783161e0c3c483830bfe0e5c0d9812b149d0cf63c18789070617fc0c583970366293c303813317b213842cc42cd820a062e3c1878900a60e541c582cd031609bc564418b8f0a1e0c3c48bef0b5e06f440b87970f9e1de43c38bed118a0a5c595833f0ec6062c3668bcd023a014c4728611072e0e5403b894701fe040c011800d0f0a1e0c3c48bef0c0e17fc1c5838300da01bc19e42cd8396205c3cb880d0f0a1e0c3c48bef067e1e1c5f682cd05b62caa429c06f00190b363678307059920e63c18789118a1e145f7833f0b5e1e1c5f687790d9a1d8a40bc7830f1206f43c38bed0f8a205c4d785570616051240bc7830f12205c595808505be32ea40bc7850f061e245f7878717da1b3c8d68cba9017337c3908cea8ffb1e1c3c190288ff30bec38b45c18f9222643fe45a7837e46ea25ac7870f0a425a254c8b10f8d0d661cb80672369014e02987890f06239400b800d0f0a1e0c3c48bef0c0e17fc1c5838300d201ac19ec32f0b360ce65bb874d17c50896315866483fb0a2458c40a183fa0a4204ac00700021e243c187870bfe0e5c1ca8391070600ac01681b70496090c527863d0c5a08943328bd9225a04cc5e080b318d1022e00380010f121e0c2ff8397070644b40158bc1181606dc0598a4e80a71e0c3c3878917da014c4d7830b0aae01d43c28bef11ca0e441c5808b06e20cfc19c833d13f22cac564818d0236170404a819f128e12c42548031006a00cc5cf8a9b134245540ec914b0cc200b48c1408b8f061e1c3c48bed00a626bc185855700ea1e145f78779072e022c2f885af0b4e16ac4fc8bcd033e063408d80a1012e2cac56489470d9e0a7c0d0914d149e0d643978649095200d40198b9f13422a6a254c1bf16990d660df88af116a1e643ce87bd10321f2c0768379034605120d0c7850f061e245f7878717da046c59586cf135e183401580230052451c0858b9f230a00d4618408b8f061e1c3c48bed00a626bc18585570ef2022c01580230052042c32483590e5a1cbc37986c501d606821acc7830f0e1e245f68053135e0c2c2ab81bf00ea1e145f787790c1a17fc1cb8383115a22d43cb879d0f9e1f2c0c5814513f206340d98a4f02662f6429d84cd211a46041abcbcd02362caa085c6110c1a0e541c8824b0846461a075c7890f0618342ff83910706150417e8bd9026a09d2045c7830f12014c4d7860d0bfe0e5c1c181b7149e022c1ab813317b208942a086f30f061e1c3c48bed00a626bc1858557037e01d43c28bef0ef20114085803101d62f321abc7830f0e1e245f68053135e0c2c2ab81bf00ea1e145f786070bfe32bc0a287c50f2e1f3c0c589f9031a166c64b858317c50a763ce8858811711a404540eb828e12a43e286cf01d508963c487830c220e5c1ca83db004e0f5c5e08101173e251c01a80b31815022e3c187890bfe0e0c1cb81b7149e001c02989af11ca1e1c1ca839115ea06840998bd9044a110c222808b0c36187c013802d07ae461c332824a844b18442ff83db094506863c187870f122fb402989af0616155c0df80750f0a2fbc65d81450d9a1b3c3e28bcd01d72cac3cb811b0f9e062c4fc408b8f061e242ff8383072e06dc527878517de1e1c5f6860d0a7613842c98bcd0d9a338c647819d197502263168664810b1e143c1878917de1e1c5f686cd0d9e2f3408a8b2a80a7) (q (ReplayFast.packedGroup 6 0x4c45a781fb051105163c287830f0e2fc42ab830b235a0e441c18bdd0266174c65d81450f86233c42d852d0de61c848d08cb7169e1a5417e45c18a1a13b45e84309872a08a41c1828f18161e0c3c287a08453072c3c287830f0e2fc402980310be6081c3c9805700aa2a844d9864d061208a40df85570b82051a3c9d1ad0f0a1e0c3c38bf100a60e541c187990c9a2a8411787c51a3e1e4c64747c58f061e142f9878717e2014c3cc864d154201644d9822f1296070404b820700620e541c187290e4e051c3e388b10f7a03bc14887a185022c72114c30904511e662d385f3081a02841ca83830f3208bc322828f04211e6664687850f060e541c187988be700742d380a10f0a1e0c3c38bf100a60e541c18ba30c96022464685f300be08bc3cccd1d0f270a0c3cc45f3872e18441ca80ff0b4e022402987850f061e1c5f88ba30c96007405088e9001a0d6465b40898f121e1c31e80888be3190483145a7872a0e0c30885ff09460a3c36644878c1a184420e87890f0e121c3c9866c8133118c03580a4812f00c43c287830f0e2fc402983970c220e542f985f1096e12bc4a58baf01fe015c02a8099012e01d455089b3159a27f4184833b0b4d081e02987850f060a941538aa100ae252a050c5ff0706028401280270c220e5425182910d9902863c28783040e2e8c1cb86110c1a17fc1ca8391070604044a580a1005a05340db89b314a600d460580b10f330a4458e40a180a61e143c1878717e2081c5d1864b0c2217fc0508c8d1a8a1e646a7849d09022f12050c611072a081c3c487870bfe0e0c33684a301421b363c28783178a1b3402947998f061e143088395072e04044a580530f0e2fc41038ba30c9600044748c8d185e121c0b880e50c720eec2318c5c840f1e643c28783040e2f123cdc89b10da1f02395c3970c220e5484542078002001c3c2878300a61e1c30685ff072a0e0c34d8b1d052246641038025005a26cc5a791070e551e6630885ff07a6128a3cbc2a7096e03b23c5c7870f0618ec38a472b8a82057a267c94b099e2a82376c4e102f11b3634d8b1c86b31e143c1835900d2019c5298ba719bd197e03b8acc8bdf15fc5f445cf969e173638c815e8b93004400645c78c52168631d86248a8b18442ff84a0890f014c3c287830c2218341ca8391049a108c5508487174514760348b4089e70e7400a8403077512d631a84b482bf1e143c191a102be2f721bac4eb0dd10d5e2d7833f09e50d56466833d90da1f5219cc63d08490b363c487870c7a199a0afc1351981045e08b89f713be057c4e14117822e289c0aa8b7083fb0b7c16141a1876a11d20c5c69b16c1060630385ff0b35059e3268309025343ec356411d80a61e1c3c18b7b0c9a29c208bc15902a62932085ccc7012b0ca412b408b8f0a1e0c58e8b130e9a2ba2042c085120a01f448f408580f201ec4e54053a35a022c08e8053072e1e0c3c486110bfe0e541c180850046009407f8c8f036e251c52780b103f902161c580530c0e0e5c3c18789010a27e4045801103321e145f788e5001a05a41aa833881170474029808b02523182045c10b00a61e0c3c4808513f21e145f788e50f0e469c08b80950dda142c3c580450116003204ac7830f1202144fc811b237d022e3c18789135e18441ca839700a6040c4a380951536461c019808a822f1e1c3c2811702321bb2094c10b0f061e243088395072e014c0818947023a181c1c5808513f20664472860d18620394647806d06ea26bc01a8b9f0252000400f8475083a19c424a844902ce0362094c7830f1218441ca839700a6040c4a3811d1862181c1c5808513f206640368375135e00cc54d810b11ca0e44006802903421514121410b8f061e243088395072e014c0818947023a18341c891ad1862042c54d80330f3504763c18789010a27e43c28bef0f0e2fb436686cf06ad042e3c187890c220e541cb80530206251c074838b0c0e02144fc91ad03321e145f788e50f0e2fb48908b2b0d9e30c463080e5191e01b4022802b001a007413740e98f121e14348408580a61e143c1878917de1e1c5f68611072e0e541c8838b07060214081911f128e26bc074819f00f2301c0198a9b235a31843678b2b01d7448434840e98f061e1c3c48bed072a0e0c1c58391010a447c4d7830b0aae18441cb80530206251c075878517de0cfc2d780e90d9a2f3419e913f173e00d408540e981d2184402980eb0c0e11d400f87830f0e1e245f6839507060e2c1c88085223e26bc1858557072e040c4a381810f0a2fbc3bc8c311166318401a80330c9201dc5cf8a9b159244fc28e812881d3184402980eb0c0e11d431887830f0e1e245f6839507060e2c1c8818b010a447c4d7830b0aae0e5c08189470f0a2fbc19f85af037a1de430685ff0d8a12d43b188c50f2e219c456872b0de614f45ec85230a4e316461580e90bed02163c287830f122fbc19f85af0f0e2fb401882cd179a0cf404289af0aae04722c2c0130019042e0de810a810b0cf43c287830f122fbc19f85af037a1de404284f2867b03ac02987890f06184430385ff072e0e0c0a781b3149e05545f18597067a26bc04291ad0a0231846998d5108ea11440cf42cd81d61e0c3c486070bfe0e5c1c182cd029e06cc52781550b362f8a166c7830f0e1e245f6878517de1b3419f85af037a) (ReplayFast.packedGroup 6 0x2e8c550805913660c2c51040e981421e143c1878717e2014c3c486110c1a0e541c58145175e03a413781630c6610943458ba30ce2192c0c1cd4f1a62114462e41638c921e0c3c28145175e18441ca83970206252c0e080a100aa02bc02987890ef20e2c1c186910c4e45d4137868b11361a54338886d05161f0458e87970aee114413d8d10828b18441ca83970206028402a87850f0623a43c4860d0c0e0e2c1c1847500de19c40a2802b092a036c145864507c6109431386950f39051602987830f0a18441ca83970206252c25b82a70382028402a80af0f0e2fc43bc860d070610742438ba30c9605c48ba869511360a2c4368b1d0f8215dc06283ef01dd02863c187850c0e015400f814500da0e2c1cb8067033227f430883950f0e1e2405081630206252c02981bd015e1de43249175113621b43e0879700ee2b3403c8baf022618ac3068183040e199c8a39121024d081e02987830f0a18441ca8055003e0514050806f022617fc1c1863f0516126c8ce418380aa007c0a2806f0142044c31587850f0623a43c487870c2218342ff839507062e8c1de86650a0218ec31f85390516126c5ee8b1d178a0f0c06241638c56105c3368665047e187c3ce41458f0a1e0c47481450019057e86781f6828b0e5c1c880550c1a008c0a680290142044c31587890f0e17fc1ca8383028a0bf431d86670f16090c29d82db0a0204920a2c7830f0a0e5c1c880550c1a008c0a689b30142044c3c38b4f0b9a1e1c3c1860d0bfe150431d871681431e143c1878717e223a402986110c1a0514050815f0c9619345d18aa11672108a0afc0a1028a1e143c188e9003e003402a87850f060e5c308860d072a0e440118029185e108c125814d17462a8401c89b28143051402a80af0f0a1e0c3c38bf100a60e5c308860d0c0e0e2c033806d033227f40de80a10c9619345d18aa10846015c018820700b2252c4d984b70616155c51c80ee81431e143c1860700aa019c1c5839700da0664001839518ba057c280812705b60284680415f80aa01bc6a7806d19be1e143c186070bfe35642cb85ee828b0e8c02a87850f061e1c5f888e900a61de41cb86070bfe0e2c1e0802b02be2e8c259864b0aa60fdc5ff883b107a22c444c886910ae051484e800d18ba01b40378cdf0332353c4fe81830bee15ec5f48597099a14042778bd0828b0054010814482bf100c3c1878500aa00ac0a2802111d20e5c303838b213a0034036819907220b6c889414580aa1e143c1878717e223a4029839507220e2c1268aa10c9a340484e8c5d014309bc12e8acc80ab1e143c1878717e2014c1ca83910b4e051402a80a102263234325864d17462a84201824c82271e243c3863d0223100411240a180aa169c8d687850f061e1c5f883970c220e540b185f1045202844a58101081a174a050c05517ea014c3bc8649014204440af80750f2e1e6c8ba411189d6051402a8c7118f21e143c18011002e044c08c8c0b186e26cc4fe8035006601dc5ac83aa814346b402a8c8f028a058c2d387850f061e1c5f888e9072e17fc1ca839107062f443688b2f09ca06dc6348a53014200440888c0b136600d4019813117462a845a783cf048607ec36640a182c61e143c188e909ce028430385ff02be00340d1c06900d6166a0b1c05518f246b464787850f06183430385c11909057e3c2878302be294c05088e9001a015461b81450f0a1e0c1cb86110c0e0e2c0b1819918da27f40aa807917d22ebc21d847482c71e243c286110c0e0e541c582c882bf01540a280a10f0a1e0c47483970bfe0e541c58383036a457c0068c3702c627f4137865e80ab169c1cb860d0722068c02a840d029a1e143c189b30f061e143088395072e169c0d18055081a04044a585ff07220e0c0db8a53016202cc58e8bc5079e2f743c5813302be303c5a7803305fa07ec5504097802e049202ac1a3028a169c3c287830f0e2fc402983970bfe0e541c8838300aa1934550824d00ae01644a589b3036e294c05880b3163a2f1481183cf0b9d01560d187850f060e5c3068391012e26cc02a814c812f1e143c1878717e2155c04b4055834605142d387850f061e241cb86110c0e17fc1ca838b0706100c0088055129606dc65b8a53033a02cc66f8bc5225a0d64164c071034b09bc23a8690812f0b24018809703490b260a287850f061e1c5f88053072e18441ca83910202093426741a58f0a1e0c3c38bf106162ffc0298779185e051c10387cb10da226c35641a38b4e0f043c287830f0e2fc40298ba30966192c2a9830907f220f444c87c90ba62ffc0d189b30616051a0d1c7830f0a068c59780530f0e2fc45d1864b0612174c5ff84b30aa6169c1e083f9107622c44348779072e17fc1c18115021a06dc65b8bd113fa294c0d285a90bed068e18480530f0a1e0c3c38bf11746192c2e98c2f028a00445ff91ad1ac2340425985530b4e0f041fc883f10da207405088e90ef20e5c30885ff072a0e0c18382c9001a06dc65b835914a6068c07f8379054e252a2e9c7870f12169c31e852d8c4e1992184c7850f062e8c1cb86110c1a0e541c880310202252c01a814d136508a66478c8d0e42324a0a2c3090f061e143088395072e08a4080894b0382169c1e0860d0bfe0e441c1814d036e26cc529803500662e8c5508145079e2f1436680b318d2))) (q (ReplayFast.packedGroup 6 0x211c21648578ada151423b843090ab09ec690483da1a207e22a2c0cd01c205cc3e242298c3e18643c487870f0a1e0c308860d072a0e0c2a28c93051e1dac029883d04f61b9463a8bc30c7e191464682290c961ba45c3917b0d1520f602986210c3e18643c487870f0a1e0c58d8b0108fe31f431e8c8d045219345338b3f0d1920ee3258a8c907335946af84b51a6920a65e9874717a9205e85581f8901b21ec30b47d991761f5e43986168fab353c066862120ea087c82a8c268fa3143c1e647cf97d62a643288b9c8f9b033431086110c1a106c86184228f97187c30c87890f0a1a2c346844b04b644323e4c7530e9a01523e2c391070605ba3d0c6170e971d443a580548b9f45946b1410b8216173a373c43717761d1c5dc45d3889642422e7c6070bfe166c1c58383065e1e143738cd70652174c6a785cf0f42022a2e7c39507060a2c0ff86430b9e04722e9c395070618fc31d828b0ba63552373c38b07060cbc30f86190f121e141ca868b0d1a112c12d8255100e218c423842d085e1b9c2c1828b08fe191466945d38ed6022a2e0c44b085d082e372878321de1d1c5dd410b84e20e2c1c1832f019a188430f86190f121e141ca85c10d161a34225825b0dce211442388a510c621d4403825704f6042c32185d3210209bc04f800d04160b122e0c6070bfe166c66b832904f61b9468885f3086f1e143c18b5b16c21d145af416f85fa0b12066c61f0c321e243c2868d0b8210dc03880cd050202bc2a28395072e184403480ff07060a3c30f86190f121e143c186070bfe096c12a868b1002200c23a88bb114a20bc43a87c50f9235543b58b011252022c059816f142d1f2606685c1050202bc2a2839507060a3c3c487870c7619046a78d3b09120f2457d864b15f91f1603886070bfe165425a90ed1aa11f0e34b892701662852366caab0d2e2a9a21bc0cd015e187c30c87890f0a1b3421b85448d9b1f0c1c58383065e03340578395051e1e143e2808b0d9a1f1e57f874715bd1b3604587890d9a1a5c58747c5850203323e1c61f0c321e243c286070bfe166c21d868a8b831704066861f0c321e243c2825b0d16112c3e187c18f8210b23e1c48501991f064238863100e1efe14082548f730c843d5c56d0f371214218884710c6201c337c28104b117ce30885ff0317191424d40cd8cde01bc03386110c0e0e2c036818b0be6335c1cb8199019a1e0c2ff8383065e166c08b849b0ed619046aa466f831617cc30f86190f121e146408437886e1a2a2f9c4770c3e18643c487850c2217fc213854500da126c322868d0c3e18643c4878504b61a2c225842d108e218c403866f04a9174e19490e319d5062e2f9879b00de01b466b860707160e5c03381990f0617fc1ca8383065e166c0c5828b0196174a0c5ccd70652181c2ff859b0f0a062c3b58d550c86344413d87a195c21d14573418b8f06014c0c5808a8f3717cc30f86190f121e14640868d00e231b41cb914d0c0e0e2c03581990c3e18643c487850f060e0c12d868b08c2112c21d8c79065e0ca408b82570ed6201c64988630c7619044148c8d18fa1e661f683a88be7187c30c87890f0a17cc346465f845e079a2f9c61f0c321e243c285f3011a1a2a2f9c25b084e187c30c87890f0a18443038395071609bc345844b08ea17cc32f4793a1e6095a2f9c06d084e184430387890c321e1430f83950d1611d4225825b07061e4c138828b04aa190c403880310c622944238875085e160c2f9479380da17fc1c58383065e0e5c3c486190f0a187c345844b04b6001c37388471082218c45b88070f56095c0d980df01c601fc1948c3c8dcf109c30385ff0b3610bc21686cd8d9a1b9634e869b00a51b363c4808b0d2e1d4c571466f84f6042a32fc7870f060e541c1828f0cbe10bc216857d08fe321463e84b50c7a19143208c75192608a413d876b1635197e30c8845108e22944318875100e095413d8c750c8642046499051191d17ce675857d20a2336c25a8ce28bdf248c49d80b71215174e08b86430b9f1dac6aa45cd816602d450945c18c3e18643c487850d19169e3c48783148228fc34c8a108b2f185c82683c88af72bac5c3869917010196514893680c70194000806289df1b9431244cf8d4610b4243d0771119115e56c9085161107ce3f78885114207cc210c6a10c9a1c120a6c14902490126024814c883f107c305842087ef12e489d437183521f6446787b90f9a03b41b88188877b13042d9861486b3071c0db4309899203fa164c6e70b761d9a14dc0150c56449a112c6310775081e31883be8307156c2f084bb0c29058e1d284ad08ad05160a289290536251a0a2c2a705322c62074c01d229102861d0850309cd015605080550f121e1c3c287830c2218341ca8391070603a4011802b005210745d181710cda090c145862d163a19942bb80c50c760fbc17e866f169d03a6074801700aa019c0b140e981d2004430386110142051423a805500de03a401181638f0a1e0c474800c828b014c3c18785175e12bc074878717e21e241ca838b07061a4413786330d16187c33881451296058c02b823f045e2e8c145864b05fe2c720b1c0a10f0a1e0c3c38bf100a61e2455086670c9a060a0a2c0e90062015405787850f061e1c5f880530ef2070415380ef0f821efc436889911361f248ba864b0c9a) (q (ReplayFast.packedGroup 6 0x18840668029001a0b041ca8391041a07740089134845307cc3218645023a042c06686210c3e1e0c308860d0bfe0e541c1828f1926128c63e876b0892164c64285390a3e115c3728bb483e70474085839507060a2c114863d0c8215146468c7519260ddc13d86bf0ed60bac3ec81f28a8b190406686210c3e1254015854508910dde320863d0f0e1e0c6468c75192609ec3b5845700a62c6c1ea864b15e108a61ca83830516047408580cd0c4208a431d887722de1f3441082eb0e262154422880906ee34346a086c3102d0dde45787890f0622cc41a847707860ddc34b8aec9167328c2908d18906b07e43fa87f710c6205441a888f07921a8c325864f152d22be3c48787115d20263c487850f06351465b8d590a422c345838b0b0d2e1d1c4044845a04a09ec42248218c761f3431080cd22de0e541c1828b0c3e1e243c387830c1a17fc38c82c50582143c190853b0b26112422384e708ee20844628809119222cc58a48c98c9a193c57748098c3e18643c487851a8a0f3441788bb1002202412948c58f0a1e0c5338a650e8a297a410c477019a188406283cd105a22dc41088c5001a034c08d8178918b112c1da857706e60ea2461cb1514c222ce3288aec90ef0334310861f0c2217fc25184490b2632140838c6884530e0c1c882fd04511e8629c851f161908a61ca838305160474085860d0bfe1504114845719821e8442ac6210b2613a2114c5ff0c1a1504310878310aa0314372827b0ed6328c43b8529176a10cc2748107204905be3c3878300a62f6c3268a8e823b042c1c58383065e08a40b786450c8622cc19488c30ed6047410182c49187190c19487890f0e324c46182c50412080c5728ae30c9a2952461c6450c921e243c382c50406047434c8b7314da19443e68b509167192430f86190f121e1c3c287830c2218341ca838b19d6334c3b5868b0d1a1184234841b199609bc1f6908121d22e82457cb0914ba1934583416f845219241c58383065e033431087890f0e0e541c8828b058a0bac46188b3045205bc320838b07060cbc16282eb118617fc1cb81b30e26042c3108789018a09ec4578ca30d322d945128521026634644ca84e5022a0b0a461c3290e96331c45ac27b102d22ce5728ae30c9a192c52a8add0b0b0914125804d0b0922be32487870f061844306805316f621dc3258b5508c2106a456c6e50f121e0c5ae869916c122863f788bb10020954404c25b0d1908a61c58383065e1e0c30685ff045218fc322864319be358c6a2876b0652150465b852916d11f46404875b102a230a114c38b07060cbc3c487870f060e54145816f0c76190466f82ff1a3a3514194825904522ba4571880105d61a5c45d8719105e1f420b7c38307160cbc1c8816e90ef187c30c87890f0a1a2a43acae90d2e2b8a422c1071945200e43b86168fab33043d0c1071abd17ce1768cb68453337c194903283a342ac0fb410b8c3e18643c48785021632040e886450c8617cc6aa86bf0ed61a3412d82290f42082430b8875114a200c12987c586420b123d0cd551a761e0c30685ff195e15042948b0c8453355469d87830c1a17fc3728caf0a821e820e8c0cd0c421e243c3839507060a2c688827b03a218ec3208d4f22de1f343ea8a5714c2192c53141d19a2209ec1ca83830516033431087870f0635543b580531636074431e88451a9d074630685ff07220e0c2a082fd08ad042e06686210c2217fc1ca8383021618ec32186410516126c11487c522de1f3444284a708fe34340e8832104b2200445d87ef03f207d4175821d05820b6c67a41d18f121e140e88697112f2b8c3a38b16910b1e143c18b0115fe21663a3874521ad1f1631d86430c8208a406686210f121e1c17f916f0f9a1b943e2869915022ef43288b8090af2a04541864b14e51f2e3c387830f3e2a7a114c39507060a2c3c2878318ea31f413d847f16022bfc3a387ca821708a408585f310ae21644428209058a0c8412c8803114a21d48b248958ed61a92442c5f30c8a18fc3c1860d0bfe150422b82030f9a1dac58081d1094d115e3c3878308ad216642b86450c7e358c85087cd10e6082442c82c490e71e243c38afd15f6192c57548578c8a18fc3c387830c1a17fc2a088570f9a1b943b58bc300a62ed45c3864b166507463cf81d090af191431f8d6321421f3442b885986421f2a42bd0ef0f120b1410187c50d321d1c5ae47c58f0e1e0c3cf8bc283432ed434c8bb08217042c11487870f06184430685ff072a0e441c1828b034218f424d854105fa215c3e2845788ae216437c86f715ad21663c1878708ae09d437d8b0c8f8b0e441c182fd0bfe18342a087850f0642846608ad516022bfc57b8745027a1f1457c81731421215e2ff860d0a821e0c42a80c504f61b943b58ca30f4314a45da41a1872a0e0c145885903421e841ca83830516033431087870f061dac0298b1b108b19348b78a668f430e541c1828b10b2191c01580cd0c420e443d087c5064209644038863108e41742be8d5f09ce0bf485982c08f43215c4228847114a218c43a88070f4209620d0c64700560334310861f0c321e243c287830c22181c6b1876b001a21cc589857d1ab21a2c34684e7013e0682439c54510ae11dc42fc8430d4a216e45d888490b3187c30c87890f0a215435f86e50c2e21e434588630896) (ReplayFast.packedGroup 6 0x248a3e3c10b015e0e0c1ca829107b20334310861907220914125908103b2076c567800d1ac2013443946f7948202c449f45f38f0e1e0c2f9908304e917ce37b870116790f661ec8949072a0e0c08580af051e19142ff86110946190c31f87830be61f3c4648d630ed62c022f9c2810215173e37287ee87b30f641ca8383021602bc14487c70c7a19041408d1d1ac617cc17581f90fee205443d85ce8f8f0f640f9810b015e0334310861f0c2217fc25187c7115e1cae2ff8611021602bc2518783072a0e0c144828110762c043c28aff0e5618ec43a88a68e571cac68e48a7910a355243ac5ff0c22042c05784a307220e0c37982fd114d1f1e08582810bfe184405784a3072a0e0c14487850f060e2c19787c70b4f042c1c58383065e169c194848919a5169e1408395070602bc14487890f0621d21ecc649072a0e0c08580af051207cc06686210c2218342d3828107b1169e0f983950706042c0578289019a188430f86110bfe169c2518281117e26922d3c649072a0e0c08580af05120a042d343d98f9e0f641ea800d09ca0ecc0088424872f0e5c30883950202003c07f49498c8a18fc06686210c22183420d842310af0094863482f8e421c1a3f7c78910ae1fbc328864d17011fbe3c48787177a193c5c1472b821620ec3c387830c8e35146a787450862210c45d882f0fde0f34851850f05d61c622d3c5ff0c22042c05784a3072e453439587cf1192337c4ca85a68e5717fc308810b015e128c1cb914d019a1884306841b08460054006872b129226945088cdf132b067465b4949872e042c057914d0f121e0c24487c319a632ac0ce8a16928f087c0fb45f38c7a115c1ea85f2917f20ec457c5930891229e56a87870f062c0437c8afc9117222c45347d5911622fa1d8c21f02bd07ce08580af072a0e0c0f986450c820a44457850f05020ec410b894708ae34846af81f50fee205443d87d4928f07cc32086450f3b0e441c182fc8763251c08581f30c8a0a040578383072a0a44320863d019a188430f86190f121e14308860d071625244ca8d630f9e0f644d284851aaa1114006915d07621094009879c934b1e243c38a5b15fa193457d4995928e042c0f98645050222bc28780af07060e5414887870f06115c17590a30fee205443d8995134a2c6c37a8616934b1e243c386f70d2e2c524cac7870f062c0437b8afc92931e1c3c18d1d1a421dac0298b1b0c9a299a4a3c10b03e6191414088af0a1e02bc1c183950522190431e847707a21f3c68e8d6308ae0bac4a0c1f90fee205444788949273014c5e1864d150924de43d90ec915f07cc32283950c7a033431083911142042c0f982810c8218342ff853d021602bc3228383072a0a44320863d0f062c34457876b1ac52286122824b002608a6013800c83e722843218229072a22841c1810b015e0a3c30685ff0c8614e430884a3034207cc10186e50912115c6a441f38bfe187c3108611021602bc45084a3019a18343218539072a0e0c14781a11076111431f88c903e6108c459892d804a0032482c9290166285a464c4891a891f2e3e58bb49167184430683b108351f3e3c387ce90af1e243c388568fb31e1c3ec48a18c1a17fc29d810b11420a040578383072a0a442ff861109461e1c3c1871905d624b445981f90fee1fbc40a88bb10f62004464890509121f546a049058f0a1e0c3e3c7c716012326085832121c922ce4598d0c9143042c05786110bfe0e541c188a11a9234846af8289094612243c2810b04f22bfc3c18b010d861d1c81d90e48f9f1f3c4648a630c96295a3ecc7d91526192c53b48a18c1a17fc29c810b015e187c30c87890f0a0e541c182890502115c1758937120a228485149378bfe184408580af094624b63c4878315ee2c1c34b8b0c920b343428f8d1883e71e1c0f9890492570f34493d04b1001248e30f86190f121e141ca838b04de11a4345483b890a122469d41f38f0e07cc5eb883a923f1e240cf869916f924160f98b910c9a29d2474d1cb03ad17ce3b582750f3e17cc68e48e791ce24b466d48e78b0215f466b48e58f121e140298be10e8e2daa46cc3cd0d46235645e8830919f00840f348cd8e8a04722bdc7890f0615ea465c7850f062e545c687451725230e86481f8902f1e143c188170f922da43a28b6686ef0ddc41848bd914a221a3f1c8b70fc6074a43bc6bf0ed6202242ad02f1045211635f876b0eb520d68b883ac9053160c83f48218b0610c240bc7850f0620a45b148098eb6410c45e47d98f121e1c5cb8bdf0ca22a423eac6c30c2d1f3e3c4878711850dde45288870d4908a611483771a9108a611487d88f9b2f0c57e8699177906863c4878303422bda3e5cb3b0df22eca1bbcd410a4632aa114c51f0a5232ca0f9c78906ed05be8508d54823b1e243c387850f9d042e085860d0bfe04740f9863f0c8a190c11482eb0412080c2a0885502de1f343e587d48fb3357c2908cc08fab17fc30685410f0635146b18cb70d7e1dac2948053161a1c2434d88a90a8b41241e6437795162f5c5c7416f8bfe18342a08c8d192631f4634876b0a5205ba114c1f30c86191431f811d021608a43e6837703fe151442a87130f971f543cf876b1abe33042908d488f3f1e1c3c180530f3e1f2c3278ba08fab05bc3b587d48e2732dc0838d588a8b18342ff854086ef))))) (q (q (q (ReplayFast.packedGroup 6 0x29b25ebc2dd05812f5628783e697a70fa428783e497a300b40158ea0979f09ec0fc8a9b04b12cb65968848979b019c5a04bc98c320f8a5e3c795111d2f16216907711512f0631e83e2977f10c45dec56d09d2143c57d4b07882e2c1a5ddcf41020a3bea056cf3f020a3be2054c0ad000602a25dcce93020a3a025d9c3130e792ec62188baf8ada139a5d3c4fb09cd2e8e7a28b9f820a3bfa5cec3e9042e2dfa463c481118d2e563c787e6918f231c1e44b918c2e1e445c84b93a082185c8608791085e15b45c8c4e709d60eb25c7c62b08020eea5c6c4fd09cd25a61f489689717143c5b14b83863a1cf25c0d17d0bed2df62ad84e496ef006c1dd4b7385da221a5b3c4f909cd2d9627f84e496c715b42744a91a082185c860879115212d8626a83ac96bf03d40514b5d820e3b9a5adc3e907c52d660848f3e96a304247a04b4f803e0eea5a6d04907952d2e0838e7c968b041c77d4b3f8aba14f259ec1071d052cee0838f14967308d41084b3782f207140c88614966718a43124b2f83e6201a596c79504a92cae00a840322652ca6185881e964f0ff41f14b258c7a10041f14b21a08241148564b0d8436074a585cba515f52c261409038960f00544374afd89720eea56ec63d15b92bee23f83cc95ef00ac73e4af5820e3be2577c2ed03f11f863f0837895d70fa4275886e95cb40c412a4add88020f9256ccba507952b5e3348665063a2b3e2ae873c959b041c77b4acb873618ac3124ac98022018255ed06708592ade15882429557410413c8aa7a08a095254fc21b21512a6e1908a9985d60b1254bc2c706420afa548c3ad09aa10ba547c27904a92a2e1f983ca950b0fd46d64a83845e078a540c7210db1258631c896094ef13140804a738ad60492172c2e503d529c60838ef294db0c8412b4a6981ca01fa532c2c70ddd298e1f783ca92d325a41f14a618446074a52fc50f08ee0f9a52ec25703ae296e19088ae94ab08541098271042e095485c81d294a31fa44038a5094a71e54528c1d304aa293e10b827104212906034801b147f0e6c0064a398e421f5c8dc870694630424514c1071dd128960838f1094430bac3834a15864209624b4c4770859258601081ea918f10b41f4844b077522ee034818d02f922de201802700b922c618682fc915f0b1c16148a5a12a0b0c44ec2c703ad226624083cc90ff063400b812686e3142c31a89f8854b06f41b84167854a059a0c2c1bd03091f0e34e87c286af06f41ab487d80da44da436c96112d1218e06690ca907f01c44574049863601220a6c0110299058e2d28162852f1dfc14b43f18f020fc2022c04500a91cbe18a91188e5b1dfc39746ad8efe1cb20c4c1bd0311061e0de818681e3070407840ed838203b20dfc7810d59051e0df8146828706fc0a147638efa1d8a40ac86d107d1f8643687e08f5320543d447af90c61eba3d3c8630f4d213644c884c90bb22c442e48139162204a425c8c710951eb645287ac90f322ec43f47a591761e92435c8b7113921a645b887c8c2f21e430b45f790d617da433c8690bed207643385f686f320741bc481b90360de20ddc39b2139069e0dd81a6835306ec0d440ef838203ba0d5c1bb03550d662f2835887ef176c1fb42c98f0a0b22184c1c90611026600d8098844b0e6c11242078736081a3cbc1c10f2d27f63c0917493f700648b549f98736470a4f7c39b2295278e1cd913c90df0e6c89142e1803a0b8240cc6e521dd040e0e4810281fb072407e4101839204021ddc39b077503fe0e480fe833307140cc4445873e11120dbc1c3036d06ce0e181b28d6f1e2435b43b987360ee21dfc39b077d13961d084e489c70e8427143b787360eda1f2c39d07c90f861ce83e087c70e741f144e78742139a220c39f088111261cf844888870e7c2214447873e111a3fdc671214d1d063c387408eef1e0c3bb473f8f0e1cfa39ec7870e791cee3c3873a8363070c0d841b5838606d23bac7830ee91dce3c187728ee31e0c3b847678f0a1d9a14dc39b0535089e1138379103222c43fd481f86f217dc437881e93bf00ac1f34887843a07da252c51f0afa41b224fc617206e221a149c4a50bfa127a146c28d06fe0a4a4e5c4eb0755270e34a80cd0f121e1c333908f2305115e2f986e508ad26c61e489afa0961f924cacd550a3e352a464d1cb03a5230683984310ada2324274c3a109d11f2e00a84228be717cc3c387830f95211e3c3878300a62f0c3258b868eb71d6c46088469293324c2948c68924720ec23f8c809193143c82748bf901e0f2a450c3ed10f7263c1e44875901e0ea2373c2eb058110de21b87c90dcd1fde02987890f0a1fda373c7850f061b9a3fbcb5d0e8e2efa105c7c904151f1e06686248f6f039405d47b5801e457a395c4ed0755169e06687870f061c5c38a858585d6143c41e43d9817a081640a87b68407440c0fc41f390c61ed20ecc5290799042e14088a6819b0f640668621072a0e44085863f040a080c00682c103ba0044126410b87b2033431083950722042c31e88a0821707cc08580af019a188430f86110bfe128c0ec883b115e169a0ecc10b050217fc30880af09460e0c1ca829103e60f6406686210c3e0e440ec88af0e5619242c2887283b31e1430f86190f121a341c5838302160a0419782c30bfe184405784a307b21f1c324872b03b2) (q (ReplayFast.packedGroup 6 0x1aec85448199a7620646a7489b8aee0dcc1f88d3b1a9e18c41cd86110bfe126c306801b08e20eec2119089103332044918281113512ce225869087e30dcc1cd85770c2217fc24d860d07e215ec211801509661214372847f18fa008c00685770c0e17fc1c5838300da334c2cd832f0b060ca457047bd845e1eea2a9c8190f120e2c1c186990e8a1fdc2a98bb6896712cc30885ff0aee126c40c860d07e215ec21180cd0f0e1e0c3de87bb05fe43b449c47bd850209cc30885ff0aee126c40c803100ae016487687870f06014c5e1893f134612dc077830b0aae1ef42548146913726944d088158f0a2bfc3c18b0107160e0c3a3874515be2be42a9c32f02ea0032259c6110bfe15dc1fdc49b11090fc62bb86110bfe126c874847f110a43a423f8373074618442ff8577093643bc17f90f30f0e1e0c259869907e22f0c44d8553102a0fec0188044a1e7014c3b587fd1ac543be30885ff0aee126c40c90e908fe0fa442390ed8e861d1483f50e987d218442ff8577093635148748873108e03143b587fd1a9143a63c487850dca3496579864b00a62c5c3a18747208d2c56822825895e71b943c487870f062c5434b8b1a86e718442ff85770936183420d857b06e629f66a78d3b07da34a21b9caf31a4a11fc1b98a7d1a610dce3068611083617fc2bb849b0af605c42e7887306e643a48774d258c1a184420d85ff0aee126c2bd81711a8a3494876887308a21214562908918f943be3068611083617fc2bb849b0af6181c14090ed18f20fb464650e38c661a2a579c60d0c22106c2ff8577093615ec0b887890c0e438c53e90ed110a121463e908908ea067c34b8af2a1db1834308841b0bfe15dc24d8d450b9e15ec0b8828106e631f4874c22f21d129f63068611083617fc2bb849b0af605c423f83ed110a0bfc53e8281045e3234874d0890349438e306861108363494698847f10e6211c216881921821d0c82047498e921d3c02a437586ea0eaa684c7870f0a46ca0d2c7890f0a18443038395071606922bbc7fb0dea15dc52c863315da0e2c1ca826f0c1a184420d87890f0615ec5628cef04ba2ab656186cd8d9a2ab2677c39507220e2c1c18d01224a0fb467a4ac5872a0e441c5838318ba31341f6914295871b943c4878315861a645624aed8ce201ac234844494fb03340b887bb06e52966338891f873e1f1a3ddc0250421173e2e787ce8af71e243c1857b0dca2bb434b8af08deb1fec33880cd0f121e1c3c286110c1a0e541c586270cca1a343458667083a11a411f826e8aef17fc30884a308ee1fec3dd8577042e247c319862f14b21bd46268cf514f6351a37ac6f518ba340453d8d6094f3097446446f5872a0e441c5838314f229f437a914294fb1bd46998a7b84ba1aec4644a79872a0e441c583830dea449252cc06f073e29ea37ac3ed019a1e1c3c183a91046412c43c83c50cb2143c38a8a590dea45ca52cc3a9105642fc6828d6522e61b240ea491f8ff615dc2ff8611094601bc338839f0f121e141ca838b0d1a1a2c234826f03b60034014916e8ff718c43fd45778f76033453e82110aee247c53c8d4505fe33bc52c4a798c1a184420d87890f9e1e7c1b98a78972f0fb45cb4c17901e0f222bbc6710bfe1844251860d083629f460b87bb019a084423b891f0aee351417f8cee982f1e243c2839507161a44345863304de305c5d64cef88ee1e143c184330b4e358c3b58895163a2c4c447874d0f2a09622bbc60d0c22106c3e783730aee03145cbc8750791247e0668a7d04221834308841b0f761e246848d1d1a1a1f3c3cf83ed123e1a6421988cd172d29f63068611083617fc2518671073e0334014802302e229f46778c2f8c66189253ec7890f0630bc52b8a7d14f31a6453c47bb8bfe1844251806f0ce20e7c3c487850c1a0e541c5844b0d221a2c319863104de106c3dd8a7b182e2eb40148023185e33ba5d6c0cd042233bc5d68c2e99df33bc680827b0f9d305e06680f3018e08446178c1719de087c6804c2fa1c630bc10e8c1aa1c7086c1118d1c8f771e243c2844b0d220e541c5839f084e01bc338868b0c6609bc53d87bb012246223ddc0750c1a184420d80af0f7605c40118bad801e017a53dc39517591eee3c4878514f229ec48984af0b561e5c22a884b0f75432e1ce800ca18f19c422250b78c4e0b32853c3130e7d4276003800301fe03f415b8060a13306641a58124a12f16f4847c345033142362d8859aa11700841dd50858c36187c20483e50aba1992841c02d04294206146828f005a0aac10950738ac215641ef4c7998ee31e430a46558e421952836c3e90cd1418e00e81e6a0ab0b0c160903386420bac819505381c20364828c2ad02054136190910ca087147c1e6503f8a3e2bea81bc47f08591e3e3c78830a05332dc65a8398a04741dc2164d419c46019c7484ccb84f642a25d7c4eb175d331e16d82c29983143c659c4eb09c932be7a68cab820a3c1a642cc591c0e31b61d0915e98b30e848ac4c3d8366038261bc34905520e62618cc5918aa0e62615ccdb19b20e6260fc7210cb1304e2b6842e8daf1c8436b4c0f889613ca603c4030495300682086172182412446347f391161fca5efc63f17bd2ff674983ef1b012fee17581f697eb096c12b4bef87de36ca5f6c51f07952fae25e83e297bf08c41084bdd84b6) (ReplayFast.packedGroup 6 0x3ac3c4878518da077404dc09b013a1a420eec053019a0134016821101d601a42ff838302fa05dc0ee81b681d71e243c286110c0e11d407541dd8c0e17fc2cd80cd009a00b41088053073a31640ee87a98a3a06923cec79d0ef3013430385ff0be20bec2ca808b0dca09ec8128d110d86218a394d17107551c9e25787088d531a643d44053809a033408987870f060e541c8838b0706014c84187170d52358c68e876b04ea0bb481446a9809a033402990830f0e1e0c38b81130f121e143938d551a4209ec40c86a91aca1aec431880d0d2e1e5458b874704b11aa669086070bfe0e541c884b522c616543548d048e4f0134066805321061c9c3b588188e4f014c066804d21061b9413d8d110d7e218a355cbd30cb1120e57987890f0e1e0c3e64053809a18c402985f105f6044c175871304fe181c2ff8595090635446a58d1104f6458c36190752151120e0898483072a0e446ad8d1922c6409467e86a9848a087446244838f0e1e142be8107194632ec13d86eb10322c4415e874715c109fe30385ff0b2a09fc68886bb116909fe35d880d0c2e434c83b827f2056346213fc57d020e417413d8ca280a70bac026863102261e1c3c286070bfe014c13f8d611a9e358c37584b50d7e1dac15e859510c61b94045427f809a18c4175805304fe0e8c3c387850c0e17fc2418d6510721bac25a86c30afa218c15e859511ca1b9434b808a89071dac35f804d019a218c40184770dca222c40c8709005a2f5213fc7870f0a181c2ff8d551aa21afc3b586eb096a458c16382bd0b2a33e4045828111d2320412e802b03763142029c04d022609fc02987251aa9014e3c487850d761c94601880d0f2a218c3728af3090609643948727064e014c3a38697162d014e3bc805300aa1aac354875f0ec2207a431c61720ee20343ca87890f0a0784218844b0f922fd434847258d761c843b587238e0a12be445880284ff03343bc8bff1a9e358c35f876b1006014c02a888b0ebe1d8438287090e4a1c8c287827f08ee12141f3802b191909fe35f9041117a185c83b81e108622254257857904fe09cc40f483b83c2355240cc1130f0e1e0c58d8053072a0e44326864b14ce301c57847e395c21ea63a38b108f171e243c3879f0d322f2c543865117111b36066806f092a036c46d83e28be72c0c58286cf15a115de1408c8e87f7076c00990b70849082e86d81d282171f5c43c8658818b17fc1c180db01be01b40d9405184ba1f8a026c0510c4e1e2406687870cca0fa42bb86110bfe126c3c283950716013408580c50d2a09bc34885cf0896082c1f8c47f0341082e67a825d18990686835842c818b01443138789019a1e1c33285770216068420b804d0cce085c1f486110bfe126c1f880c507f609ec6228c1b079220b441887a3208a430401f842d086201ec2b6820b04ad0fee02886270f1203343c3866507d2199c10b804d021615dc0d0841707e218442ff83fa818b01443138789019a1e1c33283e90cce085c026810b0aee068420b83f10c2217fc24d80c487e31b9423f8d0d184631340fa87f50fe21e9c83b9045007e095412c807b0f9210ba100c28104f631d2062c0c5110906863c38789019a189c33386650c22183420e823f0349042e02687870f12033402886270cce19942bb86110bfe126c0858201047e42240d0827b0d9a31f441d8884834301443138789019a1e1c33286670216080430885ff0aee126c844804d1a1a11fc0d08c7484031e243c286110c1a0e541c8841d048611c41358690821701343c38789019a014431386670c2217fc2bb849b138611c400d83bf0df6042c63e883b03430a04442410b8c2217fc24d80cd0f0e1e0c306847f07e2290410087170a8206842f9810b12910fc62ff838b070642341978436809b1e1c3c480cd00a2189c33382170cca0fa430885ff0aee126c1ca838b1a760fc4026826f0f161b94140827b190234448448029210e309c071803f07921ea441b478b871615dc02883f1072a0134137825b1a761e1c3c480cd0c4e19941f486110bfe126c3668d1113861bec49183c9124e095237dc02903751b363c38789019a199c1ca839103da218c1219089124501362bb805107e233e469d87870f12033431386670cca18442ff849b0f0a1834348868d0c46173c12e8c5108e2270c20e8d112112003c026827b124620522e7c7890f062ab21f8cd3b0f0e1e2406686270cce085c33283e90f0a18443068695047e344420e827b03ea1fd43f89049208a0f2c28783730d220ebc3c584e513290dce12d825480a303341b9839b0c6218941b983f10aee226c62886310c2217fc24d80cd0df619f4028828104f62b0c6408d11049e097401488ad19f2085401082bd03d501462bb83f11a9e18442ff849b0f121e14028857b1a4a21ca028c5770c2217fc24d83730c620fc444d8c510df619f42e7839b0c1a108c02883af1342015c40c91bf01b6354403686bb19ae41041948b148b9f353c06687890f06184430685cf084622cc3dd81e71a2233e413d825d0d991bee2bb837307e2226c6a78d3b0c6218442ff849b019a1e243c387850f0618341ca838b0d22096c137908b07d2108c49f87bb1a2209ec4d2825515e62004825902f079607e428786fb0e2a355249fc38b072a1e243c2869104de085c890822f13d234446a8893984f6))) (q (ReplayFast.packedGroup 6 0x14c026827108d2312412e82758d7640e2114c7fb04ea014c35d804d22b609c452c8627059a1dac11442cd9a621f5c8dc885b019a1a9423b83e70a1e08a439087028523067405e427f912a341213aca590c66189c029804d0ce2456c3fd839f04e20334308860d0bfe0e541c1828f00de125457683e307ce111422483e9084a143c225856d075220944139045109e022c13a883f0366003402780d884eb0e541c8838b070633f461881dd84ba09520cfc671073e0334617405380a601341ca8383033e09d424a829103ba11dc1389041117a22543fe8d6484eb067c23b87fb00a634cc37a8d471ac20fb402682710b2e1afc0ee8d650b4e347a0cfc671009a09d4003915b088a112c0cf4275809a0e541c1828f00a619c43fd8d33019a01bc222844b033e0f8c1f483a90f22185c35f86c31aca17c46ad425f8fa20962100c7d51009077606687870f061afc3fc8d64833f014c3fd8d33009a09c437a8d471ac20fb41d488250f22411430b809d8e960962029c6710c5e247a026c04d00a6077404e862f033e359435f9041117a080404e81dd0c5e0334026839d00a619c46178d03072a0e2c576826f04ea3182100c477092a15dc44a419f8be2356c0838cba813b0274026820103ba189c6b185f10e25027635d819f009a014c3fd820104520334438909520ca097c4748a6103a60b1c10b821d013a30cc3dd8d20813b1b1430686070be2143413f84ed013a0eac1f4878a84ff1ff468c425f833e013402987fb040208a43c48785072a0e441c5838304b60974348844b08d20eb463284ed0be230c2114cd350be234b40838ca684031ae4029804d019a21c44018869111608a412f872109061254100802d2106084417582170e0a1a6432a425f83ba189c029804d019a0a0417f8c8d005a084424a8aed0d9908a60ee86b9033e410445e8627019a01341ce80530ce230bc1ca838b0452097c576826f18ba09d612e85ce84bf11dc44a42298d72410445e872115e622520cfc1dd0c4e0334026839d00a619c4617819f1a0a1ae482088bd1a021c845798483092a31c40efc281112907760298671009a0e743e3419f819a01341ce80530ce230bc2f88cfd020e326a0c0c6b9105d031614181f480af0e7402b409d8f0e1e142f9409b90a21e44276808b17a60eaa045c6bd09da137a044c02707c9015e01385c880ab09ec0fa4053809a1e243c286110c0e17fc1c180550ed60224029802b005a128404d81b70402015c34b87c3162e324c3a285f10b2a2c3a02bc7850c0e17fc4538aff0be21d142ca8af880a7022402a804d073a18442ff80570942014c37282010aa61ff40454053809a015430885ff0112015c25080c501361dac3c487850c0e014c34b8b170e8a2c3c2ca81730be21f0c6494053809a033430885ff0112015c25083e300aa1dac029839d102a229c07591b705f60272062c76b0c0e17fc06281810d2e10dc45385f10b2906063c48785112d031637286990fed022602a87890f0a0e2c1c1832f030202243e4874516ea1a6457340898f0a239434c86a915c1015e029804d073a03343c487870f0a1e0c308860700da003402b80db08ee022c2f891b70e2a0bec17583cf018a11d40d2869122c602240ed871304fe097c3e740c58c0e17fc2ca805300ae01540268395072200640078243216e1c4c5d687cf0fb21a64466408b802e022a048c25b0965022e02a876b1aaa014c69a81a518ca458c2288d650d7620ea02bc611072a015c0d280130205015e3c48785012101561c1838b01160cbc026805300aa015c0158c59073a00743d440578be20e0c1c5832f019a18442ff84a1036e015c15e908304ea026c0628c7519260bb4634409b873a18441ca80ff02020e5c034822880af17fc1c181b7019a18441ca839105820bac17e802d04220f8c1f3850f0136031402b8100818b1e0c0628905160103163c186e50ded026e64986bf0e4d01561c1838b01160cbc02680cd0f0e1e0c308860d0bfe0e541c8809b057a01540158027005a12840db910b02020bf410087151602285c4c3892907ae02cc2bd80351815015630385ff0b2a014c026839d019a0154036800d018a0f9428e80eb8f121e14308860d0c0e11d40d283fb0d210316026839d00da003430685ff072a0e4429e82fb018a0f3c0cf8019001e090c85b80ea833f014c02687890f0a18443038475034a1a4404481db01d71e7c38940c5809a0e74036800d019a18441ca83e3018a0274027810280ab0154029804d019a1e0c308860d0c0e17fc250848307c60f9c29e82fb040202745898ad3160211d48d686cf033e10a46a8409b8bfe03343c387830c1a1c5c29e83830716022c19782c10f0e03343c18717009a420c029839d0f121e143088607013600ac1f2809d00da003423a81a503be1a4204ec39d072a0e44034800d22ba0064007862704860b3204dc6070bfe16543c186110942080422b8b131aaa15f46af408b858a014c026839d019a1e243c286110c1a181c2ff87790f3a00b4108808b0b2a14f41f384a1013a01b4161800d02fa026c075409d8c0e17fc2ca860d0a7a205c3c188e716e20ca46758cdb0a46325a045c79d019a0134016821100a60e743c487850c2217fc1c182c301d602740c081b301161b9421b84a100ce035c00680918122024c348409d80a60334026802d0422) (q (ReplayFast.packedGroup 6 0x12cc190832919ae0954022847518a218c412e8cf900420b1414581fb03cd01160298091013a353c022804d08e201a453e8d29073a456c1fa8bab184d027606580cd08ee01141f4804d04e203ac1eb844b085210b4424879501390476008805e822708740fa40eb809a032c8ad80cd0c22014c2ff84a1019e0e7400680eb002e0692075c0cb019a11dc04889fb03b603ac1fd8d3081d7032c0668477008a0fa402682710f3e21641f487870f0a0474327864b1539033602283e9009a03348ad83e281970244022804d072a0e0c065861b0c3a18c40b882ff001e2c8a065c0cb08521afc0cf8d48819711fc02682710f121e142bd8553009a0e541c180cb051e00a4048804507d209c41c5862301d6096c33e825507ae201c0b89077086215b421b832f20b201b486c40eb8aa6032c048804500a6013413880cd0f121e1c3c287830c22181c348844b0aee10b4421884910b61e5412c827f08ea044c12e80eb0042079c11781fb0e2e08a41f483f3108e1dac619427f809a0e541c1828f01220114238905902e1044e048804507d23174423875110c503ae048804507d2013413880cd0f0e1e0c680827f0d9a1fba065c0530c2217fc24d4091808a0fa406687890f0e14b2022c09101d618c43c480cd0f0e199420b866700a6044c0268783072a0e0c14581fb0e2e032c6aa876b0089032e3c380cd0f061e2407586310122199c026839507060a2c0fd87170746120c214409181960244026839507060a3c036860c8123014c0658d4f06ea129c0488831079235121bac0eb073601348ad8892845322546b140eb81960134066839507060e9c22b839d22b60dd423b83e3051e03ac34a8d610be208a403390ca8453014c02682710f121e14308860708ea08a43484695801a01341ca8383051e014c03381a515620bfa1bac37500a6032c1d38d4f08ae35842f8886286eb014c06583a71a9e02444128d310f0e1e1431783748c1b337c0828cb68123013413887890f0a41148608255012210b22f8c6b90d7a358c2f88d5888af032c1d38457094f014c253457b8d1a15ec34544578c1a18441d3841b0196014c6a7804d04e21e143c185ff09362e1c42c8b8487f7014c6a7804d04e2096c135825518ba201c2289022874f01341ca83830c4e0e9c4e1828a874f1b9422587870f1203343138667009a154c0fd80530f060e9c69487170e26115c21443a78f0e1e2406686270cce01342a981fb0d2a085c02987830e2e0e9c1d4882510561e4482290c1217e34241fd86f68e871aec30b46f79aaa354437ac6b90c2d0e9e0298cf9074e3412372c7870f1203343138667009a154c0fd869522b6085c3c287830d22096c38b86f50dca014c37b8d5519f21ae446446f7809a09c412a87ff212a074c37b8d048e27014c6948d350def1ae421446f5809a189c3c287890d22096c3c380cd0cce154c0fd869522b61ba427582c50642013413880cd0dea295467946f58756209482282528dcb033452a8d028d9b07ec38b40cb833e032a354c4a107c5193686e81f48be7434c44145cf84e2411a2e0c3a10b4f18bc312439185d605be16382c0819705bc065839106420e8c241903b0967439c02643918746120c02984b308523554390876b072115ee225825b0aef2cb421644b38746120c029804d04e2203421487951aa20dcc3c487850d220ebc8df43918f0e1e0c5bd874b07221e1c3c18b7b0e961f5c8dc8a990e090e4602983908197032c0b7439188523552065c60d0c22192420d8553009a03ac8ad839d084a014c30385ff072a0e2c1c1800d051e019c03680cb034a0cbc2cd8199045e12cc1c84553a1d60132075c60d0c22106c029915d01d512d60138baa89671e243c3878509661f243a28b7516f2193453744b38f0a2394259864d152a1d1c53544b38f0e1e145f2874716d9120e35d8456872346b41c8878302f6045c4058ce287231e1c3c18be70f922dea17fc0530f121e14308860708ea438c0d2416f80a60e440b780cd009a456c1f184770d761e1c3c1886305fd0f5e31887890f0a0e541c586912116089400d826e8723014c1c88d511aca0e9e35f8428872305bc1ce864900a6013406687870f0a0e541c883830c5e456c24184b50dd61894147828b074e0f5c15e91630426069482c824c874f05bc241862f019a01348ad83e50f0e1e1437484e1096a1e0c5cd8b990e860e9a241c0cd02de01348ad83e50c1a17fc29e43d78f921e143c18b550e8a2d4a0b7c16f07ae1aec02987870f0610a417fc2ff1aa90f5e1d180530c1a181c2ff84570852354425a85950a720f5c46544578d7e1b0c41c44298c2e203483b879507f50f5e4ca8d3a82df0f5c0b786bf074f014c026827110e2185c406906520ee1e541fd8d291aa20dcc3c487850d2246fc22584eb074d0fee02682710f121e1412a825904b61f242e0869082df014c02682711aaa05bc431874b0e92435a0b7c05302dd0f5e02986bb07ae3554850886287af1e1c3c182ff8e421dac5d0419f809a1ff4875405380a61aec338804d04e21e243c2819f0c661a34114c25b2071067e02986bb033e1fec11486f5009a09c43c4878505fe1a44225846910e241941d48ac519de0e5e12e903885ff014c35d82cd809a096c138903884eb0fb42cb419f80a6013413887890f0a067c348825b04e9067e0cf87fb19e6) (ReplayFast.packedGroup 6 0x70c557c02b092a036213ec0270c1e072430981c7083609f403149b98b26333a326c21b0c9a2c324ced0dd03a526661f7899184362dfa4a9cccf07de304248fc01701492426606821b193123d639886ea84fb0e3c1c9824d004a09120a0c017028108860e481c31212071c09588f483e3084c0c2c60f0c02190c322854082ab18a4398866a828307240e1891f121207144dc81f115e6286c0aa822113fe07ec50780010006035c61a82990022301461c8141020a09f40c2491f82aa04ac61c42218392071c10b803300c630120aac1c5038e254c0f88af3038e26240e488f5038625944cc898104120554000860f0c020e0461c82fb18c626442a0809d108e088448f835b133926460e3899707ca14a462542218392071c47a81f115e626240e18965133226040fd89770546018c602838f038a0e241c98381003a048c62082bd044226440a98185803a2fcc00181c3038a0e241c98c3b030a05dc19b833b057a09bc5574af383e2000430786010392070c0e382eb18722c8c10b806304263014321864518c61504625852915e600cc4cb4b23803a2c8c0088c049647007c623838107260e3c1c48c4118722c8c596c7a5025a0102591c1c5038e1f944118b2e83e3007c623838f0392070c1c483930702071c6218b2d00c6301400e8c410436244c4ff897713322cdc59181f0966f07140e387f50fda1e4484a8b2f8756075427582c70245266600080030392070c5974155838e070c4b28003038a05e44cc815518752cbe13880b101ae30d2596c38f072600740088242964704c461c4b17816230d258ac3f507da3082582c3110425032625f80c896070c54186821295770fd439083ab15761962074c01904d607aa06fc2db01d1037606e800701bd2c06195839895ff103401383e295e7243409888f895e30b04574c34105892b4e030805b0ab6132430a45438912427a29fc5430bf614fa0dac5eb036d06be0da81af058906d61b388cd036a177c2744ad18c3e085410982c1058a0d7c155831505b20e62562c5610ab20f92561c645005a16742cd85db0a660f9a133c5f90c0a1282131c26904c60e62130c26104ce0e6255ec34d05912aee3c88880956301bc24a8444955b270c5f586b695331914016884707ce156c2124863855e218c4e18846952b18fc3344a878c861892541c55d0e7529f625f8a6f8bb6128a533c01908d209ac0534a5f845e004c012862d0c7e2f7c0f480cb14b3084c1b2830d0089295605d87b3141320c41e44a03884a0f924fdc3690ee9032615680c901fd0ef62ec83bc93eb11441d449e9957a0eb24f3c3f50751271e27484e70ab21502423c02d108d00fe072803e9387131c35b4349802608bc1a449a58b7218521a4c1e7069207a24d1c2310c7e079c0008212934300b41f34995897212824a4c013150524fe38b871d0aba1d02494c5e70ee9248e1f783a8923f179c3bb49198c8a420a42cc8590cb124162ed85e109d123fe11d87ba877b156c1de48e7890a10c2444c88b1111239618985a70e81236e18788b8919b0d9c2f281b69197121421888c98f6202f2462c361036d22e61588343073122ce0e481c7004a004c117805a915b00740e281c7221d229e00b81209137112c1d64897803e0482442c1c5038e04822dfc68d0d1e0d342df876690e7218c25e86b709360a4c15d85e901ad218e25e82af0d6d21668248880908f19141f1483b8c3e1864349868d09861ada41cc0110c6214044fc913309ca139c20a85d9077906c62f281b0905f1564413c5e10c2920661b085df02e606ca388c7111765205e2ae873e813b156404e48158a0614f2405c34906860b0a402c5af21fa0ca40c447fd88c2431a3fdc7fb00f201f448c47fb938e01ec47f45f3843e19642f981f68cc319848b447f983261fde00b811e8fdf11c45bb47d98b7a139a3e9c5b30b72139a3e8c0ab014a0acc08047cf8c0606543e6c4fd0f93049c0908317221501160228c368f8f011459b43bd808a0ef20c1c04503051f0e022912e8f5301148a2472f808a1cba30ac0450c290e6602283988f3f249c1e4479d84f62ba23c5c44b0f1311dc22245ff8bfe292a3c3cae715d21d14570449f893e1a923c2cb9503ad1e0e27582c70ef322e41d5474b88ee0f223a4c46305351c4e17588b48e07125422446f793ce28dc0a98b5682b326d4504815914051b9605980b10aed0cf619e81868d9b06243cb91c10fa51a562be90908cbf087c0fa464f88ee41fa325d0410c2e4304428843114be137a311c00f18d9184619482588c1b40bc85146078d7e185a2ffcb6f02a627d22f8c5830652435a2bdc42d0aa741dc3f4452da3960752259c45103c112be55d8866894f225435f849e890709c423b90d688af00b410944378d7e12bc04844298f220eaa1fdc069031a02aa1ebc3ad089602aa1e2c21704e21eea1d3d0ab21450e560118c588717086c0af4383833a0dd612c8b2f01790dce3a28a268127024c08142ff8c3a46c2166c06b08c6111213fc481034108a622581a083b7143c1e241a58a0213920cfc02d07c905c635c8a3881d72004066c85b0d45032e009865e813b138429e40918ed61c0a029c86b10e101362859132808b0114029809d0d7e067c6aa4045809a09c43c487852082411402283730d210116029809d2082411402682710c22181c1ca8383059a)))) (q (q (ReplayFast.packedGroup 6 0x3bc138818881df070c0e2817b0c02184c07780af0b9a0a045898af90ed6128c3208ce681df1b1407781c9038607140bd8c6b01ba0c9c0c58a13162606fc8e085d70fbe06a20c5c6010c2609ec3ed818b198906fe0e181c502f6072463580dd0c3e183c300861307261d1c3b58ce70c8618ec3208cc519ba1adc667849b04f62c3c0378bb713aa2c443cb84471992106c03b868907da2ae20c4c1c5125e1b140a282a501de0c8c193820903120b2405781bf0bda175c2ea89f717c61b3403b8255067f2f1c35242c987260e041474189838607140bd8189149906fe0df82098c260e4c1c086b70c7e0a2a0dfc1c3038a05ec5fc81b907260e040e381bf135a2f8c15381ab1692082414541bf838607140bd818987260e043b5828b0c86339a077c38f03860e4c0e38a2313262dc42eb835b03122dac15384b7059206a43ef91c1231e03bc0df803100661a643248a6b15c207fc12542c98386288c1c98381015e02c41478ae0831307144ed82c915661a0c3428b6f16ae16bc19f807903110b260e289db038605ec498833b00ee1a045b785af03131d8c1aa8188854b0514317892f038607140bd82c911ae0a9431286750cee24c455942c9828a24bc0e181c502f60d5c3a3862f0c260e4c1c0876b0592339c35b87310e2e0bec662828b04f6234c58886730c490d5e31786c5038607140bd8bf911c627dc312857106ae2fa22b8c1c3038a05ec0e486790cf62ea4054808518750b260e181c502f60a9430086130e8e1dac67382c90c4a0e7c1ce88e109361a5c46e42c98ae20b241278699158e19ec5f04571838607140bd867119aa0724217843108961a5c5f089f10cf601e452442c987260e04424879504aa0b2429ccbff05150b2612d81c3038a05ec0e48b1113aa19e403b8a48854b070c0e2817b16e22dac46b86250ce2335434c869721ad0516317892f038607140bd838f07120e4c1c08539198a051416485cb0e8a1e742b88575054a18943388cd5051615f413d8c3715cd15d6662839307020a2c13d8574854b187c0e181c502f6331449786010c260e4c1c0828b04f61dbc3b58ae3141a2b9c4e68ce7096e1a5c3208adf0936128c057806f054a111c03b8689154515c60e181c502f60e3c1c483930702168c2b88c3713b91e761c7838907260e041cf83a1180d15d657386830d0224c455142c9998a0e4c1c0828b0f3905160e181c502f614e4662892f0c5e2fe43078601071e0e241c98381064e0c8c3a9874d059230ac2b8857d0aea33541cf86710c4a0a2c4d4827b028a171c31e8ce70f42333a0a2c1c7130e183c1c781c90372184c1c986b71632051425b8b2916361b7c39f870f057d0b260e181c502f61d343a9853907120b244d4ccc507260e04145827b163914e60e181c502f624bc31789d9064e0c8c3a980a117f2183c300838f03720e2430983930702071c61585710afa15d466a839f0ce21894321863f0c8a339c39f86b7199e14e428f8bd917b626a415384b71653155c59449d98c5e070c0e2817b071e0e241c9838116d219c466a857d18560b1427382fb09d6339c27f86bf1992276441a844b12612da60e181c502f6183c300838f07120e4c1c08c33185615f466a839f0c4a190c3228ce7199e14e43b5851f16d130ce1d08625030a13a24ecc1c3038a05ec1c7838907260e043388cd50afa095c6158801058a46e427482eb05f6143c67389458ed61c224a1c67100d611a4223493184b607240e280a9187601ec03b89d8925f0b0c16383890c12070c0e2817b039224bc498876718660e3c1c9838105920b746158cc30d8623a2497c1c90712182449789450e8e250c0fe87669867096c0e181c502f60e3c0e4838907260e044988c331986097461d80a908d233542be8c3798560b2616182c909cd30ce1c48609039224c43b3825b1279252e27f84e69267180430984a0926324c43a68745126524c649887531295309e4568cc28fb701bc0e481c304e2035c014827b1989061e0d487db21fa061a611c60107021dd2610c6290e621992333c6290e62199a60dc27101ad1f0624287c098171dd41b9c3730e9a1d1c526437386e6288a603cc2b0afa33524e0c2710392070c23b89c0949302a461d49c181ba02d4635455588a615544e0470b8c020e0438587768e1b18041c0870d0eed270601a814690bb056c4e0452b90ce217429549f393e6054c524495b82a616bc52547e1838607140e3896d02a6256a0d5c13106021f840d54c03838607143a987470bfd2ffe17d82c497eb0cac1614be5884a131c260869097ab09740e94a03931e280a56cc3ed15b12f4e14086a2979716dc0cc4bc38bca06ca371c3190dc61d025dbc461088d263e1f284bb07cd0f1e4c783c6975b111c25c844897571d9c1a382d505852e8600a83b8973721e43f24b99897a1ada5c4c40301112e1e2c984e8861b0b0c18682c4970b118c22143398bf617f41f3833907c1236e1ae81eb11b6467a417c4b90fa613a441784e696f7003c82b4b798ffa176c2234b778c762b2a5bac63d080218ac3344b5583ae43740fc4b5384e2225259bc2dd233d2cbe013801100b9050630486130c02183c63c8075001e109460483f5028109f60e481c7001e09f402e4b238392070c1c9838101ba0364014828a93ff07240e190e092ef25dc09989fe937326e469e4af38392) (q (ReplayFast.packedGroup 6 0x626743806b0746186c41a844b031211142ed84a30c0a182c286887f0edd25164a281071d95251608389318c2e1e441d583ed0c4e3b6a497cb4b1d51243e38f86d891cb185c3c8862707560fb475c45ed8bda3ada471c5b10b72111a3bec21d0ef923862758017024e063446ece8d11b7041474f48d385da2034869810503ee086c10e8d8f1d36003c0138c8491a31c84401861711161e44044850f14420b02215c56d0855218610e8c1e90bb0eac83384309097042474f483f84b620be35386908efb0bb40fb87f303011b5e27586d68cff19fc3be8edc8cff13ac276867e8fb71f6c223481f8c36200c41a884f0896137c2b681889037157c04b481587da0f2a409c45d0889203e1d5880f17d920161f789d68fdf041c74647e3802e049c73e818d0fc3041474747dd88ee0c023edc82f0891173630d90490f2217323e7c8e50ac613923e3c5b10c291e8640682eb21a607da3cececd043a203441a90bf0896074c12d83fb0b5d022630c8299075636141f480888cff005c093818d0cfd1e5e885811e8f0f042474e4781804e10341f2477f89da1df60838e8a8edf04240838e7a8edb14dc272476383aa1b4432c4761802e049c742818d0ebf041474b474d94da0b0a2ffc4eb1cfe005c093818d0bfd1d1e0838e848e8b1bdc75c47118dee3aaa386c52115b11c2e0848e9a8def0fb439446e3843a0fb43bc46d7838e0714091469985d61c6a34bc3ef04361de2233c4670c291a267418683820a3a52340c3bd089119fe74c867b820a3a1a33cd10b0ad2157c1ef467388ee2bb2333c11f2222049a2ffc1051d2117b60838e7e8bab041463545cd879a1e2c1d645cb85e60b022d7c1091d2907ee13d9054838307040fd459f86ba2c022cec55f102915d603487c682cf1dfc0b34141803605022b8c63711b5155e00b87ce81231afc04845558d721b5a2a8c6b9150114e62308b78896318ec610448b8c76199a124c671176d013631a801f0099091e124838d048d11560378aae87f7005c1fd445380d62e121b9c06b14cd02762ec809c86af18b44d14355874220fa024c1c70091045e319811686670d8c077432586ce2f0a191c5630dc50c2e0378af2860b19144d043018c7a2bfa074c63301d106d61b781b4833f19140cf42ef9166297a152c55d0e210a8e31887ee853f18e4845429987ea0eaa113c39d22f106fe58182c083571224141883c83171afc4a241618b3e17e42ce415986860dfc13741578a520f2a0a9c8bd0fe1051e2da876682530aa41444117803209ac0f340ef8bba1dd2076c0ef01da058407680ef02ae03bc07681c3038a05744db40ed838a03b44ed80ef03862172076c0ef044e045c094832501d904a60e481c301de089c0a9890f038a1e043be81bf14961a043418a37015201e45f941178392070c077822702a6243c15381bf038a0a7c0ac867f0cee0a6450988d104121892076c1c301de089c0a987e1038a0e2430480ed0a9615442ab8a451486062c385811718061b743b340ed838603bc11381530fc20714076830106160c1450f818b14321c3408b8c030712182436f876681db07240e180ef044e054c48783330fc2183c0dc81c50c2644e41bc84530aaa28b415180ed0356207c4ad85ad0b521bdc0a38a430d0200c41d781bf084a192409441ab81de089c0a981c3145a02bc0e180ef044e054c30081c50c260e042458a3d09460f3c52285d10eea045a076c1b9044e0ccc89c82a3103647040e481c301de054c4878601038a0e04076807700f2056437b8689181606aa151c1c9038603bc1138153121e0ccc0e284b1096e1bdc0df86810d0a06ac0ac80771009089e07781c302a2288a094c2a7096e04a20fdc4b100f220744258454837f070c0e289f102a6291a0c5c0ef03162db20d5c0ef038607142ff418b838607144f9418980d6111a0c3c25d11d10516225883481df05140e181c502f618041c4860907021dd449780ef0ece338435d8187031206ac3c38753031506ae300838f0392070c1c4861307260e041408c6b01ba1f6c66a849b0afa30ac0d4c53709d106260e181c502f6339c3b5818903171e1c3a68b1c8313070c0e2817b19ce1dac1c781c907120e4c1c089c1050209ec6358cc501ba1f6c014818b19aa085406b82110afa0bac0338c2b187613a4161850f22421c240428bc4830f070c0e2817b19c21aec0c38ce70ed62c4c4e0828120fe31ac3ed8cd4830f070c0e2817b19c2070c0e2817b0312061c589418983120a043f14189838607140bd876d0ede2fe40dc81c703121e1c511899316de0a6413d87610356331417d8b308313070c0e2817b0e8e2c440c3c27b17fe33120a2c1c3038a05ec1c4860907260e04611892f01de1d9c0c481870ea60a3c3b580af028a339a0c3c323064e070c0e2817b19c2183c1c781c7030e339c39e81a90e9a1d7c1b989ad17ce155c1388bf903720e4c1c0828f094e02bc2ea84ab10c106a60e181c502f6339c0e389b317e21c84185839307020a2c0e389b317f206e40f682c503f62a8401982a3044d06260e181c502f6308c0778ce10d76173a0c3c393070214e20a2c6f303860e2430483930702071c3b480ef0ece051419387471356292c2eb81a90fba204c14581ed05f62d1c18082ee828b070c0e2817b19c2288c4ed8b6f06b6175c2d78761030d03be0a2892f054a) (ReplayFast.packedGroup 6 0xb1c497881f0b5626c629688a7843a086c6c7481f9d761d7c75c47a9831a04823a2c4e50a5e14cc273861b00d6161c25a88130d120714453468980d6119c30a848d088916ae03584b58c3a12d207dc0fb0941043e75d84ed1d6d02ae0518a770155020e044810f103e01a434485ab0e8a13ac272881f00d21ea42d5874509d61394273881f0c4e176404189b10a81020e00380170abe156c090808300b926c630c853105f6218416283330e2d218618c8740903f16ac3a284eb09ca187400b800d004a204c090818d0d1216ac3a284eb002e139430e800d004a204c090818d0f53143c3d44813862e1dfa3d4c3a30c2e41241e583ef17fa04146bf477f8abe442a3b0c4a308891d1616386270e8a3a947678ecd0ebf1944438469787ea1a5a3a2c62713f616aa371ceab1b061ab68b882988d2f088c3bc467f838a072405145ab858e16ac27587e30f52189c3bf8edb1d0e0fb400b861d020a3a6428e818d004a04846c6813f0446075402085cd8f4e1fa22d5c95b0c4e1d84430452585f6083a257c21703a9043e04482c7021e12bc2d585250c4e13ac273856d09ca143c56c86171daa41241e583a52121149627584e50a1e0b1c2e6852509d613942878aed08ee413a2e6cea50c4e2b6475544af81120b1c25785ab9d4a149675986270e223b32257c10f01120b1c257881f0c4e1d1437186971b1e145641a8871089642540eb825b0a2a01a474d81051d11145600780ab1d1204140c68e9a895f0224163806b0ebe189c57684770cfe14543718c8b190e12bc744451591423ae2257c83510e2185c84a906510d617340ea83ab0db21b6c29485150a4a08641f586ad0b5612ba3afc62715da1d7c755410f81120b1c08787e30c4e1e763ce84ed1d6e1c4476d479d9d763b84388c21d0a5919fe75d8ee1043a0fb44d881d4821f0224313810f1d4a3acc3ce8eca821f189c163810f0ec23adc3718eda821f189c38840898112043c27586d713ba21fc33f89c109ca204c2998a1e814f03ec0534195832a02aa510c4770609277627580970cfe277427247a99d9e13b476545af8c161502233c45d08cd0d6624985330671043e04485af06b2005c4d689c1005a28343d485330c2a1874006806b0a6e143c28e861905860b041788a1305d6189c236826d1432287c401861711161e441d583e907c612fc054810f144227dc0828e9d1d36060474f4a21880e017250fc59b09cd28667568eab14723aba509c35d1425283630c8a0c94270d7c48c4a0d8a5e2b142724797868e1d9a1acc5af01120d6427284f705820bc43cb86890c4e27ea3cbc017031a188c3cb49fb8c2e1e441d583ed07de3a246c781050c463a6a4fbce8b1d123a346bf89f184462aea1acc9f109c20d64313850f08560b0417588030c2e222c3c883ab13f60fb44fb8e8893f73b3c76881811d9927de1f681051d350d6600b8069031a05f40bc811f06c20d624f9c5832121209e2248bad104d27c604b89dd89ce157c2ec842b0a81276e1af821493b300941094623804a188a4eac7670d21273623f887a9383005c27e8195024d26b60e381c5023d1ea6016861909ca0c144c784e909fa2b142ed87a90c2a071c08f49878a5e10240cf481b86da1dd2136c26d04ca0e622d7c0890b5e1864215881b12630fa439448e187d2067a40dc02d033e0f8c2f0853d0ab2206a2d7c5af12623b2a430c6f71db516be044861d0ec2189c30b8ecd0f220a646c480250a3a16ba3b0c627020e261a3afc4771141194684a906510d607541d586510db117fe152866c88570bec160418982123a3a044c08909d6062433f89ad0bfe3aec76b88030c2e222c824907708563b3c272850f0a6e3b9474582ed031510ae275847f15f60f2428783a50856138a2ffc5ff0ec213ac40690d309ca14dc470887f138221843af49c19cf626de13d8aee90c313ac273856d0fae21e40829091074a21843138e888ebf1d7c74249b39d22041473f476189d621fc3448617209213942878afb0ec126b633f818909d63a847568ea71966143c4018617111641dc273856d0c4e10c4755847f1d4a14dc7578e7d05da06023f1cead09da3aa20c4c6d709d6062433f87e3102701ac30e861b002e1394093800d0a6614bc0ca83db102618523f1c7e309d6185c406904921a61394287862715da11dc1e68ecd11cb09ec08947e380d61b5c275861b1d7613b475b801709ca025c09384e70a1e157c0ca858d0c2a11742228477091a413c759418989d61f8a044c18911ca26b404448d18436332a044cebb0c4e3ae430b8791011214dc4688ebc91cb23944d6d041208a0b0c190902c91cb2394759481f9d4e185c3c8881f1d4a189c75582991b06003c0138c6d13573a3c0828e7c93530ca481649a386ba0cba4d0c4f709c9264e4fd871a928b0fbc1d541898bda06244a28993101a434c3138edb043a2fec16049939326041c31386170f22187474482991afe009c28e81091cf5264e0838e830c4e261e30b879107560fb474449458c3a18647548ea7128a3a940838af70c9615fc28e8e8e928b3a9c40fc617209211fc1e4862707da3aaa0c4c189128a3a1c49785ed1d16186440f8617101a136486982c101360bac01381f7043635fa4a2c5ed125e06240358107101a434c30e8017001a0b0401382eb1b1a086c0fb4189928a06224adcb3d1d95))) (q (ReplayFast.packedGroup 6 0x210c5f9c85b11292fc67568f03033a3d225f5c76b1e952fa623b87fc97cf14fc29e855b07c52f860bb836786ce0b122f4c0d70bd2036a5efc5c303312f6e00082dd05822f662b882c2978b1394000863507792f0e1b282af0731159e2b3873a976f029425f80c70fa12ea6347868b173b0d3c5c2c5bb0ecd1f6e30f87da96f315644134b718b6215642ec8614877b0ef48994b6f94e61bba5b6c451085d0ef61df83bd09cd2dae2ee84e8934b44cc1dd855913492da62028beb0cc92d5e23183ba96930634055438b87de0e2a1a4c0690691020e03a80828193191406440cb804a032a39bc63d0e6d0016316800491eb18a447a4af38c522bca29cc6710a7122de00a88b68f0318f43c04b47801e03cc011805e895f12bc3354b3f873e00ac4294b31833605da594c18d02ed2c7605e856d0642066c0bf4b1b873a41c258cc62f044d2c4e42a8298807f0fd4111803e962310343354b0f8c4e18fc1808781081a08ec2f08b3f0cd5276631f823b13b1032601680c894b308fc4efc01303d10016002800914b11a06037849500561a02064c301081a08ec00880c885430e7c1504777892a277a351c6a3209640bc1e4877703e92c067e6863f20192bfe1f6821d02bd2be62ac871a95ef19c42e34a598c7e2962579c7310dd11d5e3b5875681930844064805e95cf12fc15b810095c7178c3b84ae18ed6097a3bbc21720d90dbe1b7877680c3018402e82b704891a8e35386a295bf096c347460d8c1a208a563c45104ba1e4a385c2c70e161bba55cd0a70ddd2ace2f187748e6f102439b86648d030f8c34083e6925324a438a49b78fae40bc4db4a658e3e2992557c8031167222c0c540cb9166032a551c44b08852a8639886ee8d030c2c24a868115612a06398871494ef160c2174a6d8f6602ea2c5c6bf20290d2623386150b16110a065c3490f7a08bc065821303d20aa41b28b03073129665ef823103d229640f34a6b9606011240bc6f10dd20c6440b4a6787d20f8252fc6bf1e69294635f8f7c81d709ec075902c949b020c6fc479d8c4e1e724e5c8610e3511ce1f489ca88db11b42394a4b8c5e39c2524c96914a1291e3178eba948718bc3138ee0947b14dc1f344998c5e189c80544918932124430a4a398fd225a63c8907712d20ea251bc48520fd28b63178fd2838316b40e04113843a09ec0894a238892288c2224197832e048a494c71b06d224a2511c433108e0ef4182431386261d0250fc3610365286631886331f291b8e31886e293f718cc31786271f6927de31786271e6d277631786271fb904361f6810c938318bc313901c9363189c7b9499d8c4e18bc80b49238f5e1fa23a5c74b2111243e824810c91a718cc3188e34914f18bc3138e748bd317a40d948858c4e18bc7bf482f843a2f5240fc21d02272674089475f8ebe21c2184c05b061201823f1c86b121d194e31986528f3b18cc78047898c62384a3c3c6271c951d8e88283c88ebf41943cc438389120a041c146db87de1b6a3a2c44b0f120f22388c28109122362385c71f0cb11b8e31786271fed038e07180ba8db7305c49146ad84220854187824c8d13088c3b146538c62189c7cc464b87de0f222d5c3f504462dfa25ac05d173a016a1b5c5f90c0a126a17fc3ef10f5054e3518153022509f617d871a828b14841e6410f86d606ca086c5210795026e75686bd1d5102261cc91410c1e14ea041c0890106043c04d8627002e09f430c802d16060b1c16b810d028909f60168a0d058e0e8c30c819f060a1394274898f14060fa427584fd022a176c30a81c918de016c10b8778828b005c01683a31232084c162821705560934509839904fa31bc44283e909d61de2086c09b0a6e143c3138619005a2c0c30e801705ae147417f82eb05ee0af450c84b504da0e640a284eb09ce04342ab8ac2821b005c07c823300b6017c08683bd015105162998537005a187428e8627141a0b1c0a285570c2a11b435986910eba21c44fb886b0db6041474e4145802e03e4119805b021a051405444b581da0274442447388e618520a0c5db2119026e25a802d028201a404d8619058e16ac74c8871101a42543ca81d5042e084413886108b5713b43c3457f8a1e0c1225ac14100d2026c31382c70ede3b743af8eda813718640168ea90fc6026c753857f0fc6189c25a86e281373ab430c802d128615b404d86168aab0fa423b88468a2b0fa4287819e828300b430e8b40821f020c04482c70c4e043c0a0851509d61394273850f0a6e15b42d585550e22139429b86271dc6234c74445558c4e3aec75c8eb51d7a1c8443888e9212221a4435825b08960e942aa86530eba20ba2d5cea11d5a3aac7578e7d05da28e228ac0890c4e0b1c32586890b561c4428a45ab8c4e26c20a0c62700d611a457685ab096a12340e28c8902821f42344c627058e207a325c089021e020c31382c70c323ab46378eab0d5a360c0138a0d10c221c443585511d5e14dc38a84e509d20f9c4c785b122ad16ae30d8aed1286161c3a2849309ee1a22087c0890c4e0b1c087879d0fc5043e04480830c4e0b1c087881f0b5601a4438909503aa08743858eda8b57189c16388a6821f0224041810f0c4e18647548eab1d4e1ab46c18027096a15fe0348e8f0afe192a087c627058e01ac2d587e3021e229e438909503aa12d445345ab8c4e) (q (ReplayFast.packedGroup 6 0xe3c0e48393038e092c1228027002601720d0c1c90341282e0828cc892ef070c0e3897692ff32542948ce68267070c0e38a0b12fe04cc41e4ced99da3032670c4a71aa531ee15e89ac955322b467d4aa58436075252bd0cf03f128ce0e181c518f5273e12e910c9223273c6708d1a806b295c488803512e9274e419888b0301273e10d821f19fd2456072825d122923ce47990e48cfb097458645ef84ba1e1221cc39f0872446a058c1c90386071433e85ef01622a9403b89ce816302c405a8a32924b07240e289d3124a01dc5544d058ada10bc21884770cf9340e4218849205e34063ca8cfda1462a6c8724ab58c621a4a094c1c9038a19fc09480a493c340ec04a49358446244a3fdc1c9038a1fec4f0893500ee2ad266ac5530151225e0e281c70a02225a669c46104490ed61da84e6966b18fc5654ae18ada05e248dc40110dd23f603881768cfb07240e1867d123623f403e8907016e245247ec1c90386071447e80b711f5246e0e181c500f602cc03c89b48cfb240c03c867c920707240e2891b00fa240a515c38f07120e4c1c08c0518960fbc8a14a1b8c02070c0e2860900160e844cbc59502f1262635f8ae0827b070c0e381351312259409e8996826b04d459a8133143504d609a8131145531ee0368178983b0a0425341df890a077a604c5210a5235724e8ccd3195906164e881851a45083e118863f041d1e4e225879293a3061469783f3183926f654788f3a062428a343ccd5020a32b201bc039006e23ca33ec1c3038a274405889bc8cc318041c4860907020cbc2cd80ec8aa722b4046427f8c0218242ca41cf891234e423f848518f506860e3805d0cc2016a04fc7e90fce41dc8228c09086102360468393071209bc0e481c5123e0e4c1c4826f00d21804304859b0d0902361c9838904de096c2258b7f0cfa1a1c04f808d08e233c469381a1183a33f4683821b039e2c6c13f41cf9a4e340419080ed058615b4163842f0aa6073a680cd231a4e11fc8864cfd96fe0e4c1c4826f08e2096c225867d0d0e023469381c3038a089c6528cbb1a46041463b8cc9090241340bb41a18c1e072430981c703420094113805d00b608ec20d41a19a4e0684011827f8f8231da0d0c38f03920e4c0e3805d00b60fa4122840d1a4609fc0d08c7708ee27fa67ccceb002233d2675cceb198533d60e281c7135a048416384eb0f1933ce24483cc99df0b1c8784ced820e30a2675c1051931338e16f82c099c3088c10f8cec99bf041c62a4cdb8c02184c31e84a299af041c6414b15803a2c52645cd0b183201946394b7f82522642429c39f10a52c5617489ac93230e4c1c48983915a09ba342c0ed0c1e18040e183890c260e044c84129915a04a20c2cb15185a0fbc6a1406589120fbc0e481c300c904a6046809f030a112c23486870d0a04a20c2c3a304b6112c3098609084e11d4135867d0d0e027c0468983191606145bf8cbb8c0207240e186130052126c06c4185991606143108009084e180430983930702126c591828f0422085c0e987e90fce41dc822842f1813095c2b6832101d9061664584270c02184c312849b1646061465d8c09020e334e3e08c66997713a465bc4e50ada13ac8344c098f82320a4c8c575065d260e30486130746109c23a808d013e09ac22584270c0207240e1861307260e04145898301ae0374015849a9307096c5bf898313212dfe3e08c6e93231f046048c7304f619324c1c25b096a009c01189830f8231ea4c1c7c118e609ec23f85768253096c30081c30c260e040e38cf7132232b425a8025004e008c6878d39025231fc24e82790912260c0958a10896b07240e384b4932333dc4c88b7f19170e7488a4b7f984a0e8c3078613083a34e41f78b7f042e088c54a8d4c9323309467b838f0726090c687899107d20fd41f78d4d191634e2653c5050a12185252cc62d14b1214e011885299470d8c19742cf859e0b0264dc62b0cd5325e2f0853c94e7158c5394c938a1618d43774c8f8c861c6a646c3ed13ad0d9e228906886c30d841b34c8b8c7a19a2574c2fb15d210aa292c6430a49322627484e70ab217842a04c878c860bec63e4c858bb2139a640c215004a093263ec2130556085263cc233050a1eea63ac347065d31c618b82c098db157c2b284e498d3409c5fd855d8aba2182632c2b7020516ee2ac85bb0c290d361a687668b0331947b385811ff931962be85831ed12c7e1cf8b1e87f30f0c1fc4c638c32187c3454c61856209ba62ec4c508e93146159826e82d705ac0064c4d86ba0bf25ecc63903cd1fae01185c88e5b1fac396481185ba2f623bfc6450195153e15e84e909ce046c0bd817d00da233219ac4e102da048c181c3110efd0b2e188910a853b08741f68b97079221ec41688372096169484a886921a6075432c81f7066a0c0c2a786d10596204414e84f109af135c3eb419580d619fc30a8467032931261798c4585a20b02620c4eb02492a86314850309ce139455085d916de150261bc11f024a16f40cc4ad185f62b42619c63d0c4930ae10d90de9847308c2c085831fd5308e7af857d1eb930866108f450afa3d0a610c5830b023e9a60bcc171ea6160c7e74c178b0215f47a84b7991c62de2605c5b30866166a603c5b30b35079616e863703c9300e31f883a97f70bec321871c91630b1445882c297f3) (ReplayFast.packedGroup 6 0x18240d183f705fe346c2a982c307260e0421e8c4718ee349c12e808d058e12a656d8840887b0bfc300860903460b1c2b6843d189e30d416f8c5f0d7628da21ec2ff0ada09740eb87e920ee2db463f86010c12068c309887d07a10fde19080ed0592180430481a30b3601bc21e83210586016c08282c7187631ac61383d187120e4c0e5825d04de075c05887e704e22a9a164c32105860b1c16280ed0c02070c0e2860902ee166c05b88ad07ee0b2417d84a91876339c12e86bf11d10b260e181c5064205dc16488ad07ee182430080ed07a2166a25ad0bb151d12a6082805a87a30c8416288ad016e070c0e2817705d60b0c16383d0830b184c307841d00b6192410e818512ee29d21fbc32919850f4602d83d1020a097461d43d184f6016c0828cc516aa330a164c32919890826076860103860714304859911fa16520f8c1c3038a05e20dcc05b0386071c0738a1d0256262a073c05b0386071c09b812d12cd02d6008892c811319c4349405b80b60222046c28f1a0902260468cad0112112c0e481c5194a114466a8c38811b023402dc05b1972142c02d8cb90c6a022422589f8811b039c0378c67011a30e4044844b07120e4c16480b5130602c205ac0e700de0234338839f0c02184c05a84a281cf016c65c862f0ce20e7c0738c670c4a0234044844b00b632e431786710392070c1c48393162a0b7c13789ad0d1e000410480d681cf023461c80890896329407386010c2602bc25180af0112112c0468c39194a19c4073839f0169050e1908876816b016c65c862f044e189466d83d1016902de0e481c500d6247a044c0891872016c65c81c903862c5464c825d05be0b0c4d680b70642000c0008011104a30343d6904514d2094460d8c66816f07140e389ad0246007c27583ad194902d667f891281130224656808d8392071404c806b194a005c0944089884e154c02d8cb90386071433080890d0a30e40bc8003011a109c330808914662742044c4270cc2154c30081c90386071430481c70ada10bc420884921261e5405b81771a36000c00381a318ce30e4044825d04aa29a403f8c0d0dca02d425a8a05140e329445b83f68113016c0448cb8816f016c65c86610aa607240e1832102ea095c12c82710502319c06b80010cfe30e4046c25d011329fc64c405b811a022461c8017058e07240e281c7016e001c034806b192a32b42a980a90896048427581091962225c65288ad193243c483482170ada016c07684e912120af40a140b783920714094867f1a22329204fc3210f09022636b808918ce0234163809f192a04246588897016e01bc0448c67011a0b1c03a86c5013e32540848cb1112e02dc1858d2303e206e423b8ca9194a0e84225867108662e5c6448cb50c4e16820f8c1c9038627fc06e80d9181a09c40148c2b193d06e61c486130c120e4c3b386710d261a4431386b682a326ec03b8a04816f329464a81cb00ea070c0e283890c2618241c98cad08ea114405b8151137601dc1378a0482a332b464a815b02ba2b1a05bc1c9038607140a8409f80da06e2044c075011a0b1c0e481c307120e4c044809f115a3264137825d03ae241c3f380b7154d054648081511215039e22890c71959027e456808d058e326407381b900e20974656809f03ad039e64c808d058e325407381d70fce411404a41b9838607140bb83210bdd050e0f88c9e811307140e380e5181a00440908089011a13ac0728c0d00220b1c0e481c7116e009c652805b00ba085c1f487790dad022604488ad01cf097464c40898112023427580e5181a004405782c70c02072430981c701ce14046528143089619c44568c9903ae1fa43c883ab07d20174003876081cf039c6838089073e03946068011015e01d40e2838907260e04038892d193e22b464c826f0512097413c89c481cf022407280af0c02184c03b80790946039a0a1cc0d0022050a073cc0d0022039c64a810919621404652814399ea1b5a073c6c50c1e182417f80710ffa1432044c08d01ca303407380af058e18041c781c90712184c1c98381038e32b449a88b70a0232a424e80890902050c03b8079085a210484a88ad03ae32620a1ccb1195a2fdc30081b9038a18240e3895713d614642a581430952219c2b7859513d9341e6588109192924d6656808d09d603946068011015e01d416386010392070c0e286130c12071c652847508a21b5c67a90f100ee085c4dd805b0166009c24e89e48daf22b464c42ff8386071468c408d811a00744d6408d9a1a1b5c0468d09187219c422582ff18ce1b14307838f03920e2430483930702326468f89ad002230343b380e50d26189c814824d17ca341c49a4d1f9a123482046c44b194a07240e28cad08a230e405480e901191b5e17f8c670dae34346528d09187226b41d68011003a20946068c990f5a097453442ff8dae343468f8ca50392070c4d680030002004406c8c0d08ee34942288cad06160bfc6544d25875a208c412904b2182192c654830b085a32b2691c1cb1a430e241c9826e9a3f342461c4d1b8386071468d4d1d8aa6445a68dc06d02ed34662c9807102f1344604c85529a1b007c4d64d09802e26b266cc107020a3362489c1c9038e018c1c7838907260e046068c9f205230e46338d07043e03944894d07871e0e241c98381181a40a41fa8ca499ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf44032c89700730614032863d071e19141c9864107020bf41608039010a2dfc30986190d6e068421c4065807204a40428b7f0c1e180430981950252019417f82090642053c01c808516fe016c30781c90c26071c09e841b020e0fdc3c78d57155211241f6825d00c60544110897b006630a2224c065025201c41cf838f072622b412680b5048904f601c81850c3206840428b7f071e07241c081c70c7618fc17e82c1027a1124031865b087111260c2838f070218fc31d82fd058218640d08039010a2dfc32e843985be16fa09ec1850c7e0e3c1c0863b05fa01941c980390252070c0e2807102f210cc591828f010a0bfc300860f0a76053c5bf805b0c26107409e8c8b145609ec492810718121e3a0c2c12903420e7c88d86090c2600e409481c3038a0194038817908660bfc10481a1073e016c3078601071e0e4c0e388ad0c4a18bc28681210246000400882bd084a093410983e3020e1de429d8d57030a33ea184c07103e10686338812880cb016c0828129007211a4032830b010a112c6358c3b115a33ac0d08cdd06120ea441187a5007e304412e8cf8861307240e383e907ea2cbc60841a1825219c4032839f0c7a446a032c05b020a021401c844b00b6183c0e18613038e333c0328cdd08361e641f6882320960f2c09c812f12c901962a58ccf02520e7c042860f0c260e4c1c086710612000c003806f18d606841478c11083a0192184c129007211a4338854b0726071c224843913fe15bc012823b00220c222b7c1290ce20e7c1c48381223618ec19788b08873021466781290072254c2b7897f0c7610e22b7c0850072112c43a83ca8443088402d454b807204a4219843500b60e7c31385a1191233620cac017032904a62a586090c2600e423a8085002e04a403381c7038a048427581c916fe445c225805b075a209408290c118d61214216454b838a1824309803908ea005c04281c916fe445c3434085810a152c62380170aa6152c623805b0392071488b8a0a8a971824309803900ea021423a44838a060b7c378443d842e2f521e8ccd900b50b2666f805a816702cc0e481c3038a0b244dd807712150b260e481c3038a01f403d88fa825b041c02d40e78022214a046c05b0392070c0e281c7026e04b404680e6816f259c046c8ed00f2253201cc1c9038a00e40468c47015202dc2a9408d807202342a9805b0392071c4568cf104ba02cc095843d11e102ce0e481c3038a28144da8079120d02c602d81c9038a071c059856f0256152c478408d8072021602d8107020a34ac17f8cc8807302340e481c3059202142a98661143600e40588c7f00da0f448ac80d901ae09c412c87ff212a004423b8c2504e222b467b825d03ae2c341638d0f085633821e8c60f0c2600ac0118d39083a1aa461240b18cc2154c22883d1090610b40dc884901621e5487344838392070c23b8483146603742b6827121aa2db2241c25d0dc90f4602d81c3038e25f40958a04837307240e2893b157e01dc4f240b18cc207240e189331a3601b406b800118f606e201cc0850aa60b2404686010c2602bc01c8271094202c20a8c25d172a2f5201cc55300ea07240e281c704b2120c40387ff08ee1e4484a8151115a33dc12e83d117aa0b1c4d68123002213ac61283ab01ca00e447841518386071422881508907016c0e281c704b20dd4400812b219a02ec21e807b0d0910f60e281c712a201e44be4085859201d4046805b07260e040e3839f087a021412c8801219a175423b876106ea041405d89910256039408388ad09060bfc0388aa91852097405a828912f1175636b867100b6111403885d48daf0e4c1c0828f0f590216138843d0592023404286d68f5b01d44c880b08daf01d402d8107020a264445680b10dae120e661825d172a120a3c7cd3d05fe333a3bcc05b020e041468a82ff19891d8621e805b020a041c63586d785fe320a354c3ef0ff50216138843d0592180430983810eea128c140827b18e6246417d8c910ed622b403a81c9038a0e241c9826f18de021412e8ac08a9701f4475443d8592023430781c90386184c037830b087a09c406e80d708ee00a4011841d04f6342c60c83ef0ff60f2412d878e887b152c185805b020e04144dc843c8a9709643ff9095100e1e4402d81c5038e041c08288ad09060bfc554825d03ae0b1c4d68123002213ac4a28c2889070e241c0832f19860b0c12e889c887b0e241c080ed14660cba164c08d059210f461a83f70906312c0e481c30cc2313c0368a33197615b4621854b04e2037406b8477004610c4515906a8a97312c02d90d704b211dc40089ff209640bc51581f902760f2a241c1c903860c2c0158661189e01b451980d901ae15b4241443d83920714054843d0aa50b2604682c90f2a19ba164c2c9087b02dc1fbc05b020e041462a82ff18750b2642480af039207142a986610152313c4738c4f105618040e481c3038a184c0e3856d0afa05e462a8003000e139c27583ab07d201746028a2b0532316c31e86a8811b1804304832101da0b240d1808d07ee22b461f43f7864208241fb82ff1a36023421e85530a96114436b86e5915a31ba36bc1c3038a05462b781510ade016c0e281c702561b94342c07712a915be02d81c90386071c485812b11ed152e4568cf6887b22b4678408d864203b410482c90c02) (ReplayFast.packedGroup 6 0x1b96140904684c3164c13084e88daf16245c646cfa0962bea029c0530db11b36280876c80fb01f427446a99e6214dc790469587da22fc3cc4687a1320482342c61707e62d32130c61b0b2601c4130467f831a2eda331c4e50b0e03522e1c4e904c309842734199868e170c0cc801102d1040615c830f011903c68e080f0808f132402381008aa7156c1e785528cc30dec1c3828e855b0ab407f465d8882110c30d8003077d0c76315891b21622dd4000831d159e2b7232dc3bf0f960eda30ac35d0251184e160835d058500e601c8bd68c1f140c272456b857215aa304c54d074a44aa2b5c663138515a618f856b2215012e02585688c0316e426080b08bbf14d427445d585023ada2e8c34106be02322ddc6c30d2916b6361857d20fd16a640981208b3f00040ea83ab058e310205bc7fd0c62092405b8cd28aeb13d405845718c36187c56b456f87a6154e25d84228a9711fc13d90d68a271b045d28bec893b2b940fc424f89fe093a248c4bf18c90de620280b0860f15845be4297860e0a5c367872c867b0cf41bc446d803e140417f43398bb60ce2233c645060a263c2ed80b08893176c2d884f5038602c405b8afc87ef0fbc240885c877b09740eb43b38bbe179427443af890a2fe4218425f8d7e1dac194827b04bd08de119823701190e6625c840f07750506272814109d10e4e27f82fe871f1034013805e8267007409943898d86294217fc2ff09c90e0686881f486930b141608a130682023219dc21f1575076e0ed84e4807300e4408430980722f6a17fc03907790b2601c8a6a851300e44d2427f8072329a136c0390b75098e01c8bc284c300e45bc42558072209a127c0391789082601c87da83e300e45b841cf80722b42002c0390009072601c846c838f00e41a441c58072288a0e1c0390921070601c8466837300e413641a3807209820d0c0390b3d060e01c826282ef00e45694133807215c2096c039107104a601c88b8808b00e402240d58072060a05bc0390f8502ce01c872e816300e430a408d80720e62042c4ed20d101f601c861907ce176c4c784e5141a1f1a03dc2eb0a1e060203cc45900f2000c222407987fa116422283bb000e2f2203bc03908c218c410383b7000610041ff83fd0a72092430a85b50d161a4c15a89c280cb22f4822848905022f4c12a86a715bd016e03681ad20a500e60e281c90072021402d801b0132347202dc039112e016c083808500ca01b4003800300f201dc2258039039207140e38aa91906047c090825d058e0ebc02e8c2903ae248c534406580ee021401c81c3038a05e4032846104fd01e603c805a80ef00e403e8077112e04a203cc06519bd01de01c8897059201dc03e80850c1e18040e481c3038a01ec17f853b011a02c40d18a35137e01e448640b18392070c0e281c7016d02360e481c7011a112447c81c5038e256403c899e811b04ac02d407b8c02184c2a9849d039e01ea03bc05b020e00e403b889718a901de06a807d078201dc2b6808d0aa602cc30086130162128403d40d580fa04b40328c82811b0c24042407d810a070c0e2806d02f201f4032827e80f707140dc890300f601e44e4407d810a01b40e181c502ee0214036807d0ada2c8c23b81a1000200a406a807700b60fdc046877918f609ec09941a1810a00e4076c01f163d01f60f8808480ef01f401c805b00ee041c44b8d3c80ef016c097850f03420c1423b808501da01c42a9806d00d207240e181c5038e11244a6896d11da257c0ba807712c630d4104824f1191068604280ed00e2154c01c850f000e2b7403680690006071c0e488b7071e07141c983810512092c5ec81a10676068e097805a81db016c09786010c2603b40e084a103450cee4a788ef12e625d44ae8077162d068e2a981c70072072445b850f010a070c0e2839307020c141448179067613940d18439071200041d983e0887318f487a438980720e3c0e481c3038a0e4c0e3824b17b206844a788ef12e621b421c433b83860714042827f02f1070604281c3038a05dc0e281c700b6070c19d81c1027225320e0c3330072016c2308139010a0bfc01c81c503920264213805b071e070c1c483930702071c476897112ce1dec2e880790382144c61844498272016a19dc24900710c2e31c88ce81db07240e1802b0072143c56e861307261adc06b830b015e016c09c80ec841310c462740ed8386071c4b781c90386071c47681c5129a02140a7803907260e042a9828b12be067c03b833b0d9a16a42d6896b075e259a03ec05b010a053c076807d020e1e3a03ec08501da0bfc01c81c5039202640e388b7061604a41fb8ced00fa039401c805b0392070c0e283890726071c104812d1552007c08f88ad04ba0af413789170262241a1fbc039038a072404c83f680fb021417f830b025203940e281c7039223ac01c8099132223c403e846111ed03b601c889701d9068e01c86010c12006c0d1867e887301dc61a40ed838e00e40e486010c1e03b429d88b70c12165404281c30c2628cc2ba8553025204b462a8c291552039412e891c8253335c02d40ed8c0218242ca81c7134e016c0e18a4502622d0c07682bd02510f4631884610ffa000c1dd4221802a214a0d0c911185a305410e8c18832b001c02e4145974a05120c2c47f104104f623086710d1504a66868038810b)) (q (ReplayFast.packedGroup 6 0xb8c0a649db84460752370c6e10ab9141e2838b6e89af0fb426b48b9861e22e233fc0690cfd22de24288b680b717f402d496185f631a214fc29f12c123ee00e88fa9203100c48047cf8c5e1f3a125c37d0495012e285804a88cf00b423349d1865a2f824e4c35f030526ee18a89ba89a70e7c26940938982024a462c01711890836014820c8eff004c3bf413385d204ca03bc67100ed04f6318813c91ff0b7c649486d80362d5a431c5db1815032e00980ca8c2b0c3c30a45b38b6621b2300c5610c011e5e2da87968bd718fc47f436f8bd60dba2f1c6bf155d09ae38d85e30e2d03a6238826b053e03a2185c86312e50a7e1858021040e0a7c55e856b0d21224e1cd8892873318f41cc49c592ce07c207ec24d048e0c3c48c405d81fa0172467c4bd0941132e26588ce82ef156c26480b081ff09ec75840fd8162157c07f80fd056e05da145c38705151cce12e873287f3151c1fc49bf86be01124ddc2b122611ade15a86b6937316cc2ec80b0936b18246eb821d1b8926b62448c1c934f190429b83de934b2d34303499f9276163c058499188560bec32189568e330b0427484e50e321c7431d8322931717642a086030b3516a62d484e485a70b4c16c808c928f003c58d409785be0b0c30785030142048c04b89470b6e423a4c1c02b0c8228f23abc6bf0ead25f6230863119a615841df427f8c6211843fe853904fd124e249848d0162158c18f45f38cde0a045f9880084ff27e45a784bb04fd172e1f685f289a701ac00c811722ee0dca11ec4851cfd068e04681a3047a078a256c4d30959135616985ca89a70e843618f0c895b0e84786839b1e0e0e74784839f1e16327465081091dd2185c824879112fa135427684d320fe42441e5847d095925f61cd8f07073e3c2c00583ad089611444be8e11061a06341fd8be1037125fe174909a92fb0c841d08f0d0d860e6c783839f1e16114470883fb04b617d24bdc82b217e208c817897983ee25de1c881d492eb09e482f8a8e92e700b4322821088a7164422948c5831a445a39bc59300e2110c249848d09ce13a40be85590b7a02c2399c055206242b218ec63d080218ac33287370e66158c18e459f918a225209fc7a3212a4194020813f0b3d0e66200839880cb1224001867119a611841f48065141125c63a786a492df1d4c35244d7879221ec82584d6821f036408780da92db000c1c9c635072525ae6408244832b000c0ca484d801218841ae89da8c1336ec7cc821f1f0917de0ab85a5a092181a256c4ad0b4a18220b1c5a50a9a17dc42681628127013c04949678bfa182c29d46cf8d9e210a4b2c459016124b64968cc692c7158c19190a705811c6616283330e31257e398861b0c3e12c433582b904852576361887092b30b044abc5d105892556130846c92a719c41aa49518b1a253e33885c280f3123403c47cf8c4e187430d8619054a1f3a492c71b0e2e0d8c55945d198fa085458185d086830d040168645142631f4492494d8c5611b2094c62d003a04a23fbc18d0fed251e270816d024524ee27484e7126b14cc27c80b09267007c31c892d85b604a4160492596060232491c5690ddd247e466817e923b1864377491b8976132406c49178c2e12242a2491385da0742433c42b05f60b141998c688ebf0fb43af8814873318ac1f283e3073218ac433491187ca325c1f148278c56209a261c4c305110ed631a84ff076e0ed4899490d8742242e011801122b1242685e846300d6186c22249078a1e0692481c67f088924060138b890fb60f8a47ec5bd0a1923ee16d8cc7001a0b0430e812891f30b7c47bc2c305820c8417588f291e30b6c16182c10c6604a2477c2df085523b62ec859a811311a4044473b94e61cea475c2fb191d23561f68bec919f131434748c980ce2d7a45cc2fd04560232125c37f05ee092a1b6c6c30d7e408213ec6bb0d863fca0ffc8b904fa18640ff906284fb22e41b682cf0eea2acc3b985fb05f609f41ab8bd70e81231646a83cc917f041478b48b986da060c167c2f1059d22de42f88e6810f08ec043470380de1c0a458cc49004a10ac32182fb190e0b142e88214915b000444ec6410a6e225e27484e510fb0f9c4c785db0b622b140584875868a05b45ef486d8bb612e405848678bc20a2242ec62b002a1e0458384f3060215642dc85e1073202c2224c4010c7a18ac29b83e507be000448d844909d100163168005223907a61ce8c3282530d740f581e9061e04a2156c56315f102fe31d8a80810f18fc3dd80250736105c00a829b00be131449680bf010e0ab2106c285041920e6238829a904f2b7459284010fb717843ed431f89ce13942c38531016105a62f28b86809718d437786f10736007c02681250586049c18f834717be012c0b4479f8f7e12243cf410b8d721c840854821890a114421644578c8a115a409c01d166d20461f985968ff711fc5cb47db803e0eec89984b904fd1f2e0cf83e900811f1e26584c50d211f0e3e183ed17dd1f0e5428f6a8f5b436c0ea47998086028a3c7c451172505f60bc88c502f91e2e3b086168ef7120446047798c4e39da3b6c3f5044607545cd86588ec341243c883cb0ebf143c65983aa8e8b427402e459788fe165a397c19b02f11cb6824879107921e2c1d445f38fae1d7c82587448853251c2f987f50da210a233fc0010cfd) (q (ReplayFast.packedGroup 6 0x1043188e50808313443718991005200942158a690d8a1e2416382fb0c4e18c420f89611cae35c40da822313b60fcc3f2904b0f4a0f2c020850f02691b8e26888b10dc5218609780408dc7219c268842b058e1b8c3138861020a2b0670d86971ad1218671686971ad51bb6270833317f51b8e268842b0dc6046c17d8619055a264401480070c5e189c4b08861036a1bb438d486789d61b8e26886270aef139c317886689a313443178e4d0d7613442bb86e31c9239143188e43160e13ac5604b0789ca143c56c4ac18c621bdc72146e3820e3842268c577158213443714ae59cbe2abe0838e148dc7221c31786e31cc51d7e30c84e906661c52268c5771582221c3fa90490f2213443af8577158229a444386e3a05e2be2268c57715821344326c64d0da318c472a464d820e1e22268c8870fda21a484a87f50f22434c10e862f07da2bfc0ea83ab0cb21b4473884d1101915de3c3862715ca189c3268e691cc21b8c70384810aed1b8e3138e1b0dc60f1449b8aaf04362c164868d788c9b189c3264afda05e40aa57cc6bb0fad2b065608787078a1aec17582c5064224dc55781ef208d2b961fb8adf820e386a560cac11c8a18bc3188e4d1c861aec56c86f70a1e13ac27684e51c912b4e71181051c212b3e81788e4958b1aec43841f5a05e07d443c904b07da0f2434d865695830bac162832111ca40c48164abf8c6235c247ec61911f92a9e71781051c392a3e1fa90490f220a6439584eb1c761d7c27285371c6d23f6092811f158a23f24bdc97b07552a1635d8ad89503143c0b84a7f8296244253ac4eb13ad1eb610e82ed0f5929a631786311cb1293e3178d7a949313a4521c63b01dd012e16f804a93f708cc10649cf94e60bec73b82eb1c36273c73089f78a52178a4e7ca7305f639dc1758e1b0bc6143c29189ce93bb143c2f149cf80fa39ba4e0c2d717e926762408e1b0b4a0762495c489125619ba453c6bf074d229613d849c910b0b142a782c28c9b193470d46e3820a38b2326c105020e38b41308e6e8af714dc03e4577878a1aec46044998c3a186c30c8627185e38f21fbc6271cdd0f161e28a430af61264553899d090215dc45386e30c9a27744fb8105020e22144e0818d0c46005c2d48a8509d60fbc1fb8b8b078d19361e28a4304f215ec24c864d03f20bac553899d09020b141908375026e27da326caa7133a0f14521857b093212043fa902f209241dc3eb83cd0862136c287856d09d227022bdc577114e0f1452189fb0af6112c4528027005a2a144ee827914ea22141fd825b0c9915ee4fd89cf13ba22940138a85043627dc00080070af6096c2bb88a7078a1b8c53a8107110a27040c68a810b520e342758cef0ccd273e01688a594fe15dc453861d0a3915ee553899d13f61b8c30c857b13ba00b4524457b954e26741e28a430dc627ec30c8a8f100e1ffc4b49095004e2c345424577878a290c553899d0dc627ec228857704ba15ec24c8027150a29a43d78ad28af727ec12e8aa7133a1b8c22883c5148612044e7842d0642229442045778af627741e28a4304f215da2bdcaa7133a1b8c22883c5148627ec5278abf093212042bd8bd4957f27ec3718aa7133a2b3c527c619042e08441388577954e26743718451078a290c4fd861904ba07742bb8807090225a424c43c593f6186455f89dd00520f143f488071582229c5ea8a4f03b92b0655f89dd005218745e643c5954e267455f89dd00521b8c30e83c508a22f3445343c58f220f145428aa7133a2afc4ee80290dc618644b483a907de12621e2cabf13ba27ec30e8b7b114e2b0430c87e9100e2f541e281dc95b709c40ee4abf8c3a2afc5428b7b114e2b04569c8070fd227ec52ec25d14b92b4652d825695832a9c4ce861d16f6229c37184510f2241dc1d684eb085e15b45b084e713812afe55f8499005627ec10d8aa7133a1b8c56788a7163627ec3718aa7133a086c5608acf8c3228e62288a3917a92b0600b88a6957f27ec10d8aaf0dc60fbc41b882b14c60eac406850f09d6134427289c09567003c3c94aa7954e29fa557d0d3217e25e2554c39103ed2a9e13089c1020e27da542c62f0c4e37ca540c017169129fe4428a75820a27da2e8c0290ba129ce30c895880f7186401681bf00f601f2373c06d01c10c561878315058110a616386e7085129ae35f880c8e6b186c30f82390e6a1c6c135866b0a77156c29d489b89d6226a2f4c37f0bd11eee11b87ba94a30c446384a458cfe147251ec06916511e4e1cf91ae8147028c052825b0f2528d66a0806d00d237fa0b2d08701ba000450f8165014928ce30c89fe8e471c8435c8722837f00b463e81bf069128ae32289008fb700b432283e30fb60f92511c48903b12876178808c943711fc0ec4a13975a111c23280b09417125c058424184820232504c3290be5281e1ff852f07c9260610f805492430ca404a82010eb117a615b85e886370c6c582403786fa093201ac1c90d2100ce01a8037124200cc4c040ff850203fa2d4c5a9024d1bae2c380b081df1cc405f871b06d203ba2b1c6eb0de2158c85346ab8e421aac0c04a058c8227fe01689ed8856255e17d895693d7086c3d649e59c0a097475444678b622b1423341eb803a18b416d8cc701be0b0430a81ea89171cc4314863b091619ac263841c90df007c280886e85c7) (ReplayFast.packedGroup 6 0x1d121ecc6190fd2220445481d507221aaa0e9c1bf00b1053602c814d037f18bc128414d80b218c40a681b5820e384a0a6c059029a06660838e1e829b13b40868abb019f041c6b4405980be18c4317810d00821b445258e730e4201646bb83f504461db40ba8659058e227c44082c10f4e0bac70c8861030101667398619004e033c02c83e50a1e3864488877d0abe39240da81bf0fca0bac8dc818080b3009c73987210c9218741f485670cb222044418791217e0eac0da81d509d6016416386d3029a2a740cc82c2819f085c10e8e4912e609c430c81bf05d638640138e730d72074c1f3847700ae033c7028171101a082e09c83d883a72a0473941b583aa0b1c00888fc82eb21a484a83f504461a2455d414d8cb2220c85f81d5058e0044093405f821a01043b0805f036a139c2878619029a088c10e817503a60bac0df8ad283a7143c317820a823b1864013811c82eb01042f1861905d606fc1628d6f02ea015a0a6c041021a1d8402f81b509ce143c317814d0b12074c105c171154d074e020862f0c320bac0df81d30d720914569414d821a01043b0805f036a18bc2a8814d05d60b0416381d30d7214b20e9ce1d05da39320a6c55100821d84299852f0162043402f81b509ce143c318862f029a29a470e8e4d20b61eb410587f50fda0b1c12d8791212a21a416082c306ba1e5c17e87c714a20c3c30a83a90896074a30aca6907d20fd40318a4e829b1c840c0889f1156425443490d30cb207dc72183f503aa35bc16382c105860534626455180821d84086805f139e06d627385330a5e18640da80b10aa200b430a8217044635f408ec40707c612fc08e46158c2a39b4273862f1cf215b456286bb212a21a483f909108ee112c42383e903a518564ce8e1e8aa3393c10e8e4f0c5e39e435d824590e2203484a90d312f106d670f858910cd01ee194907f10121a74823405f821a1924020876103961e1c03d84fd1c3e009c299852f0c3202c4008840707c6065425f81bf05ee017c0828237138238c203dc0410f0e009c3b0809d09d614cc297850f0c62043430c880f0e421ae41228e130efa390c0df807b1146227c822886910d6154436a82c7036a1d7416186590caa00445c683e90d4e02c41f184bf09721852122c0270a6614bc30c824513e20f8a122c52f0a6602745468649039613f40cac3cf004e14cc29780b10022015c25f805f032a0c54122811506fe466a546c6b90e42009c2758619037e01ec454889f0f2221ac32883ad07561b54163844b07d21d7416183e300222e3405884bf097a185602f86150d21203e08680410f0e1d843178a691c3a203c4e78e4c93e3101c4f84a018fa612e423a49cf8a1e273a4f8c4fd0161273e30c81bf12c70bac2f1480f804e13ac0f6821d20b61eb43fa82c70f220b0416183ab06ba0fa43c4c2fd14a20c3c564478789d61d8428786310c5e0434407821d0f0e1e245348e1d1af62c4c82d4789821a1df43c4833b1ad1203e27586310c5e04344078e5b1cf235f414c89138f221d0a407c76109d6143c317810d101e29a46bd829910b31e44303480f821a18c40208619101e07360e681be901f203c7214761808218c4317810d0c9201f427284e9005a009c27589630ec239347218e4f101f27c46b747618082009c318862f021a1d843c3ce5b1cf235f43bcc3f508521a5a3b0c10d043a19240e58041005a009c123862f0ec229a470e8d7b20b60fd409f87ec8ec3043410e86310e422a343b08e13157e0bb44f582c7058604e440c8a008ec31ae410e833b122635a22bac58d0b0e15d42724707843a0fde13c90a8832f0b5c27e8196821b189c70d810d020e0fda086c10d0f0e189c0208e1b0e0e381c015807d0af6143c3bc872585da178a383c10d0f0e0f1432bc6bb0c9b2034268d0d31a0104363138041005a273a020c041021a0fdc3138ade821b0104268864d0cae043436887890a421c1c17d86311cb51c1e53982c1004a0b1c55f86c793b61a564d78a8a821b195c326804109a218bc1f686951ce239e417d8e1d14e60434012882d1af6088c09f46958c9a010426886951ce60bec53982c1004a0b1c6bb869713b61db484a86c710e11a5632484ed020e387c17d8a73058200941638ac08caf193402084d11cca397c317863105f6398c7288a73058213b401282c70d2e35ca326c04115ca0104326804109a218bc1f686570dc61a5470c46e389da203a34ac6b90e420fb4083852902ae04d44198d771116009437187068caf39c4128c1071c390106268804104a218bc39283c51cc639e41f68e1d0a521d8434a89d70fd2220422584eb09ca139c2ec854118da156c0e982170446293c0128ac883a707540e98657058e096c35382c30f2e1a42392c25100821c9473286bb10b126761308867820a38c242cc6271cee1e961f6878a8e4b189c12887251c3638541f687610de91c9631386b909a21e947308871212a2164175872490b329cc1608025058e276c6b947a5820a189c35c825109a214a43d2826115b21bd47349049133a298c5828e068f4b38b41f687210ec204d44548d6b03020094371c2eb14e5107e5d28a6284a301042688a690f1218c472d8e510c4e395c2948721026a35c40128a73039b0bac0b841b58c32009410b821104e20b1c0e682c30642094209ac22307e6216454540418dc6)))) (q (q (ReplayFast.packedGroup 6 0x179c3b841638786058c26f471d87e6432432f4715880e02c2276c4ed00a50c4e38a83130e391f1e35b86928cbb19745c743b987721de6038827e891b19c455a43b986a22f7a03cc3fd091a01e43bc83b88f7b0d1c4d1431f863e1634273428b86be0a2c19743d1897a131c1e840d58c6a13fc5b280d5076d0d3e3188671027a09241a7868e877718c43d643b98c360eea0e9c3b9077e12ec0e947ad8ce22ea2247c48f14151e36347868b069f0d3c0a34121803e14040d283b90806007c1ff85010a660ee41fe83cf07aa24ec05885b702411e1e140827b1d691de60008003088a187c1f1476197320f42355c0710b261aac221475f9562125436a861f02ed1d3600d806b016d1d162c38b668ca313e428a80b10ca213a239bc4f9126a267c0a083de87ff13d41ff83b70772000450646d58daa2ac2384c2eb13b11bae27a85148dab187c3bb469d8ed63b7a249c641092624a232ec00115b9154600a8a3e88bf130420d428980020a22220c52f0a66117c2a884410c3619722a8c52f091a24d42a8465d8a6614bc22f84410c3e19741fe869d164d1976299852f08be24d428a865c888301e428a84408da7006c3c946d1880a01bc28a80b10fa6110a367c0190f251aae24a873682ef01bc015810f02ee0f8a34ec00107751a6631a88170b6a252a344c3fd22660edc00084b9164d104620880b08cf3043c081905106fe30f222fc45f12c9198e190866e88cb12643388a130cc6111212ac67108ca116c4dc82548cc7123428a46558c4e18f43578ad683e319c403b846100f207c4124844100060f3c66946518bb21784220461588d6104400a82248c13112c2dd45c98d9e40da2bdc537196e06a2030c01f004e100c595811500c115de32284e5029a13a2116c63d131e08b41f245678c8606a429b814d09c908260388593041110a64da86090852088c7e04317820e3baa090c127062e04822a8c4e70a2b1634375449988ca116c058446785da2bbc3f987088853086c3044317862e19e2116c4090161014602887fe845708ac116808c87b3097485f8a528647042c28a8170862b0eb43c68825058e41143a642ad83ae1e343f484eb20ee304c2734251800e255a120c7e310e100d630585fd006907d635c836c83a7186c482849b03a6198c27341d391c6158405841bf8766287a0ccc21d0d7e09120cac315048106060828e18826338940828e12819f1aec35f8e78813b0074478405f859e18643de82db198e27244a440418082187430c861b185e016471d81071c1d0166020861d0c32186c61780590932017c7198e0f013a390406781810262187430c861b185e010402f8e33019e02747078e410302016435c88d315b212620c0c6190a1e14a42748e37029b00b423340cf808202747208e0f00b2234c31784990c4e186427284e70a1e2a0c0678131839a38da067c5d90a1e1c841e083ed102a15044198c6d0ab6222c4cd818102620bac51788190589027602088d30932189c5198991085638dc0128d6d0aee13ac191829911d6208c287904b1029017e020861d0c32186c6178e0f03da010430e86190c3630bc02c88d30932189c02f8e41019e13ac19d8d6d033238dc0138a0d00fa02740a6802700fa18643028407032a0f8a0ccc2ed0a52274c40a414d8a662e3405840cf85da010402c84991502139202fc61d0c32186c61780cf0082017c71b849911a60164272850f1509033e30e86190c3630bc020805f1c6e234c24c862709d6033c16083230e36143c64640cf8c3a186430d8c2f0082017c71b84eb019e234c24c83ed05d605340118dfd033209e446141998c3a186430d8c2f004612246fe414d8082187430c861b185e017c71b84eb019e172430e86190c3630bc020814d1bfa017c71b84eb0912010446988a10931053630e86190c3630bc020806d020a3882067c04111a612646b6821f053207d4411405f8082126402c862f11a6189c30c857b0a6e009c2728d6d043e2a3c3fa8c4909ee07dc3a0869880b30104317861d0c3618646178e3e80830104086862f00b2017c5348a331c9a05340df8e710af614dc01384e5149e13ac14c405f8c62017c70980cf020e1b42067c05f0c62010408686490c5e01645198e430c3206a42bd88ad0a6e009c2728abf019e09444f540cf858e0b0416182f30cce05b484b405f8082043402c8a3300be033c7088e190af614dc01384e51ad213ac3bc40cf8082043402c805f0332087406781d3004e15ec15681d5058e0b04161805705d60c840828e2b00da23cc70242ad804e15ec0cc87e50fce40bc822888705d6015c1628321020a38ac03690e51c09033e0678883029a08741fa829908521a244f58b2d0fc9074e02f8199043a18bc32486191aee14dc27281d30fca40bc443825185d60b0415689ca83a7075416382c105861f3c3af40cfa17e434c0674199946639240d4857b115a14dc01384e51ade13ac34b82c718920414161866702da388a0a6c823105640bc85f80ce80bf041c02f40cf843a25dc443405f9466384410e84ed0d7a21c4406865121a62aa202cc62f00b20944086814d0446085c02c805f0082033c3188619004e06d40cc87910e560fa453f8ac883331af430b414d80b2017c0868041029a074c0cc8631036a009c30c83d90f221cac083810907d238341f2891100ae0044036860b0abe) (q (ReplayFast.packedGroup 6 0x74496407d82be3dc4096807d1eea139427482411ea21aec7b8812d0e2606ae27482c506661c6203ecf7102be04b427284e904823d442758f4300fa3d9c5b28f5d149206aa120c2fb0dda0b120afc15f025a3dc427282410a023d72120cf771ee204b427284eb00fa3d9c1ab8f7307da09021abcf7706ae36bc03e8f6713b20bac4fb8eee86af0d5c7ae8f71025a06921abc07d1ece3dc409684e509d60fbc120c9d70a523bba0afcf511eee057c7ba86b90f1106ae7b9821d07da25ea0afcf710c1e04b60d5812d05f6057a0d5c3571eea06ac1208f7286d70bdc50e43578d9204b4287807d1ece3d0c1ab8f7306d60ec4363838a87630b1c215438b916236ba1b5c3571ee60dac7ba82418a1e09040b88f7686d70dac7ae83571ee63d0c096850f00fa3d9c7b883a109fe25b431a813510ae36ba09ac13514ca1b1a1b5c50f06ae3dcc03e8f6707da3dc44eb84eb10a90d5e096815f05f606ae03e8f6702be04b431f86491ee206ac11d80871eba0d5c152836b136219aa1b5c50f07d20c1c4eb854109d632121abc07d0efe3dc20d5cf711eee057c6d7830306ae3dd4482850f03550d5e04b8f708677084c10b852c84830bac0afc2c105b6057a107c20f137e0d5a0afcf7105820b1c096850f00fa3d9c7a1815f1eba09047b986c71b5e0094539846c82bf3d0c16082c7025a143c03e8f6702be3dd419d8f730d8e36bc01289911eee1ae456c433b858a0c84160812d0c7e174474b850f00fa24ac7b3424b89ce16a42db859a835701f47b386b9083d057e16082c7025a143c03e8f6702be3dcc3638daf004a29cc4c8807d1ece3dcc1f68f711eee06ac2758859075506ae27388170bb2092a0afc12d0a1e01f47b3863f13b236bc1f7815f1eee1cc445c415f80fa26947b3412d867606ac7b98f510a1e04b47a1807d1ece0dac478412d9ee2143c7a881ab1ee60cec03e8f67043a2bfc0af8f5d07e604b46d7436b802600846d78f5d07ea0ec219dc2eb05820b6c03e8f670a1e3d440d58f7305d63dc4160833b1eba19641c58f7703560bac7a882c10a1e3dcc03e8f6706763d747a1821d06d6157445c438b8a1e06ac7b982eb1ea201f47b382c106763d747a1821d06d63dd43be8eee86d73dc416082c700fa3d9c31a84ff05fe00540ea86951b5d0cee1638815105a425485282db1e8506ae0d58f5d048325347b841ab83d63d447a182410c76143c03e8f671ee20e8419d838b03560dac6d7433b86763dd47bb86b905d6252685a82c48483143c7a8833b12923ddc7b8853504823d0c7b8807d1ece0e2c6d783a103560dae74b8b7b0bce38a2120cf711eea0bac1b584e709d61aec16082c7048222e21b5cf4305820b1c1628f750d7601f47b38f5112f236bc03e8f670b360a2c48b836b030e3a5c8448e2892933d4428789490bc525e653189af154925261768eee86770cec7a1850f00fa3d9c16e803917ae2964161802105d636bc1ae8f5d07de057c10b81e506860cba19dcf7106763ddc29a88fd8a0621e245ccaf1058a328c38b487995e6092c273433b9ee20cec7ae84ff0de601f442ac98b09cd0cee7b8807d1ece143c19d8daf0eff0b7c0088aa086770e2c0e6c2eb19c501f67b8833b0aee0cec322807d1eba22e47b98f710a1e14dc08f8f751eee19140e6433b9ea23dc403e8f5d1172069419d86598c3211b219dc5371eee3bbc176850f1ee625e408fc5370a6614bc31a84ff0d321a24058407d91723dc41d18659023e1914016833b033e01f43bf8a030ac2139219dc11f0cb222e47b885371eee143c01686451ee6256417589790c8a00b44ac82f70c6e0b742b18c750585047e32c88b91ee63dc47a8811f10aa18643208f7710f23dd427284eb067636bc009892c90f321543208f7709d20b742b68143058521567b984e509d213ac43e8027005636bc74b82830d2d047e32c8f710a6e3ddc08f86c9803a00e208fc11f1ee919667a188fd0cb219044a446978532215432f46599ee219642b389488cb33dc445c8f731ea208744c784e509d213ac43e80271b5e0fd414c86970a06208c7ba88790d9219624c7c53712931afc7bb47cf8f9e0f8a47ec8fd0c8a19047a887891eed23f67b88f4311fa25224bcc1711ee925de016896592b2255e17589dd0aed252645c8f731ea224d610e8244920b25347ae48b99ee222e47a8863d11fb00b44ac85770ace0bac4ee8f76917322e40f58f4291733dc431e88b91eee14dc0d4878109ca36bc43e821b00563a5c06287ed212a2a94479c2c711ed22e635f8789936e3bba125c5b50b35078e16e863717ae158c12588b9068e0b0a094c2c105860d743c4411f9ea21bcc1ce801d05b6331c160835d05fa04a41c2830f06223dcc0f18125023e30dc27591cd0676009c6d7437795f611fc1bb48eb873e2bda469c72d0c2d1056287852109ca3d12208c415082122b679f80151e7e0bfc3188f3e914b11b479f48839106227e5ae8f449107220c44f8f3d05f60b14452850f115713a437684e4914b227c79e8883114a3d045458831208a0bec1628321132200a43378e8e913f22947a0889f0a1e2a2c41b90d3130122a623f827b0e3922964418537113f183c35d8f4891071afc7a548818c6a11b2433c08d046a0bf2430d0951589203e2be854a8fe715a409247e388fe12ca3e7c52f0385179e12e88a48787) (ReplayFast.packedGroup 6 0x9ec380847f1002210c21882590ada0c842748585058921e635d8f6c90470e843eb904111a21e3c817904519fa1c043e74419848e0e9c3ee824700fa0bcc1abc33f1ed10bce39886270742189407785350a6222e443c82f309f60d5c05884190d5e12c2077c0ef09d11f763ee887d104622be35d8f7a904714dc0d584e502820bac27589a707d20eac57e882290fb07f416f8ce311ea207e17c8c748fbb01f43ee853709ca05042758931134d1f76468849f0fba36c23f8c53701de06a21d3c07d1e8a0e9c3f8881b8a6e13a42728141211a21f44d390730bfa009c21243a780fa0e9c3f8c33f1e810e9e29b84e90356050407782eb13063d2474786bb074d165e1f685968e7f21c484a8a710e770874852839103a11c0613d847f0a751be63518f788703087413d847f11ca0e043fa850f20ee13a42b684308d47087447287ed20c2425419088af21490a7623f827b053a207a327c83105d6206a29dc85b0d450d5e4af8307083a17f447e4247848e0c7442a8356863b28a47a94247848e0d5c42a851a85c7241417142478c9e0c7403e8701048e14ec53590d320b60fe4776453b843a29c2123c31d0e0201f41ab864f099a058429d82e3003e29ac2be90bf048e100c01387f0848f091c6da8db30e4208740ea8a93058e1cea29dc31d0e020d5c32782e30062091c10d84cd02c21b0403e8a6b0afa14ec85f82eb0df20752171c635003e142c1d888ff05be141c171873e909f18d448083b08e03193c360831d06ae01f44c787010afa200c42786091b5a007c4ce46098c120a6a4cec6c10a3e269457584de8e031b0410d8a6b0a7642fc0ea82c705d61b04401884f0afa0afc19088090e02137c27585bb089627ba4c7c85d126625e60838d9292bb112c14d49338d822342482c04d082e0ec2327c31d06ae193c48288558e6e1d4e280897921f11cde090850121f21f4c27285330b350ed627f83b516ca0edc2ec8c068c9f01f435f864f129a259a33ac6a70cc9193e35f885d129a36c410d893287ff2b2c200862b0cea1abc1ff8737076d0c765ae864e82232dd4088831d1705193e1ab8f450c9e3d1c3a78f4917d6215417587228e9f13fc5b2894b0d3223b2327cf45129a0d5a04fc2eb013d146e3e28f7c8a2342e4856447d89ce11e627283a58ada143c837411f823e2d921abc07d074a3d9479f8f4d08f211f47b2895d212a0d5c6d5885907f23d6a1abc6bf06ad11e61d28f651e9a01f479f8f5f08f2121e7ad84871e99129650d8eea890f215c7b2447988f211f67b0821d14d6434c82d8eea88f33bac17684790ada277427444799dd60bb435f807d0a7636ac3278300874b01f424383a5094a3dbc0b1c4cd07122574832861720ee200c427857d16da33a467284cd07122674218842f1f0611f423c81630e5512962be84cd0712185c83b8b6d1c62005c58d8a371d3d0e962438a290e9e121c266838900fa1d4c25283a514d6434c7b5821d20b63bb2252c08b00f90e96401884f0afa147c28984df074a16ea045c4cd0712185c83b8803109e2574832857d0c9226744c7808b07f311fc252408b99a233347b6842f0862022c395844d089e146c2888b8107f1267667181fd06ba0cbc1c282fc8ea71d3c24384cd071201f43a98a6b21a623444ce8a6b0f2a434c4d747f18fe20f8a4d7c57d0c2e41dc5b68935134738b467e89471d3526766d9821d20b6364a37cc2c7057e0c8440486f90e022a4c5418a88933711444b447538ea601f24c7c95d212a0d5a3a9c4cd07121d4a42cc3010fe311dc2d647538afa185c83b8b6d0fae216c4ae90950b5a11dc18083571ad6005c0ef8b1b1b010d5e1ab853a8e9f2d74243c8590fe10cfe13d847f093e0cfc3a887550d4a121c218433f88fe09ec2a582590e9e0cfa24fc27b208e41fc3a9849e8fe33d644c782eb04f607e43f8902f208a1f5c12c86bb064207f47c1498f858a0c8413d90470d76338c7c1498b87422dec3c78e2292f7139c4bcc98b09c924167bc821d14d6434c4824887910e36ca4b3cf690fae412c4a4ca1b1de1250673d8e0d16f6364a499c7d7205e241682d8ef090b321644998f5300fa241435f82eb0bc6143c272814109d624c41ef493385d624b635f88b4921f09ec23f894091671afc4db8ee690b301f442c8f53116624167a788f18c0e41241d086bf135a11fc74884b30c96388c5bd8da891671afc16283210f1e411c7118281002e2c6c74848598d7e252242bc27b08fe129a42acee704f62bbc3f8881b858a411450a47f385da3b9a3e7ce951b5a2dec71347c5820e3bd23c4c1071dd90f9601587cf07c91dfe19081fc813f0b0416282c7013d1df6274850f0b911c6e3e290468a77086c0e8428987e6144a0f2c2cf03060792135c6430e2e1c6c135881b042a259c29d82888eb322cc41941cf805a0e740e78a33150d1c6648786168e1720344388729217e21a4275870b03a91c4e16182c10ac60c843ae87588ddb25cc22b827105d615fe25385e308ee15fa371c6070d93412428f8a628cd7005c58d4421842e25cc22b827105d610822aec933198d05be10d880d03a242fc175816f13b514b631d839b0e62171c4af8c9b06fa0c3c13587750e2d107e01080388763007c47f82df0a161fca03ec07d020e3bba1c5c3ef0dc507de0fb835787222a920afc5dd211901f604e807c825b))) (q (ReplayFast.packedGroup 6 0xc5c0308415094a00b423688270fb636c47bc83e90446042a252c7371ef50c5e0d887371e8908e634a8a60836306c411c806105f627b4162802906421b0c372876e847306c418b8238878f00a41428b38862f01f41fc87c4847306c43c481b1062e06c403e8239067712142d64239820e16ec2288584839f0f6453541b1847206c47af8061094a3de403e81cf1ed20fb417d847f078e0f220e7cf4505f60cec0e788ae86772464138802d208e2a5c19d44a5894a21f445744a585f60b0416283210ba21b9474c43c790620b041629045064217443378e98836308e403081b11e7e0f1c7b082fb0856206c4c881ab058e3d6c012850f0d8e36aa1e3c1b100c208e42b38f5b00fa018417d899115d20b140148ca31d261c5c3988f6304971aec3bd41b1847206c4030823b85f6264457482c5004a0cbc1be837f06be093429241b180c208e42b3823b036201f417d842b13222ba40d582c513b20b1c014850f065e0d7c292821703aa1f94825889917fa0f2a0d8c07d1dda0bec4c88ae903560b1401481b1065e0a4c74a835f0502121456a8137142108ee7a0806100fa0bec4c881ab13b20004014850f0a6a369c74783ef09020f1c275824a8473018403e823904763df47a283891ef2185c8248f5f095e3da41f684a4895f29ac01687d707b238ac257866b1d3112960ab8ef0847708e411d8f651f0212947b783ed1ede01f44bd84eb139912967b2806100fa152435d84a51f0515267a589051c62005c58d8e9f099f20343ca87d710b60a043378a37090a25ba252c62f114508ee030807d04761afc30b904912ee0a962528f5a847708e4498897b09d601f411d86bf0fae0a94257c85b03bd0a961d0878f0e521bdc1fa87ce84770e847798f6b0a52275c35f86070f861e3c8248e2d1132208a11cc07d047208ec7be838912cd08ee11c807d04763d947ad86bf0fae412c25242978052091e1758958847708e41238061052e018403e86271ede25ec275847f10f60fa41f78db7047627642f58a9505ee09c435386b1099e0a3c2288b471c610a5e03e829700520a921a4c3ef0bed0a9635f86070fae412442d81df11fe286c74a42978c4e256417586bf0c921dac53585e30fae200c85f850f23721f5427284e90e0a13ac2b6871f0a9220d43948757089e0fa414b84ae847301841528f7d1de22c3c6d8823905d60d2410b86070bc61e9c287812f0f950d263768f7c847300b41098c7d04720d2215fc80d208e42fc19081d5058e0afa152c061048e24c47b2807d127e3e0c35d8627130e00b42bb89590a660a945b48905016238c42ab823b162124fe31388a2926325dc030490588a2097481d825714b60ab247fc1df1cf5230628785769147028424185b51585221e8248948848f018403e8f3f1e963d141238f49110e3d0437a904908fe129c32582710bd6369a443c061005a25947a548838a1e258a123c07d1e8a091c7a08f4b0d7e3b9c5d28a1a8eb71d6c218424780c201f47a58987005a15dc4ac850f0a660bac0c588a3117a43dc0ef8e8f048e15b45d386a3816210141f242478c521d5c3ae848280c30184514824700c23d4c179c63108d9091e030824705e628a435147dd873a1b0c2be8a370b763a44228802b1c461bc651a8b408d473d4c7a686a31e9e01f423f85d300f91a8e324881a85e7018451482f28bbb11fc2d642f380c23d4c12380611eaa3d342ee8f4f05e63d5c35d807d0c2711fc46042f380c2091c7a682f30bbb14dc03e84e909ca05042b684eb1306269c74883e911ce419c1d544798a0211e487c45d387da14b61e4887b106213ac8608bb0874f11fc1e4416f8ba6081a030c0610a5a091c03e816f074e1f745ae821d0d86074417582c515e23124651893e874f0e9c2a8c6350a160b7c0fe861318ea1bc220ac50b00960ec623886ca82df05bc1d38631120105be12380610a5a0e9c03e8b5d082a0ec436187d7205e05bc443857d05d6312416286a3127d05be361816e882b36cc1d88f7f0d7a23421c0c21f1106332a0afc24f12da1542030c52d074e091c03e841500c2057c1ab852d048e0e9c2ee838091fb1aec74e45dd802a18c430a82ff09f213d405885350bbe1774189438180fa14b41c048f58d7605ba45ccf7f1b6622b635d88d087031f741c0827b10f22a7c6d6484f89020ed6681843082bf01f41ab86350726252c5b28015076a14d429884230c0a166a030c247074e14b420a884f02be3de410e88af03a20bac624816f058236c4318806082bf14dc0af81a8882b3d147a38ee70c123d044408f490d761f5c82583a30a0210544568a8b1b4d182629b81a9023e057e272815f09ea0c4a296c52d074e1b0c5ae807d11a218244bc476988fe1c0442184308df311fc0a2452d848e0e9c37c807d0a5a25341ab473f924a0b12296c85d080211246d8852d115e234237cc94d1e891616706866b1cf50e9e2c283a716ba1b0c39f46a386421da44044585874e2d7403e8585020e0cfc776458580fa1b0c468885912f10e9e1d382470b0a1a8c7ad833f00f91a8e40d8f5e8b0b3d7c79f827b0c4e01f42c28f5b0a6e1fc43c08f631b561aec54f44199b663a6c5bd8e2c83df07bc0ea43a7848e0e9c20c86f90d45208e5bd8e9a8d4701f435187dd867e3daa37cc81b0df1106612383a70fba189c20c807d06ae01f441188790b0b) (q (ReplayFast.packedGroup 6 0x41044389045212a2972459c4eb123914ee31d847f0a751a8e31e85330d45229635e86f89147041c6cc489993a2221e0dc88c9011920f623f827b107921f63eb907f209613641e64857820e3c5a428c1071e41197e40387e914b9058e23f81630cbd1f6e82487910fb6298a0fbc21b03ed07be17582c505820c8416381ef208d1fce2e88baf0fe5213e13d8376904f23446ce48238736430a40ac25d20f242b2401c1051e611fce5b68841109242543ca8a5c8fdb00ac41347e5854611c420787d08a7714ec3eb405180a20772397c56d0e5d1f7682486f4840704e410147db8a1e32cc4a2452d88fe14b220bc1051d09013642e8417009a401a07dc21701f51f5613c86ff03e641dc05e815d0861055631d81548f9f18c41db40fb801e0c043c0838f0bc203ea3e5c2790f251f161418a9e8f87041478047a18c56104c43640558fea01522a2c4890a8a1bfa3c9c8f318551e2628788148ecb11dc05d475387de1cb239ec63d0d010a461488efe8e6f09ec38bc8b51536411a385c109173d1bfe3fa880719f91bde13c865f091207cc148465f900e1fd45e741f78fd21fd40fb4659873e1faa323cedb105e381204fc09f1379174e190892a8b2f0c4417e4557802e1e4a2a4c06f04fd144600a80b6818b0874062437786ee30aa062c0c50fda42541bb81d489e7009c5594377858e07ea1abc25d0a22075a0a1c14306ae177403e431d88fe41fa0a1c3570f1201f41ab806102861964360808b0aae0c7430b907703b6191460b88770cb21b0443890950642191430c842f0fba112c2cb84f3058636a416389da863b3d043228f3c82870d5c03e81db011601840a183770de619042e986c30fae40bc18e437783da191c1c483770ba615f451b8e9f0fae40bc10e827b14f2197c37b437783da191c1bb83890a920c842be88768a9308743d082c486ef15f41c4827b13120ebc1908e9b058607f416388b9030e251c716414383b6022c0308c210b923d1c3b58143058a07f417587231e910d5e03e81db00c20ddc1ab8f530c863df4443860686af0f041ab437783b63da47a2808b1ef201842a4821d0c823df453590d30712188406288d106ed1bf60fe903519c519663858f6f0c8a3d622e9cf6b0c823e022e4cf410c823d2a2cbcf5b0c8a3d322abcf550c8a3daa2a4cf530c8a3da21bbca7905390c7610e80c50c4209ec53c865f0f9d0a960ed831c853b36c42ab8e9883b701840ed86430c320a9414e86bb090e3d5a14ec0610c3211b403082a5053a186435d84871ec50a7620c8377054a076c030807d053a190430c848710f10dde15280610c321aec2438f48854b076c03e80610c82190c20c82a5126a184c7a742a583b601f40308641083218642cb41db80fa018432c84190116076c152864506ee3dbc35d847f1f061d3c2e98f6486ef1afc0ed42a58d7e3d620edc07d0b92076c3098f6e83b7172420c854900c2186403e87d72096076c23682a483b721c430c81db06ee0fd411181750dfd0dde26783768b9319642a4841900c2186403e86451eb2172443886450c321c5c6d483f5044605d437e47178c8a262c2678e908cb3018420c8549043a186412286590d76121c7c146598a92066420c45499e961afc03e841900c218642a485979e82165c452454980c2191479e88b31e95106604580610c3219640458f4700c2186403e84190c82152435d84871efd15263098f6a883318847c086bf14d6181c82090d30f2a412445e85491eaa19147b5847f0966192c0ef84188a9307b4323827b03ba23442a4470b8c8619047a746ff8e163db237ec70b1ead1bde71889471b6d1a5623b8a670e5119662368f6083b70fb430b86f708fe412427581da8ba3097422883148b9311b47a645858efe41822a4c9a31b65121e24180a10c1e1d9447643a581420e9430743778c4215220b1d04920ee2efa045c16300fa018431e863b0c7e022c7ac85851e9d022e03e80610c32187c31f863b0c7a058c1bb808b090e3dbc7be847f04523e0c35e88d103c225746db4487890e215c03e448780fa018430c861f0c7e18ec31e816306ee022c31e8f690d8224cc5908dad04ba20e471343779e7a3d2c7a28f410a3e11fc13d85c915f6236422588310d4e1a3c82290ae82c7018432c808b80fa018431e863b0c7e0ddc1c484870d2a185c824808b0ba20d5c81f816281173d3c7b7808b1ed1121e7a58f4507f23d021bbc63f0c7618f437e84870c7618fc37f8377067e3d621bbc6ff0c7e23c437f861304f60ddc49646ff8c7a18ec31f86211e9e3dbc35f8a6b0f1e234426887ce8dfb3cf47a58f410fe6243a34acf651eb60fe47af45d19eb216161fc8f528aaf2dec71543778dfe1bf41bb45498f1e1f3a29ac4d1109e20dc5de451b84ba2c82285c5e704ba027a26fc47f095f0fbc29644a5908e24442f0860b094106c635f86bb1f0505be39e8bb306320b02085d077118d0186252807d00c2041c2ee8eec80c301f408581b100c205bc2578551115d12be2678e99005227b2252c10b13fe0182114c6350a1601344fc83e904510c5e2b690f882df253411d410b821605bc3e2807d07f21e220b7c10b036205bc3a98f7c82df042c03e81b10d7e1d4c4b3410b8362042c39b851a82171afc08581b100fa018400f857d0c2e21442d6816f08ee13ac182850f09bd042e0d886311202) (ReplayFast.packedGroup 6 0x48424684590986047c31a8b6509fe102629783d5123a0ede23583b682430f6c8208121117a15b487c84088243410484888bd0896048420444738502232a1edc04507b61234203c5030c1e14bc2b043db87b6027421381db020a133c73f43dd9eb2041478943db87b621c48209065117a101c2b684e709d213ac1ee85630759101e24183db2082430445e8b6d08e60f742034473a0fe21c483284e509d613ec14c8027090a36121edc48310e2410483288bd0aaa15b427384e909d611cc1d683db0ac71144203c563080e37fa2b1c39d0a39155624187d72372410487b887120ca011483f847707be11cc2758555146e3af22aac50f0aaa18bc40b875d0ead15863178ce305be2ae22aac4851d761c84048447385320eac1f483e3004e373c0548d8487bf139423983de89f71a5483f44ed8c12206a261c48d0e9e1162204c4091d61123635d86bf1fc1121e35f8f908907011475c80a91fbd116635f8fc4887b1afc7274439824243e42d98b2687531144438906503c215541d4442184ba17d220ccf0307b238720f5d07b117a1c8435f876b086e108428788e1183d01160f58044815302a4140850f16c60eba204c1df1f89101e0ef8e4e8073006401c43ff88a229da022c64900890f4e31e83fe83c708c40f143cf89ea19420b2c06702c90f1631d87f0877718bc243430f861e219a1bcc6bd09d90d46355875e869f11841dd434b89fe1a6219ec461069d0bd617a873485570aac2f443398d8622ba088c63d02210b664e18760859719c450942c98bb20ce2154c6c314bd09b6230848c84a3190c12841f58de607d2131c3a100190536322814c847b13844e242378c5e120a03cc45900f106f60de833c80cb18c403242338a5e1a8a0d2c62b0c7a093c344419b833600044678b248337100431584c3171d063e202840909c5018e2f18e8c808b01140318eb90336063c0d2419b808a018c75c8f8d084e3f0411984e509d617447258f0f020a1064274856d05021e6c4658321033628f2119c04500c63ae40c7c50f0a6e3f7c054c48505b22a6c2f94063884e18f40228063083202a427284e9028213ac2b6843907be32ac1f483ab104a4304082823d086102a629b80a8823b160c077c32910ed02a608287cc80c718f402280630152225c3c083d309d2163c21384a1132a12f40c7862901de19943348739023a090a0c7c4e90b12270433f87670c4e1a446308668821b1994336843d021902a60228063079e14dc29984270c7a12844ca84bd015218a433286690e7204740c782c505820cb4169418f834207f208ec37f05620bf434886df058102a603184270a6612841e785370ca9018e03985330a5e0c0431e80630c5223fc05886af080a19942b4809680e718f427284e907be15842c7858906f1018e180852f0a6614dc0318bc1000e1f6432a80b080c714cc297818e808b047421380450c8a00b44ac82f70aee14cc297856704c6211c2508267132a12fc25e8ac309ce01cc36282c90b3a018c119823705a60b0c1a383c50ac501ce322802d12b20bdc17882a904da015c34880730ece0d4405442a98c8a00b44ac82f701fb03f4330828f0552275207ec97301fa0e1c15889d484c715dc2978645005a25642b3811d008a429c29982cb0d8a0b2420380b104c613ec1e286e885970b2c322802d12b20bdc17885770a6614bc1a584070162109613687d304c61a421a5c645005a256417b85770a5e159c213885502f50b2e2b5830a84db202c0dc826f05521eea131c5b504da139a0bdc4250c0a098c4b980fd05620e1c0bd4263884a1814330828f055205ee3b38be4808b1914016895905ee0bc42bb85330ace109c02283cf0942099c4ca84bd1586139c32a862916d219a436e886710161a42022c5670c8a00b44ac85770a6614bc1f18301080a0b2c05887d312b20bdc17884fd171a065c2da85b710ce048c1088263008a1a4208ec645005a256417585770a1e159c08e817b1d563edc16cc18b1112077a0bdc17b0c8a00b44ac82f705e215dc299852f0ace109c1e784a1097a0d2c17b82f105b10d2e0b7866d1382219a195c281075d05ee322802d0aee14cc297834a823b05ec49884270aee0f3c2978645005a25642b390a705ee14cc13384a1132a12fc25e80b3059207f419586ef046e0472377c2f7057a0cac37782370b3a018a164c2cb012d02ce17b802d0c8a2334161834d0d220b240598972926305ec016864512b215dc29783e3121e0b2c4968097098d24b62bb852f005a1914593891d933e162449d44c785ee00b432284250c0a130426388cd05860d345f282c9137625ca487c5770a6614bc20386d701612336178832b03421d9c34882b1055208420bdc645005a15dc299852f02f60d2e1f18301031f10140c7417b8c8a00b44ac82f705e215dc46685330a5e159c21383cf094212f40bd8bb305b318a454a886705b22fd20bdc477097a19b410b886706562fd4163834b03aa05ec3f4856d20f924060828ef68b7b147470f418f816216240c780030b791f3673f88f31e25063e0c787cc8b7b063c0be44e38162162427185bd02f923fe2c48ba68fb316243ec817c8d132b7459284ff0a661a2425048f3890a3072478c3d91019064603485f9032216240be48ed82e23e6a46cc3e91185231e6fa8b7b1ced22e67348b7b1bcd208e0368822916b))))) (q (q (q (ReplayFast.packedGroup 6 0x115c7c286070f2211941168f3c88cb0164480845780660164322802d0aee2564113850f05d6178c01689911e0a11260828f4a87bf3bdc0828f3c80b300cc02c81e98ce2189c0f4436786521afc37242af835600ca059c63d0a6e06a427285870926269c839836680b300cc05982af00b20f7c06285e9113a009c3e58da087bf0f7c2c986ab09ce112c2758435875a134441543df818a04147c087cb113a009c6d94059855e016401981ab07bb0f74320853703520f162c683da855f1afc32686bf006602cc18986bf006601643eb880d10b61e5435f828116122254308825d08ee2bb4711425595c62dac3b8422d8b261aac44d84e68357164c355807109d214bc12a41918b2601c42e140b380b200cc0598191045a3c1a0c8c105032222740d480270b2636ac3e58f4c83233f140628ff8816702cc02c86bf101a1344783418f8ada21da059c059006603fc35f9047020a203419084d105860b147a685930a9d0166019802d132215dc297853304c2016408282810652411c35d84071e750166113802d0c8a0e7433884650c4a01ac02c862f07b224dc7c140738c8a2592019c04500663a9c77e8f9500e63e2414185671f5a14dc44e84e5004e13ac6de86971f520f1432b8faa80e70114322802d132215dc4ac88831f5900ce02280b3032200cc76c8eb50a6e22740138d8b11a21aec3078ed6806706ac0598191008a00cc039889d004e063c1e284d10f962034122c6bb1bd1063e29b81a90b1e19041ed407389a2203435d8597203500ce02281ab016606447ea86410a6e22740d48007004e163c6e383db00e6063c49484a1132a12fc624867f0ad20a343c38e4700662adc48a4191816601140d581911d0a182475a4191808a0abc02281911e160a0c35f82448323011437983df0c32187c3c386bf0ed6159c82088bd1612411c12e86a104b60c8472386a70d1a0b0c0c8859706990f7e02286bf0c0e41043c89045080a0bac2f1850f07be11dc3c384a6880b198c16242af9e2e159c7de40b38aee14cc016864512b20bdc178852f132206ac1ce82af005a264405942af9382147436b830f011a03240588973055e0c0c20280970bfd06ae02281db0356105e0828efc8357076c0228435082e06ac7608ed90c8214dc27685b5078a1e443a18ed68357076c45f81ab0c82200a0d5c1db0782041479886a903563c2a20bc045082e10d402286bf020a3c2c1418245848a2344253821d1b3a11dc1808f2c886b01141e0857704c2041435442618c8a25da113c2610d56164c2bb822709ce14cc21a8601108d0ff6338862486cf101428a43138b261aac2258b9085633a446ff824384ba278209fc22307ea04fa01bcc7d08ae00dc84040b3880e02ca0ccc641089213b4320853716ca112444e81a909ca001c2c784f509c60c4c1fe89a70eea24a41be8740808b027402240fb8d7e1aec772407b8d763fea022c42701f6190429b81a9048601ec07d81a90ada227401385370c82109c22482b1008a39f47518ead0d76185c3c89077020a0f7c5b680610bb6265433f8dfc808b01ec07d844903520ac444e8027008a06646c388ad1d89066607d81a9056201ec44e8027008a066474588ad1afd01ee07d81a90a6e1904213807b048711ac276422d818a3c6a03dc0fb0352011422482b1045a01ec1b38ef880f703ec44e80270a6e139421381a909ee3124885856d008a07b4146807b00e611dc1418242856314dc521422d81f6112444e8027008a0ac41b38f1d045a36621b3c6410a6e06a42b6842706ce06ae0d5814105d618341ef436780e611dc1da42b181f62274013853709ca112421384f71892442c0d4856d008a07b40cc828d01fe090c23b8560848710c442190cd017a04e40958984833303ec29b84e5084e190427b8c49035216c4275856d113a009c003804503da15ec1b3844b020a0184039858f09c6270425d867f097a1d9c020866904860ac434840fb8b3a03ec75786bf1cfa3abc4db804481f7167407d81990bea1aec2038ee48beb011449a8ee2833303ec2ce8629008a066474440fb884e03ec022857183da165a07dc0450b3a03ec75786091cf903ee21381110b3a01142b88ee51d8e1aec3c788d1048a382c07d8d908ae3109c088863d0b3a01141ce86bf11a218a47408d7f0bea1e04180840d0c4a14cc25084bd0ae118a602286098d7e26da2fac6bf0f1e2932204c74f09fe047c2048b648bd33c140628f388b2f0eec0fe8ce3012e0cb42cb45b582820f7a1e9c1051e0904461e981108b671afc326459d808a09e4242849f076a05ec3aa879521c9159e17688a68ac71afc261456180e601ea2aac50310fd011e1328046845b1aec3e241218c0617ec297822c80f704140454045824201142b3840700f5099e08281da82f71214424888f12e2239a03dc09d04ce0484016864512b20bac2bb850f0ace109c0ed807b020a05ea03dc5e31dca160c35d807a89f70ac410843a98d760ea2133c121008a109c04e80b282f7178c79d80fd8d76133a059c577005a19144ac853301fa243c42384a1132a099c25e80b281fb00b4322857712b20bdc299852f01fa211c496817a81fb12844ca8267097a03f2261c6bb1e7510e621c891c890704147884121808a109c090864109da14dc0d4846b8b1e0f6e2728c490c1e13dc3a0899306250486022842707b6) (q (ReplayFast.packedGroup 6 0x2440b8810d080e033c6f58fad203223d480d40cf8122101c08f80330cd605c40678fb71c82370c7dc84511226279a067c091080e047c08680330cd605c409180cf04ba11442e882ad09d60b1c27284e705820cd416140cf9afa033c4684123806619ac0488407023e05040ed410d82e2047c048803302ea0434335812282eb047c2038091006619ac091819703b6200c0828174832f15dc2978033005619144ac8171080e089a0bacf3b0752387a0b8c033073a08b40488407023e00cc4a3890d03b6200c0a0c1051e76387c35d878e82473e4472787f3021e3f5208fc0911f3a3fe408f8ddb0446101c7fd80330cd629ec72d411f8122101c7fd8f9d1ff200cc4a3811f1cb63f14430882e8123027404841118d7e20a2048c123006600ac31e88970466044404880330056225c0f68102824704440f6809102e217e430186050dae2e340918515020605020b8c091006600ac1ce817109d2139416484f7038602c41f084c10daa166c0b9c06d2166246c0b982c282e3143c04880330cd604440b881750d7e20344db90d313023c020bac6bf11a105c60b887251b2905c639282b11ad1048e3028033005619ac36b84fd171a19e42db80030b5104460b88111012200cc015863d112e08cc081c605006600ac33586d709fa2e342db85a90006048c57882c5037e0a2c19780d706fe040a091c303064a048c16882fd06fe0d9408180d682e302440888033005618f444b8233024201ce4ac807305ee065c31e802b12b20bc4187808d050a25ca088c091006600ac057839d02ea04446dc8f851f1a121c77b83f50c2e1ca43c884eb13ce1394273844b0a6605c47c4858706a105c63c781050de238ca088c175012200cc01586450aee2564287852f05d6101c1308227006600ac322895905d615dc287810d03b60abc15586b902e2185c83b811085570414781426191da3e620bac10f01220aac1308407068200cc036848d00560e744068871217e0d2c1ac835502e90d6612e890514c23f420bace4d02ea392a1aac03300da00ac1ce8b408697371c3c78b411add0d060ed8105023a3c2a157c66b00650aae048803300560e741308459085229e45e68e42844f131c36b83e482ef00ac14282ab12e50436019802b06b212543228577044e2a643028176812300cc4a38091021a06643c083010a1e11dc157834b06823bf470784510ed609ec42f842c86971c9477c42af80660c0423b89470d7e066428d89b7093e385a12fc76b04f6119a086c091021a097c35f82ae868300cc18dc105062724340ed42af8066251c157810f136e1e3c77e42af936e383a12fc033128e1afc087880d217e26dc12f882f0f1e3cb212fc73b1c35043e0878032821b02440198947021a1afc40690d30a36384c5b98e56821b182477c40918066251c12f863d03321e04180840d0a1e11dc31380c9021a0abc0488f8905631afc0c340918c7a1144216884310b646e4048876b0e3e19d434f42af9f0a11640c3c5e30722061a086c6491c6610f443890410ed610dc84a88bd0d3e1c7c353810c819300cc4a380c884bf00cc12f810f80de19c4087425f823e00cc4a3825f1c8e06ac7c4425f80660e743f5803300da04740ed411f806600ac322857712b231e4556811f0a660bc417b8605084908b603787ea8357097435f8a6b11d21e54568410f806600ac24a8355021d06a624880d6833300cc01581210c7a12543bb8bc10a661b42097cae307860f9a08fc0330056047a087c703088a163408784c50a2a14bc1f0840b15da19e201dc5270a2e04bc432803a823f047c44b415d8ce21a0208fc5330a5e00cc38a83e482233ea41ff8e3c8067027401940b3865240f203cc68f0d1609a40a340738636442a022c321198d00ce019807900660114200886e808b011403980b30066066476c86bf1d4e3b5475a821d101a434c82d8e84816701cc01980450166066476c40b380e601140198645023e3b5c76a8721118210da039c03300f202cc019804500e61b347d6407380e602cc02285671df902ce019807900e600cc022819902ba02cc80c8111043a406c35d83f682bb00cc0cc80b3008a057403941a5957a318a0aec5671e5a1afc38341118c6a047c27f8b65069614bc29983d5076e02c2039c03300f201141e0807303323f54322802d0aee281c35481050872076a03cc079088215d427440738de600cc03980b3834a0442039c2610d7e00cc4068795008a1dac7e886f3080a0bac3918fd3145a102202cc3290cdd00ce01981ab0066016403988dd0c8214dc0d480b3078901ce019805906c21bcc116807304aa097c3b581ed051a09ec0ae8a1684bf00cc02c822d0d7e0c4c751415d9d1e057412f407380b208b45e880731d4108b602c822d055e1afc02c8033045a164c35584e7089613ac41a89b71d010abe35f839d11a2410482289b70a3626a44a0422d8066016415786bf045a21dc2b684e90a1e178c17582c1058a0d044a182b0845b0c8419482c512ae3a4202cc03300b208b41ee83db0b261aac27381a9089613ac21a8f9c87b700cc02c822d07ba0f6c1418f05045a01640198537113a02cc2728ef9004e3c0427586971b290f6e22481a9078216340828f4b0b9214dc05983da87bb16cc1164361835e0d840b481b6845b01640198457045a3e440d480b30b260f72116c03300b2) (ReplayFast.packedGroup 6 0x36541b080231dee192413d83691e0a18ec1c0c39f0f3a0ff21b4c3ef0a3e0e2c52b81cd1e050d8677c802913220d8205fc63b0b8e1cc426a80bf0e7e257c1b487750bfa17ec20e42538c760f2c52b883105d64114160873f058a2bc418c8321065a094c0468017031a096c4644365805226442fb8fb286c336543718f0481c70a041f7864b0f3e20c412d87b301c623121accdbf1c763aa41f780e509120a0452a4351805231620b8c56d0bbd051619f8ea08137026c0a2817108f2105c0ed427f88fe10c4421902f0a962a6c815423b847a15042f2817882e3026c23c809b078205c44a6802282e3026c0a2817113220bec01482c51d4e0c84483892a82e305147d68171135a3a9a0b8c02902e1026e11d814504fe026c1a88355973e050a1a8c36104530cfc7c5409b86a2066423f882304520d5404d8e7d0a8a13641da409b8a421be42a2809a82834114860814086a3009423f83f9132208a41a8427f847611fc0a2827f1b7e0d647c5827b11523ebc3158eff05da3ecc31d87011002210c12c842d0642112c1628b4f05d62362176c52905da20f21acc47f1dfe08a47d8836102860d647d982fb13220b14014832107063aa21b0c47f04523ec400f839b23223aa41b082fb058a0c8435d86e486c33bfc7d983598fba286a13fc23b04fe11fc1a5822907f20d441aa88a906b21b0c37c43599e0218ac31d857d0ed10d5677b88a51f1d0d4678288a51f710d2e0838d94859301a40a0427f847605140cc801f073646441fc826105f60b1436183210df239f4131c57d0f3508ee0a28fa7028a098a0e3c0d508c21ff4124833d07a2145437587cf0826154c27241bf80d609fa0c4c5010d95051600f81450ef2062415082fb04760b14578894d0642328c5fd850f125624ba0c4c1450782109c011867116ed051600f81450c5611b43bc81bf0542071c36182c9061e06221a0c06504fd071e7a28fb305223aa20dfc779028a18ac23681c70c5611b40df82c8861f2e9416641bf837e097c0848ee6859309fc2a4830e838f3e2c1a08fb2813318ac1cd84630e921e844368099148a103c16481c68683097c77f4145884e0f040a28022837f06fc79e42c9892e114a12fc6bf0a52097a148c48914110516164877904761de4171801f0542051414842cd8912410a148cfb31e8a3aa47d8907b09120a043d98290813301c400f839f08c6063452280990fa20b34264861b169d0cd62448bd2861f019475742c9815a2554280801f21f213943a286870b1a31b4528910b1162150206ac46112da1d1406a40ad80d602b2158c4610c62005430a83cf077d0abe23082490a721664301860511c6196a146cb451f410a0e7d38263820e3bf2130c1071e09089e27b831e81ab03543fe422180ca14420a2c27f00ca0622011c14502be008a10fc6c30c99057e361873680470514011821f04423e7c7d4815f1d4e089c7ca8261121a36f2130c27b0d2e260427587f509ca41243c4422787462864236415f89120a0c38e8dbd0cae3eac0af828d1f29088601181450386087e7d08fa71f5e087c7548221051a3e5a110cea909120a0c38e8dbf00e2144210fc0711f5e087c7cb83ed0442089c6df422180e2196210fc071044236fc13d8be90e39008e011841700f9008e0118bba83a71aec7d140ad88c6006c28081d31211008e5d18145055e02b410f80231d1e1224141871d1b4e00541c982c91e91008e01180ad04c20054131850121f21d142c6843b08222e82130c261043f008c0378893015b087c15782b1015a0a3473e42b1815a0414747828d8a86412437f4261820a39f41588d94843f087c15742338d7e26946608728843f0e7c037821f0465093e338806f091e1264222421f80de0e7c3f5821e84671fac0378ef90466365210fc06f020a09846d34023800e000414680b7051a093c0118f4705fa3ed2011c023049e087c6d38dc105fb1aec05942ad8002001c3fe897d0ade334a10fc381020a087c12789391e050a3615682af051a02b2164c6bb0e6d0a361468007060e106c22f84bb218d0a361f681af04f60a3439b8a0f0d761bf45f842b189120a0c38e42ad855a0abe3e18f46855b008c1568da7020a3652156c00704c10aae16f862f012e141c8854261815a08ce1f9822793021fd4338872c828b3e247c383df00e2070c7c586c3028a224c7c68f87044e3e120a2cf8b04663a8424481451ded08ce7c58f8d004636e477b83f30e31089e3868ef6838701c42c9894e837f04247c541998212050a0cbc003000e0e620baca411c0a05c603688928283239c2428281163a19ba094c0e510421ec405d412388a22a42064c4510c8a0322090c45104ba1f0208fc1071e15017600a8403004e00cc5c483e30bc22444305805c821f114430b81e10f2211dc5ad89f4821b0974584410384ba095a06cc57d075d03064068a790f2a085c06040cf80da00cc1f380d9035a2f9a02ec55f0c060172064ca3912d2085c40380c195b625ca039c1051e1900ce019802b113a01ca048cefd104e3c2a039c2f3019e00cc015863d112e08cc090809100e6040a048c0cf006600ac31e889704662e342b681990dae0274030866b01220e74180840d01921fac0088477018204a41c782c7042e04340878fad06ae39b2087c431108242540ea83d2821b393c7c88fd514723f12067c09d021e))) (q (ReplayFast.packedGroup 6 0x41c12fc8b51c29092e18d81070d8622d40e6c5dd1c2d06d603680290fd6188463c895913820daa0c3c30b063600a44c8806d11260e7c3f581b50c7e061c0e68215820e097a0e6c06d073e1fac18d80291322041c36188b5067a07341924187842a1b0c7288fe91e2a148c0c342158d86041c78f851f049506d6014806d073e1fac18d8991036a085414281a10d860d2c4788aae869723c4083833d9ad2387c1c58e1c842b00a418d89910422085410b82eb06960cf470a8e650a46178a1a5c33d020e0c961928e1e867b1b0c53c41b580da0c6c0148893067a09c41a581b4834307f40d08ce286971b0c1cb433d805201b44498b3b005208541758029132201b444981071e3e0c9628f85e2863701b4014851d002e063431089d112b22704178808d050a13ec464430b807a2d12182c03d1f410a0e0d685948223160c194876b0222262423b869b04e2211c5f1856b12e503ce6ce89db1e59013e027808e81472dec03380f3001e235c051884d05050bb623f8110857f042403042b9873e0d2a157c215042609c410b82be84ff18c41574275820a3dba066c0cd0fad097e79282a91c2a366c1118a7883430bc40d042538d7e407a125c1871c25092635f8df0848f1aec1b6419b8c7e0f1a0bbc6bf1ce50366016864508022cd456e8b25122217840cd9084819f1e544d440938502036202dc02d0c8a0c1402d8be6811f00b44c88645167e1ddc24a806f108e25642ad83250a7a05dc22a85d90126110a027c02d132201b41ce91590c8a1ddc24a8847019e156c027853d0b2206b402d808f02f109060128ab2847700b4322830b05722ab20a6c1f10492053403b42298d7e0c72101c6bb0639063e35d805882e71afc309416387de11441f8414581aa026a09dc3ef11a504663ac8afa817f18ec334409b8ffa14e419e83d1094501661f7878a807b02fc01e8229013611f402c81450a6a092c2818f8e80b311fc08c82810276058c45882fb058a0c844958375027201620b1c0a9074a063c7dc413b850211f423f84271df2038c0828f9d03b6264421582fb000e0b14190879b06ea046c39741199d4639f408c88b109be360a08cc3911d5d02fe01e8229013602fc1d08b7b023204ec0b184270635058e77b8e0f04fe11442b6877c827704640b18f8482330e845bd8233023208cc213831b08fe383c7828451206e2e5c4218f0110b62d4c2f5411988fe109c7ce8111062502fe05f811908fe109c1d28059020a076c0c78f8f1b8205cc13d83ef11520fc44618fb508a204ec1298e3e831f1aec30941739f1e0bb47dc4119867e3e1205fc47d09d611fc21383a1078200a411980bf00b2041427e84f703b601b41a889c1216608ec08c82c10ada163c4e882f120de2284058808d0a523edc0b982350d6a18fc3138668817f08cc23f842707823be47ce81110a52076c837806d06a215b411d405989be365201ec229013609d402c8efd017e3a9c2448281020a076c01e8dbd031e3e2445880e31f59063e14084890a8a04ec10140e38a52167a01ec28109120fbc3258763105a04ac3d1803d01c6039471c40bf86360f046de83ef031e3e24011827b04be3eb405f850f048102fe1d084e5017e13ac1da8faa84830f2c3278a56831f00a41198fad0d7e14a45318ad910663ea4445824680b30e04114805903860f044d583a3020a0ebc287852909d213947a58241031d0ebe14084890a8a167c79e88b11e950e8e1e08ee705223c14458818f86d2008a02cc38104ea08a41d1818f00b21f842448281020a369c1f7864b0ec620dc09c84d112563cf41908bfe80b336547738e7d09120164493864a874701c42c984e709d213ac28783a312560c8448f82c4874720146c1438184520e04116c3a104590e06114827503860f040c782330046192431d8381074604146d38f3d07de09ec1d7850f09ca290c2758f49076b1aec39443af87de18ec5318a5720920bac3a1873f0e623d221d1c4e709d213ac2878105100a369a119c0291321063e0c781050465063e7738f050652063c27384e909d6143c1d143a9875a0f34225847708850e8e4028d948733164c27384e90ab215042f089528477139c274811909ee08ea1acc50f14e908ce6d38f4b07de08ca141c345065d09d6114809b1f2a3be41e082831d4609d47c2802304be0da47ce4283820a3cfc2c984e90a1e24ac190888484eb3be41e0806f005226440828f3f0b26139c274895109ee1502123c18b0c7e091a114c28304ea3bfc1ac822911623ecc1c8c5a514350d6677f8fa7073e0d647c581051e8a01c43f58ea9071f23e426889371f610d66012810506b23d1213ac28301362bd41c783911162041c3618ef704f611fc13a8f010f3a14ea1c8c10707f23c121c7c107071e3bf477b86c30022214c3268e7c871f041c77e839f02123b9c1c1c07101690b4e16982c086b3004458f434b8ce2169a141c09b0506109c1ac834b06cb1c2c0a1434b86ca0d2c6df436588fe0fbc32583f11062112c2289045218210c42b6857d1c760fec5ee88ba85070a0c5d1810916b90d865ac8f9686b32bd47cb42838506026c1b083651f2e36fc754848901c60d621b2caf5020e365473e83ef09120a041e480e31062383c3d987b686c30f041b08f971b7e3bfc1f783651f16008c12f8fb306d318ec1cf867122350d861e081071df2) (q (ReplayFast.packedGroup 6 0x88e3218222829b12241e44085806e02140a682250477177476c42258316077e2408324829b07ac0ef814c84270a0438880bb017a1a944fe85d706b6026e44881a6810b00dc04287ef07360f0404d863f0c56084a04dc74d0d86013c1dc880d040a19c41e0828109121b9403280bd06422cc413f4085873600dc1e0851f0d820894042863f0ce22ccc04d8007030d021601b8107010908960f58036842719c42308b330136000c0038225077e0d3c2b586b10426084417b828e84470e6c31883fc83d71b0418741df8d8218ac30b90770a260fa40838b4f089640dc74241b5820e35fa0bac6c3102105360a6828907f2362a0a6c3231da902162898d7f07e63a2201bc085006e256a06cc1751d3100de04280f3140a00dc0a680d8806f0214502802d00ba00dc6c68e871dbe3b6c11186bf14f238140828a411d3100de01b82eb140a041c7448e8d0d8635fc3b5880d2082088c0da90bf21ee075474582c70c6a1c4a02ec02d0c8a01742018b890da61292079cec30133041c740408581e6021404c81eb1fca3ff40438161050217c40a181df201226442158007058e06840a08e5f0fce0ef20efc24b03be0974446888f0476397a10ac2c50642098c42841eb813203cc0f54099810a0da407980992012073e14086bf1612129c12e847715da397a04cc0f30d86021404c8fe905022c24253825d039d02660838b090212097477680991c290216079808505f608540f58ffd0502133c0bd879508090ab619d8f20842b021407982151fca22c41568990842b2cec361874d020e043470a4085810a03cc0f58ffd11e640220f5c33b10a1021607980850279073e3398e50810b073c0429008839f073c0128015163e07ac1b38f6883d7009400a8b1f0d861d34584810904ba389a0e7c1cf0d7e04343a68e5e839f1d3410a40f3805a26440e780f301b207ac7f58ff504960cac0ef825d184622344478e55047707cc83b8795059107ae0e780f301b20d520eec109011503ce0168991039e03cc0ee8feb11e63fd20eec3510d82041c2678f1681e700b407981eb202a3cd414081050286133c0bd8a410f2a077473941eb81e607ac79582a9099d07ae079802d11e6162c086810506b2399a079c23b0d8221c43eb9041212a21a48dc90f70c6228ac083833b1e5a03cc3b581eb058e1c4c79743599482050a1aac10706763c5a1a8c33b1fdd08ee083833b1e61073e0f481ce832f19cc253414d832e05320e7c1cf140a08ec7fa86bf0dda1dac3eb821710b629e414086a50ce6395211dc1cf020e3c7c3618281094e043423b8aed1c25073e11d8645039d04f659d8fe4809f04f41e8804e82831ecc0a0434b8d4e12c21a4c39f07050cf603880b6864b016c43e432387f23b6a166c2cd1e610c2e5c58b0a807f00fc2e68a6082b70a04244892b079a056c882418988c20622182c4890c950b9e6c58d7f14363642171c67103890afe2b6817c855f13ac2d442738a0616a2136c06b120505a60bc816902f9092e3df8bc703bd080659a8eda839f0e74338863108c201dc09e84ef0f5906d6111832280af01c402b41a1803601a40c687e4806f00b432280371231040e31f810282c31214765412f85ce1fe2088c4e906b2139a081c3a1166503060148bcc811f264479a4085820e3ca202dc4db09ba41ba027c26d0d6e04f201dc0290076013c042866b00b6023c0a18645132204bc0b08329036a044406480c10d76040a088c1111ce5040e0888ff501470b8c810408f8076013c02d814302c2021432280291f4e264409781111f65016e02d80858076013c0428143011e00a44c8816102062f3431089590a7e0bc417b8773014606847fe40a380522f3400b83290b06028c46b82bd065e0d1433341a1a02a3cac3b5852911bd040e19489910206397c2c081a12011040e1948991036a08040e7810284030bb473941cf900e41dc0c241b59322399c2c58420830306146f2408f8076013c1aa8085809e00ec1828029073e2f3404280291322023c08282a8811f22d40c0408593220e2445a8e2a809f00ec0cc804f00b700ec047404f809e00ec0cc404f809e00ec01482a1002e004402d81090d86021445a8e26810b1b0c4c888b50c2e38c43648d6a80b700f45a8404f8076016c027808480b700ec02d81988317041c798405b805200ec1cf82a100de2d0400f801100b604240c541a182060804422418b8d8626446d58f5b1c4a3d9412e851f04723d8431f818792c60aba042c645057d016e01d82a1003e0d8201dc02913220c6c0da8187009e016c23b80850342073c027864500522644057824b019238646298c571aee39cc30384a70dda1afc3eb81e10f4e09cc10b82af2372113422782eb0076062a125ce670b1623c20e7cfb31c763e9c35f84b28343092c042c029132206d418d818700b611dc02781a1010a041c0e78f310192387a0e7c1cf0b5a385a0e7c645039d02160d0831b0052264436181071dfa383c78284510afa1dac042875b0efe3c0a0d0c02900da224c08385ad1e2d061e18d80291322061c1858325034240240d58e5e834300a44c8831b036a0cf41a488b50d7e1aec1b68df103fa0684190819b02a2088c80f43499aee0d24739433d9322386415488b4864b061c182430b830e092e18d802900da224c4c88f971caa06ac7fa418786360c2c0c3824b0d86) (ReplayFast.packedGroup 6 0xbec458873f058e366c38f876d06d23c9204cc0331e51021e01986bf0131021601b80070066021404390030856264432182fb11621cfc163825100020b146ee871f06421db47ff873101b2041433786bb03b61ffc056886b02da0abc36c4087810a001c0e18086815b03242734087806609d42158ae90c860bec39f82c506320cbc1bf835f0a4a0da44b54085800e00cc0428d370d7e1dac3eb887110b646e484a82810dca2c24253871b0d420c84193833108f60bac1618705058e059c0ea40858de600cc1cc8281020a1afc25388b508ee2bb47134037800e00cc01b80871e423c540038033010a3ca2043c037000e00cc790800700663c540038033015a385435f810c806f001c0198037010e3f8c80180a38856190c17d873f0a02253423686e109c9021e00380a3020a021a051c59300e2139c05180c98856177c08d817c8147164c27380330a023fa2043c0331eb63dbc042c42b116209440e34037800e00cc01b82f31fc5018e1948062806f070c01b406385021dac50b8a270cc2442201bc033020a3d6c05686bf021a389a003c063010a3a1c0428063000e00dc769808707223b7c17d847f020a3a6421588b1058a0b1c6c683210db61e14225825b07f62792043c08500c63b2c0168991010a018c76f808500c63b2c0168645073a00dc76980070c0e266c702851d1da604740a14085814602140318037000e021c79580c9028610ac45882511b3e050441883048193160c18e86bb11de3cca043c0630146021c79a40a3806e018c04280870146088c11a828103ae40840bd87950efe19ba051c2232029023e07c88c4810f26b4042c063006e021c042808f20123c8c7fe82fb02c20a4c458873f058a15a4190828106ea04ac09b898c811f00b44c88063010e3cd4016808700c600dc0038991011e00b41ce8105019203340a1408f805a264480a408791e6018c01b80871ff9018e03185dd011d018e03180370e8d023e03181071d0600b4003803700c6041c74280c9073a04240a1851d1bf1018e03185dd00c6028c04780370315018e01b806305f62644016821480c7023c0838f29000e00dc0478063020e0e7401680c9021216f40a14063811e00dc08380631e41036680d8a052001023e0f58037020e021c1564063805a26447984037806e018c0478edf0c860bec00388b105823634163873f0e3e1db41b48eda811f018c01b8e87006e018c0478ecb000e14a435f85f70bc62b641f782eb1db627646c6408f806e018c016808f13223b7a047c063006e00b43228a6b07b2155c702403780c600dc04789ad1e6a190c17d82810e360ae404dc6bb1e65023e01b806301363c8c031802d011d026e031809a806f018c003803701b2042c244828103ae038c123834903fa37c41908305124e19ba085c1d7020a0ce44778f7c81c70bec0ef40d98a52075c495877f03e900de031809b006e402417d842b11620b141638ddf064219bc3ff909506d2276c8024037805a0e7c4c881051efa00dc12388b5019b1474739409b839e021e140802d0c8a1afc0438186810b1914321900880c7001c042809b00c6190c17d873f05f61c7c16082c711620de4083871f1afe3a2c3b687311d11018e04280070136041c74686c30fae412c28f8a6311aa018c6bf87091d11026e04d80a385f60b1419080a28137122405181070212135c15482810912185c48b80cd03e6146405d80bd13fa0d4c04d40a39256136c3724085810a26440168225167902160428b3d0d86041c0168645101a0f642ab8df8810b041c0428f29010a1b0c083809985022c2412e81971c290216083808502120a04016839f1dea01c41a4851d1b4a387c12e80e50f7e200433890cd0eca0712042c007020e00dc04240878a1e288425340858d8200b43228281101a185c3c880850e560fa40cf850f030d02160168645032e106201bc6711631001e01b8007010a3b0c04382fb04163c62043cff50d7e245c2948f18810b001c04c808505f6001c47782c504fa0c843724085800e00dc3618107061e3c7a003c037010a001c45880a31dbe021c01280e301463b4c0128e8708fe076482481050cbe0362071cedf002a013c3a68b1f0eba279474c869d0d7e2482051c8b10c62005411080a31e560aa460040538d7637ba003c085006e0f0410082930c62001c6c68ed308fe038c17d826b05821c7c16384151dba1aec02981e1102213ac22589ef1db5038e34e8edf1d0e11fc1e085290a7e04645da813706de28ea003c63101c60bec244828104163cac4c882c50be2001c00083210286050433788310216201a0efc2c50642077a071c0a3135a3cd2051c28101c6028c11ac6bb03ad038e24480e28403021401b82351d0e1d341cd86310ce22a1c76f89e51b1a14a411c8200846b0d0401b422385f6082e162832109120a040efc92b02720dd20ebc28109122034105891682eb06147954085810a00dc45881d702ea08ec0eb8175020e0fe474241d7916205d400a863103ae1af436081df082a406a0ebcc010c2e412408382cc839b144c4254175916200540128b1f020e334c1f481090a263bd2042c037010a0bec111822502ea0b041628af1058e07320bac1071d0a3a240ba8d7e839b0f041908b7705ea04240838143065a068404682350a4a09c412c87ff212a075c12e81cc844b0bec36182810e35)))) (q (q (ReplayFast.packedGroup 6 0x264700413790460772094c02301da04a436188d10a3635ca095c21b14f242a413c8e008253007c3618b8f089621c484a85bb020e367433e8e1681db0a8c41c840102521b0c07688d11bb904a600f804703b9046628d8d76821f146c6b4410d8d7639c2085c6bb2025040e3158b0d1bca030c04a808a81e303643e5805281db185c83b880d0f2a18ac0ee80c38376019c0c680ed0642095c12d83fb118a112c0618ae1085d03b600f88bb147a278c14140e381c6039410e897501b1039635d901c81c721c455590950c8d036635d8edc8193009c28e8198817b11841b88076817315f42174023805a07b406480bd084e02e401140bd817a007c016839b005645641b240c9805a1fb405ec03d051902ee35d86c31f6102e600f8b3e808f0e6c02340b5845e078a01bc6bf006d02b601989c6815319c415840a380663222049c0170f51012e01d8f8a8007072c00140018396000201dc03b004900b6016804b169600b6012802d01260e3c7c54099890a127a049c025043e2b32041c6310105021e1888666808f14741518471031a01a4052804707f5020e237850913f101de03b81f108c20d3c32e82d9009e0e1c5c240638bbe05f202ec4f70d0d00b60198025007a3e1c019865711f23e8a012c001004a00b4025c0871d51009601680010096020c02e802500960174000803301263d040ce800100663d040d78fa504aa018a049c0331f4a02a41cc8f9e80bb00b4000805d1d520004043c033007a3a9202ec02d0002012c02e80839dfe00cc77d405d85f60004016804b00ba0b14190842b04a200cc0828f41010e02b43d58f9e80bb28147d0404b800200f2016c001005a00f40838a051df500b62668025800224bc000803d051a00b40258001010600947d9805711e63e9a012c39d004a1ed4000805704c2191436081071df23bf40878e0e805b000401e828d009600041ce802d010601740498f971b7e3e9c28e8485013238ea049c05d010600b41ce804b000214740498f9d1f5a370c720848501330a0409440938002017408380931df90176041802d073a000402e8fb31b7e3bfc28e8e3b01ca0a04535857f026e081405c405d84c201c414084a708ee0b8a025c001007a012c02e828c8097000401e828d010600040168a4101320a0402580a31f6638ec7d88dbf1f4e039483d848514d9028e0838efd11e63c1204cc02d01da020e000889f00021c2a003c6bb1d9d0006003808305f60b144c88001085609444588099014602b4270816d0b51028e003808305f60b1421582c71162190c5748003124a0c648848525042e0cbc1bf824d0e62075484a80a306d2099a051cac51d15020e00380a3016a000c04180c90176036474287f309be02f46fc40d981b202ea041c007000602d405180c9010603640718ed90fe6137c70586231b21038e29486bf0c2e21c440680591616412484a879505ce29743118e0281b33b040b98ec68107001c00180b50146032401983a11d7e3b2406a87f310e2380431180691b12063428e8017027e09cc2d48ecd010613ac27b863f0e5220d40b783e90896199435787d0819b258c4ec40c980660e62051c003000e028c06680c881ab1afc76840cd814602d4001800700663a047418e8d0d7e22d402c8df9048235fa064c1db01763a341768e848147001c1338003016a001c0198683014641044389045212a041452e8e931bf601641208d80817b188c6bf40bb80663a0a05ac2f3000d028e35f88da806f1aec80d4003800e000c0648037019a053c05180b50a1e13a42b6828101761e6c3098751116d02ee4d68f30816b0a042448711125633cc190883105861ecc82288bd058e02ec05e87bf0d4a12dc15385d706b6069c12e82130fbe1b1c07840a38066028a001c037000e033400380c9006e000c0a18489016a035428784e509d213ac2b6908d10f617141f5854701b20a4479840b590aa038a001c007019200dc001810b0912056c28784e509d213ac43d83ed016a10fc14883291e721b9408184c2816b12240ad850f09ca13ac43d83ef07420a4405a40038006042e4d68ef48007000c071c2911e3d0366266861320d21afc2278cbd197e14aa06accf320960eec2b187d6816b02d46d240c9806e001c06480cd85f60264162850f0ba5032601b80c9019a001c28784e90ada00dc307852901aa04e423940d5846a406a066c489050233cc4958831117a1a943a88916819300dc0038033014603242878529020a075c35d860f1f050326244828119e624ac0eb8831117a1d4435240a380e2164c27489c70a1e0ecc2e9817e81330bec45582c4810f10ac1288593015902161788c44800700cc06a8671028a18c42308003040e1eb41e883ce806f001c0428087006e109c24282810be2076c0518098810f02140438037084e001c08281db00660324215899105f622c41288001058a02b4199816d17f608f42d440c9890a00cc1d081ed0242399431180691bc605044128017031a16a413984eb09ee0a644f483ab02de2c04806844b07d2189c1fd86650cee1892043c037000e021c04280c901320bec1628321062e1e6a064c0331e29021e01b8427000e021408281db010e00cc7f480a388560bec12882c50f7202b2043c037000e028c019888101fa403a042c0370152001a01bc007006600dc0428f21010e00cc04c842b0c86) (q (ReplayFast.packedGroup 6 0x96c052844b13310106017804100aa028636180d880ab0e7c3f580530436015404cc6710ea500be05080ed005e338c0fe87bd046d00be05080ed01a200bc37f80f8805f0284076802f0ac604140d8402f8f22028407680d1002e155c03581ed005e03e447b82c7096a096c04c831f09d6046c1eb40ed81a201ac0c6859302a602e403186ff01f50346035839f0fd6045c068811103ee03b2088c7db01d903460358117073e1fac068859301c603961f781108143051405080e5012f338c0b680970c1e004418140e581f2010626888f7111e0b1c25a825b04ba010433880e50b7d03e647e81050d763a2a076c0ed020a1aec6da40a18b26054c05080f8828b0e7c03787eb022e070c0b2865f028a015410d8d6a82cb01bc08b839f0fd61f6c07681050a1635aa0a9c791209201c42c984e909ce143c27583a8827b1b0c0bb40f98fd2201c37f8a5d0279008e02d80f1067e03cc0b386fd002e008c01b83a11892054c0b78b7b02ca23dc16382d7020a12d403e825b019e063407c416f82a6008c00b824504360fbc082807d031a199c3c185a882cf1bf40b3416d83fa0b7c11b8503014221d409341678046054c0b3825d0e66086c082824500fa243404f816482cf1aec73541658d763b5a0a9c6bb1e5d052616f8555077504fe09f82d102921fda0a7c337037904f635d8e0881e71f5c817902b10e242540f740538d86014a078c09b0079034e00b8067031a27440a0405b80b6034c00f80f1027a03ca078c05b01a6007c079864d00b6034c00f80f301e2040c1b4809b005a1b0c0628ff082071b0c35f8ff481e319c40c888f902061bdc07840f381e619c40c88bb881cb1a9c19a40d380b6007c0698ec111f20394326413f938206344e8808d0372023a069c0d3067e04f647c813f0c99034e19f8ebe80b7034c00f814f027a016c0a9839f02d62dec361816682a701bc1cf8f1902a62dec0828f5f073e11a45228aec82a73954399821b0fd6375202dc15310ae054c0b6805b02ca0c84407416d901e0c8416282eb020e179c7094165858a0bac0b2816682d71b0c08388b51c25059e46888a282cb1f5c0e8904b205e085c0fc8b4704e20fa43a54153867e3faa0a7c09b003e034c7cb809b15e9034e0a980d3029e15c20b0c06f049e161c165415b843636620a9c0d3003e1cdc03dc6bf00f504e635d86bf201d038e35d80e281a7034c09c814f80de045e1d0850305be18bc04b87eb1245034e09c822d0272007c04d8117029603444278dd905fa36aa068cc4907422f340378593019e27040c684e91176177c04681790a6203d406880d30382059208bc139003e053c04d81ed022e1ccc1b48428829f026c0a54139829e04e448683ba8273053c00f84d50272005c15541398136052c09c87331ca60e94728414f803e0e8404d814b029e2dec18981fb058e0d5c17e8e58829f007c04d814b029e374409f88d0829f213c19f8dd2829700f47c94117813635c408b88d11c690516427810501d9050662489c1031a221a09fc6bb1fcd04e604d81ed042e10a40aa83070915045e35d8e5880ef134c00c807706e6045c5768b1b15cd013e31c8461009e0efc5ce829e826f096c14f412b8b06080a094c03310f21932092c879020a042e35d8f2682071aec7b140f9811a03e488b40cf85f2033a078c6bb1e3903b635d8da281cb1aec7f640e38d7e37da067c32d0589030e2c98110817319c410485c0814f1aec6f040498c6e00e4024409980d61174053405d8296180c02e40498742007428182e91026028404c850701720494024816a817324f4050809904d22f2a05bc2db05820b0c1ae801d031a27043fb8a510346199a059c7f52055026e16d81fa80ef01dc3678aed018e0dca04cc50312fd024645c8ed48107184c78b407795da0dcc53e8942803f0bcc00f40658d76398a026c105013500c635d900680471b0c085401f8aba013420a80830c62007c011846119a61b2c3d6804f13860e1c3b34023809a10540118065012200c4072811304ba0432018c39b0232203403b803110461e5405788b513520a72048c6c30c6224d428d8e6911a217742dd8d79181e398203bc0e304ba27943838e6e80cb013420a80230106007c0f6847100ca011c03b809101ca042c06c848504f223dc0898153069a20fa048c80d0f2a02440598e9881231c1c87283291ef101961d8850508e20a8c00f839b16f6019c0dd80650ade17f426480a5031a046c161828b02c901de00f80470d8619343b7406596362dec211404d809a118420a8369048e007c66983e9053601dc2a4833d037e02dc0118091023201940e64091853604ac40680cf1b590136026841501221b0c19f810a81230244011804d0132410486081190536112c28d90371ccd026608380990536112c82090c10a3640dc70b409991a2146c2ee8d748123008c20a883901221b0c42780528123008c026809108e220e4438880d208242543ca90c10132040c12d83fb011604140ba40999072007c023808b11a20602048c107107218c40f6880d20821e5486081dd0342030c048404d8046026405c883910ba013472f86bb0a3502e620a802301da02e420a87ed01e20466665821b023103b615184010173401c4568dde8133105401180ed02520a6c42e844b01721af404c40b9a002398c40a80b8813304dc42e851b1cba) (ReplayFast.packedGroup 6 0x150c1e483351b9a3f741f486a70c5a08fc05f407d944a3f62033c1071fb101864aa800f89063d5a006c11f1f9e003c7de80331f8e0034785807d00ce1e940308fd080fb1aec7e94061801e3ef40198fc70c2e01648248dc71e161e2c1f4810500fa24344e080150c4e288c7ea8c490c76033c04681950d6219a2007c11f05e63f3a006c149012d00260048b7a8017003c006800980c2002c00488fa80c700f47c34061800e0e7c31080ab00c20e8404780628157002c09f40a99f7e3f241f68fd68133129c7ed408f8c3a1884065803a80570b5416e809912c200ac162405f85b6017c047405b80b62f5a02ac01d0c660b840c1805503cd029e17c81b8802b00542f6409984620262050c2ef0049027e003809b0029016e17b80b503c9012611880de805707fc1b1822b0a490056024867107420bcc00a86270c4a08244d940159d62005475e86bf00663acc30b904900563ae2024ceb500663acc00a8ebd0d7e0c2c75a80331d6600541148ebc80570fb4015401580663acc00a8d8500b63aec30780490a06143c016809f1d72291c09a409f80b63aec0198eb311d60e9475a405b802a361402d8eb10066063c759405b80663acc440894d0a023aec75c84e50d76027a00ac0331d660054313805b0ce23ad430986bb074a3aea00ace7f00663acc00a8eb11d720fb405086bb020a3aec74880b90a5a3ad2050ceb900661e947594015802a0e4c75d86bb00663acc05486150c623ad417f84f509f20c740b880b0813f143c342409b813a009204cc2cf13220bec215852506120b140ff820f12c1023e11789de81173c240838fc8810f3c24038c1051e9d019e0838fce806300c47df40558c660152032c46109ea1f3a031c1050959016e1d085a080ab08ac0c182e480a701b406d4051820e365a026c0731ea500c60838f0680573af40ab8e7e803f0c7c11384fd003e02c2013c44714de111200fc5150bbd001e018801f000e00ac01386c30c9a0134361805111a213cc0da40518d86041c28d8df8809b1b0c326839d0136013406486c3020e23446bf404d8d860144026880d21a6014c701885911ca381a029c10702463a12028c6c311a101366c581231acd009e39b802b0062001c0288027006609ec27980530066028435f804d1dbd009e028802b0062001c019839d0136015401387b5028609ec03180c509a2016c082830108ee1f547954063806619ea02ac03304f60154029c8f711f20b1c615805280ab09ec1bb8d8c80a300ac018800700aa00cc13d806504ba014404f821d03d23b6a02ac02b003e00c4003803300aa009c0318065821a23e4702406384ba018c019825d0cbe266c04f8ed280ab00cc13d8055043630ac02882c711ee381202ac0711aee04846f2402b800e19ac0af80070062007c02a8737000e00c4015806504ba018c0ae4065806604f4026810c8057001c015803100660e7404d806504ba197c031899b1e560414485814280cb3864082890b1c55018e01986410c7a044c129405580aa041c36188d1021d01560198119005600cc03180530492013402a40638066086c3998585021901560198d7704923794228865f0c8225a200fc031000e0e7402a8063003e019401387b50d86019c2ab81090136022c74987071ec1019e003866b00c5019600f86c30cd6041c0ad81ed01fe42a2031c03100aa007c0b54055800e00c4019839d00aa009c03187b500ca007c7af8ff1065209ec180840d208e11dc13e8103069603aa032c027073a018c3da8033003e3d7c4d48acf1001018e019801f1caa09ec28d825d04fa040c0288113042e3fc4206815480ab001c018803300aa09ec00f8dd50f263b0a02dcedb02f6404202ac007006200cc1ce802b003e375410d8733179a3952026c641057100c6003827b0e2e026c01980bb19c640cc0fe402f99c60b7c0fe802386ba005c43f8023024d001e00387368047064c19740078046016c003802f0d8601341cf80310d7e402479181fd11f204141908ecb1ed201b43f58ddf043605440698e5e809b00c40fe832119c60d7417588f90d7e1b0c8048ecb1ffa34fc79184d5020a3da44e0808d052a013472f80170281013612e865f08a217bc5638151093a1ebc0408573043209dc0a740318d8600c2017c09b0519001e011805b009a001c02a806300ca00bc47c80d4805f338c0fe802f103e08da032c0070292015604b800780aa0194003810b04f223dc1638105185604a40538069027d019609c810b020a034c43c405580ca097402a809f000d015603287f300aa0974092806f0b261b5c1cc84e909ce14c4275848f15460c5202ac6bb20010136011809b005a013402a806380ce045a02ac023012e013604d81d2808301ac0c6859302d100be0358593031a018a011c0f101e603c4011805b005e01040268ce303fa0d741978387070a0d141a18055010e01ac2ab8017025e1e64055408780aa023a038c6c31b19015667182eb05be0e7c03787eb00aa005c333404d808200bc19c81090099010601780710082338c16f8087011e005c0c687f7062204fc333408f91f21b0c2858e04810f338c17582df00e20e7c3f58055002e063404387f680ab02cc04c85e70d8635da020c9c100e200bc1cf8247189201040c689d1011a0154050827911ee0b1c61584b500a6096c0474055802e1fac46480f500a6))) (q (ReplayFast.packedGroup 6 0x2c001800500a6000401286530259001603a81c30ce2000c019806f0b8602c41838004801701d40e18671000600cc00583e9004201bc2e180b1000b01940298005116a052a010c01300160fcc3248003013e014c012802100be02ea029c189004f22d404e80aa8017004c3eb904b0016053404f400b80261f5c825867100de170c05883cb0a1e2682001c0130f4a000c31380130016018445a812d0079002e82090c10026016401380530c7e01f40318d9d030a002c6c940638026010c6f589ad0ed614a404f82970e4d0186001801300b2009c02980431c2e35d473685290199014e003804580860032013c627000e004c1d086710c4a18fc02c9041208a009c02288b5025a013a013c0070742189c33886250c7e070c019806b128611a403185870062009c044800904b602546d44045800e070c33880131c9e388c148876b0652027c404806f00c1000e001867103860114029805b1cee38b404e8329004a01bc43b80618ada170a02dc0770059014e0228003000e004c0078fdf1c961bd4576904908ee07647874045800e011445a809d009d011600180750386004c45a803d000a026a001c0070026000c006901900b2379c02288b500be3ea2022c013074226b40484003800e004c3c780031c9601643bd80931b95000e3c780130742027401e800300b21f5c050904b005a286c70d40438c26004e0038012804707f416f8ce30a06008a018c34d0f2e0b0a009c09d0062004c016c02500860e845e64013806200ac0098427005a01141618321013a050c03c80330272014c0198583116a21dc7d24053823a3992022c0450c4e04b402280310c7e0094021819b1606256417b82d70119011616b803100f200b4015806100a6448404e802518a209bc022828506fe0ad40528c6301ba218c0514053805a004c213809d008f011c021802500c22564581804505ee02d4080808d014a0bcc34882b714020372023c0610c32187c41d85bf0d261acc3e982f308e90116021802504222c0c05a402d805a02740218045071a0e1417882d304de256416080611805011600984271382006604e8025008601b4016802b0066023405a80190586011437380d701460acc07b858f016e010c10886190c3e132c24d4045876620640564019813a00940218045033601b401582bd110a00642c480470422186430f805b00a60acc15d868f0b7e220462e405b806621cc24d80b9097206942724047813a0094021804500560af400c802d0066448408082b700a6126c01980b90972139455e8690808b01b401582c513f6083415b80b700a62064051402d865a4402015c99105f610ac0158042802700cc00981c31cba00b40198001046606ac80140138066004c713809d004a3d0411981ab1edd004e009809b0066397411990030d7e22d4016c09d1f3d004e0228013013a00b2009c671046601bc2e1856d020a011a002c67100de170c058860b0b0e16341508233005218cc002805b00262eac33c84330f8e01a2023c03301de3ca2022c033000208cc0828f290d7e097a018c033099a027402282f3015e3c240238e450fe600c4338819100e102ee4d68dda817317f42d740b78352038205ac285050e0232059c7a51c9502c62c68160815f00cc0038fba8157001c7c240a5876606ca050c8c71dc5024e004809e811f002c7084087882a003a023c033008d0136005804c80c7116c357878d1759013e019806280430084027405d80861ab2008c01100b9000e057800280fb0024050407983fa338c099803b0742010c04b8bcd004901a6319807880cf00ec77b4061957a051c27340478016021a022c04b00663e1a021c029004901062258136802f3924005c00b008200c4034818d002e19c457684690aae029413680c7097e13cc0134031800e0032005c043031a01a416882d713a202341bf800b084e06340348017006217ec02281b704ca2322022c5fb0c06265a018c031022a06340348017027e1f22005c031022a0b5c16882c7016e0634034801709ce27442b6808d0b520114004800a80630b5c168818d00d2024c01884f713a2023402281c90766163c0bc4031812601a4023813f0061011e168818d00d216e41fd89d1037100c616b82d1031a01a400b889901260b7c00b8031008e1432018c041000e024c0c68069002e182c28287d1089600c404985fb09d6063403482bf20d101160c68069002e029415983fa80870b043fb831110fe1594034813f2215002e005802d0896096c254842e808302dc18d8024801701a44628043001500662c781ad22c1003e2418f1100ce010400680191f863d5c007806900663f2c23f84af027e3732020c0191f863d5c0078a251fb200cc2c98fcb01ca37340048040803301147e58019001a289423c8fd880333c440308066801f003c7c78e4d1eae01f43618fd900663f2c04780191f85023e32f87f302a6003203ec00f116a3e3a022c03300f9003e5128fd900663f2c007801980c211e4006400f944a3f6402280151f86003c006801d1e2200644298dcc803300cc7e58fc307de04140618f56801f28947ec80331f96003c00980191b9a058c726400f808a00545128fd900663f2c23f800f00663f2c1ca84af1b99011603e808f001a01140198fcb0f362e2c495408f80663f2c24480611f86011433785f310023f84825885b060a) (q (ReplayFast.packedGroup 5 0x2bb423b80091fb6026430380110ba900260008017001a003c7248aed08ee004c00480051f7e0da4054887b09d600ba007c001002e0034338839f001218bc31280051f7e197c45a87910d7e3f6c1b482df19c602a438788b3075500260008013000a3efc00b800d001e1aec00c8009116a3922004c001001e1aec009867108d22bb44a1806b0f1a176c09d84bd0012128a00cc001000a3efc00b800d0ce2189c45a8fd71c9201ac2e54005810e000400b800d037e001472440178002005c7df801d05460fa400c800f0036004c1d3904b15f1006e00d8b1b01fa005200ec001002e3efc7248005010d00660008017082a3efa00bc0010396109c00c8001002e00046898d1704ba114432f87af0f2241dc040807f075a27d45b6842d0b4612ac2a68579103a44a42d1800509e1006603982a4801300246e44011802601bc3a980108027000404e80070076022a008c001000e004c0088dc91bbe379401d8019009237b200cc0011be2007401d8019083e1fec6ea401d800200ec00c8001083e00e46ea84511aed00660008def0dea412450d8d9e80230004004801900223f6c7e48e491f7e1afc3f1800c8033000441180190aa2091a00cc0011046002400c9041208a00440068f5313e6010404a4019800200ec02582a504863922009c0070032004c08380010076039c6cb401380260074429805080330004037839f01ce372401d80292189004e00e82a08023000402f803a8017041c0478a30800701cc000c0010046025a000c0010056001c005800d0006250c2c3803103860084576846906d2007c30584bd0e82318c01a80a70e7d002e00380010056002a001c0010056001c001800d0017003c35d8042800b1aec45a4003800200ac003809d009e003c35d88b50312001c000802b06d2003c35d80130166390a000c09d0002001435f8002800b001c000802d0919000e000800305e601ea001c013007a001c000848d004a1aec73c87f30cbe00dc33881c300de170c3a980b10022038a000c00b000a006402f8013007a0bcc000800310e2203484a879514ba010c7294019800a000c1798007004e390a005c005000e000400580451382021400c400b8016189c00182f3000204b40a180470025002e00182f3000a00040038013001600cc6638143008f04140414033864200cc1bd8387068e0d0c02a883b0b9e0172019c32f05ee0b0416d8159008d00861be8385065e0c32005c00f001a04ac7a640058002001c00280e9008a1bec01240058002001c02280030002001404f83a10181001600980050ef63fba002c9ad0025000600081890386000c09881890386001c02d8cae8003) (ReplayFast.packedGroup 2 0x1c00080030009000604e80010075001604e80070002012c08380668007000c00588b50d86000e00080091c92001400b800d017a3efc0018f5300ae3724000825d001e005401f81e91fad003e00086710e7a2ac47eb844b0b550026000804c800b00040028fbf002e0034338800f1c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41591 : (runProg 6 (evenMask 217) (s41591,get4 s41591 0) p41591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h61 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41591 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7773,(R u65 Z19 65)⟩,⟨Z970,Z5205,Z970,Z970⟩,⟨Z1847,Z5942,Z1847,Z1847⟩,⟨(R u112 Z2476 112),Z6892,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3799,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5393,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R u118 Z2774 118),(R Z7058 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z404,Z4759,Z404,Z404⟩,⟨(R u32 Z1419 32),Z5565,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z6380,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3018,(R Z7314 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4969,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5764,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u61 Z2314 61),Z6733,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7477,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7830,(R u65 Z71 65)⟩,⟨Z1003,Z5257,Z1003,Z1003⟩,⟨Z1868,Z5994,Z1868,Z1868⟩,⟨(R u113 Z2513 113),Z6932,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3852,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5417,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2027 u119 119),(R Z6243 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7082,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4816,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1466,Z5616,Z1466,Z1466⟩,⟨Z2204,Z6444,Z2204,Z2204⟩,⟨Z3054,(R Z7362 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z739,Z5028,Z739,Z739⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5787,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),(R Z6773 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z7532,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3661,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1034,Z5291,Z1034,Z1034⟩,⟨Z1918,Z6048,Z1918,Z1918⟩,⟨(R u113 Z2615 113),Z6957,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z330,Z3871,Z330,Z330⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5480,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6288 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2907 49),Z7129,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z573,Z4888,Z573,Z573⟩,⟨(R u96 Z1546 96),Z5692,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2240 u75 75),Z6576,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3104,Z7402,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u112 Z2389 112),Z6803,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7591,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z191,Z3741,Z191,Z191⟩,⟨Z1133,Z5336,Z1133,Z1133⟩,⟨(R u118 Z1956 118),Z6092,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨Z352,Z4696,Z352,Z352⟩,⟨(R u74 Z1347 74),Z5537,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z6338,Z2110,Z2110⟩,⟨Z2987,Z7160,Z2987,Z2987⟩⟩,⟨⟨(R u9 Z637 9),Z4923,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1601 96),Z5731,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2279 112),Z6664,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u61 Z3165 61),Z7447,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z927,Z5148,Z927,Z927⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,⟨(R u112 Z2432 112),Z6853,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,Z7630,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,Z7780,(R u65 Z27 65)⟩,⟨Z980,Z5217,Z980,Z980⟩,⟨Z1852,Z5958,Z1852,Z1852⟩,⟨(R u112 Z2480 112),Z6898,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z281,Z3822,Z281,Z281⟩,⟨(R Z1195 u85 85),Z5403,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u55 Z1996 55),Z6146,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 Z2780 118),(R Z7062 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4774,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1431 32),Z5574,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2180 74),Z6412,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3025 u51 51),(R Z7323 u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z695,Z4992,Z695,Z695⟩,⟨(R u96 Z1650 96),Z5770,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,Z6739,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7493,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1015,Z5269,Z1015,Z1015⟩,⟨Z1873,Z6002,Z1873,Z1873⟩,⟨(R u113 Z2550 113),Z6938,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3856,Z297,Z297⟩,⟨(R u96 Z1229 96),Z5425,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6258 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2846 55),Z7088,(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R u74 Z511 74),Z4825,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u61 (R u21 Z1486 21) 61),Z5646,(R u61 (R u21 Z1486 21) 61),(R u61 (R u21 Z1486 21) 61)⟩,⟨Z2209,Z6540,Z2209,Z2209⟩,⟨Z3067,(R Z7368 u75 75),Z3067,Z3067⟩⟩,⟨⟨Z748,Z5046,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5810,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6780,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,Z7540,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3670,Z175,Z175⟩,⟨Z1039,Z5304,Z1039,Z1039⟩,⟨Z1923,Z6064,Z1923,Z1923⟩,⟨Z2628,Z6964,Z2628,Z2628⟩⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,⟨Z1325,Z5505,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6310,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2950,Z7137,Z2950,Z2950⟩⟩,⟨⟨(R u74 Z605 74),Z4902,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1556 96),Z5701,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6596,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3111 61),Z7408,(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5094,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5846,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z6811,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,Z7598,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1139 118),Z5362,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),(R Z6108 u75 75),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2677,Z7010,Z2677,Z2677⟩⟩,⟨⟨Z366,Z4732,Z366,Z366⟩,⟨(R u74 Z1353 74),Z5541,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6343,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2993 u121 121),(R Z7294 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨(R u96 Z1605 96),Z5742,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2286 112),(R Z6715 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩,⟨⟨(R Z933 u81 81),Z5164,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R u112 Z2436 112),Z6860,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3569,Z7797,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z985 u81 81),Z5227,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1857,Z5970,Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z6919 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z285,Z3826,Z285,Z285⟩,⟨(R Z1199 u119 119),Z5408,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R u118 Z2784 118),Z7069,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u74 Z499 74),Z4785,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1445 96),Z5579,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2192,Z6420,Z2192,Z2192⟩,⟨Z3035,(R Z7329 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z706,Z5002,Z706,Z706⟩,⟨(R u96 Z1654 96),Z5776,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2336,Z6746,Z2336,Z2336⟩,⟨Z3324,Z7499,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z1019,Z5276,Z1019,Z1019⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6020,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6944,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨(R u96 Z1238 96),Z5453,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6266 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2879 118),Z7097,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5658,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2218,Z6548,Z2218,Z2218⟩,⟨Z3080,(R Z7375 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z772 u75 75),Z5055,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1751,Z5824,Z1751,Z1751⟩,⟨(R u112 Z2375 112),Z6786,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z7549,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z183,Z3704,Z183,Z183⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5311,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨Z2648,Z6992,Z2648,Z2648⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5514,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2086,Z6315,Z2086,Z2086⟩,⟨Z2962,Z7143,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z619 9),Z4906,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1561 96),Z5713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z6620,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u61 Z3118 61),Z7415,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5107,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,Z5852,Z1797,Z1797⟩,⟨(R u48 Z2407 48),Z6839,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,Z7606,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z5372,Z1148,Z1148⟩,⟨(R u118 Z1969 118),Z6116,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7019,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z379,Z4736,Z379,Z379⟩,⟨(R u89 Z1388 89),Z5550,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2159 u10 10),Z6362,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2997 u121 121),(R Z7300 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z659,Z4936,Z659,Z659⟩,⟨(R u32 Z1633 32),Z5746,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u61 Z2301 61),Z6721,(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7461,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5183,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1827,Z5872,Z1827,Z1827⟩,⟨(R u48 Z2462 48),Z6867,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,Z7748,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3616,Z7806,(R u65 Z67 65)⟩,⟨Z991,Z5242,Z991,Z991⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨(R u113 Z2506 113),(R Z6925 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z6238 u75 75),Z2021,Z2021⟩,⟨(R u55 Z2796 55),Z7075,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u74 Z503 74),Z4803,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2200,Z6424,Z2200,Z2200⟩,⟨(R Z3048 u121 121),(R Z7355 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z721,Z5016,Z721,Z721⟩,⟨(R u96 Z1658 96),Z5781,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2344 u125 125),(R Z6769 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,Z7525,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨Z1024,Z5284,Z1024,Z1024⟩,⟨Z1905,(R Z6038 u75 75),Z1905,Z1905⟩,⟨(R u113 Z2558 113),Z6951,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3867,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5468,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6282 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2895 49),Z7101,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z525 9),Z4867,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z6570,Z2236,Z2236⟩,⟨Z3093,(R Z7386 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z777,Z5063,Z777,Z777⟩,⟨Z1760,Z5830,Z1760,Z1760⟩,⟨(R u112 Z2385 112),Z6793,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z7564,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5331,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,Z6076,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),Z6998,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z348,Z4588,Z348,Z348⟩,⟨(R u89 Z1340 89),Z5529,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2096 9),Z6322,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2970 u50 50),Z7150,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z628,Z4915,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5724,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),Z6632,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 (R Z3127 u53 53) 61),Z7421,(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨Z920,Z5139,Z920,Z920⟩,⟨Z1801,Z5859,Z1801,Z1801⟩,⟨(R u112 Z2428 112),Z6845,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,Z7615,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3773,Z262,Z262⟩,⟨(R u21 Z1160 21),Z5378,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1978,Z6132,Z1978,Z1978⟩,⟨(R u118 Z2768 118),Z7034,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z391,Z4745,Z391,Z391⟩,⟨(R u89 Z1399 89),Z5561,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,Z6372,Z2167,Z2167⟩,⟨Z3006,(R Z7310 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z4952,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1642 32),Z5750,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u61 Z2309 61),Z6725,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3264,Z7468,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5189,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5895,Z1843,Z1843⟩,⟨(R u112 Z2472 112),(R Z6885 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3509,Z7757,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z7774,(R u65 Z20 65)⟩,⟨Z971,Z5211,Z971,Z971⟩,⟨Z1848,Z5946,Z1848,Z1848⟩,⟨(R u112 Z2477 112),Z6893,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨(R u55 Z1167 55),Z5394,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1991 55),Z6142,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u118 Z2775 118),(R Z7059 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z405,Z4760,Z405,Z405⟩,⟨(R u32 Z1420 32),Z5569,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z6392,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3020 u51 51),(R Z7317 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z680,Z4971,Z680,Z680⟩,⟨(R u96 Z1647 96),Z5765,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u61 Z2315 61),Z6734,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7486,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨(R u113 Z2516 113),Z6933,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z294,Z3853,Z294,Z294⟩,⟨(R u32 Z1218 32),Z5420,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),(R Z6244 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7085,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4817,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u61 (R u21 Z1475 21) 61),Z5624,(R u61 (R u21 Z1475 21) 61),(R u61 (R u21 Z1475 21) 61)⟩,⟨Z2205,Z6534,Z2205,Z2205⟩,⟨Z3055,(R Z7363 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z741,Z5035,Z741,Z741⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R u48 Z2352 48),(R Z6776 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7536,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3663,Z172,Z172⟩,⟨Z1036,Z5293,Z1036,Z1036⟩,⟨Z1919,Z6050,Z1919,Z1919⟩,⟨(R u113 Z2616 113),Z6961,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3872,Z331,Z331⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5484,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6294,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7130,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨(R Z587 u10 10),Z4896,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1547 96),Z5693,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2241 u75 75),Z6578,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u61 Z3106 61),Z7403,(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,⟨(R u112 Z2390 112),Z6804,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,Z7594,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z192,Z3756,Z192,Z192⟩,⟨(R u118 Z1134 118),Z5337,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨Z2673,Z7006,Z2673,Z2673⟩⟩,⟨⟨Z353,Z4708,Z353,Z353⟩,⟨(R u74 Z1349 74),Z5538,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2130 u121 121),Z6340,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2988,Z7161,Z2988,Z2988⟩⟩,⟨⟨Z646,Z4926,Z646,Z646⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2280 112),Z6668,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z7450,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z930 u81 81),Z5156,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,⟨(R u112 Z2433 112),Z6854,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,Z7733,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,Z7784,(R u65 Z30 65)⟩,⟨Z982,Z5223,Z982,Z982⟩,⟨Z1853,Z5960,Z1853,Z1853⟩,⟨(R u112 Z2481 112),Z6899,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z282,Z3823,Z282,Z282⟩,⟨(R (R Z1196 u85 85) u119 119),Z5404,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 Z1997 55),Z6147,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 Z2781 118),(R Z7065 u75 75),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u74 Z496 74),Z4775,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1432 32),Z5575,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),Z6414,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,(R Z7324 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R Z697 u10 10),Z4993,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),Z5773,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨Z3318,Z7494,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z5271,Z1016,Z1016⟩,⟨(R (R Z1892 u33 33) u53 53),Z6004,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2551 113),Z6939,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3857,Z298,Z298⟩,⟨(R u96 Z1232 96),Z5427,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z6260 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2847 55),Z7089,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u9 Z513 9),Z4837,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1498 89),Z5649,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2212,Z6542,Z2212,Z2212⟩,⟨Z3075,(R Z7370 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z749,Z5049,Z749,Z749⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5813,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6783,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3672,Z176,Z176⟩,⟨Z1040,Z5305,Z1040,Z1040⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2645,Z6965,Z2645,Z2645⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨(R (R Z1330 u10 10) u25 25),Z5507,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),Z6312,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2952,Z7138,Z2952,Z2952⟩⟩,⟨⟨(R u74 Z606 74),Z4903,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6604,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3112 61),Z7409,(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨Z883,Z5101,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5847,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z6812,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,Z7602,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1140 118),Z5368,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),Z6110,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2678,Z7013,Z2678,Z2678⟩⟩,⟨⟨Z375,Z4733,Z375,Z375⟩,⟨Z1360,Z5543,Z1360,Z1360⟩,⟨Z2136,Z6344,Z2136,Z2136⟩,⟨(R Z2994 u121 121),(R Z7297 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z653,Z4930,Z653,Z653⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2287 112),Z6716,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u61 (R u55 Z3222 55) 61),Z7455,(R u61 (R u55 Z3222 55) 61),(R u61 (R u55 Z3222 55) 61)⟩⟩,⟨⟨(R Z934 u81 81),Z5166,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,Z5869,Z1819,Z1819⟩,⟨(R u112 Z2437 112),Z6861,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3496,Z7741,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3575,Z7800,(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z5230,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨(R u112 Z2485 112),(R Z6922 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨(R (R Z1200 u85 85) u119 119),Z5409,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2014,Z6164,Z2014,Z2014⟩,⟨(R u118 Z2785 118),Z7072,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u74 Z500 74),Z4789,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1446 96),Z5580,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,Z6421,Z2193,Z2193⟩,⟨Z3045,(R Z7330 u75 75),Z3045,Z3045⟩⟩,⟨⟨(R u74 Z714 74),Z5007,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1655 96),Z5777,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2339,(R Z6764 u75 75),Z2339,Z2339⟩,⟨Z3326,Z7522,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3647,Z158,Z158⟩,⟨Z1021,Z5277,Z1021,Z1021⟩,⟨Z1899,Z6024,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6946,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨(R u96 Z1241 96),Z5459,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6268 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2882 118),Z7098,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z519,Z4858,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5662,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2226,Z6560,Z2226,Z2226⟩,⟨Z3086,(R Z7380 u75 75),Z3086,Z3086⟩⟩,⟨⟨(R Z773 u75 75),Z5056,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1753,Z5825,Z1753,Z1753⟩,⟨(R u112 Z2376 112),Z6787,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z7550,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5312,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1945 u54 54),Z6073,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6993,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z344,Z4404,Z344,Z344⟩,⟨(R u89 Z1337 89),Z5520,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2087 9),Z6316,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2965,Z7145,Z2965,Z2965⟩⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5715,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6622,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3121 61),Z7416,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5109,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z5855,Z1798,Z1798⟩,⟨(R u48 Z2408 48),Z6840,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,Z7609,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3767,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5374,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u118 Z1970 118),Z6118,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2762 118),Z7020,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z380,Z4737,Z380,Z380⟩,⟨(R u89 Z1390 89),Z5555,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2162 u10 10),Z6364,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2999,(R Z7301 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z660,Z4937,Z660,Z660⟩,⟨(R u32 Z1634 32),Z5747,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u61 Z2303 61),Z6722,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7462,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5184,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1828,Z5879,Z1828,Z1828⟩,⟨(R u48 Z2465 48),Z6871,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3503,Z7751,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3617,Z7815,(R u65 Z68 65)⟩,⟨Z992,Z5248,Z992,Z992⟩,⟨Z1865,Z5980,Z1865,Z1865⟩,⟨(R u113 Z2507 113),(R Z6926 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3831,Z290,Z290⟩,⟨(R u32 Z1210 32),Z5414,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2024 u119 119),(R Z6240 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2797 55),Z7076,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z504 74),Z4805,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z5585,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z6426,Z2201,Z2201⟩,⟨(R Z3049 u121 121),(R Z7356 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z724,Z5018,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5782,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2345 u125 125),(R Z6770 u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3654,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1025,Z5286,Z1025,Z1025⟩,⟨Z1906,Z6042,Z1906,Z1906⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3868,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5470,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z6284 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7104,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R u9 Z528 9),Z4868,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2237 u75 75),Z6572,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3099,(R Z7395 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,Z5831,Z1761,Z1761⟩,⟨(R u112 Z2386 112),Z6796,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z7588,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z1095,Z5332,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z6078,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2660,Z6999,Z2660,Z2660⟩⟩,⟨⟨Z349,Z4620,Z349,Z349⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5531,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2099 9),Z6324,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2971 u50 50),Z7152,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4916,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1582 32),Z5727,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2273 112),Z6644,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 (R Z3131 u53 53) 61),Z7444,(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨Z921,Z5143,Z921,Z921⟩,⟨Z1809,Z5861,Z1809,Z1809⟩,⟨(R u112 Z2429 112),Z6846,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,Z7616,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3774,Z263,Z263⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5380,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1987 55),Z6134,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u118 Z2769 118),(R Z7053 u75 75),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨(R u89 Z1401 89),Z5562,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2168,Z6374,Z2168,Z2168⟩,⟨Z3009,(R Z7311 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z4956,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z5751,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2310,Z6728,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7471,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5191,Z967,Z967⟩,⟨Z1844,Z5918,Z1844,Z1844⟩,⟨(R u112 Z2473 112),Z6886,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,Z7766,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z7776,(R u65 Z23 65)⟩,⟨Z972,Z5213,Z972,Z972⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨(R u112 Z2478 112),Z6894,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z276,Z3820,Z276,Z276⟩,⟨Z1180,Z5396,Z1180,Z1180⟩,⟨(R u55 Z1993 55),Z6144,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 Z2776 118),(R Z7060 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4767,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1425 32),Z5570,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z6396,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3021 u51 51),(R Z7318 u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z692 u10 10),Z4973,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1648 96),Z5766,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2317,Z6735,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7491,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,Z5264,Z1010,Z1010⟩,⟨Z1870,Z5998,Z1870,Z1870⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6936,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u32 Z1219 32),Z5422,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2029 u119 119),(R Z6254 u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7086,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4820,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u21 Z1480 21),Z5631,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2207,Z6536,Z2207,Z2207⟩,⟨Z3056,(R Z7364 u75 75),Z3056,Z3056⟩⟩,⟨⟨Z742,Z5041,Z742,Z742⟩,⟨Z1723,Z5795,Z1723,Z1723⟩,⟨(R u48 Z2359 48),(R Z6777 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,Z7537,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3665,Z173,Z173⟩,⟨Z1037,Z5298,Z1037,Z1037⟩,⟨Z1920,Z6052,Z1920,Z1920⟩,⟨(R u113 Z2617 113),Z6962,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5487,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6298,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u10 10),Z4897,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3108 61),Z7404,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5088,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5837,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2401,Z6808,Z2401,Z2401⟩,⟨Z3433,Z7595,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z193,Z3758,Z193,Z193⟩,⟨(R u118 Z1137 118),Z5338,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1958 118),Z6096,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2675,Z7007,Z2675,Z2675⟩⟩,⟨⟨Z354,Z4720,Z354,Z354⟩,⟨(R u74 Z1350 74),Z5539,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6341,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2989,Z7170,Z2989,Z2989⟩⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5739,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2281 112),Z6704,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3201 118),Z7451,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z931 u81 81),Z5157,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,Z5866,Z1815,Z1815⟩,⟨(R u112 Z2434 112),Z6856,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7734,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3564,Z7785,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z983 u81 81),Z5224,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1854,(R Z5966 u75 75),Z1854,Z1854⟩,⟨(R u112 Z2482 112),(R Z6917 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z283,Z3824,Z283,Z283⟩,⟨(R (R Z1197 u85 85) u119 119),Z5405,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2004,Z6148,Z2004,Z2004⟩,⟨(R u118 Z2782 118),(R Z7066 u75 75),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u74 Z497 74),Z4778,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1440 96),Z5576,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,Z6416,Z2183,Z2183⟩,⟨Z3032,(R Z7325 u75 75),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z702 74),Z4994,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1652 96),Z5774,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z5272,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6006,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2552 113),Z6940,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z299,Z3859,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5430,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6262 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),Z7092,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u9 Z515 9),Z4848,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u89 Z1504 89),Z5651,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2214,Z6544,Z2214,Z2214⟩,⟨Z3077,(R Z7371 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z765,Z5050,Z765,Z765⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5815,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6784,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,Z7544,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z177,Z3675,Z177,Z177⟩,⟨Z1041,Z5306,Z1041,Z1041⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨Z2646,Z6968,Z2646,Z2646⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨(R Z1333 u10 10),Z5508,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6313,Z2083,Z2083⟩,⟨Z2958,Z7139,Z2958,Z2958⟩⟩,⟨⟨(R Z616 u75 75),Z4904,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z6606,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 Z3115 61),Z7413,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z6815,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,Z7603,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1141 118),Z5369,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1966 118),Z6112,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2679,Z7014,Z2679,Z2679⟩⟩,⟨⟨Z377,Z4734,Z377,Z377⟩,⟨Z1380,Z5547,Z1380,Z1380⟩,⟨Z2144,Z6350,Z2144,Z2144⟩,⟨(R Z2995 u121 121),(R Z7298 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z6717,Z2295,Z2295⟩,⟨(R u61 (R u55 Z3225 55) 61),Z7458,(R u61 (R u55 Z3225 55) 61),(R u61 (R u55 Z3225 55) 61)⟩⟩,⟨⟨Z936,Z5167,Z936,Z936⟩,⟨Z1821,Z5870,Z1821,Z1821⟩,⟨(R u48 Z2456 48),Z6863,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3498,Z7745,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3613,Z7801,(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z5231,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1859,Z5974,Z1859,Z1859⟩,⟨(R u112 Z2487 112),(R Z6923 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z287,Z3828,Z287,Z287⟩,⟨Z1201,Z5410,Z1201,Z1201⟩,⟨Z2016,(R Z6234 u75 75),Z2016,Z2016⟩,⟨(R u118 Z2786 118),Z7073,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u74 Z501 74),Z4799,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1450 96),Z5581,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R Z3046 u121 121),(R Z7353 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z5008,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1656 96),Z5778,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2342 u125 125),(R Z6765 u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7523,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3649,Z159,Z159⟩,⟨Z1022,Z5279,Z1022,Z1022⟩,⟨Z1900,Z6030,Z1900,Z1900⟩,⟨(R u113 Z2556 113),Z6949,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3863,Z310,Z310⟩,⟨(R u96 Z1242 96),Z5464,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z6270 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,Z7099,Z2885,Z2885⟩⟩,⟨⟨Z522,Z4859,Z522,Z522⟩,⟨(R u32 Z1530 32),Z5666,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2227,Z6564,Z2227,Z2227⟩,⟨Z3087,(R Z7381 u75 75),Z3087,Z3087⟩⟩,⟨⟨Z774,Z5058,Z774,Z774⟩,⟨Z1756,Z5827,Z1756,Z1756⟩,⟨(R u112 Z2377 112),Z6790,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,Z7554,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5329,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1948 u54 54),Z6074,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6994,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z345,Z4512,Z345,Z345⟩,⟨(R u89 Z1338 89),Z5524,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2090 9),Z6318,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2967 u50 50),Z7146,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z622,Z4912,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5716,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 Z3124 61),Z7417,(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5110,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R u48 Z2410 48),Z6841,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,Z7610,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R u55 Z1155 55),Z5376,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1972,Z6120,Z1972,Z1972⟩,⟨(R u118 Z2763 118),Z7024,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z382,Z4741,Z382,Z382⟩,⟨Z1395,Z5558,Z1395,Z1395⟩,⟨Z2164,Z6368,Z2164,Z2164⟩,⟨Z3002,(R Z7305 u75 75),Z3002,Z3002⟩⟩,⟨⟨Z664,Z4938,Z664,Z664⟩,⟨(R u32 Z1636 32),Z5748,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u61 Z2307 61),Z6723,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7465,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5185,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5882,Z1834,Z1834⟩,⟨(R u48 Z2469 48),Z6872,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3505,Z7752,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3618,Z7820,(R u74 (R u65 Z69 65) 74)⟩,⟨Z993,Z5249,Z993,Z993⟩,⟨Z1866,Z5990,Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R Z6929 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3842,Z291,Z291⟩,⟨(R u32 Z1212 32),Z5415,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,(R Z6241 u75 75),Z2025,Z2025⟩,⟨(R u55 Z2807 55),Z7079,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4808,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1457 96),Z5586,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z6428,Z2202,Z2202⟩,⟨(R Z3051 u121 121),(R Z7359 u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z735,Z5020,Z735,Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5784,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2346 u125 125),(R Z6771 u75 75),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z7529,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3656,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1027,Z5287,Z1027,Z1027⟩,⟨Z1912,Z6044,Z1912,Z1912⟩,⟨(R u113 Z2604 113),Z6953,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3869,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5472,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),(R Z6285 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2901 49),Z7105,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z531,Z4875,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5684,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2238 u75 75),Z6574,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3101,Z7398,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5065,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,Z5832,Z1762,Z1762⟩,⟨(R u112 Z2387 112),Z6798,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7589,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u21 Z1101 21),Z5334,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,Z6080,Z1954,Z1954⟩,⟨Z2661,Z7001,Z2661,Z2661⟩⟩,⟨⟨Z350,Z4632,Z350,Z350⟩,⟨(R u89 Z1342 89),Z5532,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2102 9),Z6326,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2984,Z7155,Z2984,Z2984⟩⟩,⟨⟨(R u9 Z631 9),Z4921,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1599 96),Z5728,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),Z6646,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7445,Z3158,Z3158⟩⟩,⟨⟨Z923,Z5146,Z923,Z923⟩,⟨Z1811,Z5862,Z1811,Z1811⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,Z7620,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3793,Z267,Z267⟩,⟨(R u21 Z1162 21),Z5381,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1988,Z6136,Z1988,Z1988⟩,⟨(R u118 Z2770 118),(R Z7054 u75 75),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z401,Z4754,Z401,Z401⟩,⟨(R Z1411 u75 75),Z5563,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2169 74),Z6376,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3012,(R Z7312 u75 75),Z3012,Z3012⟩⟩,⟨⟨(R Z669 u73 73),Z4957,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1644 96),Z5757,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u61 Z2312 61),Z6729,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7472,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z968,Z5192,Z968,Z968⟩,⟨Z1845,Z5922,Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z6887,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,Z7769,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7779,(R u65 Z24 65)⟩,⟨Z979,Z5214,Z979,Z979⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z6895,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z277,Z3821,Z277,Z277⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨(R u55 Z1994 55),Z6145,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u118 Z2779 118),(R Z7061 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4769,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1426 32),Z5573,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z6410,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3023 u51 51),(R Z7322 u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z694 u10 10),Z4978,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1649 96),Z5767,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,Z6738,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7492,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1014,Z5267,Z1014,Z1014⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6937,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨(R u32 Z1221 32),Z5423,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R Z6256 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z7087,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4822,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u61 (R u21 Z1481 21) 61),Z5642,(R u61 (R u21 Z1481 21) 61),(R u61 (R u21 Z1481 21) 61)⟩,⟨Z2208,Z6538,Z2208,Z2208⟩,⟨Z3066,(R Z7367 u75 75),Z3066,Z3066⟩⟩,⟨⟨Z747,Z5042,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),Z5801,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6779,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,Z7539,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z174,Z174⟩,⟨Z1038,Z5303,Z1038,Z1038⟩,⟨Z1922,Z6062,Z1922,Z1922⟩,⟨(R Z2626 u119 119),Z6963,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨Z1307,Z5499,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6300,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2949,Z7135,Z2949,Z2949⟩⟩,⟨⟨(R Z591 u10 10),Z4900,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),Z5700,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6592,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u61 Z3109 61),Z7405,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5092,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5842,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),Z6810,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7597,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5339,Z1138,Z1138⟩,⟨Z1959,(R Z6106 u75 75),Z1959,Z1959⟩,⟨Z2676,Z7009,Z2676,Z2676⟩⟩,⟨⟨Z357,Z4728,Z357,Z357⟩,⟨(R u74 Z1352 74),Z5540,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6342,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2991,(R Z7293 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z648,Z4928,Z648,Z648⟩,⟨(R u96 Z1604 96),Z5741,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2285 112),Z6713,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3207 u125 125),Z7453,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z932 u81 81),Z5160,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,⟨(R u112 Z2435 112),Z6857,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,Z7738,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3566,Z7794,(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z5225,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1856,(R Z5968 u75 75),Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z6918 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z284,Z3825,Z284,Z284⟩,⟨(R (R Z1198 u85 85) u119 119),Z5407,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2007,Z6160,Z2007,Z2007⟩,⟨(R u118 Z2783 118),Z7068,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u74 Z498 74),Z4779,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1444 96),Z5577,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3034,(R Z7326 u75 75),Z3034,Z3034⟩⟩,⟨⟨(R u74 Z704 74),Z5001,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1653 96),Z5775,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2334,Z6742,Z2334,Z2334⟩,⟨Z3322,Z7498,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3644,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1018,Z5274,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6008,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6943,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5433,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6264 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2878 118),Z7093,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u9 Z516 9),Z4854,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5652,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2217,Z6546,Z2217,Z2217⟩,⟨Z3078,(R Z7374 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z771 u75 75),Z5053,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u48 Z2364 48),Z6785,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z180,Z3703,Z180,Z180⟩,⟨(R u21 Z1044 21),Z5309,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1929,Z6070,Z1929,Z1929⟩,⟨Z2647,Z6969,Z2647,Z2647⟩⟩,⟨⟨Z342,Z3881,Z342,Z342⟩,⟨(R u89 Z1335 89),Z5513,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2084,Z6314,Z2084,Z2084⟩,⟨Z2959,Z7142,Z2959,Z2959⟩⟩,⟨⟨Z618,Z4905,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),Z6608,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 Z3117 61),Z7414,(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5106,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1796,Z5851,Z1796,Z1796⟩,⟨(R u48 Z2406 48),Z6816,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,Z7605,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u85 85),Z5371,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1967 118),Z6114,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2680,Z7016,Z2680,Z2680⟩⟩,⟨⟨Z378,Z4735,Z378,Z378⟩,⟨(R Z1382 u25 25),Z5548,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2158 u10 10),Z6352,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2996 u121 121),(R Z7299 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z658,Z4933,Z658,Z658⟩,⟨(R u96 Z1608 96),Z5745,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2300,Z6718,Z2300,Z2300⟩,⟨(R u61 (R u55 Z3226 55) 61),Z7459,(R u61 (R u55 Z3226 55) 61),(R u61 (R u55 Z3226 55) 61)⟩⟩,⟨⟨Z941,Z5182,Z941,Z941⟩,⟨Z1822,Z5871,Z1822,Z1822⟩,⟨(R u48 Z2457 48),Z6866,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,Z7746,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3615,Z7805,(R u74 (R u65 Z66 65) 74)⟩,⟨Z989,Z5234,Z989,Z989⟩,⟨Z1860,Z5976,Z1860,Z1860⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z6924 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨(R u32 Z1203 32),Z5412,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,(R Z6236 u75 75),Z2018,Z2018⟩,⟨(R u55 Z2795 55),Z7074,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u74 Z502 74),Z4801,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1451 96),Z5582,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2199,Z6423,Z2199,Z2199⟩,⟨(R Z3047 u121 121),(R Z7354 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 Z716 74),Z5015,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1657 96),Z5779,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2343,(R Z6766 u75 75),Z2343,Z2343⟩,⟨Z3331,Z7524,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,⟨Z1023,Z5280,Z1023,Z1023⟩,⟨Z1901,Z6032,Z1901,Z1901⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3866,Z320,Z320⟩,⟨(R u96 Z1244 96),Z5467,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z6272 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u119 119),Z7100,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u9 Z524 9),Z4860,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1531 32),Z5671,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,Z6569,Z2229,Z2229⟩,⟨Z3092,(R Z7385 u75 75),Z3092,Z3092⟩⟩,⟨⟨(R Z775 u75 75),Z5062,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1759,Z5828,Z1759,Z1759⟩,⟨(R u112 Z2378 112),Z6791,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5330,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u54 54),Z6075,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6995,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z347,Z4536,Z347,Z347⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5526,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2093 9),Z6320,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2968 u50 50),Z7149,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z625 9),Z4913,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6630,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 (R Z3126 u53 53) 61),Z7420,(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5137,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1800,Z5857,Z1800,Z1800⟩,⟨(R u48 Z2411 48),Z6842,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3771,Z261,Z261⟩,⟨(R u21 Z1159 21),Z5377,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,Z6130,Z1977,Z1977⟩,⟨(R u118 Z2764 118),Z7025,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z385,Z4742,Z385,Z385⟩,⟨(R u89 Z1397 89),Z5560,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2166 74),Z6370,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3005,(R Z7307 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z4942,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z5749,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2308,Z6724,Z2308,Z2308⟩,⟨(R Z3262 u119 119),Z7466,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5186,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1839,(R Z5891 u75 75),Z1839,Z1839⟩,⟨(R u48 Z2471 48),Z6881,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,Z7756,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3619,Z7821,(R u74 (R u65 Z70 65) 74)⟩,⟨Z999,Z5253,Z999,Z999⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨(R u113 Z2511 113),(R Z6930 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3850,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5416,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2026 u119 119),(R Z6242 u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7080,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4812,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5597,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6440,Z2203,Z2203⟩,⟨Z3052,(R Z7360 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z738,Z5023,Z738,Z738⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2347 u125 125),(R Z6772 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3658,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1031,Z5288,Z1031,Z1031⟩,⟨Z1917,Z6046,Z1917,Z1917⟩,⟨(R u113 Z2605 113),Z6956,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z3870,Z329,Z329⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5473,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),(R Z6287 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7128,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨Z565,Z4882,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2239 u75 75),Z6575,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3103,Z7401,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,Z5833,Z1763,Z1763⟩,⟨(R u112 Z2388 112),Z6799,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,Z7590,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z190,Z3733,Z190,Z190⟩,⟨(R Z1121 u54 54),Z5335,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1955,Z6090,Z1955,Z1955⟩,⟨Z2664,Z7002,Z2664,Z2664⟩⟩,⟨⟨Z351,Z4692,Z351,Z351⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5534,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2104 u33 33),Z6328,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2985,Z7156,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4922,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5730,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2275 112),Z6648,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u61 Z3164 61),Z7446,(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨Z1812,Z5863,Z1812,Z1812⟩,⟨(R u112 Z2431 112),Z6849,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,Z7621,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3794,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5389,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1989 55),Z6138,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u118 Z2773 118),(R Z7055 u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z403,Z4758,Z403,Z403⟩,⟨(R u32 Z1414 32),Z5564,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨Z3015,(R Z7313 u75 75),Z3015,Z3015⟩⟩,⟨⟨(R Z670 u73 73),Z4967,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1645 96),Z5760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2313,(R Z6732 u75 75),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7476,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z969,Z5198,Z969,Z969⟩,⟨Z1846,Z5930,Z1846,Z1846⟩,⟨(R u112 Z2475 112),Z6888,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3517,Z7770,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41591 ok41591)
