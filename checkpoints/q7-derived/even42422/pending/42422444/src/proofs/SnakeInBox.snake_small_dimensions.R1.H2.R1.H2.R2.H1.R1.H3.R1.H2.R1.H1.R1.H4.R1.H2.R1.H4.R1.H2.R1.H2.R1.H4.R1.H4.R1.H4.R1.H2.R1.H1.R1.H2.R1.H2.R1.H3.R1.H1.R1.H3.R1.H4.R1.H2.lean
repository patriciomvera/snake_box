import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s34836 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3293515) (lf 2113542) (lf 2113542)) (node (lf 25841275035655) (lf 7896125283639350624284) (lf 25841275035655) (lf 25841275035655)) (node (lf 46734412161093) (lf 1098966829294845966) (lf 46734412161093) (lf 46734412161093)) (node (lf 16174882985) (lf 7231817309306648477710) (lf 16174882985) (lf 16174882985))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059277) (lf 9150566932148176764958) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972559) (lf 1125988427864424474) (lf 14966972559) (lf 14966972559)) (node (lf 139104664330421) (lf 1107978974740693012) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132513813) (lf 7527109330774125920272) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 64324987297813) (lf 9371846809433940754486) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384919) (lf 9224002615577585745928) (lf 14564384919) (lf 14564384919)) (node (lf 114852675792889672658288700) (lf 9002893898167406329882) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539944263818) (lf 8855355973274968883224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16845856923) (lf 141304022384673) (lf 16845856923) (lf 16845856923)) (node (lf 14832804045) (lf 738667307118788620) (lf 14832804045) (lf 14832804045)) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 9298275991627431346204) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430101705) (lf 141300398063636) (lf 14430101705) (lf 14430101705)) (node (lf 200119438671916) (lf 9076545759876487626766) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 17043571204103) (lf 7822104113566684741648) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702695) (lf 9371864816135868874792) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 1157562554194542628) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 9002704744784033169430) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879251) (lf 9371864802941729341456) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 8043735281518988918842) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 882780298318872584) (lf 8120901657) (lf 8120901657)) (node (lf 17114816703) (lf 7748398213060121411620) (lf 17114816703) (lf 17114816703))) (node (node (lf 990879889489084556) (lf 7379409283991684235292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091067) (lf 1157518571849728008) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 6272586616372495335436) (lf 14967070935) (lf 14967070935)) (lf 3440927))) (node (node (node (lf 9740205152083657170950) (lf 3408241) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342104577880981547) (lf 8855247890182446678046) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564270217) (lf 1157518572789252118) (lf 14564270217) (lf 14564270217)) (node (lf 139654084542638) (lf 9224480000436622770190) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 927837191354318991) (lf 9371648630159615164432) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288703017) (lf 9150503889449974857772) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113170) (lf 1157540564364312618) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710125068344) (lf 7748398205363540017174) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 48929945329673) (lf 7526974227183351070744) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 8855419052257054507084) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 9002704737087451774984) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293443) (lf 9224137740059081523238) (lf 3293443) (lf 3293443))) (node (node (lf 122606218076303) (lf 7527046286976412385308) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 1157509776025010188) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 9002776796880513089548) (lf 1827033) (lf 1827033)) (lf 3195179))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422538) (lf 7822320294045380313118) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 761933) (lf 765700457674129434) (lf 761933) (lf 761933)) (node (lf 68727597867093) (lf 1125984577425457172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674566190327676371080) (lf 7379472327789397770256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12550856885) (lf 7822239241346715402292) (lf 12550856885) (lf 12550856885)) (node (lf 134705007206611) (lf 1157559258746617938) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067163835) (lf 7748371185964799000602) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1270064576834289691) (lf 7527082313574408159256) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624193450027) (lf 9298276023513268551766) (lf 67624193450027) (lf 67624193450027)) (node (lf 1126021967399051418) (lf 7748515291257270468616) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3211535) (lf 9076897056040585953322) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 7379517370382741323804) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 88520215658510) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 882783596853755918) (lf 1990891) (lf 1990891)) (lf 3522881)))) (node (node (node (node (lf 9799024772) (lf 3162451) (lf 9799024772) (lf 9799024772)) (node (lf 3691372583) (lf 9371864809538799108124) (lf 3691372583) (lf 3691372583)) (node (lf 178126521434181) (lf 1157562552718147598) (lf 178126521434181) (lf 178126521434181)) (node (lf 131956697792680) (lf 9224065669270903930894) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123812) (lf 9372026940224896368670) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7583965263) (lf 1157516374705487908) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618382004) (lf 1107993268392067092) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47830836387863) (lf 7527172381168909221904) (lf 47830836387863) (lf 47830836387863)) (node (lf 16443187381) (lf 7896161326730020814902) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164759) (lf 6124958618387998687240) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 9076743924857162055706) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 725157614459142152) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 945832893064839180) (lf 14832738461) (lf 14832738461)) (lf 3244315))) (node (node (node (lf 22541129293831) (lf 3440993) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318121824393) (lf 8043537107742221467678) (lf 97318121824393) (lf 97318121824393)) (node (lf 1753294) (lf 135250735710228) (lf 1753294) (lf 1753294)) (node (lf 16175161551) (lf 9002776797980024717326) (lf 16175161551) (lf 16175161551))) (node (node (lf 43432789794823) (lf 6198808649475800924176) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015105904783) (lf 7527055302971760164908) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1157532867514368038) (lf 1728595) (lf 1728595)) (node (lf 140204310421687) (lf 6272631657866327261206) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 8043735258429244735504) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282290327) (lf 9298140900131284402234) (lf 12282290327) (lf 12282290327)) (node (lf 14564384921) (lf 1125974681820758024) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 7748515306650433257508) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 7895918118056491204636) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1157540562082611208) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 9076491715581447454732) (lf 14967038159) (lf 14967038159)) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 3539313) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082665643) (lf 9297978755151535980574) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 1157540563022135318) (lf 13490495625) (lf 13490495625)) (node (lf 1974481) (lf 765694402843820052) (lf 1974481) (lf 1974481))) (node (node (lf 26939175854093) (lf 6862900443329807499280) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703081) (lf 9298140892434703007788) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 1157560355573907498) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 7748515298953851863062) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302635278472) (lf 6862900447727854010392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639145) (lf 9372026965513663807564) (lf 12416639145) (lf 12416639145)) (node (lf 8255135771) (lf 7231862342004387381256) (lf 8255135771) (lf 8255135771)) (node (lf 3416479) (lf 9224254833649393369126) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104910) (lf 9297933718055750565916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292335) (lf 1157516373094875148) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 9002893890470824935436) (lf 1810649) (lf 1810649)) (lf 3326251))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7600977379558972555294) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960239378628) (lf 882790198017556506) (lf 120960239378628) (lf 120960239378628)) (node (lf 1675407239156768852) (lf 945846087204503572) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10403111059) (lf 7895981161854204739600) (lf 10403111059) (lf 10403111059)) (node (lf 12550856851) (lf 7822338320538517733428) (lf 12550856851) (lf 12550856851)) (node (lf 9003002018649834406084) (lf 1157562557281550418) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138004481663163) (lf 6272640667264605274138) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102814874558611) (lf 7379517368183718068248) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751533025091610) (lf 9298276025712291807322) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869901) (lf 9002956938666584981512) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 9076743947946906239044) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 7600896313666168111132) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 725164211931660302) (lf 1548473) (lf 1548473)) (node (lf 1876133) (lf 1125977980355641358) (lf 1876133) (lf 1876133)) (lf 3227973)))) (node (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 11678318759) (lf 9150539909450900865052) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 141297579147284) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056427) (lf 7748371179367729233934) (lf 2056427) (lf 2056427))) (node (node (lf 112711552966797) (lf 5829855753602429288464) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580074636) (lf 7379508369780556333096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 1157532867380150308) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1126015363751493652) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 9150485859658302554128) (lf 30238650327047) (lf 30238650327047)) (node (lf 1098981675520925860) (lf 9372080996614564446262) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 9002650693891923230728) (lf 5973401673) (lf 5973401673)) (node (lf 69827243728991) (lf 9224480007033692536858) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51129237069837) (lf 9372026936926361485336) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 725162012505718792) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 6051207673089068548108) (lf 8523604059) (lf 8523604059)) (lf 3375389))) (node (node (node (lf 40134925950983) (lf 3539297) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766217) (lf 8043555122140730982430) (lf 11342766217) (lf 11342766217)) (node (lf 1477229061658451976) (lf 1157509776696098838) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16174932143) (lf 9002893891570336563214) (lf 16174932143) (lf 16174932143))) (node (node (lf 9961593105864873598982) (lf 6862891436130552741904) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12819226791) (lf 9297969755648862617644) (lf 12819226791) (lf 12819226791)) (node (lf 185823505580115) (lf 1157559255793827878) (lf 185823505580115) (lf 185823505580115)) (node (lf 1117028513516011702) (lf 9224110709665224228886) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 963870386017198226) (lf 9372026932528314974224) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505322663) (lf 9372080998813587701818) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 7231799291609604079624) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 9002956954059747770404) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870927) (lf 9297870667660967264284) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 1125988426656464904) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 6272640659568023879692) (lf 17114587295) (lf 17114587295)) (lf 3162407))) (node (node (node (lf 110512261243017) (lf 3342709) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 7600896314765679738910) (lf 129205167038635) (lf 129205167038635)) (node (lf 22146662476) (lf 1125988427595989014) (lf 22146662476) (lf 22146662476)) (node (lf 2007283) (lf 1107967979624251412) (lf 2007283) (lf 2007283))) (node (node (lf 82209907356971112272592904) (lf 8043492064049366286352) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702673) (lf 9371765740242601426990) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045637) (lf 1157540566109143108) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827377979451) (lf 9002956946363166375958) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9372026966613175435342) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139035) (lf 7748380183268449107976) (lf 138003542139035) (lf 138003542139035)) (node (lf 3547567) (lf 9224471006431507546150) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 7527055294175667142684) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 1157532865769537548) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (lf 3359031))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 9298077834343338311710) (lf 3020251149) (lf 3020251149)) (node (lf 120960037978252) (lf 1157540563290570778) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104664576213) (lf 882796790993436692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 7527055287578597376016) (lf 14161240211) (lf 14161240211)) (node (lf 102266796671122) (lf 8855392017465150701620) (lf 102266796671122) (lf 102266796671122)) (node (lf 1098999269653364932) (lf 630578715964833800) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298289549712696230074) (lf 9076545766473557393434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 102815008776339) (lf 8043618169236979400728) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 9372081032898448162936) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 639588114242846732) (lf 8389369941) (lf 8389369941)) (node (lf 3227925) (lf 9224480030123436720196) (lf 3227925) (lf 3227925))) (node (node (lf 99517413499013) (lf 8855274910680699322396) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515697) (lf 1157516373229092878) (lf 1515697) (lf 1515697)) (node (lf 974887) (lf 7231799294908138962958) (lf 974887) (lf 974887)) (lf 3424585)))) (node (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 954875284611965060) (lf 141298384551956) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389533741) (lf 6272640660667535507470) (lf 8389533741) (lf 8389533741))) (node (node (lf 7527046286980976582794) (lf 6862873421732043227152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142112670088899641358) (lf 8043618178033072422952) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448521) (lf 1157559255659610148) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 6125012669280108625942) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044749778950) (lf 7822338300747308433424) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11437512784544570728470) (lf 9298077849736501100602) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901717) (lf 693629111150739464) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 9002758795676143108132) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736230924) (lf 6346391615862070296604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 738678858701897736) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 7748308127873434304524) (lf 6376054815) (lf 6376054815)) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524453) (lf 6862999530218191224862) (lf 12416524453) (lf 12416524453)) (node (lf 1646789) (lf 747686058896179222) (lf 1646789) (lf 1646789)) (node (lf 17114456239) (lf 9076743918260092289038) (lf 17114456239) (lf 17114456239))) (node (node (lf 96217938911371) (lf 7822122127965194256400) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719405) (lf 7527172396562072010796) (lf 3288719405) (lf 3288719405)) (node (lf 133605361361107) (lf 1157562554328760358) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393817) (lf 9002758787979561713686) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639543) (lf 9372026963314640552008) (lf 8120639543) (lf 8120639543)) (node (lf 6241869851) (lf 6125012661583527231496) (lf 6241869851) (lf 6241869851)) (node (lf 3195139) (lf 9224471005331995918372) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798358) (lf 7379454319987958022172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 141296639574028) (lf 4228309023) (lf 4228309023)) (node (lf 729169) (lf 9076545758776975998988) (lf 729169) (lf 729169)) (lf 3457321))) (node (node (node (lf 900812294652502148) (lf 3277175) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 837765199746654346) (lf 8855274911780210950174) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 663629) (lf 747682203089248282) (lf 663629) (lf 663629)) (node (lf 16846315731) (lf 882790193923571732) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 7527028265980833103888) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686381) (lf 9371864819434403758126) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 1126007669787672644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1702429936701104186) (lf 9224480004834669281302) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 50031738740763) (lf 7527046284777389129752) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 9372026969911710318676) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 7231889363602151653384) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 9224254835848416624682) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 7527082315773431414812) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 1157559254048997388) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 693632409685622798) (lf 1712289) (lf 1712289)) (lf 3408193))) (node (node (node (lf 1207006484530167821) (lf 3416479) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 97318390292645) (lf 7896161313535881281566) (lf 97318390292645) (lf 97318390292645)) (node (lf 1504253957957607438) (lf 1107974029354909722) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 136905641205941) (lf 1125991174495322132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801155093) (lf 7822230214356251344912) (lf 46732801155093) (lf 46732801155093)) (node (lf 133053390700690) (lf 9298140896832749518900) (lf 133053390700690) (lf 133053390700690)) (node (lf 65426781003799) (lf 7231754255613330292744) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615709) (lf 9002776804577094483994) (lf 8389615709) (lf 8389615709))) (node (node (lf 120409073868939) (lf 9298059816646293913624) (lf 120409073868939) (lf 120409073868939)) (node (lf 16845889723) (lf 88521021857818) (lf 16845889723) (lf 16845889723)) (node (lf 14832853205) (lf 7231763265011608305676) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 1026915284316102788) (lf 7527172387765978988572) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105521) (lf 1157532865903755278) (lf 2105521) (lf 2105521)) (node (lf 16711983273) (lf 9224047654872394416142) (lf 16711983273) (lf 16711983273)) (lf 3162443))))) (node (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 8043699236229295472668) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463857270853) (lf 1157559254183215118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711753897) (lf 7748326143371455447054) (lf 16711753897) (lf 16711753897))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695887) (lf 1125984577896005658) (lf 1695887) (lf 1695887)) (node (lf 134705544077493) (lf 1125993373518610452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966136868) (lf 8855355989767643299894) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967038163) (lf 639585915219591176) (lf 14967038163) (lf 14967038163)) (node (lf 139105067245789) (lf 9076680874462378754074) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 9298077831044803428376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 137449759055994) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353237) (lf 747674506507747340) (lf 16980353237) (lf 16980353237)) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 9372080982320913285148) (lf 101716168335525) (lf 101716168335525)) (node (lf 14362984648) (lf 115459526115348) (lf 14362984648) (lf 14362984648)) (node (lf 200118633070636) (lf 9224119712466432475150) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 25840603766799) (lf 8043465042451602014224) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702671) (lf 7896161319033439420456) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 765703206922960934) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 9076491721079005593622) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985504407) (lf 7822347307946563190800) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 8043744288718243676218) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 945830694041583624) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 9002776810074652622884) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224602) (lf 7526983236581629083676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685058221) (lf 882794046778015752) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927)) (lf 3473695))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 163830319906859) (lf 6863008537417445982238) (lf 163830319906859) (lf 163830319906859)) (node (lf 1646729) (lf 882794047717539862) (lf 1646729) (lf 1646729)) (node (lf 139653681889454) (lf 693636807732150292) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 927837191354310794) (lf 6198817656675055681552) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288702993) (lf 9298077842039919706156) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1098971778372239402) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 9002776802378071228438) (lf 16712130805) (lf 16712130805))) (node (node (lf 84628054252200188107210772) (lf 8043483061248158040088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9298140910026889052236) (lf 8120639529) (lf 8120639529)) (node (lf 8255135827) (lf 9076491713382424199176) (lf 8255135827) (lf 8255135827)) (node (lf 3318163) (lf 7748515307749944885286) (lf 3318163) (lf 3318163))) (node (node (lf 7010483411371519295630) (lf 7822194192156302082076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 738678858970333196) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 9076563773175485513740) (lf 1827025) (lf 1827025)) (lf 3244331))) (node (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 7896107270340352737310) (lf 1417261) (lf 1417261)) (node (lf 630797) (lf 1157518573057687578) (lf 630797) (lf 630797)) (node (lf 68727597867061) (lf 747687700647411732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850316) (lf 7527046280379342618640) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282405011) (lf 9371765743541136310324) (lf 12282405011) (lf 12282405011)) (node (lf 134704470319301) (lf 1108000967859552338) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067032763) (lf 9002749782979330211866) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421711769747) (lf 7822230218754297856024) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624193450011) (lf 9372081014206750490710) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126020867820241050) (lf 9002893888271801679880) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244303) (lf 9224471008630530801706) (lf 3244303) (lf 3244303))) (node (node (lf 160531650773029) (lf 8043600157037493141532) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564857) (lf 141296773791758) (lf 1564857) (lf 1564857)) (node (lf 16242262244) (lf 945833992576466958) (lf 16242262244) (lf 16242262244)) (lf 3547567)))) (node (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 3154436103) (lf 8043708243428550230044) (lf 3154436103) (lf 3154436103)) (node (lf 178126521466949) (lf 88520752545812) (lf 178126521466949) (lf 178126521466949)) (node (lf 136354744303784) (lf 6125057700878335901710) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9298275992726942973982) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465169) (lf 765702107411333156) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 1126007667169984532) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30238247673863) (lf 7822320286348798918672) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685058213) (lf 9371900852629469298742) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 6272532570977943535624) (lf 16577716439) (lf 16577716439)) (node (lf 1153060609606779068) (lf 9224317877447106904090) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537051025429) (lf 9298113859841822457880) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 88519813005320) (lf 4094124061) (lf 4094124061)) (node (lf 9298154428528259072156) (lf 1098955282677137420) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3277083))) (node (node (node (lf 40133315338247) (lf 3473761) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879653543) (lf 6420241643651337650206) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 137449758998548) (lf 1646665) (lf 1646665)) (node (lf 16175161519) (lf 9076563774274997141518) (lf 16175161519) (lf 16175161519))) (node (node (lf 43433863667727) (lf 6346382602065745772560) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226795) (lf 7527082324569524437036) (lf 12819226795) (lf 12819226795)) (node (lf 50033618231379) (lf 945847186716147745) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 7231862349700968775702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 9298113855443775946768) (lf 118209782210711) (lf 118209782210711)) (node (lf 16577388711) (lf 9371927876426256826426) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 6051207670890045292552) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 9002893903664964468772) (lf 1056889) (lf 1056889))) (node (node (lf 17044242358287) (lf 8043492070646436053020) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 1157559253780561928) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 6125057699778824273932) (lf 17114587351) (lf 17114587351)) (lf 3260709))) (node (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218878664843) (lf 9371765731446508404766) (lf 96218878664843) (lf 96218878664843)) (node (lf 6107553869) (lf 1098966829831716886) (lf 6107553869) (lf 6107553869)) (node (lf 16577896691) (lf 882787994900283412) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 7379409277394614468624) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 1125993376136511530) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 9002893895968383074326) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 7379409281792660979736) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639129) (lf 9298276018015710412876) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961242) (lf 7748371176069194350600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 9002956955159259398182) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843072142) (lf 6715398554930970476572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 765700456734605324) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 9076680866765797359628) (lf 1810641) (lf 1810641)) (lf 3359023))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251173) (lf 7822338308443889827870) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989720716) (lf 945840589646340122) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768820) (lf 1098968476816801812) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1237139) (lf 8043555114444149587984) (lf 1237139) (lf 1237139)) (node (lf 16308986039) (lf 8855355988668131672116) (lf 16308986039) (lf 16308986039)) (node (lf 990910679573217476) (lf 1157562559563251828) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372081034555501134042) (lf 7231871359099246788634) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 120407060603027) (lf 9371765728147973521432) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107371) (lf 9372081016405773746266) (lf 12685107371) (lf 12685107371)) (node (lf 8389369947) (lf 9076743914961557405704) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 9224317900536851087428) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 7822257242551085383708) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548465) (lf 738678859104550926) (lf 1548465) (lf 1548465)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845)) (lf 3260741)))) (node (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 12215189671) (lf 9298113862040845713436) (lf 12215189671) (lf 12215189671)) (node (lf 117111747289221) (lf 90170758299668) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925291) (lf 9002749776382260445198) (lf 1925291) (lf 1925291))) (node (node (lf 6346382602072256233604) (lf 6198790635077291409424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 945846092506480676) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 1108019656671526932) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836371463) (lf 9298059812248247402512) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 9076437670186895654920) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577470046) (lf 6272640672762163413028) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 85837127537679366701088780) (lf 9298275989428408090648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 675614719553486856) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 6124994649384040972300) (lf 6376087583) (lf 6376087583)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 6862972508620426952734) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101460473106039078920) (lf 738678859641421846) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114685647) (lf 9076680867865308987406) (lf 17114685647) (lf 17114685647))) (node (node (lf 96216999387275) (lf 7379400270195359711248) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745419407) (lf 9371765739143089799212) (lf 11745419407) (lf 11745419407)) (node (lf 185823505596499) (lf 1107976778603741222) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371592886) (lf 6272640665065582018582) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 963870386419859607) (lf 9372080975723843518480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135801968320663) (lf 8855355999663247949896) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711884953) (lf 7748308125674411048968) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 9076743930354720194596) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915343) (lf 9371657643955939688476) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1157562552315494408) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 7231871351402665394188) (lf 778329) (lf 778329)) (lf 3211559))) (node (node (node (lf 756688309946753156) (lf 3211639) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 129204227498123) (lf 7822257243650597011486) (lf 129204227498123) (lf 129204227498123)) (node (lf 22146662478) (lf 1157562553255018518) (lf 22146662478) (lf 22146662478)) (node (lf 16846348531) (lf 738675003700232212) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 9297870661063897497616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 8043618181331607306286) (lf 16174686383) (lf 16174686383)) (node (lf 51132995510293) (lf 1157559257807093828) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727731871803) (lf 9076743922658138800150) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 6862945483724127797272) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 9002758780282980319240) (lf 138003676356819) (lf 138003676356819)) (node (lf 3383707) (lf 7748515309948968140842) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 7600842270470639566876) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 945844441829752844) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 9224470992137856385036) (lf 2105561) (lf 2105561)) (lf 3359035))) (node (node (node (lf 1206988891270283277) (lf 3342715) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288703013) (lf 9371864810638310735902) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989720716) (lf 1098966830100152346) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104664576181) (lf 945847186716147732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1728659) (lf 8043564121643404345360) (lf 1728659) (lf 1728659)) (node (lf 133053390700724) (lf 9150539922645040398388) (lf 133053390700724) (lf 133053390700724)) (node (lf 1098999269854716100) (lf 6051162634893771505672) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372076526007534436538) (lf 9224119719063502241818) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 120407194820755) (lf 7822320290746845429784) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001394393259) (lf 141296371245064) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 5534662810227242549260) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 9076897078030818508882) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 9150422815860589019164) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515681) (lf 765700456868823054) (lf 1515681) (lf 1515681)) (node (lf 16175112393) (lf 7748308128972945932302) (lf 16175112393) (lf 16175112393)) (lf 3457353)))) (node (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 9298140883638609985564) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026932878649892996) (lf 93469293232148) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7583932461) (lf 7231871352502177021966) (lf 7583932461) (lf 7583932461))) (node (node (lf 7527046286980775231620) (lf 7379382255796850196496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 7822320299542938452008) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948559) (lf 1107975679092113444) (lf 16174948559) (lf 16174948559)) (node (lf 8121147447) (lf 6272586621870053474326) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238889312262) (lf 8043699229632225706000) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639143) (lf 9371864826031473524794) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 738665108095533064) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 9076545771971115532324) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 121506572230797) (lf 6420178592157042720796) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107381) (lf 1157515273314795528) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 9076473701182937939980) (lf 8523604047) (lf 8523604047)) (lf 3522845))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342749833) (lf 7379508364282998194206) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 747680010172940310) (lf 13490495625) (lf 13490495625)) (node (lf 139654084772046) (lf 9224317870850037137422) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 783713206245908618) (lf 7895909104260166680592) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288719401) (lf 7600977387255553949740) (lf 3288719401) (lf 3288719401)) (node (lf 1089990970954121427) (lf 882798996258062378) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440393785) (lf 9076545764274534137878) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759301653) (lf 6641530511643681980440) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639465) (lf 9372081006510169096264) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978075) (lf 6272586614173472079880) (lf 67626206978075) (lf 67626206978075)) (node (lf 3227907) (lf 9224480012531250675748) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798350) (lf 8043537106642709839900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 725162012774154252) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 9224119711366920847372) (lf 1056857) (lf 1056857)) (lf 3506473))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1053944579064430763) (lf 9150422816960100646942) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6241755205) (lf 747686059164614682) (lf 6241755205) (lf 6241755205)) (node (lf 2056435) (lf 945840589646282772) (lf 2056435) (lf 2056435))) (node (node (lf 97316511015053) (lf 8043537100045640073232) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 8043708253324154880046) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 1157562556342026308) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702428837122097210) (lf 6125057707475405668378) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1270046982769180699) (lf 9297933715856727310360) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1531963) (lf 9372081013107238862932) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 7748398197666958622728) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3244301) (lf 9002956957358282653738) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 9150395794262824747036) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 1107974028415385612) (lf 499769) (lf 499769)) (node (lf 9445732885817342951584) (lf 738668406630416398) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961))) (node (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 8043735266125826129950) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1107970179386490906) (lf 1712335) (lf 1712335)) (node (lf 136905641074869) (lf 882798990016725012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 7379517363785671557136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 9372026952319524274228) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7748263089678137262088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615677) (lf 9076563780872066908186) (lf 8389615677) (lf 8389615677))) (node (node (lf 6862900449933387776138) (lf 9371846792941266337816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610987) (lf 141298384551969) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853197) (lf 7748272099076415275020) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 1026919682362613892) (lf 8043681221830785957916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105505) (lf 945833992576573454) (lf 2105505) (lf 2105505)) (node (lf 15369576617) (lf 6051225688587089690638) (lf 15369576617) (lf 15369576617)) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 3691323431) (lf 8855355975473992138780) (lf 3691323431) (lf 3691323431)) (node (lf 1459212463857270853) (lf 1107974028549603342) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549839560) (lf 9002704740385986658318) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1157562553523453978) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513108) (lf 945863679390810132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 17044108140551) (lf 9297996761853464100880) (lf 17044108140551) (lf 17044108140551)) (node (lf 93091568025198314593222676) (lf 9298077847537477845046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650899) (lf 5534662808028219293704) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245757) (lf 9224254827052323602458) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618172539877081226) (lf 9371864807339775852568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150619963546) (lf 725156514947497992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 765688905285664780) (lf 14832803997) (lf 14832803997)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 6862945487022662680606) (lf 92919941079177) (lf 92919941079177)) (node (lf 1687752) (lf 141301337702420) (lf 1687752) (lf 1687752)) (node (lf 200119438377004) (lf 7231889366900686536718) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 43432789811215) (lf 9297843639466133225488) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 9372026945722454507560) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399313) (lf 1157518573862993958) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 9224065673668950442006) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118208171548823) (lf 8043708236831480463376) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292327) (lf 8855419042361449857082) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 1098953083653881864) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 9076563786369625047076) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 7600770212876601507868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 1157532865501102088) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 7748326142271943819276) (lf 17114587355) (lf 17114587355)) (lf 3490079))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 163831125213227) (lf 7379517371482252951582) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027399365) (lf 1157532866440626198) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 738672804676943892) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 6346391609265000529936) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 1157559256062263338) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130777) (lf 9076563778673043652630) (lf 16712130777) (lf 16712130777))) (node (node (lf 84628054252200188107210760) (lf 9297861658262689251352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9371927886321861476428) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 9224065665972369047560) (lf 6107586587) (lf 6107586587)) (node (lf 3326211) (lf 9002893904764476096550) (lf 3326211) (lf 3326211))) (node (node (lf 8191075032088930599054) (lf 8043555121041219354652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 1157515273583230988) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 9224137725765430362124) (lf 2105567) (lf 2105567)) (lf 3260715))) (node (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 8043681222930297585694) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167947789) (lf 882790193923629082) (lf 5167947789) (lf 5167947789)) (node (lf 66528305913909) (lf 765702099425329172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850312) (lf 7600833256674315042832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550840467) (lf 8043618184630142189620) (lf 12550840467) (lf 12550840467)) (node (lf 134704738771141) (lf 1157560358258262098) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578660539) (lf 9076536759274302636058) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102815008792731) (lf 9150395792063801491480) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924883483) (lf 9298239996915272777818) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967331868826) (lf 9076680864566774104072) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408145) (lf 9224480015829785559082) (lf 3408145) (lf 3408145))) (node (node (lf 160532187643941) (lf 9371765730346996776988) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 725162012908371982) (lf 1564833) (lf 1564833)) (node (lf 2007269) (lf 1098956382188765198) (lf 2007269) (lf 2007269)) (lf 3178821)))) (node (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012546469894) (lf 9298086840443081441308) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 117111747322053) (lf 141297310679060) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549610152) (lf 6272631653468280750094) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123788) (lf 9372080983420424912926) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965261) (lf 1157518573728776228) (lf 7583965261) (lf 7583965261)) (node (lf 9298262528114529304756) (lf 1098993765584617492) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830433718279) (lf 7896107262643771342864) (lf 47830433718279) (lf 47830433718279)) (node (lf 16443220149) (lf 9372026953419035902006) (lf 16443220149) (lf 16443220149)) (node (lf 16577650839) (lf 7231763262812585050120) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609204125884) (lf 9076897047244492931098) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129237069845) (lf 9150666008041444212760) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 141296371138568) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 1125976880844013580) (lf 6376087639) (lf 6376087639)) (lf 3293467))) (node (node (node (lf 22541666164743) (lf 3490145) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716168335497) (lf 6862963501421172195358) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 141304022384660) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734799) (lf 9224137726864941989902) (lf 17114734799) (lf 17114734799))) (node (node (lf 9961593097067841052678) (lf 6420169578360718196752) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11745452175) (lf 7822230229749414133804) (lf 11745452175) (lf 11745452175)) (node (lf 1522266157846528083) (lf 945847192018108454) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371822294) (lf 7748371183765775745046) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 819742003801809042) (lf 9298140877041540218896) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16577388695) (lf 9372026955618059157562) (lf 16577388695) (lf 16577388695)) (node (lf 16711885013) (lf 6124994647185017716744) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 9076680879959936892964) (lf 1056881) (lf 1056881))) (node (node (lf 34636696870935) (lf 8855148809891132719132) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 1107974028146950152) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 7231862344203410636812) (lf 14967038111) (lf 14967038111)) (lf 3309861))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204361732267) (lf 7379535385880762466334) (lf 129204361732267) (lf 129204361732267)) (node (lf 181425459019852) (lf 1107974029086474262) (lf 181425459019852) (lf 181425459019852)) (node (lf 16846332147) (lf 945838390622994452) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 7526983229984559317008) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 1157562554597195818) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 9076680872263355498518) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 8043492068447412797464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 9372062994310682837068) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 6272640657369000624136) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 9224317884044176670758) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 1157518572118163468) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 9224254819355742208012) (lf 2105565) (lf 2105565)) (lf 3391797))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898317) (lf 8043699237328807100446) (lf 33538124898317) (lf 33538124898317)) (node (lf 114362968211596) (lf 945844442769276954) (lf 114362968211596) (lf 114362968211596)) (node (lf 1675405039931916340) (lf 1125990074983677972) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14161207443) (lf 9297933711458680799248) (lf 14161207443) (lf 14161207443)) (node (lf 16308953235) (lf 9298077846437966217268) (lf 16308953235) (lf 16308953235)) (node (lf 1098999269854716114) (lf 1126035157578367094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 7748380193164053757978) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 102814874558603) (lf 7379535382582227583000) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107355) (lf 9372063014101892137072) (lf 12685107355) (lf 12685107355)) (node (lf 6241869853) (lf 9224317867551502254088) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 9076897070334237114436) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 7896044218846057807900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 1157515273717448718) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 6124994650483552600078) (lf 16443547813) (lf 16443547813)) (lf 3293509)))) (node (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 12215238823) (lf 8043744272225569259548) (lf 12215238823) (lf 12215238823)) (node (lf 125907840311429) (lf 141298250317844) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250155) (lf 9076536752677232869390) (lf 16846250155) (lf 16846250155))) (node (node (lf 7526974222789667537028) (lf 6346364587667236257808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 9371765736944066543656) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 1157540563961659428) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 1126034055449444372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 9371846788543219826704) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 8043699252721969889338) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 9224011622776840503304) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470014) (lf 7231871364596804927524) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 85837127663781805736280084) (lf 9372080980121890029592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 1157507576733286408) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 6272568601973985820684) (lf 6376054863) (lf 6376054863)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653541) (lf 8043564129339985739806) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1157515274254319638) (lf 14027399365) (lf 14027399365)) (node (lf 17114685615) (lf 9224254820455253835790) (lf 17114685615) (lf 17114685615))) (node (node (lf 113809185431691) (lf 7526974222785304559632) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819226767) (lf 7527109346167288709164) (lf 12819226767) (lf 12819226767)) (node (lf 120410953392339) (lf 1157560355305472038) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050111280234678) (lf 7231871356900223533078) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851410) (lf 5829873772398985314328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 9298077857433082495048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9224047651573859532808) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 9224317882944665042980) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431771) (lf 6346436651858344083484) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 725157614727577612) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 7748380185467472363532) (lf 778321) (lf 778321)) (lf 3309863))) (node (node (node (lf 900803498022609028) (lf 3228023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816082649227) (lf 7896044219945569435678) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 738678859909857306) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 747682203089190932) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 6346436645261274316816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 9297996778346138517550) (lf 11879686313) (lf 11879686313)) (node (lf 64327135043605) (lf 1107993271278157892) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243499579) (lf 9224317875248083648534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 7379454317788934766616) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 9150548947436481200212) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 9076545756577952743432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 9002893906963499352106) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 8043564128240474112028) (lf 270353) (lf 270353)) (node (lf 516157) (lf 1157540562351046668) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 9224479999337111142412) (lf 1777825) (lf 1777825)) (lf 3350935))) (node (node (node (lf 1207006483456327693) (lf 3375485) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3020201997) (lf 8043708244528061857822) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 1157559254988521498) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 1098969576328445972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 7379508356586416799760) (lf 29139004497941) (lf 29139004497941)) (node (lf 133053122248850) (lf 9298113875234985246772) (lf 133053122248850) (lf 133053122248850)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7231889373497756303386) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 7896107267041817853976) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325099) (lf 88520216551438) (lf 12819325099) (lf 12819325099)) (node (lf 6241755165) (lf 6051171644292049518604) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 9224471030620763357266) (lf 3293461) (lf 3293461))) (node (node (lf 810742502202318980) (lf 9297996768450533867548) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105529) (lf 1157518572252381198) (lf 2105529) (lf 2105529)) (node (lf 16175112361) (lf 9002686725987477143566) (lf 16175112361) (lf 16175112361)) (lf 3490121)))) (node (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 9371927859933582409756) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026937276696404100) (lf 141298653020180) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8389238829) (lf 7748380186566983991310) (lf 8389238829) (lf 8389238829))) (node (node (lf 7527046286980976582788) (lf 7526956208386795044880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702699) (lf 8855355982071061905448) (lf 11879702699) (lf 11879702699)) (node (lf 14027448465) (lf 1157560355171254308) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 7231817313704694988822) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777044239291965446) (lf 8855355968876922372112) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639127) (lf 8043708259921224646714) (lf 12416639127) (lf 12416639127)) (node (lf 8120901705) (lf 747672307484491784) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 9224119724561060380708) (lf 17114816759) (lf 17114816759))) (node (node (lf 121508719730843) (lf 6641539521041959993372) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107373) (lf 747686057956655112) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 6051225687487578062860) (lf 6375989279) (lf 6375989279)) (lf 3359007))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6789194545579406164104) (lf 7822230222052832739358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712329) (lf 1157516373765963798) (lf 1712329) (lf 1712329)) (node (lf 139654084772014) (lf 9076897040647423164430) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 927828394321764490) (lf 8043483056850111528976) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288719377) (lf 7822338316140471222316) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639890) (lf 1157532867782803498) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 113643749955258445950812216) (lf 9224119716864478986262) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759301641) (lf 6862891440528599253016) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 9298113888429124780108) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 7231817306008113594376) (lf 6376087635) (lf 6376087635)) (node (lf 3252619) (lf 7231889380094826070054) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 6420241642551826022428) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 1157507577001721868) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 7231889365801174908940) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857))) (node (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981860438154) (lf 9297996769550045495326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 630853) (lf 747682209196195866) (lf 630853) (lf 630853)) (node (lf 1990867) (lf 1098962979258581012) (lf 1990867) (lf 1990867))) (node (node (lf 97316510998665) (lf 6420241635954756255760) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686377) (lf 9372026949020989390894) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 1098993765584617505) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702429936633724986) (lf 6272631660065350516762) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1270064574955225115) (lf 7379481339386699038744) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67624059232299) (lf 9150666042126304673878) (lf 67624059232299) (lf 67624059232299)) (node (lf 999920078253867162) (lf 9002776794681489833992) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 9076743933653255077930) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 9297969746852769595420) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 1125988426924900364) (lf 466993) (lf 466993)) (node (lf 1925349) (lf 747675606019375118) (lf 1925349) (lf 1925349)) (lf 3473729))) (node (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059301) (lf 8043744273325080887326) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448463) (lf 1157560354500165658) (lf 14027448463) (lf 14027448463)) (node (lf 139104664461525) (lf 945849385739436052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243022086335823893) (lf 9371765723749927010320) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 33538661720085) (lf 9372080995515052818484) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384979) (lf 9002641686692668473352) (lf 14564384979) (lf 14564384979)) (node (lf 8389566557) (lf 9224137733462011756570) (lf 8389566557) (lf 8389566557))) (node (node (lf 8043492070650799079562) (lf 7822338305145354944536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550758555) (lf 93469293944874) (lf 12550758555) (lf 12550758555)) (node (lf 16980353243) (lf 9002650696090946486284) (lf 16980353243) (lf 16980353243)) (lf 3408153)) (node (node (lf 1026919682631049348) (lf 7600977378459460927516) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9445588753034933305504) (lf 945844441963970574) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081609) (lf 6125012664882062114830) (lf 16712081609) (lf 16712081609)) (lf 3244363))))) (node (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 2751782919) (lf 9298077833243826683932) (lf 2751782919) (lf 2751782919)) (node (lf 178125984563269) (lf 1125988427059118094) (lf 178125984563269) (lf 178125984563269)) (node (lf 136355549839528) (lf 9076491716680959082510) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 9298239963929923944478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 747687708901818404) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513076) (lf 1098986069003108372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30238650343447) (lf 9371783738148436525072) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622757) (lf 9371864823832450269238) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 6051171642093026263048) (lf 14430134423) (lf 14430134423)) (node (lf 1153060609606975676) (lf 9002956948562189631514) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 8043735262827291246616) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 1157502079175065608) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 882782497342128140) (lf 16980353229) (lf 16980353229)) (lf 3195163))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766245) (lf 7379454321087469649950) (lf 11342766245) (lf 11342766245)) (node (lf 1753288) (lf 141303619682324) (lf 1753288) (lf 1753288)) (node (lf 17114734827) (lf 7748398200965493506062) (lf 17114734827) (lf 17114734827))) (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745452199) (lf 9372080988917983051816) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 882796797234806822) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 6125057705276382412822) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782161559) (lf 9298086833846011674640) (lf 118209782161559) (lf 118209782161559)) (node (lf 16577454263) (lf 9150566947541339553850) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 1107960283042840584) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 9224137738959569895460) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224588) (lf 7822131141761518780444) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091061) (lf 945844441561317384) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 9002704739286475030540) (lf 14967070879) (lf 14967070879)) (lf 3178789))) (node (node (node (lf 92919001325701) (lf 3506545) (lf 92919001325701) (lf 92919001325701)) (node (lf 163831125229611) (lf 8043600158137004769310) (lf 163831125229611) (lf 163831125229611)) (node (lf 14564270277) (lf 945844442500841494) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200477232) (lf 747680004065902612) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 9346855575561) (lf 6641539514444890226704) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 8855419034664868462636) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 1107978977626996778) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114393) (lf 9224137731262988501014) (lf 16712114393) (lf 16712114393))) (node (node (lf 84628054252200188107194376) (lf 6198817661073102192664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9298239989218691383372) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 6125057697579801018376) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 9076680881059448520742) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 8855211860285916020764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 747686058225090572) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 7748515293456293724172) (lf 1826977) (lf 1826977)) (lf 3309867))) (node (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 9298059819944828796958) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 882794047985975322) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 882795691481792532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252833928) (lf 7822194185559232315408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16308936851) (lf 7822320306140008218676) (lf 16308936851) (lf 16308936851)) (node (lf 134705007206597) (lf 1126015366369067090) (lf 134705007206597) (lf 134705007206597)) (node (lf 138005018534075) (lf 9224110711864247484442) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 120407194837147) (lf 9297969744653746339864) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751533025091626) (lf 9372026973210245202010) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241869909) (lf 9224254817156718952456) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 9002956971651933814852) (lf 3440913) (lf 3440913))) (node (node (lf 160532187676709) (lf 7527109337371195686940) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 1157507577135939598) (lf 2105535) (lf 2105535)) (node (lf 1876165) (lf 1107963581577723918) (lf 1876165) (lf 1876165)) (lf 3195205)))) (node (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 7896161312436369653788) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 88521021014036) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117024664285675688) (lf 7231862345302922264590) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 112711552835717) (lf 5756068777307456864272) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 7527046293573482151976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448785) (lf 882795697723179044) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 1108000964973576212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447000599) (lf 8043681215233716191248) (lf 47832447000599) (lf 47832447000599)) (node (lf 16443154597) (lf 9372062982216054931510) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571222) (lf 7748272096877392019464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 9224470999834437779482) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 9298239960631389061144) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074925) (lf 675614713111035912) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 5682272791614206427148) (lf 6376087631) (lf 6376087631)) (lf 3326235))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416524455) (lf 7527046288075924013086) (lf 12416524455) (lf 12416524455)) (node (lf 1477229061658452036) (lf 725164212468531222) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 17114734767) (lf 7748515294555805351950) (lf 17114734767) (lf 17114734767))) (node (node (lf 9961593105863934074886) (lf 6641530507245635469328) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015105872015) (lf 8855247897879028072492) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823237144659) (lf 1157540564095877158) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371822262) (lf 9076536757075279380502) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 963857191877664914) (lf 9371927853336512643088) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015642742935) (lf 9298276008120105762874) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 6272568599774962565128) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 9224254832549881741348) (lf 2105599) (lf 2105599))) (node (node (lf 52228882915351) (lf 9150296715071022415900) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 1157560353292206088) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 7748371178268217606156) (lf 17114587343) (lf 17114587343)) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3309941) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 7527109338470707314718) (lf 102815948431499) (lf 102815948431499)) (node (lf 22146564172) (lf 1157560354231730198) (lf 22146564172) (lf 22146564172)) (node (lf 16443662547) (lf 1098960780235292692) (lf 16443662547) (lf 16443662547))) (node (node (lf 82208726765350394861289480) (lf 7822131135164449013776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702697) (lf 7379508373079091216430) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 945863684692525124) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979483) (lf 9224254824853300346902) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 8855148807692109463576) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 7231871349203642138632) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 9076897053841562697766) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 7379481341585722294300) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 882794047046451212) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (lf 3424565))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009387) (lf 8855355976573503766558) (lf 4094009387) (lf 4094009387)) (node (lf 120960239378572) (lf 945840592800858138) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407238955171892) (lf 765703198936973332) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1269907) (lf 7379481334988652527632) (lf 1269907) (lf 1269907)) (node (lf 16308986003) (lf 9371864822732938641460) (lf 16308986003) (lf 16308986003)) (node (lf 1098997070630109380) (lf 1157562559697469558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034554964132026) (lf 9002758790178584969242) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073885339) (lf 7527109335172172431384) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 9372081028500401651824) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 9224479997138087886856) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 9224471022924181962820) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 8043618171436002656284) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105533) (lf 747686058359308302) (lf 2105533) (lf 2105533)) (node (lf 15369543845) (lf 6272568603073497448462) (lf 15369543845) (lf 15369543845)) (lf 3342661)))) (node (node (node (node (lf 882795696314450053) (lf 3424597) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1384489) (lf 8855419025868775440412) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 91270269943828) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8389533773) (lf 9224110705267177717774) (lf 8389533773) (lf 8389533773))) (node (node (lf 7527046280383705464964) (lf 6420151563962208682000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 7379535391378320605224) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 1098968479837356068) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 6051225692985136201750) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256632915856673923078) (lf 7600977371862391160848) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437260579666835849238) (lf 8855355991966666555450) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973385289) (lf 675614712372822024) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 7748380198661611896868) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 6198817663272125448220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 725164211529007112) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 7231799293808627335180) (lf 8523604055) (lf 8523604055)) (lf 3473693))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 9297942726354516951070) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 747680004065992726) (lf 14564270277) (lf 14564270277)) (node (lf 15772278959) (lf 9002956941965119864846) (lf 15772278959) (lf 15772278959))) (node (node (lf 113811198713999) (lf 7600761199080276983824) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211795902611) (lf 1125991177113255974) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 7748380190965030502422) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 6198808653873847435288) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 9371864833728054919240) (lf 3825655833) (lf 3825655833)) (node (lf 6241869907) (lf 6051225685288554807304) (lf 6241869907) (lf 6241869907)) (node (lf 3162371) (lf 9076897052742051069988) (lf 3162371) (lf 3162371))) (node (node (lf 34636696838159) (lf 6862945485923151052828) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 88520081440780) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 9002758782482003574796) (lf 761945) (lf 761945)) (lf 3424553))) (node (node (node (lf 900812294115631236) (lf 3252619) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 129205167055019) (lf 8043618172535514284062) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448837) (lf 1157515274522755098) (lf 5436448837) (lf 5436448837)) (node (lf 2023667) (lf 765696601867108372) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849055752) (lf 6420223621556246741008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 9371783754641110941742) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1157560357318737988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702429936701104218) (lf 9076897045045469675542) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 50031738724379) (lf 8043537104443686584344) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 9298140914424935563348) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 9224119709167897591816) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211529) (lf 9076680883258471776298) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 7379508363183486566428) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 1098966829160628236) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 675618010907705358) (lf 2105553) (lf 2105553)) (lf 3375425))) (node (node (node (lf 1207006484530069517) (lf 3391869) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4094009357) (lf 9298086841542593069086) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 1107970178647597082) (lf 6375989263) (lf 6375989263)) (node (lf 139104933028021) (lf 1107976775717404692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190542357) (lf 7527082309176361648144) (lf 46731190542357) (lf 46731190542357)) (node (lf 133053390684306) (lf 9371900851529957670964) (lf 133053390684306) (lf 133053390684306)) (node (lf 48934106587159) (lf 6272523563778688778248) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615733) (lf 7748398207562563272730) (lf 8389615733) (lf 8389615733))) (node (node (lf 120407194820747) (lf 8043681219631762702360) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325083) (lf 10805583892) (lf 12819325083) (lf 12819325083)) (node (lf 8389369885) (lf 6124958620587021942796) (lf 8389369885) (lf 8389369885)) (node (lf 3326229) (lf 9224480037820018114642) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682631073957) (lf 9371783744745506291740) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1450145) (lf 882794047180668942) (lf 1450145) (lf 1450145)) (node (lf 16711983305) (lf 9076473702282449567758) (lf 16711983305) (lf 16711983305)) (lf 3539273)))) (node (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218129416) (lf 9372026939125384740892) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1026937276964839556) (lf 107762944606228) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 200119438671948) (lf 9002758783581515202574) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 1171471) (lf 7600743184681767469072) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 9298077839840896450600) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1125990077601628196) (lf 14027432137) (lf 14027432137)) (node (lf 13798732086666477617206) (lf 7748326147769501958166) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 87421443301523) (lf 9298077826646756917264) (lf 87421443301523) (lf 87421443301523)) (node (lf 16577405111) (lf 7896161328929044070458) (lf 16577405111) (lf 16577405111)) (node (lf 5973286937) (lf 765686706262409224) (lf 5973286937) (lf 5973286937)) (node (lf 17114816735) (lf 7231889378995314442276) (lf 17114816735) (lf 17114816735))) (node (node (lf 121508719730829) (lf 6862900449926877265948) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107357) (lf 765700456466169864) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 6125012663782550487052) (lf 8523603999) (lf 8523603999)) (lf 3408159))) (node (node (node (lf 9740205152083120300038) (lf 3375473) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1400875) (lf 8043591150937750011934) (lf 1400875) (lf 1400875)) (node (lf 1777865) (lf 765700457405693974) (lf 1777865) (lf 1777865)) (node (lf 131957100495022) (lf 9224470993237368012814) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 927837190414786698) (lf 9297861653864642740240) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7583703087) (lf 8043699245025388494892) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895442) (lf 945849391041364010) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259286072) (lf 7231889371298733047830) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 31337759285257) (lf 7379400274593406222360) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 9371900864724097204300) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 7748326140072920563720) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 7748398214159633039398) (lf 3260675) (lf 3260675))) (node (node (lf 87421577519247) (lf 7379472334386467536924) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 725164211797442572) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 7748398199865981878284) (lf 1827037) (lf 1827037)) (lf 3162411))) (node (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578930204810) (lf 9371783745845017919518) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5167947789) (lf 1157516374034399258) (lf 5167947789) (lf 5167947789)) (node (lf 2007157) (lf 1107970178647539732) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 6862963493724590800912) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 9372080992216517935150) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785989) (lf 1098993766457311314) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204713140459) (lf 7231862351899992031258) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1270064576834273307) (lf 7379508360984463310872) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67624059232283) (lf 9372026971011221946454) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675162) (lf 9224137723566407106568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 9224317886243199926314) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 1157562552583929868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 765690004797292558) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119232770189) (lf 8855419026968287068190) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 1125984577425514522) (lf 1827023) (lf 1827023)) (node (lf 139104664461493) (lf 1098971775351734292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039680132481045) (lf 7379535378184181071888) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 64325524299813) (lf 8043618185729653817398) (lf 64325524299813) (lf 64325524299813)) (node (lf 16577667287) (lf 9076428662987640897544) (lf 16577667287) (lf 16577667287)) (node (lf 8389566525) (lf 7748515301152875118618) (lf 8389566525) (lf 8389566525))) (node (node (lf 8043618172539944263826) (lf 8043699234030272217112) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16845856939) (lf 141303753916449) (lf 16845856939) (lf 16845856939)) (node (lf 14832853149) (lf 9076437672385918910476) (lf 14832853149) (lf 14832853149)) (lf 3424537)) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 945833995731091470) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 6272586617472006963214) (lf 16712081577) (lf 16712081577)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p34836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423c47e857108e601a404889e5212a2c2c84e90a31495427684b80250e5e1ccc58785d307f60fd429090a094971cc43978b11073215dc39a8b0d092a0b2c0ea8733161e1c941fd8a4aa12b1cc43978b11073215dc39a8b0d092a0b2c0ea8733161e1c941fd86610a32292e360885d10be1d243a587930ece20a40cb80d30b7a05440d9809f20ae292a2b8c72f0e6a2c343988b110c322acc8539097004a1ccc58787250ba617341fd83f507de0ffc2068b0b0cc214642b886c110ba1d2440a84d9029e25ac07b9094a12f1cbc39a8b0d0e622c442eb85cd0c2e2c1c8539097213a11a2853c72f0e662c3c2e983fb07ea0d1485390a1829e25aa84bc72f0e662c3c58585190e622c443308735161a185c583861915661c941fc83ef0d82217c3a587672142423c5d588fd0bca0b2c347909721530a440f48606a1431cbc3998b0f161614643988b110cc21c94360885f0e961d9c39a8b0d0c2e2c1c30c8ab30bae17348509097089211ca84bc069011223f40ea9096a14f0d0c1a28a9500a225aa852c6c12147197c27950a185920b2c54a804f11f9427e2e983fb07ea053a84ec72f0e6a2c343988b11081a426e30b8b06a1330b2c84bc49501ad42564f28091034d424e3978733161e1cc458885d30b9a197c33084ed1615424642e887790f221da847c5d707f60fe404480e6a11b198428c85710d82135c816885ca117421420550898e661cd43035087880642163f790838f5e079a840c7ad0fdb208c3f647858ea21e1283fc5770732065a83ec0ef070941e60d1907781de002263ac5cd07f60fbc0d34ad195a231d45ec872f0b9a0fbc1fd81a513ca06246134ad18e5e17341fd83f507de309c0d389e515a2002483c831120ee0bc61be82f0a0f31cbc2e983fb07ea3ea40068b0b029e03dc4b55077998a2f6439783f907de41e464c4ad197b21cbc2eb83fb07f20fbc568806700c6038c83b821311fa08940358287156541ee30886eea0f30a1c1348ab295a332c439783f907ce019c0318cc518060adc14a8ad0a0ef300c39785d707f60fe45d580e5018e23f283ac65b070203bc17c4f9f8bda19447cf507380c60612838c4b3101f0004407883d0e7d41be1c0817aa0db000402087550e6d41ae3d8875590d21d52834c5070851419e078906580c60022831c30103cd41862a184b0a0bf1cbc2d785da82eb0f140ba81c8a0bb0b540f49028a0b70b540f4823ca0b31cac289858d0b79415e1f385c5039105b60ec81a302d305b40b48008a0ab17a40fc505380be025a828c1d90345413e2de871711062092826c3a503b205ac0d1439f83b20e7c1e083fca09717a40fd5049859a0a320c0c05f001105fe0c0800702fd41062d1904920812f465e78bd107f941262bc857b083d411e3298fec982b305460983fca08b1f641ef504385ee197432884eca083126421b85daa05740ac1ef503f8c961aba81ec5f11d1140ee1158334a0730cd481bc65705ed40d602f8092a067194c35650318ea220c2817c74b10bd40b643c8814905b1d3c41685bca0571f5c441c88511051e1e3c3877990d61de2814c2150479409e2a28f34a04b0584811c80d0f13215c3c4502180c2002280fc5e7083940761bc83252037196c17c501985aa0e8c0f49017978a2f0c1fe501585aa0e8c0f48286993f327c65083fca027076c80185d307f91f3e0cc83050f2a21843e7501187460b541fe500f8bde11a20a4c1db0291070e0eb81c2a01b305c60c83fc8b0f161c3864ca5994632941fe47fd8ffa1de2805c78b107a1f1260ecc1b183a0ff2804c44f1f373e6c12250078bce178a802c65b0bc5400e0ed814ca003075c1e281c29fff12c47fec4511ff71f0c4064ff982c21b6c3c6882310e13fde30a85e29feb184c2f14ff38bd2178a7f8c65b1fd91f4e44287d29fdf184c1bf82609fdb18442f14feb8e3a1ad27f4c71d0c2218ea38dc7270e353f9e43c87929fcb1cb432383df108621143ee4fe38e521cb43104fe1901a21b642b886c9fbf16f4410888510493f7621c84229fb7018413f80929b0336041878d8a9fb317b42f14fd78cae178a40dc8851035201641f888510093f563df883390d220ca3bdc83d0ef53f4e2e685c501e603bc2af4fd1801611ca7e7c3f907de005400982909f9b1d0c1234fcb852a091a7e4cfa30f113f1e02e8fae8e8f1d1c3e447438f8e1d0600087430e813f1630887310e5e196c376837f03fe1cd41fc83e70c7618f424182b69f87114c7e0cf9b048d3efe0d5816101621e1c3b0c86b0ec13ef6076850702693eee2a2880b9f4a114a39dc73b00011ff6435880a8f87215c3fe473d8f86078c39e87a88f5f1d1c3d74fb98f4e1efa7dbc7e510113e1e0008f8703cd1dbe434876e9f6b06240af4811904620427d9c83d101d3ec621c86049f5f004c0044fad831204027d5c0f9184d3ea62e985cd002a13ca3d3c8690f4d1d6643487589f4f11447d2c0010ffa3e8e42b873a9f43017405f4f9f8e661cc418786869f3b3e5c2034f9b8f8e200641188009f3311742284f978ff21f9643487e49f2b1ccc3978f938a0a1ab27c8c05d01b202fa7c7c0f305f13e3607580089f1707947c4c0011f0f1e9c43487369f0b09d4231818900f13e0e0058f8180ba00227bfc8570f853df630d861d16c91ece43587b29ef71cd439782a70c793de624882c90c8d) (ReplayFast.packedGroup 6 0x417639a872f056618f282ac39903313eae19f86c096e71cd439982170c191da63bf886110511d363a68768969b22143ce417782ee0022429c86b10a52b16399872f15892d2602f9056958b1434356424d8e6a1cc4397824d158a2dba5a2c5e10d09279639a87310e5e2dbc12689e500112cfe2f681fa9637117466b469d8d3a2d7a577c7330e621cbc5b8869d16c52b1630d8acc849b1cd4397824c930b1cd4399860c849b185c30e8aca810f26142f287350e66181c12680870e5e1cd45a48731169e186456289e5001226142f283ef07f20a2482587330bae174c2e683fb07ea194407780f30d0e1a140d182e309d6025420d844901ca08f4152905c930b2c6c043872f0e6a2d243988b4f0c322b144f2824d0e662d342e985cd07ea0fbc1888a9509da2bbc4c28b3f166f198c7d54b1b810e1cbc39a8b490e622d3c30c8ac513ca09343e74b0f8892106a585c40b154342040f24a098bca4222490c7350e6608c43034751854a0842126c0870e5e1cc45a7873516920fe41f78b45049a021c399872f169a1cc45a7873516921c942e983fb07ea01a40058b0b16e6053c30c8985158a14841a280850d82248443382cb092a035c344c7510ed909363978731169e1cd45a4904b0d121ccc3978b4d07f60fd401285d32096053c4c283450a42074c0098b0f15421cc45a7873516920b2c01a8b370bf61864562808b14120e641268aef06062b6633180f5184d09361f783f9010e0a243978733169a1c941fa83110cbe194436085e310be0934128874b15b22c6c3ed83b107bd412e1fc80870e5e1cc45a7873516920fbc5a2c29121252c3e012872f0bae174c1fd83f907ea2c3c07389210066426a587c72f004a1cc45a787351692174c1fd83f5029e26140198689924202148494087968a004404390550d12021c3998735161d1a260438b450022412a043c72f0e661cc45a787351692021c30c8ac503da1812181c7330e62174c2e686870d12193c27540878e5e1cc45a787351692021c84a8aee810f1cbc0438051130a013c4908733169a1cc45a786630605021e5a280110e5e1ccc5a68731169e174c2e683fb07de021c32f86630cc22bbc59f81e9060a068c2768a7380be1f3e0798008860b175c1fd83f9013a026c02e80e4810f2d14008806903be1ccc3978b4d0e622d3c2eb85d307f60fe41fa83051242039402e80871412026c2bb839903d22bbc19f87cf01ea426a3e7c1d10f9d021e5a2872f0e622d3c39a8b49010e424a182cb45002217341fd83ef018a0c140f4809d012e1f3602f81a2860b1cbc2e983fb07ea2bbc84d83038e661cbc5a6833f0e622d3c1c98b450022077c2e683fb07de0c1407a8a090346017c53987490f9a0c0a539c7330e5e2d3419f8731169e0e4c39a8b490596075439287d907be05a40048b1b02c60ecc53943058e661cbc5a68521067e1cc45a783930e6a2d2424a82cb03aa2d1403481df0e4a17141fd83e7060a1f343a487650efa1f64069814307be027c08181b7039629ca7bdc6131ef5428e2eb83fb07f2013c0734b458bd21ccc39a8b450c0d426e0a78984968b1cbc5a28aef0e622d3c39a8b49212b07a4849c6191589423e2f487350e66089c3034b459f3e0fbc1fc872f0e6a2d243988b4f0c322b141468733169a198c5ec85e90e6a1ccc39785d707f60fe4303823b01ce2eac49080c71806184c156863c961f07cc3034b0d880e42040f14b0b8e661cbc5a68731169e0fd41f7865f0cc60c4457748798f2621e43be48438e9a210a583c07b00112c0658d86d316892b8e008831095670fe41f78ab303e22b4600582909567175c1fd83f907de00244f281e900ae01ec0718065051927961fc83ef05220184144496b8e6a1ccc30380510c091fce39a87330c091a3e42287f28d131a3c2ef868891fb195c35747bd80220022307c00b001115c6006800881031cd4398872f16222c340408ab28123077c18840818e5e27943998b0f0ae21cc458883f507de02043318ae306221cd439981f303d2183a044c7510f7902063978733161e02044b583450e6a2c342b88b010a3a12443988b110e4a175c2e686c10c2e218c583874d0fe60244219808907fe11ca048c72f010225ac2b88b01004a00d484788fc81031cbc39a8b0d0e622c444f290930c2e2c1c58580910ba617341fd83f509e613b40a58fcf01da00240408ad0a1272c2c4f280910ae21cbc3998b0f0e622c442e985cd07f20fd41f7866315c613cc84983111f9e03cc32e85ef152a0be420d8081049e0a32585c72f0e6a2c343988b11156718645594a4b847607e24f2c7350e6615c484d408980d21cbc39a8b0d0e662c3c2b88b010a3a124439283450d82217c3a5808903a61d9c4f2808711fa0b2c06b408980d21cbc39a8b0d0e662c3c2b88b010a3a1cc45888a4b0c2e23f40448b06952b174c1fd83f51f1a052a048c72f0e662c3c2b8873116222c2c3308091203e001400990a715a10246398872f16221ccc5878b0b0e6a2c342b885d70b9a0fd41f78617160e11cc03490a70c322acc044809111fa279484a8343067e428c54a50a78e6a1ccc84dc5e50c0915c63978735161a1cc458885712135425e39987310bd6425a851cae303d20c42850c507026142760748008a12f19443424571a12e00943978735161a1cc458885d70ba6173430c90a71566)) (q (ReplayFast.packedGroup 6 0x426a05cc7350e5e17141fd812301020ebc1db8b2d15ba02e40ba405187f60fd42e9814f004a1cbc399873516da144c41387650e622dbc2bb81d10e4a01440238b39092616f482c80d50b322d9c04f8a89023e05dc82b412580f61cd439785d307f60fd416382c3057a2a945658add202a092c0a780471529032e39787350fb21cc45b7839903a21ccc5b68725024a04840938a8901020ce41dc83df0e5e1cd40648afb0e66174c1fd83f5029e032c18b89310096183218bc07b0e6a1cbc16382c3057a2a945658add008e4054125800881971cd4397804d00a224c41638aa481931f643cf877d0e621cbc39a8b6f0732074403d873316da1c942eb83fb07f20cfc0b48991062e16cc289851d16be2ce48558125024e2a2404083b907be06f404f80e31262032c39a872f0ba60fd41ec82c701922a940de80511512049480140cb8e5e1cd43998b6d062e147459c851316be16cc3be816913220cfc3ec879f0e622dbc1cc81d100f61c945de8125024e2a2404083b907be06f416380cb154a01445c343178e5e1cd43998b6d067e1cc45b7866310ba05ae39286c082d30cfc0e8852101ea050a03dc7310e5e1cd45b7873316da01a43e6899103a614841a2869d15f601ec5a4807b062e1cbc39a8b9515121f344c881d30b9a0fec1f781a302a2017c0b4892100122cb443a816b07661d4c5b3879d0b2606e2490c7310e5e1cd45b7873316da1a7457d866307260c5c392805f02d20024596816b16ce15ac369870091fb074c2bb80f520a901ee39a872f0f9a26445ca8a8902122d7c081869d15f60c5c03d85d30b9a17141fd83ef108a143c079800900ba017c85d80f5182206ac5f148458e661cbc19588fc8d3b01ec1fa83ef211e0c4403d908f0e5e1ccc39a87cd13221cc432885e50d0a24843028845166e10344f280eb05c631140408be70d39279618b85d70b9a0fec1fc83ef00123f1c030805f01ca068c144809c908b01ec84783170bae174c2e684eb01e6279423480868f7321143dc4be78e661cbc81f469d8e5e1ccc39a8b6d0ba61714627850f0d392cde399873109c6193c3424a0981d206023e8c8610efd02de2eb83fb07f202dc07243178e5e1ccc39a8b6d0f9a26440088013166e197c1a285210e4a2824360885f0e961f6c42d87530fa217941818b95151201ec0ff8be70102041c1dc8316966f1cc4397873516de1ccc5b685d30b9a0fd41f78b36972b01f4397873518be002400980110f9a26443988b6f0e662db42e985cd07ea0fbc5ca8b3698bf17141fd83e701d603bc0e34b95972a194432f872f0e661cd45b687cd13220d1429087310e4a174c2e685c507f60f9c002801314121794360868510ba217c27587490e961e4c3ed8be705f2317c85081c698bf1cbc39a87cd1322074c034873116de05440b2907f143d2f9e03d872f0e661cd45b687cd13220d140e9873116de1c94170820f165a2b741c683b107be0af415c8931010a2b2a5cac6510e661cc485a4b49943e15dc07a905510f2050a173c7db07bd01f61fd805d169101ee5f382e71f1a1cd439783fb07f20f9c030805d00be2e5415b905715ba2a24051893100fa01ec5a8c24d010d0b9e39787350f9a26441738b51172a2f9c004873116de1ccc5b685cd07f60fbc6228afb0cc6317c61380f501de42ee0d18a1e98bf1f34173872f0e6a26445a88b9517ce002462287330e62317c85ac5e50d0d317e39a872f0ba617141fa83e70c96193c19a850f2169311639a872f0b8a0fec1f382e301de02040e3810715112fc61fa83ef06212f9e39787350f9a26443988b6f0e662db42e985cd07f20fd41f780110016004c11e86070bca2cde279831116b22cdc57d4b958e621cbc39a8b6f0b9a17141f783e700c2017402f8bf11f8a0e142b08c09165a1b4c5b34b5185ce1cbc39a87cd1322175c2e283fb07f20fd41f3809f03962a24084810703562d7c0408b9517ce0024008800b047a03944c28931014a10845a84be780c2017c63190bb18bd2e5639a872f0b9a0fec1f782e301de2bec0d18c1101ea287a173cbe700c2184c6228b95002209fc1738008988b1cd43998c45088630f62f3860485cf17a42f182e703f92f9e61e8c4121762f9c2418425087231162eb85cd188a11a422e8086a1771cd439783f907ce027c14a82b715b92e565ca8c3d0e6a1cbc1fc83f5047a30d410c8aa4a173074c0a380d7216f1dfc4308766a16b2d7c0878080a16715245b350af8bd218123e6d0ab01d642b4855810300d21cd439785cd0b8a0fec1fc83e70012018402e805f0f9a415c50f8a89215e42cc040812716be166485a815502a62d9c59685610dd20ca415b863ca16b1cc4397873516de0e642bb81d10e4a0fbc1f381970f221e643a9874f0f3a21fc0dc870107661b341c28b2ca1671cc4397873516de0e642bb81d10e4a17342e283b92166065c3c887990ea61d3c3ce887f03721c042c986cd0ac22d9a859c3b90e5e1ccc39a8b6d06721cc45b783990aee1c942e685c502aa2d9c2b086cd1f8a1c0418b8875216322143e850af8e5e1cd41fd905715121cc45b7873316da174c2e685c50cbe19843318b5915f613b432e8507026a130419482e10ac22cb47e2815318bd42b62e983fb07ea002c0a747cd8b9a0fec1f787cca1570fec1fa85d30295426e2eb90958b9a11aa849c82f0f05) (ReplayFast.packedGroup 6 0x3dc5ad84eb01da141c004807d025d01fe398872f0e662dc41fd83f50ba6053c4ca8521068a197c39286c110ca20bc3c181d3067e040c0a290a710be218441485d70b9a0fe41f786bd071201fc2068b4f091a069c0738a23126605a40198afd154e05ac5a8448d80961234398872f0e4a0fec2e685c507de28240d18a230aea16f42ae8b6b0a7a14fc638407f8e621cbc85383890e4a197c1fd83f50ba6053c4ca873316e20cfc08181250bca17341f78b5b083e03dc51181a3034e01fc3a54389881e425a19fc4b7214e1cc4397873316e2197c1fd83f50ba6053c4ca83450e4a1484360885f10c21f6c41481d30bca012c1fc8177087242240088303047a19444228685067e1e4c2898b1105c2083c5988adf057e0ec41ef838b0712288c0458acc8f27012c398872f0e4a108425a8b5316d612242c785bd0ada15a4511808d169d12de85387310e5e1ccc5b8865f07f60fd42e9814f132a0d1439285210d82217c430882903a6179402585cd07de05dc21c879308422d4c24486510d0a13ac25a84b716d600242c7805f0b7a068c2b68a228f27429c21c81770e62174c2f287330b9a171432886850bc613ac07980090982017c30885608efb192c3a9c5e50bc51d3e283812e8e9717ac39987310ca203bc342841300111d260078b0e8d7b17ac59b45138e621cbc577851316c504960e983450a4204940a1469d905e1e6228cc43b00b1144e0878c4e891f19442f141778bae17342378b511f3e05da1dbc5eb0bc5092e1258a1d13ee05644d9424b8496297c0aa8b2a862f1034239424d85261902125c15702a62a120bbc3f907de0a42040c365048901ee39a872f0c75012e39a872f0b9a0fec1f7807b0096069c50f404d88760152025c07b0e5e1cd42eb83fb07f20fd41f783e70096040c04080e7202624c44c8804d010e01b45c38139177105ae1fc83ef03d20a42040c07b0bae1734126817703a21cc4397873516de15dc1cc802504962d64040816b032e01ec1fc83ef00e22b2c7cf829082ef0744398872f0e6a2dbc2bb8399004a092c5ac808102d6065c2e985cd09da13cc00780f3009a05dc043416b80f6175c2e6816b049b11bc825416b82d61cbc39a873116de00941258b590102174c2e6865f09e60fbc00784ed01e601ec1fc86f7049a0edc0bb828d17be18541be85590ddd05ae3c9874910ba1cbc39a831713221ccc5b68521068a05aa1dbc4631781020602581030e6a1cbc2e985c507f60fd41f38151038e2a240a98155165a02045b3424b8096040c398872f0e6a2dbc1cc85770e662db439285d30b9a17141fd83f507ce198428c83b702a2071c544815516ce15842ae86cd09521c0443d874b102e135c07b824a876f1cbc399873516da1cc45b7804b02060e642bb85d307f60fd4125851903a20d1407b814710f2065219fc5d30b9a103c275433981de060a18bc04b020642aa040c0810497052c4c840818e5e1cd41f385c50096040c1fd81c715121cc45b7873316da1c942e985cd0a420d14084810716be020425a850f0abe1a44366824b0cc60b8457d424b873215dc38090910d7902e61bf855e80a312d4275404b8096013603d85d70b9a11ba025c04b00f60fe41f7808705220932025c07b0bae173423780b900a2003402587490ba61734043804d04960c5c0bb84eb01da03c4606818918610c5e125808700f60fe41fa83ef07ce048a0bbc07b0e6a1cbc2eb83fb07f20fbc036807102ed092e0288449017105de4988acb01c605d61468065001104963c1874f10ca1b02026c087001a1cc4397873516de1ccc5b68b590cc21464092804d0bde107a092c8150f2615dc0e8905508ca1362026c07b0e6a1cbc1fc83f507de0f9c07b8991009a24c4036812388ba2f4208fc5ef0839032e146846f16a10326031909c8173014411d898480a31cd4397804b0e9202e45ac879301960144397873507f60fd42e9814f132203d457d85d707f201ec07389311672261406481e900d62b2a065c72f0e6a175c1fc83fb00f6039c498873116de15dc0e885cd20aa01b48258473081a2ce439787350bae0fe41fd807b01ce24c42e983f5029e2e3401a899081731cbc39a85d707f20fec03d80e7126220543c9873116de15dc0e8873316da173433085190172415426c806d07fe11cc82540b98e6a1cbc2e983fb07ea03dc05c40c98e5e1cd42eb83f907f601ec07389310ba60fd45c380350173053c4c84051a11e1cbc39a85d707f20fec03d80e71262012c3a487930e622dbc1cc857703a217342e28051081a021c0368197179205447e28bdf0ac242ca028c5d30b9a3e7c279404b8e621cbc39a8b6f03a201ec3998b6d0e4a175c2e985cd07f60fe43be885d01922bec02589910a420d140a28143004a03dc0738b59126200cc01a8aa5167201440f48acb214a103430e808680a31c941fa83ef023d012e2e983fb07ea052c03d872f0e661cd42eb83fb07f2014449880e70096013430640518e5e1ccc39a8b6d01962d7c0648afb024a02e41a18051154902e6397873501922bec0658b5f0fb20744398872f0e6a2dbc1cc872510ba1ccc5b68513024a0f7c41385d307f60fd41f7814f00a202e4006811f8622197c36040b987f60fd42e9814f018a015c54a872f0e661cd45b685130e622dbc2bb81d100f61c9405c8a890b3216f4247904b0876))) (q (q (ReplayFast.packedGroup 6 0x1e4e03187928f9722143e5451d80ca1472437c61510dd1cfe39f800092430a9410a48f380ca030a43dc00b14111ce639c800090df1cc4397865b10290fee1fd85d707f2039400580e290b320f442c485f907a21ba40ac37f0dd91fde04282908fb3150c2a48c708f9b152422947c9a15a31d23cec4eb0d09093623a824c8dbb1f2436e87d510e51e6636886cf1f851e4e0df80c28f071b5436980428eff1cc40438b190d9e2c523b6cab70da22b223b5c46317bd1da64788917015623323b1c74b11a202ac479474b814a029c51a467d96862d0430c8abe8ce306ac00f8647816200047d187628aeb074407b8341028d144e338867d0bc512de25382df01c9103e39686468713129407141a78e620d4c33b86ca834707640d3416b849241220adc657029b03cc2604127824e0d2c03e412583aa01b42ba8198819700047e4815a80ff0d1429085bd0ed2050a03ec5290295010e1f783f50b9a174c1fd872f0e62010c03e80cb0346019403f814d132a13cc25b812516b6069c51180fb15fa0c440068a94829b0534092c07d00fe068c03280cb0086103c6138009001a04920a6c0cb00861cc439783fb0ba617341f784f3096e053203fc0cb00861cc4397873316e20fec2eb85d30b9a0fe41f784b701ce24cc0ea807f0206427c4ca83450a420e24430877f028613cc0a6c1a70a2501fe397873107f60fd42e9814d132a0e24430877f0bae0fe425b80e712661ccc5b88521068a075439a807f154e181c01985e902d6051a03fc72f0e620fec25b83f50ba605344ca807d0e662dc43928521068a0e24430885f0d82068c032874b00fe1daa3a5c5d707f20fec07380650b8a0fd41f783e7047a0a9405d81c706fa0a4412c407f80861cc4397873316e207bc7d4807e87131cbc39885d707f20fec25b80e71266032c02581d500fa027c3b38389008d068e0d184b78e621cbc25b807d00ba1db4511874b00111db61f785cd07f612dc03e805d20f112de065800b002212da3b5c00918ea288c3a5c0cb00861cc439785d30b9a13cc5ad840f01ee2a544ca440f8e621cbc02185d3019617342798b5b184e308426380f31849068e1fc83ef03460a345a841a38bae4254065c07d081e068c02e80650bae17341fc83ef0195103e02187310e5e1ccc5b883fb0bae174c2e683f907ea0fbc0078013002a069c0738311029e288c4998afd132a03d46138b8d0cca00d45ad840f1675068e00481a300861cc4397873316e20fec2e983f50e96309c224814f132a1dac5ad866515fa0b8c0758c5f162230340838a8c83471cc439783fb0ba617341fa83ef0e9611240a789950ed62d6c07b8a230346069a3b5c0430ba6173407984ec8e97179c3f9451d854a0982289cb5b01ee288a03ec07d067f1cd43998439187901f6021807d18060cfc092407d867e01f42218439096f010c398872f07f6174c2e683f507de0c440a7812509e62bf44ca8c2701f22d6a03ec07d00961cc43978b3b09221ccc5b8851d08621fd44178865067e010c39a872507ea0fbc30285e7062204947d58afc80fb1cc43978b3b07f6175c1fc802501ca24cc063807c871301a4398872f0bae173463a8473144601b45a743438686087a19fc7310e5e1ccc39a83fb0bae0fe419f893301ca110c857433f867e110c19f800d018a08ec02b433f80861cc439785d30b9a17141c48069002201f459d833f184e423c21c8c1909e630845ad84c7184a03cc32e8009097e017c7e28560891b19547ca433f8e621cbc034807d16760fec1fa85d3029e265402185cd0346288c07b8b5b087213ca03ec72f0e620fec1fa85d3029e2654021873316e2012c01a833f175601f45c643898e5e1cc41fd83f50ba6053c4ca81df008617341f781a70712288c07b80f516b62bf427985ef091a01ac56681e9211112361ff87310e5e1ccc5b8804b07ea0f9c5c3833f00662cec553840d20322d421c4cbb9171a031c5f1433f8a42125416581d5006a035c219876d0fc61fda0d1c3fb0b9a0fbc0d1817780be41da0b5c0430e621cbc1fd85cd07ea0fbc0d38311144603d457e407d80861cc439785d30b9a0ffc26a807c824b010c398872f0e662dc42e985cd07ea0fbc18884f300ff2bf43328b5a80fb13cc5ad4049905e1daa023c2cb092a034a021c5e50cbe1cc4397873316e21cd439283fb0b9a0fbc03e8043214e011c0d38a23009226541a285210d82217c430876700fe428c303407f83a2009402587310e5e0fe41f7893300a60b2c24a823b00fd012603e85e512d5011e03e85e50e621cbc023896b1329011e034807d004a197c398872f0e662dc4025872503a60d1429086c110be21843b38047213224ca023c73300fa429c2f28735009e181a021c07d004a179432f87310e5e1ccc5b8804b0e6a1c941fd85cd07de0014007800b0606069c51181d100922cec30684910a3a011c021899512660d1416586c110be21843b380d700d62acc56640498e621cbc1f785cd07f6002c0d38a2303a20034012865f0e662dc4025872507f20124022899512660d1429082cb092a1b0442f88610ece01fe06b806b05222b3203ec5e50cbe1cc4397873316e21c941fd85d30b9a0fe41fa814f132a0cfc081812500fe05dc844807d000a004411e865106521a1409881698a0e13aa03ec72f0e6226541fd85d30b9a0fbc50481a31446) (ReplayFast.packedGroup 6 0x3c042658e58a1931b2c30650c7899612ba862c64d0ea5430e1188443084a109c02c847f0a52143a5e4c545179143067fd8452a17f13d4135842908ea2cb427c84f50852109c2418443182242f46f88e9d1a62006432d80ef177142f630890bb8cb60ca42f185fb042542d63658606a167203c25750af8ebe1fba855c3b10f4e1f9441981e703c6101c311838706760aec2488fe4a14f10a42138475085641e2852c7470485428e21a8424a14310e4212509f8432078a84dc00f203d426624b841aa12311bc20b44ab8be212aa3d2c7a507bd322638f850e898b10e421344ab895613146448c87212209c46d5909b084a109c23d847f213242762f38013203e106c29185810bb5426e21c90999e2a11745a48e62a12312ac26286110d2241fc78a845d143a1fa44069089084a109c23a844f0ff2200c41987470c461914848904b0bbe193484bc6090c0a0d5c84ac5270d95424629a84b2a11310ac63a507f8c222ef632d9006898b196c1358611200e178c2f29089084a2f4423a8483098a091480487bf08ba1e9c7a290631ce1131630886cd098a3bac70d888501de0bec5de8db300be0024005907f211b00646a750898c22178c13590070856110c2f98c191a9e42241ad8381048a3bac3e38811106d4226135907f0036006475a8e1b01d6120c17b863f05f60a4c0f38fb9048541fe82d80ef0e7e3bac7d98836a0b709ac5dc44c584d6117450e844f18321ea43f487f903ce078c2058833070e131c26286230c4a2a24420c70110ee2102255c4f90d3212aa7d5cfab05ed306622e8407143a1fa2255c4f50c22109c214842b087211d432d85e30bca41fc135905b09561f1c17d87ed100222142298c190a8a3baa83fcf1508ba41e663a90739f2e113a82dc26b048a0d6c25582fb05ee03ac72383011d7112ae0f387ad0f561fb4400883108a63064255866d1e89416663a90578fca000282ac26b03cd413614a8242a0970914312835b143d40fe10b821283eb08940fa503180321d1280cc1390036046c3bd873ea02b00643a050138e8a200c227501186de0bda7edc843081d3f2625080e49f5f12547f24fab8e8e3e8e1ad82449f2b199c312485d90ba21dc3804221844208427bcc2a1042131d622e8406989f031c03b4c4588ba13242054c3d842e078a618c3130429306622e840b09561142608c545171a2c44606c8371807114c5f3c4f517c711d42144bd18a8a1094213847509ea2f262298ffb106d2ef61358463143a2ef2430c54510c12ef63d481e697731cec0008f7f0f4e2e56122883d83ce0d6c41e4b8d901a20247bf87a7161d2e1e212880d16e311d43e1845296df006c3a04b6d90221eb25b3c2b304212d8e22e8b2d143a11d43f484250856101a5afc483084928767bf87c31056090c22786230526287239ec21504260a4c10b873c96b70a4c1214b59848e2d4e149821496a310ac5a7c47508491cf639e82428e07193438186f09693132442b48598c7e18ec149870f04861a7c42c87c496830064063873b0eb601da59dc7ad0f8e2c3a377c7fb0ff21ffc401885310663ecc3a3869f0966090c387853505261bba59cc32904292cde32d80eb06520be2598c32920e92cb6135845d1622113a595c7e910561892588c7f910061e9c3a38b0f83c6090c10b829304212bf602f8fae876f19341db4afb84c607f2577c61110992b7e416888a95bb1bd4322861e959b1e4c4b5829306b6091a565c30f11092ace2f78015083d2a9e13884630c49221632d838110d703bc17b4869902212ba430cffd106d215e2578fb7081521363268fd89097118c227483d85f60bda41bc545096520be421882680ff074c03f48238e5242322bac51b0ae9146600785188feb074482a47e3869e4042360c72b0d811afe39586be832f07440cb419583a206520c9c1d1032506660e881988e2f1c9c38b47198e4e1c62389c7270e251c563938714819f075406740d183aa034206bc1d501ad034e0ea80d2828f074c0a3414383a6050a0a2c1d302891c0639487008f371f8c3cd47d5905e1fd23d2c82f0f491d163ea87448f1f1f543c747778faa1dda3afc7d50ebd1e36411878c8eeb208c3ba475d90461d7240ec8611039205e43088168fe321843f84821910a2082418c83d10991e2e41e878a8ee720f43b9482b90ae20da3adc8570eb51d5e4358756905321a442545bd906216f2413c82b0b79209641485bc8fbf209c2de47dd904a16f21efc7df07bd1cde3ee83de80031cdc00047458e8a00020dcc1cf037106ee0e781ba81ab075406a41bd839e06f21c4c1dd071101f60ed807c823f005408f416b873a05aa023c1d5008d2a961a7905a952b00447ed45878e62161a073c1dd01cd03860ee80e081cb077407240e383ba038a0d0c1d9034106960ec81a48397075c0e541c783ae071a544c72d1ef1053e0ed814e8297076c0a5470d8e621c32365c7330d9507160eb81c48393075c0e447238e5e1c8a385c7310e151c2639887088e0f1cc438344b783ba12da093c1db024d288e2bf904c8fb708741ef87db0f6f21843db4a1f8dea1bc250ec64508ea18fa3f0c3df0b7a40c43f047d787be0da43e987d693ef1f5c1ef49e587be1f8c3f049b38906190a4cac1bf017926462418428930b017406c80968ddf184437786f50c42191431e496b81d206fc83949318906)) (q (ReplayFast.packedGroup 6 0xd6c14986f50dda0854387905f06261a7c6198c9720321aec41150f1991e32448774b9b97322e6c877c659097e12f427e8552a1db11ec85150e98aa6176c2818836a1a30c4c80c4b6384d64342596c20f0c1921663488b7b10aa184486290d70cb209ac5888b2d13922164212842709fa1cf484e8b63042e078c3d48f7f048a0d6c3788a1d0b0642261d3870c96c70844506c6310c19216642a8b7b0cb209ac30885e3218a2c4434890d7165a272460c8841085617ec5b1821104260a4c159831304861f1c3df87a7106603cc42a8611218a19642f185e704d6216484449c98a6a12d45f1845290b309ac0f1821b03ce215432c86110bc617cc21f90c50bce08fc41b84f50a06108403d885921d2418c17f86630c4a1884553846108b2103c423869d033227242c28583141a112c50d49c98bb60fb40ec82890e1a2722874d0151c6142268448d62a1af110c1188425084e084410984fd0c62183484ec34d0d952cb632c826b16222cb484e842508ea114c29a90daa13b09ac32c86110bc6179c21585fb0be62d8c10882930566090c3e387bf0f4e079c17d909d01da435a84ec6110cb212fc25e84210c761b9450e4b2d8cb209ac30885e30bce2c4460c8841047e4274212842708ea11fc24184fd165a113c22980e5174a2e8c22a84630a6a176c67c84bf000e001404b8095033e0a2284ec611218a19642f185e704d610ac2fd8b630422358c14982430f7e1e9c844d0631a41306623d843d08492d8e1358c18943b03cc17b485596f605dc5b18177213a3ca422e8611218a3cc442a82711b5e28742278475084a110c8448d4b0fca43841598e1100320002870c2110c0218fa50ec7f90f861f9487082b31c2242248748a1d1a9543a621382310016084c0938058a1c31fe43f287c3042208c46a58c75085610942418e11143b006439d485588ba28743f4885521d24382875c47521121092874c45d0ff2200c41987470c4a188c1218645052618f410a870f062631d4205842b0cc2109c27a869ea13b18440bb83b71926325434884c50872179c212847508f611fc84e8daf04e2118c22787f91066188c32286090c0a08bc84a4b63a0fe43a4308826b16c609ac87587bf0f4e418c74250eb84d60914121835b0526084410b823103c635843d68b3716de3b22874d07f0c2209ac8628b631ecd0eb621283ad084d439e3d48f7f0489436621d842696f717c45bd50ab8cb210f421f8553106e12fc28184e10bb532ae2f3843908352dee5bd81771e2e32ac8558f14a17b415c20550ab88ba42ac2278475084a41a422190891d4e351c3f7801b0e8942ae3fc88030fca422421284270906141c7058ea72097007c3a24cab8c2205dc86c8f1696f705dc85e85f108ba4394655865904d6090c122845d0c2230642158425084e11d423d84fd089e1fe441990ab209607345bd8552995709ac121824508ba32ac30890ab18321fe486e50e58f8e438e3f6880121c3101c86ecb51089d434e3089006a187179c7d0c6591fd91a3e34788268aa715342a985da81b7036c7d050bda17a05dc30890c30cb2141c86987c70be2401c75a90dd084a120c70d90df803e1d0286ec44316de353a869c26b048a090c14985f106b6140c27e86590c22434c212847b21b2329c65485db0a9a1bc42c190db81e612fa86cc659200d434e32c8611084218fc2f985e2a18718442f88bbd1e8542f613581770852109c24c84c5087e110c24190bd0f8e17c470d90151a9d42f6122824306b6184423f8483217a19642f88ca71952176c2a684bb0b061bc285ecf43052a38ba41bc659098112ae117821082ef05dc85e883709562d2442b84c7218543363f28406a1871bbc7354acd9ffa12ca498d057080d1bbe30890c4895741fc0bb8acd1d56184425590bd106e218476f8691218a3cac4988dad04e21bbc50e8475084a110c6a490bb80361cea566d07f02ee12ac85e883710c23b7c3088691218a3cac4988dad04e2287440684b30a6a1bbc23a8425159a110c7078b411a911bbe3088a1d101a12bc22790090ff2200c1ad88330e8e18941218661052630c43774321845e0c841094c898422085411883132032352241bc4ab02ee41fc22e84631b5a42f425486910c22431479589311dbe15145e88837087e203432d90bb0f86178c22985f308ea18ec6448428926312a473384cb095e204c7d989311d56432c6a4800b2185432e00d873e9263282400587451a92006470782b3126142fe1498b38a17b42f483f817709ea10a423a844f10061fe43f28427088610ac2148483080e383c8188d48a17b12ac0bb907f08ba13d421384f9217a3aaa566c06301d22b340df817d0f8e061c3ae80789823114c7fd84b0971b18441db4841854208ac1084177895641fc85f826b02ee2c44228853704d62c4422784750e7a0c4c3668611143a1ea40f181e7042e084414982430f7e20cc31186250c8a0b24244839310b2103c3318840875b11fc287417788ba118c255907f217e09ac3088c11171a431439e90d102ee12bc2598535219a0014001800b21a6196c18d8bb900363a7432d888507020c440c183ad0de105de25781771b2e368c32d80ef00122ee4031801f1af105de30890c502ee432a86bc74116de435600c8df0a1a7358c2658d20a1a30ca439e50cf82fa07640cd85daa19b37242658d86a197) (q (ReplayFast.packedGroup 6 0x18644c0891d006a00cc59985fb15392ab639785dd0e6a18ec31e80b70bae173423487311306247c01a8033166617ec54f4a7397420fbc1fc828911c6256401a803322cd05be2eb85cd034a2fd4208846900be1db40048a7302de3304666907d1fa6150c3bf441187ea0fbc1fc83e7183a1cd439885ef0bd6004c5b98c8d051233141888a7308220c0466084cb15e22bd430c8aac97eb1db42eb85cd0b8a0fbc1f38ac118c633342b083850a921dfc5e0c5e708d11dfe398808716861b443bf476d834a1cd439885cd0b8a0fe41f783e708aa11740218cbd0bde17ac0098289198a05bc66686f716e615841c28c630a922d9430d876c96e70fbc1fc85ef0512004c2f585dd0e6a1cbc31e863b0ba6173482980b7087629cc276841882df177c2ee87310e5e1bac3768ac100be05bc04d41a58bba1cbc39a863b08ea177c31e8293034a45d439886ed07022b0639787310bba177c376835b0dd614d439a863d052618ec23a85cd0b8a0fe41fa83ef07ce3f142ae886f18c6329482e81c917ea3efc62041a58bd22dcc2e685c5158215841f781a50bae11bc2ee87350e5e18f41fc83f507ce0a4433e8bc1193e32145ef919b04ea0ab44e081c918af05545174bc187de0fe414880870e6215243678c57158609d45e0467d8e6a1cc433e4ac195822dce2f3812295830fbc1fc85e90522175c2e6846f0e5e177439a863b08ea1ccc39883f507ce2dcc8cf8c9f17be09d42278ac31582462c3fc519f8dee175c2e6846f07de0fe414885dd0e622b0c5e28bd980ce0df412f4b738bd21cbc2ee87350c7611d42f385e51932334c5ec8275089e1fe43d387e503c6101c2158b72a33b20cc3fc519b8bba1cd4397863d052618ec23a8ccd17be46661388b4e82470fe41fa83ef07ce118c0915197865204b24c2c00b1309465640087aca32709ac66251918a8a12c28c7d02f1049463621584089f373e6c228518b8cc646263d381e6993b09ac64e404b9056188a021c04b0c2e010a8c3c5e519d51e1e0d5801f02c21e1c08e4fbf803e3efa521ca551486043c4a451858c36186458c51838512024a59ac6ff0fc12cce39a87311666186459a5181852618f28bfc27f002207e28bec4550e9245da8bdc3f907ea0fbc1f38c9f04d633325e6c6530a1d2f165e68c8d04e22f125e6c26b04ea2f328b9c00d22e545e66778ff7199145de22e8cdaa2a713d4259424da2a61cd43978243049a114a8bac7310e5e1bac376853506b63f0a8b9c22503f145c600e8742a2df0c040f2516d9026431a8b5c40722d31f943df5167961a32327dec5cd0b8a12d42ad4c4198820ca47de4b4f969e113a0b6c0050b9a0fbc0b651658ba6171407980eb0a1d41f61f783e720f9458e3f28408a10b421420346dd8dba091a3e2c85f0f8945865f684aca2bf117c5a4515d800a07c417b515b808a039a8acc48922af21dc3ef51558a8612ca8a9c78304893386033838304c130966128ce10992309a612c4c709aa30928a8cb492019453e1be8260a29b1434359514b8a862b328a4c2690f4e078a8a3c2250421451604386cf08a10f760ea8827104a1d343e880d507ba051a070c00301c6038416d8058a28715e42b05141802a106a89fc22f042529c65388153140d44f61e781c897f32fdc5fc85daa277007489cc0231a6144de32c855901e212fa89ac0c3017a0b4407351338f8e204425951318f86113a897c4f9203144b63af8802a25721dc822512989f212ba893cf7f2175449622e840b08a2130c29a84bea2471d0c1225121844e084a88fc75b0e75447607280968447088c18d8212a2372bec1225119803e05da88bc73f0f16057288ac3a3059a0ff2889c0c7192d444600c8176a21f1bcc376857d21112f565ea8bd307f931c66388c6d07f9443622e8b48a217193434086f0a2131d0c1215107898e19ba882c46308ba36ca881c45d214b131c84dd0a50fd21f0c2278475213610a2880c4c71ce9404632d830b202143fe00090fd8fca027287dd02f0d813f7e7ef854aa1f3126c21250f7803a1d12815d02b0e3143d63e18450a1e70c3c17a50f1a0ae3112874c535096143860088f80a1bb135404e50d7a0be01ea852c4030856109c84dc4f510ad417e2f48ff0992f09c403b4c898bd208ec2218608986b12bc5f6c42b173713d42134b7b844e08425a7d0a51005272621c8b4e90b3112484d48538a0e41a4213849910a5215622888238ff21f94205409d88ba102a03dcb7b10aa196430888590d22431460c90d701e6027426188231736117420590e50fd21f0c4e4844f106e11d427e807b084a4384149824706b61bc42c190e907da1c325cdcc190c2219648038c8f1922399c42984f509fa141c25a90e91d56160c00d86f10e8232241ad87c70526091a429c427106e10fc2a948238986184432c90071a92117420587e90f862724227883708ea141c2128d2b0856438449882b3003e341a34fc01b02ef1cec49887c321b902763488b7b10aa184486290d71832210432c900710b212fc25e85350a9a13d427e850708d22e6c878845d08a243943fd87f910a61f944198407081610ac212848301ca05dc13182710d3e07645e18099813a000c04c469f890611d432c84bd0a0e13f425f854d0ab21844877905f0e6a2fb461a8c570c7a0a4c338417796f6215432c861110b205dc12282430c4a) (ReplayFast.packedGroup 6 0x41ea539c961020617141f381cb18be071c0318009108a0fd41f78a730986198489b8c2519a600541888a9c94e729cc1fa83ef06222212422c5d70b9a21142374a73802200547d4812313fd2586126808712c212344cac69319dd25861268ceb0cc6198408185c507ce071c0e5806318be00242e6855b12c21f1c4ca8183011a17341f781a30022022c5394995849a0d6c1be8ccd048a09c48bd801117bd25861268775020230b23ccc1030ba60fd40a58577020617141f381c702a2093405787350e66175c2e683f907de265423787990cc21c0443f869d032a065c07b80fb08c626044b08619215225623ccc1030b8a0f9c0e381cb132a175c2e6846f015e174c5528aad0f320054181812309e62ba456c897c8f33175c2e6846f00c60934057800920ce05cc3b587990ba6173467584ed0cc62ba2556caa5015e1cd43998aab020617141f381c70396018c62f8008955707bc30341738e621cbc0b9817120f52a9608185c507ce071c0e58063132a175c2e6846f0aee0544043824d07f20fbc1488a730e0221d443f87d30d3a06540cb8463153a0bec0778009154a0e044378bc5156a0ed41b44aa588c60934650827503ce25643d681390fda2ecc205800f19b52a760578799049a22146754a738e6a0fd41f7865f0cc60c445398aaf0c3a2baa539c6170c322aaa4cac577020617141f381c702a2093403481970d3a21fc380865f0cc2198c08185c507ce071c0e580630e6a174c2e683f507de265462f800900260044279831115d2185c578499598be175c2e688459f8e11a2043c5d70b9a021c3fdc33f08d11f6609d87e08edb1cc43978559070241ea33ec0af1fe1021e021808689d31cd439884e9157e2b2430b8ac689d3098c39a87311efa19f2126c0af0e6a1ccc302860708860fe41fa84e9047a3dec3b6845d049a13a42eb85cd067e11a436687310b8a0fe41f782890fb22b0c422826b193a12342ad87fb192921163b687d908ba09342eb85cd067e11a436687310b8a3324246855b0ff633023b6c24d0e661cd4057860707f2181422183f509d208f419f884519ad09363998735015e181c1fc860508860fd4274823d042e0cfc3b68c911ef632f413581e30f522c447bf824c8edb1ccc2eb85cd067e11a4398845d010e1db43998735015e181c1fc860508860fd4274823d1ef61f6627487330e6a02bc30383f90c0a110c1fa823d08ba1bdc3ec85d70b9a0cfc23480870d9e10ac36687310b8a0fbc144867d0ab6193c34284c31f7a101448ec4290fd211d489847d9815e1cd439986050856181c10b8c99161a3dec8c944e9a11e3e7c27487d9123a1bdc2f88cb0923b175c2e6833f08d2117404387330e621db23ecc33f0be232a2274cf9f211e175c2e6833f08d202bc39a87330c0a110c30386cd0e62174c2e287d919ae334c24686f70ab613a4668854316862d945b48b570c3619945648aa515f11f6619f80af0e6a1ccc3028607042e10ac2eb85cd08d2423c7cf86cd0e62171422e891d0fb232d4658848d0dee156c3fd8cae923b175c2e6833f08d202bc39a87330c0a110c36687310b8a2ebc5d5848d0dee156c5d487fb8a862d0a3ecc45d18ea00743f387e90eae1f0c020803f228a1cd43998731168e2d2c1a28521092a0b2c35f840f1086218a3ccc33f06051e0e229847522a610a23bfc86d1efe091430e86da8edb1a4c5a5441186ca091a1fdc7ed08110d86057904686bb09ac39e42c580c626520e9c7330e5e4532046c5d70b9a023423741a59652054c50d416f8ca23fd20b6c06701de061205bc507098102be2ee87350e5e18f40d280b71ef60ab4057816f03a605b465c8c09002600848bb817719b505be0b780af034a02dc03085dd0e6a1cbc31d84750bbe1cc41fc83f507de0f9c376825f193e098c8c385e722ee336c22787f90f4e1f9441981e71f2a102a0b6c5d70b9a2f040b641d3847e0e0c560416f834a02dc03085dd0bae17340b740af834a02dc03085dd0bae1734057816fa01e004413f816d04bd02be2ee87350e5e18f405b82ad015e0fec0d2800502de177c16281d305ed0b162e683ef04920df4828809883030c4417a40af82de02dc7bd85df0e661cbc1fa83e702da02bc3568181066a0bcc0e9c5e517e1060605b81a500c23e32057c1a5016e018400491650bbe02dc0d28061001203bc39785dd0e6a13d4366818102de05b42f3863d055a17341f7848d158a1f643bf9051012a031405785d70ba617342e2845d17f102be2ee87350e5e18f4149863b08ea114c3fd87ff0ec23ecc05784b3003e31220b6c1a5016e01842ee87350e5e18f4124809b02da00220b7c5d70b9a2f0205bc5d70b9a2f040b785dd0e5e1cd431d84750bbe18f41499175034a1ccc39885e90eda2d3c227808722f6200c3cc8747168e2d2c12382c506ba0d842088181001642b405b8983123e074c1a28fae8edb17a40b785dd0e5e1cd431d84750bbe18f4149917507f20fd41f783e70eda327c8bd9177048617ac3df8ceb0f4e418c616476d8bca17a42f3872f0bba1cd431d84750c7a0a4c0b783ef07f20a2439883f508ba010c6488cd30f3209ac610831106022ac2208c35b0f061dfa0c0c5cd0b8a3f4c0c0856082df17a40d28bf5082232f42eb85cd08d21db42ee87350e5e18f431d83f907de0a240b7800b215a02dc5d08a73155a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ce12e83c114e30d245164a6f879604ac2d681ca946311d406280be945b0b541ce83fc9413089c3054a0589621ddc4094a0198662e444cac1dd03b626524eecbc7138e2eea4eccc5b0312305a4cac00d1329271e0eb81db232d26fe0eb81d906fa05ea4cac22500a5264e0ee81d7131d26364c6840a931f0a9405d498d9f6e12c24c0c65d0979259e2e185cb1f1e41d42ae4961854e08520e2c5ad0389256e38e86ac928b196c17b48e188ba113a3fbc2d70fed21e618782f290eb196c17a43a980ba03640058985012a0ea4828486f8d4e427225ac523096a143a284c0ed0a12195425e47fb8b561fea429c0c1017e16b409583cb00c6071a3fdc3cd0d561c8a3f9c7f300da01c447047f3937e01bc45947e385be039a299c53302951e762fd85e28edb18ac2f1476b8e161cd63088733a18a1c32398c50d08511cbe43c81428e4b17a40fb46738ce60e9c2f186110e151c4e030825d0786097a374c57b0b0212fa34bc09b012a0b5c07240b1803e1d843bc80b117ce047233ec22f0646084a021c0432229186e02190aa8bb7010c42945d78086433a2e9c04321dd154e02185528b9b010c82045c580861f8a1cfc043073d123602185da87fb010c1fe4461874a03bc8284459a0ae10221fac7af03c50fbe0d28a82867f2bd44b380f713b90c160aa89f4849b2b5456b86cf15a5074e5b684b0815f2a84204408d844a084a021c5d70b9a1fec33e824d0eda19f4126833f19b61184046824d0cfa32e40218c53015e1cd4399872f0c0e18142218217176631d400e87e70f6617c467781d3158a0c4c2f0918104190236230867d049a0cfc66d83f50086314c05787350e6617341f786050886423c22c8263011a2824828830488b319f412680af0e6a1ccc303908f042e2c3465043f58cfa09341fa833f19b50fd633e824d07ea02bc39a8733185a123423a844f0ff21f9422c8406891b010c126867d18a610a483484f5169233a2230c0af0e6a1ccc22cc42b0c090fd633e824d22ee004c3b5436188de0c0e0098468810f09c41214043810e0c0c399873102060fd40218b61015e0d82181c3f500860c0c0438103015e1cd4399861716ba0d861b08fec87f3167c1df904e87eb0c0c0438103049a02bc2e983f522fa400c5d983f9027230b21fcc7350e661cc41fc40438606021c081824d015e1cd439987310ba60fd4021917d20062ecc616813907f3263430b89928087010c27c83f921ae21bc660404389ea093402184f708b212341fc8cee88b333a42e28ce48087093427a861b0606010c2cb846108b21c94416888b0e25186e5c08b7f0b8b1ccc397903287f302bc7d043618ba6171432c8bcc860719f419f83030856093466d84431766006c4984303815e1fca043c33f010d02361268bdf04ea3282043c3f9010e0234181848d0cae1cbc39986ad09ea0d841268ceb19b645dc67484e9898e215a1fcc087049a19f44ca43978b3e0efc3f043038bae1734234824d015e0fe41f78f9f0ca20c0c2f1879d091a21d4437861b051241444ad8961072e1ba417084e902ce251434b8c9d22f1251639a87311289258622e8b1b00f632f24adcc6300f631f23cec0af0e661cc42e985cd0f3925165828619160521d61268994908b19647fb47c98ca63fda3ccc8830e311db619f91768d7b280c536815316290f9e078855902f90e5e39a873107260e5c8c28b16872f1cd43988a710c3229bc0a98a0487272ad44e08153145d059e62b89c082cb266451881571459058e51788e3024702940518b4e811b040c398872f0b8a0f9c0e581c700c60e4c091816302ca059c83d8009049a1cc42e683ef011a1f241cb91771306068c616813900162eca1cbc5cd07de004c0d14123867e048a0b9c0d900a9048e1cb8393020617141f381c70396018c12687310bae174c2e683f508d2048c00480f102e6052c61684eb22ee260c07b8b3c8247175c2e684690726040c12687310ba60fd4091917719b6052c616898301ee04e42058bb30fd2002c006882b17be328413a86248d2b18541c1825e8247174c1fa81030296175c2e68469072617141f381c7015e1cd439987310246260c34a86bd15562bb235ec0af0e62174c2e682fb01ea0c0c61384f30cca2cf234ac8850c3702bc39987310ba617341fa83ef0eda0c42091c5d307ea040c0a587350e620fe41f7845d02463084008800b174a04e44c7861b12b621bc14443978726040c2e283e7038e072c031824d0e62175c2e985cd07ea0cfc2348a0722ee117409181730012052c610800b128a04e45d24393820617141f381c70396018c04387350d7a0e4c1cb839918be25840048981108a1a547e789c10c2e271a34ac24d07f20fbc3cc869522ee060c4e089d903e20df41444799815e1ccc39885d30b9a1db6326876d0d091af608185c507ce071c0e58087015e1ccc39885d30b9a1e6462f884512c2260435e864d0d0a0cfc3b6c76d09d51af632f8695067e054412685d30b9a45dc66d8a030b2215ac38088751042152c2548c2d09d613244ff4695849a02bc39987310b9a17142ad848d0d7a193c67791770d0a1a547de8a009303040c2e283e70396071c0318009108a093439a87310e5e17341f787c902ca059c0d1907b1f8e002c0458c2d22ee2ecc09c89810c3225624b0c1030b8a0f9c0e387310e5e2584539816502ce) (ReplayFast.packedGroup 6 0x42c00f810d14c228ec52280cf14c613cc34082e10eca014432f8a67149a21dc53285770da61c02513c3f307da195c17a83110bca1b0c30549dd800600141fd80110016273c01984b503ae07644d08a2713ba271c1968b9d152317c45d64a27972204144f0c1dd03b21d1400089310fde1e9c22a8409013203e413181e693bb07640eb89a103b604b44f081071721273e25a83f303ae07641fb81db17b630b44d089b9047a273c107812d13c2041c5c880270001275e32882f4939f07640eb89a103ba02ec4e780a3171204e44e38be4896b0fcc0ee81d703b20fdc0ed8b99027200cc619812d096a26844dc823d041e02ec4eb89ce896b076c0eb8b99027230cc096803307e607741fb80f5096a2a4451d823d041e02ec56789d781462faa25ac1db03ae04b41f981d907ee271c170823d02f62a5c513815318a90fee3b683f303ba075c0ec83ed07ee0f945e784b507f6232c4d08c27144e2edc07a8bdb147607bc80b48fb841e02ea1fdc005096a0fec0828bbb03b2077447d88b3138e275a47dc1d707f6000c0ee80a1176a1ec624180bc87f712d43b68bcf07e607740ec83ed07ee0f945db87b115ea22cc1fd8c27170a00345ef80008f632edc25a81dd03b21ec445988ff153603d447d82e111e91ec65db84b50eda2f3c1f983ed07ee0f945498c2713ba2f1c4eb8c0907f60c4c5c2820d001a1ec45efcc2d202d277625a8c27176e1db45e783f303ba0fb41fb83e503b62f7c5c2899500b6405c5ed89dd041e30225efc1ff176e2f7c25a4c2d8fca1e9c20480f903c9309e0ee81db042e00cc02d8b84896b07640ed84b5127d308623a80bc95eb001400181d703b20d6c0a9817b177d12d64eb8a9b03b625a461680050b8e271c1958427096a07740ed89d7153625a444d81d712962a4c4ae820f00b61db45e78973176e135407d8c41002d2a6e4eb800503ae076c189812d1776042c81f8a9a8217075c0ed81110216252a54dc00503b6075c189812d17762a6c4eb876d179e308411281ef170a2edc09c804112be1d5c07d8af4984300140ed81d7062604b45dd876d179e0fcc1f683f707ca405c5db8bdb129630b408a897500a225cc07d8f8a97b703dc07a80ae9537075c0ed8a27020e25524ebc9d7176d2a4e00181dd03ae30824ebc1dd03b6275c02d8b85178e1db45e785d507e6173c1f2801717b62a4c54d85e918920cd430586c3184d312654d8c2d13ae07740ed805b0eda005c5e7800503ae04bc028897309aa03ec620cbd7061e257a028c5d50b9e0142616c1db03ae252c002800303b205f44bb8155177d2a6e4eb81dd03b6016c5c2876d002e00142ea81d70b9e03dc07a8139177604bc616803302d305a454d4c2d8baa07742e7890b11ea0c3c2794a9383ba076c5498969006623ea5edc76d179e00142ea81d70b9e076c189812d17760c5409c8bdb0cae0bd41878c2789e62f5c26a897293af2f1c00283f303ae0fb40ed8bb713ae0c4c0968bbb062a2f6c32b82f503de0c442f2877d0d8630963578ae78c4e18124ebc217000607740eb81db13ae226c4a58ae718430a4c05180bb17692b9e3b68bcf07e60fb41fb83e515ce2e1400690171842083401185f11776109c2868bda98431ed43d887ed0f4e102407d81e495cf0074020906b0419275e10b876d179e00142ea83f303ae0fb42e783f707ca076c07b80f5015e405c00681ef170a2b9c09c84eb0e9e2eea1fdc0250eda2f3c1f981dd03b20fdc0ed88b3127e009c01989b913ba0a4c6048313041e08f45e381ef041a2edc4eb87b501f20fea604c1db03b224fc0eb89a1000a04b44f08107177527760ec81d7134207744598003017630844e7476d801e004c5c283e507ee0fcc1f68015202e277410b82190eda2f1a4eec00f00262e145db8c0902722772610c0a31769277600281db03ae004c5dd812d13ba0cb460ec5f117b530260078013170a005400283f307ee076c4aa823d138e2eec5fac01b20d92fc63ab87388edb17542f386090c160844109832b213a19443b64bdf800a04e44ee4bcd8cb60dbc3764bc5869e0d1c1094bc18a8e12ca5d9c36d07f92ebe03181bf12d603a45d5c17b0afe068a147c44308490a2e14583eb051d2ea61658495081d2e961a28521028a42dc06a4ba18a8e12c25c0c5e1042a084c17a82f907860b3c1a7830d07f90a162958523084d0a0e141828507f92dfe2578fb708110abe02e82af01760f2c10a4b73885218fc32086110ff50cbe197821496cb1ddc3f74b61844a00342f48b7b03f645cc5aec21307920d1c0214b578bde07ea5a5c34b04252d1e21284290b63149428743d387a616c40e44af983de0842389c27f04ba097c3898af89687131c4c64b3d8b4a1b943914b33a0f61bcc326870c8b5f16bc58dc3cd0e452c5e2d6913c95f3004413f917f15da2be40fe4b118a863042582d1570e012c0e149825c95f30e6c16783fc95eb1f9c2044af18b0a068a11bc00d046e07ea576c27f002245fc1a781fc95d71e3c4014ad9801a08942384ad78566085256ac581091911c60fc83a303f511b623885cb08d907d600681f4959312740724ac7814600ea562c13900812b0603282a50c262a7654e851c956309841ce825c955f0a6c16e8210955b184c12f4aab84620842552c6130c852a8637287fa86e70dcc12f4a73842229cc1304a9d8422)) (q (ReplayFast.packedGroup 6 0xfba531c1d703b21b3c182c30514b929860ee81d907da0fdc144829100c2004c04a4a4588c62efa51dc5e9062117e638e86110656195c35782130bf2178a513c34706692786142848c93bb03ec20549cf87ee0fb40ec81dd230526fe2128429085613d45bf497792ee39ac2648f2a92f317942f3897512f2394c76f89b988ba41cc622497992f225ee73590f11e5525e62a28c1112ef131c2658e6692eb25d400d801f1a0e25cc6fd49759bd63a5c00c8d2b12e7110c5e8496d81de0db417b496986d60bdc003825e83ab09a40f141d183a20754039495f8c2618fa4aec6ef0e4504ae09589558b5a071a288c5110b2a16f216bc2d701cd139e27284e70919252e1358244927f184c1568260922b109c24c842892273ee40f349119782151c812490f8e120e841858a1c86070264049857b0605243613884631f35242e3f58fb3113523fe18786510d1923ee07782f7068e0be247ac3c103fa29c459f48cb89b6407a44dc4c90961205e28284288f331dcc3d547978a861db62588fe10db51d9618f830905e51d3e30a82ad19c11cbe21c85e70c111b96077906e8d07089c30445b983ba07641f685d90b9e0fdc2348099096a0a2226bc005012912e613a81e2896b07740ec801101290fee264898c87b707740eb80bc87ab085c02942418856015210dc0ef137d06de37b84d5060219ba0c9c2ad017505a60eb81db01da1d3a09ec6c30d0d044e0ca81b9169a1e42088c5d50b8e17642e78bf909922ff2085c3f307da0fdc1f28bd509922f3a028c1d703b6017c0978c2e805317540ee81d703b2173c0ed80050eda0fec00880291166226c465810b01ee03d448588f509e619ec34086830cbe244448983450a420e642bb811100a2243c0aa819721f61e52088c1dd03ae232c0ed889b03b222cc097890d021230cc6218bdb042e182a085c1dd03ae00a446581db1136076445983fb001600443b6800500060fcc1f683f707ca2e2c5bb8c1f182a042c09e80510226242c60585730a3604b40b481b7022206e4607859f02f6064c48a411183ba075c46581db1136076445981cd07ca054c47f8193122a167c0de8019022226e41a0821b0722050c0f0c7d105cd06de3cf87a11fce1f440cc83db0285064e3558b3c82d30f541eb872f033104f60ee81d711960764459817d121e0554607411387e60fec1f683e507ee004460a800b1716000c014876d183e044c10c900d042e0844149821b03ba075c46581db1136041409e800502162ddc0ec88b3039a014448585730e7626e47bf839103c2066434e83df036e0ecc5f08241131e306a089c1dd03ae232c0ed889b020a044a085c1dd03ae232c0ed889b025e24340848c0a80530fec00580291716042c019802707da0fcc00883f707ca30543b68111183d044e1f683f307ee0f9460a811183ba076400089310f4e11543b281e282170fec3b6802900162e2c00281d703b2076c49f894b021605544bb81130ae60442089cc1f03ae076c4b9840900a21fbc09787450036302a088c029021605440ed81d71296076449f815502a625b40ed897703ae252c0ec893f0b8e173c2b086cd0dca1b8c4bd89790b3e0efc3fa87990f21042e0ed81d9127e00a43b680050006075c607817d022215cc085411183b6075c4a58c1f12e6102402887e5025e25d460581130001042e0eb81d9000a000c1fd8029181e05f4085855900220fcc1f685cf03b6044432f83110e12257c3338978822300a40ed81d9127e064c3cb874d0f2a205c3c88b4d021612a460781d71296001400184d70b6616e408881bb07b2034a088c1d703b205f429a81db12960284052880a8217000c00281d903ae00a4607817b02fa076c49f876d183e17542e385cf184613ac4b98573098e064c34e887f0ab61b343718979019f0e64380402987f61db406781db03ae252c0ec893f00160044002800303ba042c088817b12da054c5cb8c5502d200a400e801b0142255462d8c2f17d223ec096411180060014008800b0216076c0eb894b03b224fc088817d12ee05545cb8c5502d2001400e801b18b6271c61741699372000407d91628223042c0ed81d71296076449f85d50b9e12d408882fb01f625cc2758051097225d40b4895508b2044c0148b9082d3076c0eb894b07e607741fb8217047a0bd410780bb12ba028c5c48bf517c904461ad83f307da0fdc0ed895f06221944170811118662e440b48217205207942f282930f52178c7bf8257048e30fa0b4c1db12aa08641098c388223076c4b481d71296044400087550f4e05a410b89b90426321c18a8a27193526e600087a703ba076449881e708aa1d96131809882d301040f28b9882172e8c647810b02d212d4621801b00021d5402082170432329c10983131736406225ac1db03b224fc0eb812f025a01444b980fb05c2257a0b4c1db03ae252c0ec893f02f625b40a98c668217076c0eb894b03b224fc0be897702aa319a067c3fb001600443b6800503ae076c0678ba3027200cc621812f138e2e8c09c8c430baa0fcc0ec85cf07ee08f44dc80f702d1033e001800507f6004400584b5139e042c4f0800500660fec0058b91019e00844e38b9c819f00cc1638341019e1d9c3db82070439042e1fd8003000a004400584b513ba03d407b84090fde1ebc0f38395139e0b1c019876d0baa075c2e789e1020a) (q (ReplayFast.packedGroup 6 0xb1c01983df03c2012429d43d783ba075c46881cd0c5a18bc53a80c1146a122c3a583b116ea1cda0d3c3ef068207740eb815311a20b1c019838b039a1c9c1da81e113ca0f7c0c4888d0092035c2da87188333075c068815303ba23441f780cd039a07641f685cf09f606641eb8337068a0cf45238a81147e17fc53f849509b2092c0d386910d4e29f42cb8717111620b438d85118cee1c320d3c1d702a60774468838b0baa069c84e871b1506197c380851110f913662ea85c707ca1a944ae909c833303440a984fb03ae0fbc0ec819907b20ec41d783b5146a291c125820f0c5e29fc34e86350d7a1c6c26c86a114c91af62e383e50e461aa632d86f08d431aa43ce469d87da173c385868187ba1c322cdc6150de113660ee81d711a218e453a84d90f0214464218ba889b307740eb88d1092600d41f981cd07ca19e40a286890206144419a86ab14f90666068815309f607740eb88d1019a07340ec83ed0b9e066415e82cb146a29fc31586010c6218bc5328a7504962ccc249859b0e161c6438d8ade833303440a984fb03ba075c468838b07de073417383df0fa2012433c8a650332180c54043678e022a0a0ccc0d102a6075c0cc8a3f07de077446881cd09f60e2c17387d107be012433c8a650c0229fc34e89f70fa6279440c888107da173c1b3870d0cbe1a0453d8573024906660e680d102a613ec1c582e70fa20fbc07a8199028d049607b8147024a1364013893086cf03441c58153019a075c0ec83ed07ee1c6c54187010cc6186451f816503d20a2411f83668cf300d42498541828e14ee0c480d689f7075c396872b14fe17fc540419983ae03440a983ed0b9e0664394876b1505066606881d702a60fbc0ee88d1006a299407a838b039a07642ec85cf07be1a7409286bd033229ec2068468833317642e78573033201a423741e180660b1c0f0814681a307640688a1b0893173c1f6876a87bb171c1f286df0efa2572068c1d703b226ac1d981dd117a0fbc37a838d01a228641a2852107ba41ec22482bd059627543178a1688931bd483d83450e5207640ee88bd03ae26ac0e689e5100e21244a68fe5142e18b4505859d014a11e21eec1d903ae03342e383e507ba1c8c12581d703b226ac2cf872903ba22f40e68449142e0b2c24a89e50fc2219c37e86c08893075c0ec89ab0b3e1ca40ee88bd039a1c64443888b111a40bc4f286c1057a1bf44ea882d0c62122c50543dd8e5207640ee88bd019a075c0e686910d7e216c433888313ca0af416589d5142e18bc38a824a849b03cc17c86ab02b5034637a83ef01a241ec06681d903ba22f40eb824d142e185c30c86bd138a0f745d88035006627ec30189ba87bb07742ec85cf03b60d7c30184491fa2014a1afc1dd07da0fdc0ed805b00aa08ec568424d83b2077445e81db0bfe17f44dd810f80b600cc5d840d18dea17542e383f307ca034439186cb0c22193437840d183ae07644d583ef019a076c35286a313c604cc083871d18a103362e381d703b20fb42e783e503b61b3438580d10e46093435086a50d4604cc066835f06ca0fbc0878153034a28544f1811507b9043e0eb81db0266173c1f686cd0e162a0c5238a7d021e0f7661f86f705e6184c62586790bc50d7e0eb81db0266173c1f686cd0e16295c5948b2315fe045437b86c31895033636685c707ca1c8c34885cf07da1c2c0eb81cd03b614ec2a3854106be0d8c1828729019a05541ee8a4314aa1454412881d09f5033639481d703ba07340ec899f1162277c4f68107066e0ee428a84fb103e206c37d878513ee1f74066814486bf075c0ec8862849b03442e783ed0d9a1c2c0eb81d9049a0d7c431c15902ae1b4c4d8435f8d9a171c1f287230d2207740ec859906be0f740aa88b1092a122c4f8862d13d10d7e1af83628df307740eb88c9059629622ccc1d703b2296c0aa89f2860b075c0ec830487bb07740eb88c9092a122c52c862d14a10d8e0eb81d903b624f40aa894886bf150429d81cd07b90c6602381890285093636685c707ca034439186910b9e0fb438581d703b209341af83630df20c6450c815315010c661f7869103ba07340ec872b068a148435f885b10c6219c858884313ca298c1ee8a6702a616742cc81af117a282c50a8319057a18e435589ca94cf07740eb88d117520af453f862f1469298e0ee81d7129a054c4688ba9091629fc3168a74929b07740ec88bd1752122c50b862d14151be62e783ed0d9a1c2c0eb81d90e361be450d48278c261df238dc1530aee2a0a1f7c1d703b2076c4a6815312850f7639583450a42463c35f424d83ba075c0e681d903b6295c4818b2913de25c459387290aee0d1429086bf10c621944218ba9164a18b458e859d091620b2068c5cf07da1b3438581dd03ae07340ec81db04961c9c1f78a6314ae240c59489ef12e2167c2bb871b05960b1c15e8b25153209342ff86010c622c9c5898b1d0a4200d424980a5104e0f743a6818901a11c6e0ec89ef0b9e0fb4366870b165215dc1cc81d714ae167c1df81db12e207744818727039a299c4f2888d0e3629c45928693164e17f458984930a3e1f82538c1cd13ca21240ee8ba91205299e0eb8a570b3e076c4b881dd12061c9c0e68341068a2a6459385ff164a1254301840f1626211c28f882c8e6f03543a6873687df075c0ec86d50da2) (ReplayFast.packedGroup 6 0xd8c068899f1192050c0678599068a01242da849509162964528862d0c621dac1258a33060a0ef415e8399205501260238363019e166429083450286075c0ec80d1133e15b40ee88c9019a073403f824b0b2220b42de888b0d121e14024871907b219e40838a4d00661804512407f8286011c1b180cf0b3214840eb81d901a2267c2b681cd01ae16f43c28689105a21941a281dd119201fc528810f0c5e112451986c1060a0af405386610cf2034c52981251499043e0eb80d10286011c1b180cf0b3214840ec899f0ada073406b882d108e296437c840e820f1e14344854081af03440eb80470b1e294403fc62d0093034437c81d714b2011c1b180cf0b3214841a281d9133e15b40ee88c9019a11245d48305108e0e64024807f0cbe198433186170c32294c51c8a4f021e0592067c14303ae034402381d9020e035c067858d0b2229541eb824a8287075c06880cd03b20fb42e787270e522e0c125868114b9035e0eb80d1008e0d8c28d851f14a6293409285fd0df2075c52c810703ba23243018a250066035c0248142824b075c0ee88c903b2267c2ec85cf00d201b418b8a4e820f075c0ee88c9092a124c52c85fd1499033e02381d703b203444cf856d03ba23241b181cd105a1f7c2de887f0f763f9c81686890f0a033c52c85ff0bfa289452682c7068219e2067c04703ae0764068899f0ada07744648363019a0fb42ec85cf0c8a0b2c067865f0e1a0c1430b8619149e05940838a53021e28e419e88fd0cf201a418b8a4c821f075c0ee88c907e60fb4087806901ae00cc18881e91449043e1f685d90b9e0fdc14884730bd207a42068608820f075c0ee88c903b2267c1f683f701ee199c3fa8a3900d20a440ef81e9144a00cc1a0821e819f075c0ee88c903b2267c1f685cf019e297438686750cee294c51c833d072219e409240d183ba076402381551162043c4f884950596075c083824b01a2164c06681478e323f6c444413387da173c3088b32821f075c0ec810704961c9c06881dd008e0554458859306c603340ed84490e320c1483d8887111622342b5902f026616642ff85fd021e26da099c1dd03b222c40e683450a421b0441686ff091627944f482bd0c622732083c0d103ba076402381551162164c06685d507e6075c0e6810713e218bc3168627089227344f480c103160c1415e80a30916301c394871d0dde30143658c010b321ae435d8b34820f0764023815506c603342ea85c707e6075c1f281db028e166426c83d713be04cc0838c510e3a069a0a3c1dd03b20554458849505961cb42c98363039a14840a381d907da173c2b589f50e161b7c0c5c1d907da173c2b5856713ea27ac289870c828f20b40a1c847081d03460ee81d9008e05544588363019a075c1ec83bf036206b41dd83b9049627344ef862f09b227c42cc8495174a009c0198741136e1ed434e820f041a32dc31a871d0d79011e0eb81d901a2295c0238b2502860efc1dd824b0c5e2b4a0a1c1d901a227bc0eb8a57008e2c9422481a5073215dc0ed8971028e2c9c29083450332077448180cd039a050c125859f0e32222c446882d13ca122c15e8b1d0c622b4a0a1c1dd1206075c52b81cd0c5e18b45698b1d057a167424587e080ff2174360404783b603444b88147164e14841a2819903b227bc0ee890303ae295c0e683ed0b9e0fdc165849500fe0694385870d0c9a050c0238391072a062c0c78ae5156e42e433f8033153207a47fb82888287075c52b81d9077e0f7412540478366125416587e107be06340c880492126011c0d5814283670b2c0d9407f859614841a2839900fe06ce0da81b3035e0f7c0249093063101fe1cc8577092a0b2c29083450fc216f40d881ad0d12011c0c4807e828f066406881db12e207644f781dd1206075c52b80cd0baa0fcc0e683ed0b9e13ec0a38341066e0cf454c8aff15ca17fc26c8b25049612542cf82e70e1a1b2c30181a50d222c4c2bb851f07f10b9e0ed897103b227bc0eb8a57039a197c33d8677164206942b9851b1609066606881d714ae03340ec83ed0b9e1c9c3948b830496069436f8732828f034428884fb028e076c4b881d913de077448181d714ae03340e683ed0b9e0fdc1ef904505ce0124849836710ee1edc58983ef153200cc2ba8b2103321c340d285fd043e2c940ef84950c32035c55b806905210fbe068851109f6051c1f7451183ae295c0ec83bf0772092c26c8afe89f7076406889ef03ae295c1f685cf07220e64572851103490fbe0ed897103b227bc0ee8903039a0f7c1b3860316250d9e84980490a3e19e20ccc65f0cea06942bb8700828f077448182c705962a642ff8b2481a303340ee81d7039a07641f780d102a60e2c46881470b6616ec2db851b0a2a147c2908a7b14fa2994540819907ae092c1b384fb13ca0b1c1658a290c0229fa27dc1d70682180c51443678baa0fcc0eb888d11021c5c34886cb0cbe19d41b343d78baa171c1f983e50d46069e4ae86ca8333075c0ec83af076a291c26c824a828f075c068815303ba23441c583ef019a0fcc0e681d907da06645148033058e0d040d3824b07ae29fc396849509f60ebc52384d91502051c85c80d701ea1d9c51f902f0f6e1b041a1865f0121051e1a082c70066075c0ec83ed07ee01a4035818902ca051c148878103be1ee41a144fb8682)))) (q (q (ReplayFast.packedGroup 6 0x20cc3a28623004e125406a40d198c207740ec83ed07ee026414484b500ba048c5f4402d805a035c0eb81d902fe011c04881dd07da173c1318099177e041c0358a0313ce034436686d30e16281a083c1d703b205fc02380d703ba0244480891b01a203e60ee83ed0b9e1b34369870b123d03460eb81d902fe011c06b81dd04c602645df827518aa03441f685cf021d00b606881d703b205fc023809100fe07740838c55152a2efc0168c810b361bd431288390eba2004227807708ea07740eb80a517d2019405e402d8c26075c0ec817f008e024406880d7020e315401685cf07da1b3438580f915862a7c0f685e281f303440eb81d902fe011c37b8fd918e500b602381d703b205fc0ee8a95177e035c068809107da173c0ed815b005a03e44b7897f024a043e64086150b36213438640f9821e00cc0068b96805b085c0ee81d903b622d444e88e300ee03d43ad88f70e7607c401680f882b7011c0eb81d902fe303a092c3ed0b9e076c36686d30e16260a087c21703ba076c01980f8820f035c06881d703b205fc023809100fe2de40ee81cd07da173c0ed81df020e1c34639859b19021bdc3128b19140e247c4c18ac3107220ec1d9838b14c21fb43d78c67080e418c0f1851f06820782083c1df01ae03440eb81d902fe011c04881070b3632040878c6714c22afc56186d31569043e02381d703b205fc06881070b36320406b8091021e04943128b010d9e1b4458a412583ae07640bf804701220344083810f0c4619142cd85c707ca1c8c09287ad0fda101c21581478bca1b0c302412583c6085c0924143854e0842092c5e50d86181a087c83910761fb43d7809d03ce130c17d85e50d19041e06b81d703b205fc023809103ba0fb42e781db0dea1c2c312883910761fb43d7810718ce101c0f181e70856085c02d8b97181e00dc4ee88b4820f18541db40f980a62e5a06bc5cf0bb211a406b85eb01a23fd206bc1d90bb2173c237846900260774030809304c6075c0bf8047152a3154068809107da1c34639859b19021bdc312883b0f5e418c60740d18cae196c0eb81d902fe011c63c85d50b8e0fcc1f685cf07ee0f943858c810e46194463986cb0dee03445b585430cba31c2068c6f701a21b543498b2e81a31bdc3498b68812307740ec8455148a117404c8a9514c2319a03fc07f012203442e783ed0d01034e38e90d718f1033602e83db08ea03345a740d1809201fa048c13300ff075c0ec817f008e320403f86f718e6034430b85c70bb2173c1f280d301ae295c5278a330d9e024452f40d78b8e075c2ec85cf07ca1b4c3688a6d146a2a14048c7230c6a0242069c1d703b205fc0238c8100fe1bdc63980d10c2e171c0ee85d90b9e0f9406b86d30da223445368a85019e1c8c0698a7481af075c0ec817f008e320403f86f718e6034430b85c703ba17642e783e514ae232452786cf019e297c528872301a718cc048c64b0bc617ac234407f83ae07640bf80471902173c1f6870b01a201fc2e383f307ee0f945418a5d0daa0e2c546872301a602441d78a490d56056c2a18c708123075c0ee809111a5034e0ed81d712a20cdc1a28a4909b22a2a067c29303ba075c23a80ce81a3011c0eb81d902fe07741f685cf01a21c2c64080d301ae2a0c52e88d30daa2a34317862d01f2033c51b40d783ae173c1f680d10e16011c0ec817f1902034c2e383e50dee31cc0838a570d9e035c52f41078b8e075c1f286d30da22a1406bc7230c4e1df2069ca5914fe1b4c54340d18266035c03f804703ae07640bf83ed0b9e076c06980f9129e2a1c068870c81f3075c316844914ed035e03f804703ae07640bf80d3026611d40ee81d701ae18bc0608be901f2234c0538a3681f30fb42e78734819f030406740d78b9e0fb40eb8a870e1a076c4a780d181a2290407a8c0e81a71bd402440cd852602ea03fc1d903ae011c0bf807f019a26c2067c0a717d103362e783ed0e16184438681d903ae076c49a80d10a2626744d380f9181d01fe0eb81d91356267c0bf80470dea1b4c64080498c221aa2023c1dd03ae07640668047009205640ab88a700fe26b41658495019e034c12583b5028d034e06781d9008e01240ac81dd03ae055c453807f135a125439681cd07da173c0698ba9108e20b42b585671362269c385870d0dbe144a069c1d903ae076c49a85150a4226a41eb89ae819f0764023804902ae05640eb83ed0b9e033c1c683871362267438680d18cfe19ca067c049008e05640ab81d703b21644125858f134a18e44cd83b103b624d42c689a907ae26bc1a281dd114e01fc4d68091892a0b2c0e68fe480ff011c024815702b2075c0ec807f0b22163c125862d134901fe023804902b2055c067807f03ae076422489b1071a15ac39481dd114e076c49a80cd0baa0fcc0e6882d104a21fc3dd87f10e02197c04889a1006a10cc1ff80d1135e17fc365805b17621c7483d40d18cbe075c0ec85d50b9e198427989a68123197c0eb81d9089226c40ee88a703b624d41f983ed0bfa18044d789970cc600cc163834301222672067c1d703b6076449a851f0a4226842fe89ae80ff01240eb804702b2055c0ec844913620e3439481dd114e076c49a80cd039a16d42458493134a268431686310bfa092c4cd89af076a0af41a2902a8093011c06681dd03ae07340ec83ed0b9e) (ReplayFast.packedGroup 6 0xdfc0d84565821e158e70585098be2385225ac5790919043e0878509096a158c26a8e1f1c5213ee22e84fa8ac7377422e8ddf09f709ac2b980010e821e9c3e38562896b15942b584b508ba02743f487ef1efe1f0c3d7856309f6389a2b2c3d90ac915ce872820b048515962b2856b9c3e38a42b3c09d0fd21fbc7bf87af0ac5159625a845d013a1fa43f787eb1efe1ebc7d9856302b637bc011853b096237fc2a188851c59158e13582430406078a284ce0b1c2614247088505088e14422a0c443084d1426263809d0fd21f0c47084750e6237ac01190fe821f043c26183d90ac6387c71b845d0a1215046fa4563898613546ee854b1bc614246eb454b88ba150601181768a7715147d344bb90061142087c10f08ba02743f487c3097638dc27dc50509f512ee3f58fb30bbe177425885350a86151471f84bb1c09043e29d810e878f008c3a2410f8bba018413d85df021e13c41e385df0bba117404e86f70fd21fac415886d1062189433482630d6e097c1ad86db0db215243878f931c0514ee2ef815b021e1274278809d0a671fac7d984b120ae150c2a280231d49146e2a18e0889e30df4435410f8bba018413d810e89df13c42e484ee8a2b0c043d3882920c61874883451188ba247404e44fb97c6113a26cc45d1ffe177c2ee85350a86151470b8dfb09771c741c186f2896b3864135845d013a10cc3f4871d1056388c0c7c6f70c49043e0c7810e8867177470c826b013a1fa47bf87c3048610cc47043bd90621eaa087c71d0bbe17741bf83bd021e1bb21decfef06fe0aac1de82f2893b131c71184938a86027422e90f50fd111ce2058b0b0fde08643d790551a15112e1358e26889309ac489894a888f13546ed428189aa37720c7c281031d10ce23a82930c851036011905a87f303cc1f7cde309aa38da1efc26b0f5a418a1eec82b0fd10f6626384c91bc90f5e0809063030e098c04d43c79c76301c07981b105ea0dd41b583bd863e0ff213dc27b053a09721dcc80f09610e5e3938396834b17b40d243b587822eca1d9c05f0bad0ebe32e890e873317b447a43918cb6259a1b9ca730429088614d822082e7002c0b943698bda23fa0a6c65d02990d9e22388ca816f03b405b43638ca21d921accac115ad0d0e0328992868303ac4e3433d80ca263a19bc5e914110c663298fea862f194c4ad4305854e2a920b6c37d02d90b9e033914e82b703ac0ad412b879604aa165c065127d0b1e4ca8b608437019c10d42bf8a4e21ba126c4a70fc5092e0338694843f03cc4c041f186b214ca0f0c3c7167906d632e8f8e836717bc8a041b18cba28720d3c53509ea13020d2c651061e21e417a835b000a446a0ccc3550295065624e80e283230eac2c1870a831f18541b9418d8652063c5e2818c831f0ca4075818d05f20e6c188418d81d60bd20c5c5650b7e158a0b2c2a10429056e32b832d05e904ce328868a824b0afc207410f87da173c38641078a1a109a07ccfad0ede000206bc1d703b6001409740d58e3a1bca069c63920f503360ee81d911d601b44e2407f98b601462f88c78808f07740eb8a75124a028c56d402d83ae07640bf81dd07da173c023802d18c2014406a807f04c609ac04c810718a901fe01683ed07ee0334144807f01a6035a03fc07f08aa00b41f683f7019a0a2402381d703b205fc22e8c67156617bc02885c707e607742e783e5089603e436685430e1631c408784e30e4631cc32b86f70bc618cc49340f9808e075c0ec817f01a6320203fc051008e075c0ec817f03ba0494480891b01f222d403f8c80824b00b41f683f7019a0a24028804703ae07640bf81dd0b9e041e069870b1902035c083810f821e1b4c3678906821f241436a8932820f035c02381d703b205fc64085cf07da1c2c2e383e50e46195c028804703ae07640bf85d503ba173c0ed810718e61bdc45f88a5049a303c27680f71255041e1f983ed0bb2173c1fb83e50bda11a42a18c7109c61a141eb84ba81af011c0eb81d902fe32042e783ed0e1601440ee8903125a1b4437b892f18e619442f6830f10f2136434340d3826600b40eb81d902fe011c0698c6080ff01fc1d986cd01aa01a4023856d0716065c3c887d306d1033606a806900a2011c0eb81d902fe01fc2ea85c703ba076c44a88df11d622ac1d98593019a15b41c581970d9a1e445a688210372152c0818109095223a4099871d0a1d0356028804703ae07640bf802d18c207741f685d90b9e0fdc5df828d04e211bc52288e2819b07741f685cf0e16320436988ec80a3011c0eb81d902fe00b403f80cd08aa31842ea81dd03b20fb42e783f708ba291463380990026098c14480951566001c02e8be90146090c3e380d1172e410c1878b6f09da30bc2838050819b075c0ec817f008e00b4630807f03ba17642e780cd04c609ac1388c55177e004404c809300ba2fa4234900f014a07e422787ff1f66089c1f983ed07ee0f9462d85f10872131463c811f09ea141426184af18e103460ee81db0099033602381d703b205fc0168c6100fe07742ec85cf01a211bc09180cd17d1034602381d703b205fc0168c6100fe0fb41fb81db01a20a344e08959157e2ad42b6859307660e2c5bc81cd024606ec3cf87a3169a3f9c3a6819501ae122c06787dd048605043df80d510660b2c31140d7889e2d3c3fc8803057a)) (q (ReplayFast.packedGroup 6 0x115404c80e503920afc48a44339c160b96683801d21fd049e2ef85dd0a82110c14784f5024e11d427f8059042e17d40f2863d0f5a1fec40086f10a6a114a102c40b08e61fbc3498e18839312dc072843d0c19022e1ff808b033e0bec2ef84ef07de162c0e4834f06a20d4c1a386b1040a0b9483a84330be238f43538e4085cb0fbc21381310856168420487ef0fd61ebc7d981e7089612c42cd851483930fbc1ff854105f60c441f083eb074a0e9c1d1839b084e245421f80e5029e026423483030b7e060c0e48533025e38444ba82e48b17022c1f7819f0bbe17741c8831106a60d1c17c86b106b60dfc21985f11c7238f472086f70f2d08165aa8aa31612081434d8e2085cb15d487f408b811613d40cf82fb0bbe0fbc27f858b0b2e0c441a78353068e41d421985f1093a0b9420486af0856183431684248b2f0e941cd82f914de05ea2c5c08b033e177c2c583e307d20d4c1a382f9070a13d430e82e50be2435c70c458b89ea13fc1f7808b033e0bec2ef831107d60e941d1839b05f20afc004800b047a161e26c849d08aa102404c842b0bfd14ce2ef85dd0012306400580e501320c0c22a86f108e610ca27fce11221a376a26cc40b093b1fbc3f587af1f66079c257844a85cb165c33d8e38811f177c2ee837505f20f24130408b85ca13d40cf83ff05f6177c2ee84ef07de0e4418883f3069e0d4c1a382f906fe0df438384330be2165c28684ff0a16062c2ee800900163064246808b04ba16ec212842b081202bc29982191a1d022e045808f0b1510ce70f849d1c390e461b583a304bd026e0498fc901350b967058e110aea17c426c419f800a001c17d83ef01d60b940778391084e10a448a85410856128420483110fde0fc43d780e508660a24049819f20a110ce23a80070bba097c13181e712f238421c8c0ef01d60fbc002800705f616841c883e9074a0e8c250807d013619b435d439187fe03ac07786b907de001c00285a107220b942ef85dd06220f8c1f8834f06a20a2435d85870de210cc2df85c308d219e22c3c005000e42242c385cb033e1a5a219c4f50d7a165c39185f108651af60038005139e13fc60c80e5091a067c04946bb800a110c02c45a19c22376c4ba90f0872303bc17182e5000a001c2d08a23031615741c8857b012a1a5c04d80dd07460a2235cc2e507de001c2ee825f04c2098c1d18311069e0d4c2dd8425085610244df87ef1c6e38446f187af20c51aae1358f868d5307640ee80928d4f1bdc337884f0fda0272250c3a5074612841f583a50746039404946a59bf61a8e2a28ffe89b3136470a4397978a0c420e7c1cf072d1a8637b86da8d3b079c312869590561ea2349c26b21051a26188837f068e06d230ec5df0c390e7e1e48042822b1c74887410f821e0e7c08a4681889609ac2638e288cf7131c71e439f873e0fba0cfc19f0b1219e6144911c87a30f4435744a181361284049427b800e17742eb82a704f60854130867787820ff233ac2310425111e2238e1287df0f641f743c387820f0a339c5df09fa0a1425e43c387860852336c455042e2c2a334c71d0dd50d2e1a5814a8c8712f432184c08c4f0f3c0e54115821e0e7c08a45bb884228321cfc3ff0b6a177c079818d05ea0c6c1cf849f0dd217ec234849708490e7e1ff862f0cd2177c07982f5062606c41e0831b0b760a3c1cf45bb87fe18bc33486270006177c07982f50636052c18981b1078210842dd839e8cd3087c0a686438af213ca313c0f30012002c2ef82f5062606c41e0831b073f0e7c2e785d90c4d18be27e843f084d189e27a850309fa12345f28b8920322f821cfcc19108203941fe839f073a02622dac5df0a0a16d230bc77701fd17fe25b860c893f1ba424f84688baf0a9c55845b787fe11543748b0b08d2085c24fc5d10c92127c864458d81e6175a08ac10f022a16dc71b8de30602027422e87ef16161ebc10b906304220a9c2254115822a37942ef818d1bea177c04e845d0fd62d247d984f9113638f42a2858d1c0914562a28e06822b16dc1ff84ef0bbe063408a861708ba375c2058b0b0bfe1fac10b88091062084c313866c822b177c31783010a2a1fbc3f587771f6603fc257813909ea13e408a85411a25145620584090856109c27a84af0a2a2022317c09d0fd63ecc25884af0a8a13e46ec858d1bcd189e2ef818d065637dc34c84ae8c2f177c18086168c3b1c7435746198a8a114230bc18d1bad17fe3f2851508150456195858d05e62b8480081151479175e19582f48b6f38442ef818d1bd6376c22e8b4909ea13e42db8e148b7708c402c45b78bbe16d621385f706561ac22ccc6f70ed916462fb86b08b1b0cac07782f48aeb384c2638e108acb03cc17a4501887e1404213410f821e15942c685748acb043c2b285910b3217c42ef8bef0b6e16d46f645b788ba02743f487ef0f861d14227801b08ea0a3c68445998b3238822dad06901da141c05b847b08fe12f42bc89e08b33177c22e809d0fd21fbc3e183c71bee41a405b84750a6a11322c8c5910b32166e2f884f51c3e109c21584090fd620c42cd83011bb916ce2a284528b371a6433645998b2213d471e8e210a82344c22e821916160c046f345918b2e17c42c88e1c8b2f38e42c8c4af21fa20222c6c5f1050115de60084d517c10a061408e1e8aeb38f426a8de68ad7) (q (ReplayFast.packedGroup 6 0x438a3cac4d51cf9120609c80fe88831fc43ca42af800a036415781c7041e015c02984410695071e06c80071f2202ec24081c690af1dcc07f485388ba438a23ec48108fa123213dc7671c3a2ff413d484988562d7a421c45d223120b62d680bc904b120c70c48218afa157240ec5451039207e2a28745103b204c4018c0c90371514860889a9033061c08047bb8a161e8e23f8428886715042f284328f03131c3c042e98bd211743dd8c450fd21f0c30c84c905d203bc87f88e10046006c23a828f1a710ba622e87bb188a1fa43e186190fde1ebc7bf87a301de0ba4403812b1bf50ba6077845d0f7631143f487c30c320ba43d1812b1bfd201e1358b0e8f3f13243cf42e98f461eec264810308ba311442b87e90fd613d427c87c31f66186444d85350a860ba23fac1390a610ba607787671c0e0ba470446eb84ea1baa3d1c7bb09921e8a3f1c01b1a0d1bae23281890dd6102a2ffc7410bfd19fe33f86ec8fc3008c85e47df8096102a3eec45d0807151430c87f90ffe1f947d9916108051f6e22e909a8fa711743c847bb88ba03bc3c890a50e291ee60778e528f6f10cc2a047ab86761f6a3d1d04b0ed91e7e24189be8f3313d44c8404f9322120c1598ad716ce214c02784248f2f1e2c0b0417185960ab4241817111e51e4630c8bd10ff210ac866478587920ada3c0c7450edb204c3f7819e8ed71324140412b800e26441598ad7090604ac0614767800e120c1658991055a030c1e289548ecb09d45a0461d81e618723b0c0eb1c950ba62ef85dd05d11d360798e848e9715147cc46ff81e61bfa37cc0f30df10c6626584b085d31c7418c82e90de51cde22e85108e6b117438c473388c63e14396d12d08a11cae74d85631d491ca61e281c68b7703ac2dd46d181e61b4216ac4551309087610e8e4684f709ec16a47278bd21794771471b8bca3c8a38cc5451ffa131c8c8451b8a363eb238bc75d0f591c562f28e5c8e1709c403c46ff81d63ab237ec27104891bee2f285e91e611be60758e4c8dd742bc03c46cf81d61b3a36cc5e51d411b560758ec08da303ac0778e9e8d9f179476846c184ea3e1a35fc5e71ea51af62f285e71ecd1ae62f28f068d63378c2cb8e728d4b03bc0798da48d2f03cc316469388ca09d403c468184d2418a33dc76f1f5919e623290bc85ab177400382d48cdf119449845d78992175a336c4c9098e362a10ec0e91ca90226544821d011221222ebc4c71cfd0b5615385d704ba084416a82908c5b03bc72d40ad8ec202b230ec0eb1d91185e37a869c8c1b09ac59d45ff8f8e41322fdca1f0cdd165e00385968b7703bc74e45b786023e1a2dac5e51e89168672280e91ca5166e09b80fe8b2f0d0c2c5c5dd0b130a9454e89208b0f0154029842b042e2c322b9c301099615ca2bacb6d22dd15ce07f879922dd159e264840882e7036400281728ac70dfc12f43b98a8a0ee2299c4cb077105ce0b981998332015a298c30109aa03fc28dcb650815145608780528a23135485e404b80961fa227fc365224512b616883fc87af0014003830107ad111e1e781c6872f151440784ac84f70a9c255827a83930cac4b0418d9c6e0c046f1410f8292052c298805681a7148c27540978126025c2c490508117043c0458bc501a603cc33983ff0bbe0e5c1f583a50746063426184bd0a0a10cc36581c9042e17ec212847501e6177c26184bf0a6a0bec223849f83ca1eb440084528393127c0e48098831b0634069444b8b46450a0c6c3ff072e0e6c1d183a507d62f14079867305f6177c0da85b5031a190c18984f50866112c60c85b701ca0262225cddb1bd6406468340dd96e210a2069c2fb01ba034c030844b0d02136622e81e7093b438c3d6444b8a220bec06e80d300c213d424e809c88670a3c118821104260afc2dd40d3886603745e282fb0bba183c1f7831107d60e941d383a307360e4426c84270852245421585fb01ca1024108830301321fac069818308aa3ecc843844b0962151428d44d98bbe0e6c17c85dd07220e8c1d283eb07de183c17d84f5057e13642c384550bf60264564842488672f140038005062210cc2a084a0886700140038bc50bbe0634188807d094208c435d42818fda20440cfcc35081103762ba8e1108ba03740cf805f0d49067e17d85df0c1e341c04e818d1bb61fbc6f581390c2d03762ba8bc5000e001406e84f50a82128418840dd88ba215c708408b821e177c04580f301ba130c25e84bf0a0a141c29a8563050211d4147819e85030a042f88df708a60b960118fa4833f177c17d819f0be2344c10c81e50f5a1fb44009124833f177c26184bf0a6a34246f6845d00363e9a093c3ed07e60c4206ec08b01ba0bec0938061033e150428a419f8a0a067c2f885671c55081622e826b0ae5067e70f8e191c421a9c03d8e22824f049c2f8808b01e6183c09380f307fe177c33986430a0a027468990f70fdd049e04580f30c1e037417d85dd1c3e117404e82050fde1fac3d7883103ce19bc13186f704be388c1cd868881bb382c2f88e150a0a1504172408b85f6022c03083ef0866145404583ef0866000c17d8443033e085c02b805901ba0d44093443389fe10cc27a85408a2b1174102447388ba05da0cfc45d1615049e04580610006067c17d85df07de0c441f083a5074e0e8c1cd82b705f2049c11e8433040a) (ReplayFast.packedGroup 6 0x3ed2058c1ab016107c63cd81968237006c09c811a824307c42a0823b02421aea474c55d0059234e11381f89163006440f416183560582452c45f02ed21de2638492900f117c84d46d18a861a963a290711006300a2cbc45f04d23e6a06ec01b20e242ec27a80dc833f131c0cf44fba1ee204a176c7471039063600c8d5682e303bc74c404f81e60bb4075818d0fa611740b8804f025222c42cb88771be5013e0c687d3009e11cc07584fb11620abc01186a489f73adc27d8ec085db0bb40c68151025603cc36842ed826e0bb2368c0eb0da11be63a387af100d1b460c6804f0fa61ae476088431c4d1ac63f788030d610636079818c87bf17c4774418d87be1b44421818d009e04a40e386f909f61b3a37cc0ef1dd90bb6309896105da178a368c6d107bf21fc0b8c0f302e20f7c37c854b1ce511c601184fe82e311c4452817107be1be44218de2914b184c238488d85f63e2a316c7d31cf911c61ef88a51cf90f7e3e9862d08e223a444683df108604a446948e989f6013a316c3df0c5a229444681711086234a452c6b9009d18b6452862c91a703bc6ec48a58c221cac45248b18a96210c70e47b99d1e03c472f4797803e06ac10ec21d0e7d1b1e21f86c70c091cae2a182d48dbf1bd436d44b3803e06ac3cb873e889b178436190330dbe1a1a16ac45d05aa11d422687f90ffe1f947d9840717da12ca16ac425085210ac27a82d48c2f0bec30b46d989062d9c36c86010849168607780eb1d4511c60778e54843b1dec08e40e9846a026a027c5a1009e1ee4395821d1162001409b800707fe21fc238800711d203a446948e9800e302c45f421d809e16843dc845d0e5622c42c5821c8e5704dc002800707fe21fc395847108ba040c09b81f111bf1a7c68e48cb8d6a18cc214472b90fe1cac46548d3981e22fa465c45d026e184c094909b0bc6131c73a8aef0c9639e46ee8e770a86232600f888189f241c2432c99510c91cae09b8005000e0ffc39547b9910222c43dc48bf854e184c1b948b5988a150c485468b8c961a2a2d0c04f116221fc22e85a101d217c472f8731090621dc6ec45a18a96013c2d0887f08ba04dc0f888631a2d22c63e9804e8d171b0c34548a581de3982446c0ef1cad222e32b8ff4910f09fc0fe45a19102013c443845d0b422f4443184431a35221e44088870f7122268528ee2910f22040278545055e1d2c3ff8fb3096613d42a08d1a9107192c36186ac9103013c43fc4c9137e11d44dc487d804643c243cc6310c1107c611d844303e21aea435c54908a1013e09b80f3009e21ac02780f301d6117443b88631be6215c6994877804205da437c5f11e6521ae07586ff0bfe3ada027c0f3009e152c22e8137000a001c1ff872b02ee007c00d8e1d0d4b215c6a845ff800a089c10982e303f5064636181fd0d160644343404f820603cc22e81770bfe1a9400d804f1a95219e32d8ff683e307c4305486595b2451c1129173042607ec16683c9178a0ff2431c01d02ed215e241828e8e57089c395476796f6089c0fd8b5d03f11d0e00c8d2e8e7b18544264471844e11c2395c211054e11c2390c6130e251c0e00d8ac48db3120c1598b7315ad11c60fd81f908e2084c1088bc5059a0a341e485b905051b3e0778ef68d6343ac4704171800e0d0c2c44129825205c2352cead00463c5a2ffcead003e38422cbc1370c26178c32882ed0cb625847a68f4b0a92135442a427b88ba429a0d0c6f506d104de09b81a104f60f7e07580ef1c8509ee09b81a10fa61be20d0c0ef01d604dc13d86d107be177400386d903421dac3d7884f20c606dc131826b0e55162e264909a84f703ac13d457f8a1a2642298c26b07f109ee1eb827a87f300842ff427b81e60f7c09b85dd000e214c3d6884f0d9e09ec83181b71d82098c2b18ed487bf04dc1ef85e901d639121efc0eb026e0f7c2f480ef1d2d0f7e09b83d70bd21bfa1ebc4c90fb90ba63a18fca85ab12cc7db84068253120c1568991025223ca145c0210e890686264876c826f152c09b418d81e603bc701413781e604dc174818d0bd2068432f813705d20a2c157c01b08e50a2e3db8d4a834304dc17486fa831b17a478b417182e21d9a09bc54b026e068417480f3031a39cc79f827b90a60f7a0c6c18d038f03bc095418d838e068432f82e9108603cc0ef818d1bc60fe41ea82d4838f04dc0d082e9108603bc07981030c5a380c7768ef707ae006c69f82af0d4a117c24e8680826f0684174884301de03cc0ef8103000e1ac418084d5038e0f5413d85971b6a04dc1d48d5084f7197c07982d4838f31b4701858b1dd906862a582e901e6210c298827b0e7a03bc0ef83ff0206177422e885302ee1f1c41c801b038e01a413a846d051604ac7398f4b1e7e062412289c106b60d940d08f4d0afe1c0a0e3c5df0bba04ac6a88f3f1b6a09ac12182450c4a0a4c1ad83650dea071c7a687210dd91cf67138e1d0d73214c306427b85d2210c081854b01de03cc0ef827a8a630ba407780f30d71146e18084d507a90ea609c885721950b560458d7a82e70a541358242826f036409b8455075217242218172855f0abc06c873d026e098c16a43d588be146a09bc4d5060200142988b0b026e0f5242ec8e11f2e02721ebc4d506021d040008f87217a1eb43b7845502020f5c03886a490b714144c847f188be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a42cb845f0b0e238c55481672012000c0be80ce850f076c0eb80eb025e13d44fc89a507ee0f941a082b70b9e1764034846b03da07ac0ec80a508ea05a421089bb00061b9c0be82870bca1d8c4f488ad13cd28365f08bf722be2ff20f6c1d703b203ac4fc8a0d02fa07b2506c1eb01d627e401681d703b6000c09682e11301282e1f983ed07ee0f946569151194d274639f878b1f690a1e1fb83ed050e173c2ea84eb07e607740ec83e5195a328c5e38ca7201a321c26482691692270c03688e68ed3031c13488dc814b07740eb81d9014a1da45058aa900d62742505c0a3014e29a24fcc5c70b9e05a42ae855b13f22212484c535121127e61f983ed0dde28ec7f8490988a2114c23a80a48fe707740ec87f313f224240358ab891a717a44694a098b8e173c0338560940f07ac04c4413882612fa502c2191f15280e21c901e93f710e408f49db83ba07640638189115d25964ed80f712c927de21c81068dcf001400185c703ae07642e7816913ee05f43738fed0ab527de7f8876293eb001400185c703ae07642e7802d02f615724f2c45f0a2126960eb81db13e523962319012915b118c14a9198814b07740eb88e5014a22b403888c501562372456c1dd03ae076445680ab114d02960eb81d900de0294036899891cb239403689a491cb07740ec88e500e222da4e9c2270656084a483c5c703ae07642e787630ab603bc2dcc06302f907ae4db83ed07ee07ac2f48ff113ca0a320f5c9b707da0fdc079865d03d60a342dc8011036200240f989d28b7326dc2dc81eda0be1d8a0f5c65d01e626dc0f581ed13e916e648389b704260b844a885b893eb00244e9c9d30bc527ce196812c93e30e042ac802c93df328c86b8cb293a7171c1f685cf07ee1844146899b137126960eb81d913a6028c4d247c18f821ecc1064907920e1d8c7f885e9136d27a665d90d719a9279e65f8c610e6a330a3b1c5c707da173c1f28762920f0fb41fb80ef120e0a344db82630baa171c0ee81d703b21764008805f1f0202541d9817b13ce2fca483c0ef136e098c2ea85c703ba075c0ec83ed0bb20fdc4838ca3051a004402f809513d20eca4f6c5f1198d241e07789b70baa171c0ee81d703b20fb42ec83f703b60a342dc801100be02541d9804d08aa14d44838b9f08a227ae87b88028b730fb41fb828d00be16e24f4c17b13cf115429a835b1f351ec60ee81d70f6127962e385cf0ab626e23b1c3850ac200b226bc1dd03b2001c26b404783ba075c3b1804693c7463402a49e18462014a474c5c703ae07642e7817d02f60e0c2ad424f8b8e173c127806711d1277e0ee81db088601524eec021003e30e24eacbe11802273e83184d52102102a4e6c1dd03b624c4000842b0f4e30f402d4903803a240a4e5c3ff138f17642e784688cd3194c33449c586fe2ec24dfc01900422e724ddc1dd03b60152426c94d109a13ca4dcc02d0baa171c0eb83ed0bb20f941c280ef076526de1f683f7051126c60ee81d7056602ea373c5c703ae07642e7855d0ab61b9c0bd49af9f7241322c3c1dd03b6161a3c1c81110021e0a4d6c65705e926ae32890f280fb0d5403e49a98bce182a099c30f0bda04ca4d3c45f10a91c1e383870d0a9a160c4a6429f853e08421a8c3510ac9268616d80e6933f17a4525499d8a46160c246499b80be15824cbc36f128912b61e484ac840308043a0499387820cd2253c05f001641da071c4a701c5263e030827f04b108ce13c823303f10e66328830f0731261601087408ea317a43a84983a23e01ca4c0c5e903f925e61d28af0925713844954677868e19da4bac4cb140a3eb21cfc3470ac60e7c7f7432f85620cba4b8c065025200224b7c65105ed1206079865d2032432c189877305ea0bec24042ab9c06152471d429d85560a724aec95d12cf15142a48f6a92bb3c142a18efe92b7184c557863c92ab255477385431dc125562a4902692a300545ab494f929e3d342a48eec929f150c2a28ef2929b197486d457b8af615824a5c30f0bda07da4a4c6570a1a0cb435a493f8cae0cac35a493d836a289c0d8493592663d0c7a284cb1ce124ce49991011ce524ce26a84c91e9514962878525084924be13e830b04be17742f081fd000a0bda2b2c65d0ac90b7e32b82f881c70b7c071472386ea0dfc391439987320bda496c755043230b4020492b8c9e12fa493c3c905a60ff2492c62b16f524862f390468cd31844334491d88be114248dc41d0836148c56a4913887a43e43024795898e1e52487c5e5091d242e189820c920f098c1fc418f88ca063a117c065045d1c860308720827b179409e48fd8bca23f22c6c6550b19158e30a8562824b1224092404d801e0132410c4f50856108a226c5e50899061629a81848b5b036402e8991090602f47c885ad088d0a7614e83fc8b1320843764343868601942c4435986860d62482cddb001a340a293c4330a4d1d9e2f487668a4f0a3c2a08443046216a430585270a1d08be30a822e8e27018438949039f12427a3a8c23b0a3b00340fd413d8c9604f20b8c0eb02e10dee13187de854b2c7c507815314f108be1a182a50a3a1d4412e837b045e28b2480c4af021a1d0247fc54308ba3e6a47ec64b0d861a1247bc2310ea123d6825881c91e70c3c0fe489b8a86226a476c5f11eb923ae3268ff68f37007c36846bba046) (ReplayFast.packedGroup 6 0x2e74014842b1376003c653800b178e076c0eb80eb025e13d40b4845f1415009601481dd03b6009401a802f006200ac0508892806b0d04067821b006a316c01c8169006d00e601483f706820fcc0128039047a02e401a8c87182e00fc07a8f8a807f00a405c8341019e086c62d85c703ae173c0ed894702aa054c4ab895306fe05a42af40398682033c10d8035004a00a40ee81d9152a2f1c4ec80a1017100d601a80cf043600a4215810700a100d60128029085603ac0eb81db02d2041c09784f5006e028405c8039006a00fc4a340b983ba07640ed88a9006a24da050c1d703b603ac09681690682033c10d85c707e6173c1fb823d0bd2219c2af802d05d63fd201cc169006e075c0ed80eb025a04bc27a80290856041c0128341019e086c2e383f303ba173c1fb8039007e230c11e85e910ce157c01688d105c2231c07a8545184500fe0aa85f120e2338a01ccbf1007500de01480cf0436171c0ee81d703b2173c0ed80370072223c448815502a6228c05c8898805302840758341019e086c0eb81db02d204bc27a803f00522ff45f48bef21ee00744099071178214d4603807f86fe00b2014c02901d6033c0328287001100fe07589a50682033c10d807f019e028400c81db03ae03ac09784f502d200fc61190710a6a151c016837f185500fe01480eb134a0d0406880a10032075c0ed80eb025a04bc4d28169019e086c2e381dd03b2173c0638189114e223c4598001027e050421087550eb222dc01f807300ea1214160855d005a22f439182e10ad223044ed838f039d00a6067806103ba076454a80a101d60d044d28009002600a46598c2919aa326c00e82008053033c03081db03ae03ac0978069001200a421083db002613d40b481dd03b22a54050834107e60fb41fb83e5022217c48064111822217c465341118222324c64384c909f612ba088c1ed0222132400c8cad040324b400041ed88121fbc3f58fb3095e43dc65640a18142080406b800b002613d45c58ba302d20adc5d340a181d607740eb81db02d204bc27a81ed050e095414b804d13ea0d04067821b0b8e173c1ad837f0abe02846568ccf17a6008433740a1819e086c0508c0f056e319a050c0cf04360d040ee81d90572151c48890710142008445e89d9178d0ae66158cd9056f13245bf42978682033c10d8b97174e26fc83885350a8e271401642878006075c0ed80eb025a04bc0b480cf03ba17642e783db0176108401489f505d6092412b87f30bc61054235425583b6075c075812f09ea05a40ee8bfd171201345f08bf702222dfa0f6c1db03ae03ac09784f502d2033c10d85c703ba17642e780090aba0194127802d06fe09540f689bb009a10842358287141a2ed2143c3f307da0fdc1f280a5008e2f542a18bdc83db033c075800900ca076c0eb812f09ea05a41a0821b172e2e9c5ce81ed171108060759021019d06e63099006812b07740ec800b0129048e0ee81d700ca064a067c1dd03b207ac067809908aa17642e389f90baa075c07583b303b604bc27a83410246316c0b488611959048e0ee81d903d6033c04c8455024601742ec85c713f217540eb80eb076600b40ed812f09ea0d6c0b481b918c232fc5f981ed8a8a008483841b983722fa44308bfc8373008417440cf81d626941a080cf01a1048e07589a50246075c0ec80eb13f205f41a080cf03d607740ed8169001204bc27a81b9178e32b4009809908aa07b20dcc1dd03b206e404c84550be2338c5d68c79003a14ea0f6c86118ce2d2460741b9977e2f4c5c28545003a41c2091c0eb0682033c4d28f8d0016034660e8bc6819f033c3d8834101a2000c4ef411383ae07642dc40d181d603445ce89a51521034607580cf01a226943d8806313de1d8a068c11301a20a4c4fc802d06b600747e6411387ee0f94068829303ae076c075812d062607b41f983ed194a2e7c6458219003a08343a087b481a3075c07580cf03da07ac4fc83f303ba0fb41fb83e50176018c4d280d113da3292068c1dd03ae030423a83f707e608f40688c870be2326a068c02d06b6076413480d102262e745cb8b8b031209144de82010f8d044e0ee81d903b608644ec88ab006624e2068c02d06b607740ec89b511aa01b480440cf83da27e4016835b01a2033c5c48beb17e60d041348bef22e20912067c0d103da07ac4fc810307e607740eb81cd03b20fb41fb83e503b60d0415b823d019e2df46528b9f1916086406388db1152224c46188d711aa15b41ca81550b260ae414b8113037204fc3d240cf87ee07b41f980d1068208f41f282b7019e07ac4fc802d06b607740ed8123190e2e6414a80c711ae225c01c843911dd048e0ee81d703b209a412287c70eba0a1c5ce829511ba28ac4de806d02450a1e13481dd03b6031c627889511aa115401c84390fe50346067800f01a1033e03481ed03d627e4016835b0bb2173c1fb83e508d60d0415b80cf050e029423a86e708be165a373c1dd1976329c5d18c8f052a1da22cbc3f707e608f40ee8597190e2e646458295018e23c22cbc3f303ba0fb41fb83e50b2e32945cf8219018e23622cbc26920110a1e1fb83f3047a173c2ec806908d607ac5c48beb17de2fcc5fb82690432117c54740cf87ee0f941a082b70b9e1764034846b03da07ac07589f9005a0d6c0ee81d703b20a1c5f58bf317ee)) (q (ReplayFast.packedGroup 6 0x114429a8155005a0e0461740f5890602a2067c5d90b9e11ba054c05b007200fc0f58025187e009c62581dd03ae17642e78be50c220edc235816280b700945dd803f019d00e601f81eb004a30fc0138c4b03ae07643b1803913722eec077817d000602a401f8039005a00941ad8c51187e009c6258f9b201209142a184750f8e311c3f6894d084a130c271842b080a310a01cc03f0ec6009461f85c703ba075c0ec85cf03b614d42ad845101e21fe440187590e8e016c0bd80330006266c5f28bbb007209a46278b910b0e0134621403980721d1202dc0250ec607ac61f835b02f2016c12240a984d230cc2f688f280b700940ee81d90bb209c41818bba807f00fc01280270bca312a01fc025004e05bc6254027804a0fcc0ee81d907da197c013803f1776016c54a831080b707740ec8025007e2eec32f80270152016c0f5809900be1d8c61f83f307da17642e78311201e411c86b8c4c81530fcc1f68ae280b707ac354403f804a302c32f802700d20bec2ea81dd03b217642e7803f188613cc23584d508be0f5448c89ff185e01ac10d81eb157900fe012805b185e302c013803f17ca0bec05485350a8a00b4623835b129a048c2618c3f1f5a1dc405ccf7f0df902a6012805b185e302c32f83f3004e0fb4188806905f617642e7846f08c62acc22884c30cf61fe202dc65f07e6009c1f68311002a009401f805117c900e60128019007100fe01f80270cbe00941f983ed0622302c02d84c3099613546238c4301ea03445598c2f08aa062488f807480b7009432f8027017200fc17d85d503ba075c2e7805b043603d461f84ed119e02a405580f98e821f1c043405b804a302c0ee81d703b230bc02d81890152229a07ac65f07da00fc034802503ba17642e789f118a21c2423784630dee247a05cc02705f602e426180f50cbe173c2ea84ed09e603442f780f9002a016c06588d281f319740128c39004a178c30988ad187d03d6013865f024d02e6013865f07e60fb418880250172302c131803f004a07740ec80cb185e062445c807309aa1d6c62180d10e75032e10d81ea817300fc01281dd03b2076c60580b9116e227c07b89228173009401f8c0b03ba032c05c818911ce30bc10d80cf84e230fa065c03f03ba076445c80b9804a302c26584d5188e310c10f8421023d00fe01280c71722197c2ea81dd0b9e076c01f804d09e5016e01280f9181500fe01280c7172207740ed804d004a031c5c8865f07e6009c1f68311132a277460581d91886135401f87450fde102c036806f138500fe0128c0b09aa197c1f9802707da0c444ca89dd03ba076c0f4805b08561162013c027007e0094050c45d188500fe012803f004e197c2ea85d90b9e302c279846903b2076c57489ff01ea25f201fc025004e310c26a8c0a804f00940658be5004e2eec009805d01721aa409189b68067075c0ec80a0804f01a4088802500d200fc6058033098607740ec81db185e3eb40c48773115e24ec39f8027019d00fe01280cb17ca00fc6238c0b07da0fdc1808c3301e617bc00a817503f9032e012803f188e302c06880fb060230cc0d8856512a217bc00a81fd01720d6c189821704c62eec0888c2f031200943a0800101961ed43ac8073018e028c500820d187103ee06880330986009460580fb1776044407cc0f9185d04460128bbb007e311c0d8835b18160fb41fb821b187e044461985ef002a0a340fe41118d0209a487340fb804a02e46198025002603447c382630d5201843558c3e8173004c0ec81dd0bde07f454a81ea8067009401f8c47181602e401940d1804a07740ed8019019f01345c840b98cbe07640d88565043e253415f80b9019e199407d86671441033e0ec81db067e19844b240b987da173c37187088143018c0bd4033804a302c05c81db12c6075c51e80a1019e00fc623865f0362159410f894d15420afc29a8af715e6167c1df83450a4206f43d087d1028a009c01980010e8a1e9c401916f18662acc22a84508173009401f8c471816197c0ec85cf03b60c0461981b10aca087c4a682bf0172034407a898901af198c4c540d19422198c50940b98dc60eba050c0251816033c0ee81db009a2e440638bbb0026280a01fc0251816197c2ea85cf0952132c27680a1019e00fc265802503ba076400c80c71776004c05c8c2f000240d43d3826303d6418c54a8c32819f07740ec81db11f222e407a88a08143173c32f85d5095213b40128c0b09962f9405080cf185e086c4428906819f00945c880b982a212a42e381dd0b9e076c2ae8545077224a401389868143173c32f85d5095213b442c405181de419201fc859172100e650089dc806f00946338bf70966310a01ac615218a219c2f485c707da173c10d837f005a1574344856a805f196c1bf82f880570dfc0da402986fe0b2a012c035005600bc0108025005210ac067800300ca26ec5c4403582d200a42158035005e0a3c23a89bb001e00ac01080cf043600dc5f08bfd17ee206c5f4403783ae033c0ee8192806b076c0eb80eb005e04bc27a802b00420094067821b172e2e241ed816908ea2f245d3402f81d6075c0ed89f3005600940178a91019e00a421589bb00060d7c2b1402f80560094014842b005e035c4dd8a90805f13d4067821b005e31e4676874510262f040b48ce2805f17c4015c341004a) (ReplayFast.packedGroup 6 0x27044d180751282133c269844f058609dc0d781ad09161f6201cc03707e607740ec83ed07ee0f9401c803f03d6033404c873b1efe091403f826b202d01fe39d8f7f048e0a4c3a2880303ba076404c803303ae01fc5da80c1012b11d4470407f804e17542e784b30a6a1514308884d17a500fe01c8037004e00cc0ee81d90c2a048c01f8a95176a1d1425988030fde15145e986590bc604dc892403f8066048c01c802700fe00fc5da407f8066048c30a803903ba076404c826300fe2fac22e90c513a901fe0138033007f12cc29a807e807300dc1ad802d0e8a200c29a8f98806f009c0ee81d90046006c01b812303d6026401f8095178e2e144ca8038812b0d6c09180270036008c1f981d703b20fb41fb83e508be0e4c04a8ca5173e265413a8c8a812b0d6c0eb81d908be09c41c9403f83ba076401b812303d602640138023007e2f1c651845f04e2033a01fc037136200dc09181eb0006234c0ee81d9006e048c0f58099004e006c01f8b85173e2e6422f8269019d00fe00181dd03b6278201cc1dd03b207ac04c83f307da0fdc1f280cd0d72405a01bc039004e007c00d8b8903b607740018053042e008c5f7899517d61ac401b86f9019a01845da4039804e007c0118bef00362e244ca8beb07da0fdc0ed8095176a117c148827512b204140a0403784ea0fd43584033804e171c0ee81d703b2173c01980d1006e00e40868151019a1584016813b0132018401f82490176047c0b1c01b003e2e2208fc5c70b9e05442b0816302d2047c4a684c321fd05a62a48c0682c711747d3413b804e07740eb8bdd0a9212cc5da833d00ca2f1c0118745100630843e6410d807200dc0688027019a086c5df8061007e024434f8b96819b07740ec8a071795011e2a48fa6807300cc01b80470ec6048c22f85c70b9e158401383f307da0fdc1f280cd021a32045f48c710a8600e2086c1db023e301c086854912fd047e013811f01f6339a08fc0270a8a12ca086c02717fa2184086853a819b171c2e78561129a130c01381d703b6033408f8be90a9229b44bf81051f4d03ee2a484b2819b009c0668c06808f03440348047006e117c07d85350276054e03187b08277034410d803708be1144401802720962fca07dc0ef043603ec4a68bf30986047e01380cd803e42f2023c21b1996241c65f8543008d00de06880331976086c08f8bcf18ce009c66c85c703ba075c2e785610a9200b401b833d194e008c3a2873b10061e24229845102be11d403880c10492033208fc0d11976086c6338cd90066171c0ee81d703b2173c04c80610ac215240168037049202ea068c033004e171c0ee81d90b9e08fc068811f179e02644dc899b04c6025412291271745047e068823f006607740eb876301de04ec08f8bf6828b07740eb87451f9a200c149845308ea030209dc033027505060ee81d703b228bc4cc806d118904ee013801f022702e439d40d1806603440a0823f0ec607ac22f80cf022605140a9411388be03bc0a881dd03ae11d409d8113018214d41498fc1123904ee134802702762fac12387c716de2e247e6899500462fba067c02703ae076c1228959145e033c3e3413b96ea009c0ee81d7039a076c132826d17c2058c035889d027623320b1c02703ae07340ec81db1346250409dc3bb0b3a06ec09d87a482a707740ec8917157601ac4fe414588ea09c48044141847e07ac0688033004e007c0978293014a11d422f9012825f009c00f8fcc824f009c00f8bf081f70fb41f2802d02260e12068c03301a203ec5da823f03ba075c3b180ef023f018c08980bd017614d423a82931f8503ee11f81dd03b2281a068c0272096200c11f81dd03b207ac3b1809917ba3e6407787ef1006150c5e9865d224900ce01385d50b8e07742e781db06b600b406880f30cba06c40da831301f6000c4cd8a09023e00cc093812f02822f0c5da830f176e190c5eb84f509aa412c80c87ef13c62e120a0c35b005a03440d881b50b8e173c07d899b01e6282408f80330a6a049c097845f123a200c0a08beb061e15dc42a4141a096009a097c1eb0626197407980270baa0fdc5e78c8f17ee0c3c60f864309ea412c80c8803174624244ca8784824f0d6c016853501a203cc07d85c70b9e266c504811f0066011c0d88127179e09a4097813f88c61142097c2fb23121fe2093c5c70b9e266c17d8127176a009c00f82fb0d55049e29a826903ce1eb4400891c808f009c65d80471795047e1ad80f50059044600f81ab222d03ee1ad802d03ae076406880f302f603d62e385cf0ac1034601685c70b9e156a067c1050e81028629a84751015011e5f9845f0073412c25d4027804a00e422a802709ae033a013c0fb04360094050811117ca00e422a8027189617ac023841f00262eec0078b91018e302c07a826301a230bc0c48982808f03d407d8025014204445f28027189617ac2e385cf0986138c623824f11d230bc2ae8545005a092402384751622219c62840f5804a00e422a81dd03b203d2050c025014200e2088c12301f7009401c845503ba07640f580f58132033e2318bba815317ac247405b84d2090a01fc9cb012900e60128027189607740ec803f03d600e402d80990c2217642e783b708d1016e01c8025007e30fc0f581dd03ae076402d80a9019e28bc4e080f501820a4c12187c71002))) (q (q (ReplayFast.packedGroup 6 0xd5c84a84c484ef131c25788210811009601289aa84db179c20b42658bea178a0d7c1af1b3a09c476e42558bba2d120e5c3c50395093e19485e50ca202ac2f1424980ce042a120cc190c5e00fc28187a2845b177484b422984e22a9c36982448437142c21442018b5618ea0f6c43f007d07ae23d803e83d310f401f41dd8a0600fa0edc269221107664bb8f291e62135473441d7a1ca3e8a0e7c7951ea6132c73d41cd8bae3d520dec5451e01057e3e3878d02bd06ee78385431e1d06ce1358ef8835f09d41358da080db168c2bc84db007e01b484c41ad831204420c9c26903cd02de83480b70a0e01d428085a302c624542a7803e82f30ccc286817882ff0df417c41798852109c10a82130c0618e4359417586ca1b720b4c229045a00ea06ac6530c2203520b3c497088a106a097c5a90836125c0974163897a112c2604155801601e42f4823b02422c1c02bc44300ad054e77585f11e05051617c82f507860e6c01d41418bbe02dc2838036804b00941cc413f804a12b209dc025053904be012891a824f00944ce4123804a249a08fc025073d045e0128676821b00943b3410b804a22fa084c0250e410416012871281fb009423e40cf804a139a066c0250505032e01283b4815700945c040a5804a28b2051c02506e5010e01280428127009430d4075804a176a038c0250ba501be012855280db00942e6406b804a171201fc025091900ee01283fc806f009421485a3122a12f433984b480670cb416f402d80c6070489a4025805a00cc0ec81dd004a017c00980cb012500962e780250bb211ba013c717189d009608280cd006e00b40eb81d901fa14d40bf835b00da00ec03580251f9a14d40eb81d9005a01bc0bf402581fa14d40f58075006e009c3a288030e821f1c0eb81d9005a05fc14980a30156029401f8109004a01be2a18381199500960eb81d9005a03f429a817f06b6091413484a901fa14d401980250baa171c1f981dd03b20fb41fb83e50a86113c03888bb0842143c0d980cf193d01ae0eb81d9005a03f429a817f0a860e045ee403b80da03f429a81d703b200b40bf835b03b600cc0ee804d019a00dc013803b17962e145db813921961ce47e6877b0eae0a4c14a8bc7042a08441898217158e045a01dc06d01fa14d40eb81d9005a05fc1ad81db0066077402680cd006e00ec037806b173d01be07e853503d601b40eb81d9005a05fc1ad80cd006e009c063803f0272306c035c10b1f9900fe0ee81db00d600fc037410b81fa14d403681eb052602940eb81d9005a03c40be80030066053421085e7083500ee07e853503ae0764016817f06b6076c01981dd009a00dc0138cbf174e031c093812f05260a546568211042e00ec09c8c2280db076c01981dd009a03345da8b89004e07740ed81eb17c204e40364037806607740ed804d006d03f606680fc820b086c01640fd83b600cc0ee804d006e1d14401845308ea428401940cd82a600b601685c7004a175407e850f019903f608287630c2603f2082c65d21a600ca07ec65d200e00ca016c02d0c2200cc07ac657200d033e01983ed0b9e411c33485eb0e1900b606783ed07ca03d4016888b070903462a18450819f179c01940cd898a00ca060c0050825024628284c480ff04e4865877301f901e6006899e8073150c1fd403782c6009a019c9c7006500d61348b40806700dc01381dd03b2076c01a8bf7024607ac04c8039179e00cc082806d80d601bc036803f80e22252019c0330a6a00dc0ee81d9006a2fdc09181eb01322f3c3a28803027d00ce01b81dd03b200d45fb812303d602645e78039197600cc6338027005a0d6c01f815500de0414089406f83ba07640ed806b127201bc447403f805a0d6c01381dd03b2076c0a2810500d6250c03688a2806b009c01b803318ce06ac01c803503d500e601b81dd03b2026403a8bce806700cc01b802703ae0764372821b0702017c0318cbb03d600b45e78bf7003e412c3a088030f8e01e44844035806a00ca01bc02703ba076401b8039007e2efc04c81eb02462fa40489118807f00cc01f80390baa0fcc0ee81d907da173c1fb83e503d602645db807f17aa13ac085802703ae076c22e90f112fa0414535407f804e07740ec80990066075c1f3913700c6130c5da801f21fd00e623280370066009c0ee81d70072048c0f5806b00ea04143a2873b10063dfc03f8c61089e11d403c80c080ff075c0ec80630dc901d603a814080d707640ed806b128100e601980370072009c00f88e516a224c203cc27116b500fe0eb81d900f100e60eb81d917d200e401f807980ce0e0c027817a807f009c0f58bf3007e008c00d8bef171226540358beb020a09a40a0406b83ba076c4ac806b113900fe3a2880308a214d4016827106b6033a01cc02703ae07640ed89a312820414000875900f2098c125827117e500de0198037007200fc091845f00fe03345f085110e7a3002066c45f004e07740eb81d903b606ac03a89a3168206245c5866f001a090203fc0010eb201fc5f58f8517c101fe01381d703b206ac03a89a3168206245c589cd182501d60ee81d703b201d44d1806b119901d60ee81d703b201c403788a6807f00dc01c81eb007e1d1440181d703b2117c48e827102cd00fe0f5802700021d643a2880303ae07340ec81db16fa306c22f81890cf2) (ReplayFast.packedGroup 6 0xea43a28d3d102615040e3c4f5218d055e176841081b302c406c8157026e17a478a40d9838e04dc0ab85b5026e071c0ab80ef1dd603cc7a1854501d63ad40618301099606f44ba83a908ea36cc06c8d4e82af0b8c09b85e902ae17941718137000a1d3430e84f301e60c0401186ab12e23d4a171c2e3026e107c29780c309960c042f880ef1e062d7c2bf84431d3a0ea469e452f8bca04dc0778f008a430864381441f826e17c45e8881d088643dc6b283c70afe34c21cbc57506310b8e29681370bd220745e890f70886352208cc4630a75044609b80f31c5e030c0778e0101d637c405885e51c3638c401184cb077103de06180f3026e1cfc338877b08ea03dc21484f502320a3c17140f78ce211d439f877b085213d408c8545072e03dc08842e3827235820ded0c10631036606c841e82573e248b740b1826e17a42f2852f02a202c43db812b1a92383c00c8745103a055e0798f28816314bc2f280c3026e02c40de848f09f6055c10dc0eb1d9508062a28318837b02c409b861c8163030c058848f026e179427983010f6e03cc6b085210d7d02c6061852f02a2179409b80b106021edc2478d63037a086c00d832b11023db2058c5e5026e02c43db848f1ac614847aa40b1820614bc0a884a90bca13bc06181370402132c10b821304220b8c18d829301621edc0a48963027204ac686452f818614b429780ef0bca04dc78087b7060203cc69e8eff09960ea2297c1370b7514b62f4813701de3b7a0abc4cb060209ac83181d30f5a1ea43ba8f7f0202055c12244fb81d63afa10dc35d1ea908068b787ad1022132c48085728163007c33884750402084c18980b08403177c2ee879d0849030e09b80ef1cb21d343b0881d01860f1c73840c3826e030c74580ef1cb21d3440e874704023a241958215052610442478e7a818704dc1008e8901de03cc0618e7b04130dfc27d40c3826e03bc72c874d01e6080474480c3043639c427d835b103a1d1c1048246843704dc10085f91d11030e09b852d08ea03bc72c874d0a8a03cc1008e8909f604dc21484f504023a2410d80ef1cb203ac3b0874d000e0d6c39487871bc2030c1499133048d14b609b80ef1cb21d342a280f30ec2080474485dd0b661ffc3c5871d09f60d6c7e18161052626cc6f044fb8bbe177427d43178bee0c5a100c1370e9a1d8407580ef01e613e472c86910bba2f245e88475085214942f982008a4717c4796452180361aaa27dc7bb0e3a162406a40b181621ce2279c0f31ecd107e0038429105a107a0a3c45d013a101c261842b028d13ae1e182f8896f2d7c25b42cd859a0b4404b44e785ee02944d644db8bba309201ec01b00790e7e010839e805b170c01641d38996074a148c65b0521135e2f4871a85e303bc17842eb8bca0baa0bfc0ef02fd130614d895a897f168c2bd4233801a08ca25dc36b125d12d60068864824317a409044ad8bd217fa076c5e50d1501d6076807486af19541ab414181da0502019c0eb00651296361864b0bca1a141d3868a807b04e401e42ff84d61eb43e381e303ce0914121833b05760bfc1d887d6871b11741358855013a14dc3f487ef1efe20ac3d78245048618940f181e707620aec1c68701067644aa24cc005025d123e003810a891b09d484f448b88c610be2a18fa6880310042b7868f085d08062d48200891301bc41b447f8de21694376414791fa2b740a343e587e6155401f43918cba03cc40187470ff21e9c1358b94867f163419583e484c3184c1a382e1072204ec13042b780ce0df417382b704bd0cc61968657067e178a191c331064600ea23ec309061a00ea23cc559226e22141c08611221511be3f68811033d11ae32a84c088d3151c35d8ba082bf02041b2815e83a7074c831445988ba2d0a225c45f1685111e32d837f1fde001c17b44458872179c30286c70d8a0a0a097c439025d107e05e8447017d107613a8463189d106e20d8e4f1d961324768441b8836393426a8ec88837132c2638e4a839f0f2c01d41cd839e07347ad441581de0092209c0ed0cba0ca4202c3e505e90ff62f48fa087ef008468542dd8d8617740a3860b047b0b7411e43f58aca0f960da83c387360f0c0b283e487e7130425f83ed8a06137c01f43e788ba3e7422843e5978a00ea1edc32b20e90f5624c84a501790f162ef85dd110a0e0417d85fa877f0c4c3cb412f8bce109c0978424877710e42218d58876b03b405b40c18bd6138c327841701821072127c0eb049d0ece00a810c83d711fc0f543af88ea0a3201ecbf100790e7e14a87c11f950e661b286a0872b03cc01243938076033411a81f8871f0c9c11a803a86e7435c719435fa1ae3c22021c307008502b600c80c7015a1ce21abc005068b14141a0c4c1097a10a448a85a30af20a1401f433f8bc2232a19ec6550a0a190a08bc39b022d0cce29786ca8607179c0b3c00f0a8221643a4828f0a4616042d48167007d0bae361864b0d16160c34340a5878207f40fd834901490ba6296831685bf119413886248587013c7c040418856010209ad13d0269072e0be81cb03050b062328275210900de2ef803709810ae62ef85dd05c219fa15bc0ef05ee23ec021429d8cb6019c83a811f09e10a5e16e8349007504962448125100a11e2148c3790de60f3417c428d88761092143c4df12990a0e2f38fb10e5e)) (q (ReplayFast.packedGroup 6 0x8641cb8e5e8c0b138c72f865d043245bc3d683b516de3a8a25fcf1101823c2425f84e38606350a25fc01d0ca212642458da900263e040dc8e070a623bea20bc6b70c8a1812060c4390bce138c06090a1097e105a1efd07f0281054e03d8ef88283054c1ef81410c863c4424984c91cbd190e1ef81410be2185a30dc6a5003234e42a0844309ea2e1c8aa46179de6124c2648e548af3109c297c4f522a905062bc8ee51e120e4477d8ef10c2619742f181410a5d164e02785188af317c41ef85790c26243c7778ef31db6164c3f58831036e39522c9c09d09aa39522bcc5f11db63bb41c88ee88aef15dc77b414180460504751439184d611741c84577876a3a6a1efc57902a61b341ef8c7718f63b9422e86ef1e1a131c5a1809d0a6a1fac3f6883105fe15dc77d43df88ba01ec2c983df0be23bbc2638b43013a14d43f588310aef15dc433459380f619341ef86150ea515e6366857918ee31ec7728f031e1219643778f0d0b263bec03a85d08b270bfc3f68801013a449426a87b88af315e42c9460b80f63ba208fc37f023e0bda2bcc60b0be23bb403a845d0ba23ba41358391872215e422884c30a6a2532276c4ed084d182e770807505c61746422837f036a24f2285c5d111d5129601780b110cd0c8e02780230a59051603d8ef4812703cc0494131828a4012096c12d162e04c2067c6c30c96179c26285fb122619f4285822b0646033c25245ff898608f22fdd0a1042218c439745f7a03a02ca1e8c4671fad0c8e191803b07a208522edc04f09b7195c19584ea847b0e84487423b88fa25ba0aac64b0d861df416e89a90692136a071c5e7135208f43024057801a08ec14781551912015c05a80e28bb3003401243958432007444641b1844e0c3c1ca894b036200440b58b7a89db13b421240b781e6197405b44058cba10121c4c3a118320e222eac5050869174e00a812e8acb18c430340a58aca02940d843458caa0d122e8c65f0e4d173e2a6892a8b9b0f0c17a45c78b8e3af47798f4106fa00ca2e3c5c71d323ba41bf80328b8f0e0414e80331d6506660cc80548b8b40ec01d450784d2448a276c4fd01f9137e50184550986114424bcffb20c112261e48640886b1974079834087db137c1f6848907ca058c21143518dee38da06fc18902bd030e13885a31b5d01f61818d5a809b13f428385030876030c01f80df00fa0132061c01309be030a168c5cb0ba213b4126c435082e125c85140c1887203020b0c3650822402c0b0414b86960d440a540e781ce268412683f12169032606480630f2602f4168915a8a33200c28c45c382361ff486341ed922a07b421345b9803e006c68545b58be23b622d7ce9d003e38022cec59d219516ae00f80231bf9169613885aa8b2f11942cb404b9b5e3c842d28271009516ae232804a87370be41cd82f48b4b11946d745a384ea09ac6df404b8096101a2cfc5f11da516767d983188b370c543cb4597a2d6021a2c9c5f11dd5079610c81e48b1b45243df45898c8a1cba2c3c43916bd0d36075832901550afe15f834d0666109a2c1c26b08ba1a742bd82fb1f5620ea2c0c0ed0c2e23f22bdc45d0c4904ce328830f026626ac17b80ed0d92264a1d0c5e50ca202ac420831b064a00ec23e82f707421a322bcc40b21161fa417d8f7f1f4606c22b8d1590e0114de0758d9701de368c0798dc705730f1c40e41b58bba196c1bc81b503620f3415c910e84af19740798145042a0be412b85e288673d242a18f42834f10cc15b81a689670dac29b41a7851e110c2b881a70906050425985e70af217c4011852f1b9515e66d98d77003e14ba2b8c5710be22f446cf457197a236a229bc3a304b512ce6c985f11b35069e6da85f11ba1043e05885df0f2e069c2594053828a0c6c29b80b10bbe15c48a38225001a014c2bc830b027e043a2bcc1f502d60bda2bbc0b10bbe17741bf82f70de20bec37a91068aeb007c2b943e185ee0be449e834707c20c422b9c4c709f242ca2b8c0b10ae1014e8a3822500a515be281838989c200fa059c47d083d014e001805900a602cc16883888adb027422e8b2a8ad31774573456381e60f841f5836f0c2210622b0c0f30e0e0e9c4cb455f8ff616bc214455b929a03c40d889790305154e26590b2806f02c428280368a6f0ca40a244038992100a15bc0b10bbe1774033808f056d14be05885df0a5b1cec3a287c30a331fbc89244e989f213a2275c4eb05e90d3e1a4834f0ac913ce2328275004e12e20b4c1690421123e05885df0bba0cac391825b00d60bda233c32b028b059405885df028a2f1417a443788c60624385441f932e21d418d803a8833196c17c86f105ee0e9c1a3803a86ab10dc27e842685c7435c76e40f7a1b213d417140d981ee008c06c40f781ee37b400e8d0481ef008400f80f685c7132c18090c7026e202410b876f0b36146209bd16f16da431a088c355169503de00c8d2c81b3007c00d8d088187119c20c40b18bce03cc06c8111026e17a405886bd1e52030c35f826b0c3a007c2db874c818704dc058861d01b204440588137091e3d0c01080070bd23ca435e85dd0e9a03bc1808eff1f0e06ac1318b0301ed02c606c8111016223d406140b181d6030c05885e501b2044409b841b1d6a00841dc40c3826e16ec29685e501b2044409b801f01de3c0406184cb0602) (q (ReplayFast.packedGroup 6 0xa6c4ae81790d4a1b642d7429b853602cc08a86150ca6119c2f1429b823e3bd476f80b3022a0cac1ae4257900624720a2c7450fde20ec0a3411f809e02cc26d811481670cfc03784a9022a02cc781811f12ba05140dd8d3d06b23804118c0190d490516781811f1e0a3bd45b18f0309523a7429384f91a7a455400d880e823f051430a8343090a219c32d813106fe3a742d780b105ee0c9417d8f8b1102085c29a821105361062059c06f023e02cc08a41bb84622aac3db8443051e179443c40b3809e02cc1ac832103763a8c12b84728377013c05983590642184c15389610286243c25583250abe17140dd863d06d6131c322825b08ba0dea059c4010166150c36c84a5099a232435c8e9a899b1ae46ff41bb895206ec70288c91d4112960278321864214041948b390cea053c096449b8a86123e27c801b20e1047e0378115091e18541a190c50f6e1854862804f090a0dfc252865b128a047c17d80610936131c26684e904ae43fa274c45d09d1133622e8d8f04ea422a24dce051a82369c22e8764891f01bc08a80b3009e407437781530c222104098841f05c2106429a8458867f01bc76f833f08ba13343958ee6867f3b9408a84a908ba0b8c4aa804f168621542ff8ee280df0454037833f0bb63bfa19fc06f067e0452242c0eb0cb60ca42e68b3688031ae477e426580c2183a104c01f0a5901ae035825a80df082408a806f1dfe1ae477b810b054e050c1ac80611556085c7018da509e634fa12bc01b003e350c47b8e0680df045403783a10f6e34f40798413086a101474e84f50626406472c406f822a01bc10484010cba095c2af82a70286184c132863c88030e843db865d072215dc77c8d3b1cae11743fa43a198320e2431780f3086a15bc1d043898c9e1d4a117c3290ce908ae00c852c8057211405886150cb215841bf802b203a1604153847f045501be10481150dde01bc77f87b706be34fc77b822f1c06042c0a18061042e13cc6d24317908a02c430a8659005640742c082a70457123c0a1406f8c5e03cc80e840506363064420806f0ac600ea059cf030d723bea049c62f0bca03cc80e84350126173c2818425007e126c304822b0165082676f8ee10412045476f87b71a6e1174209869f1d2d0826770864f0bca178c08a864f009e0d04281862f0711050601f843d09d904560a08115062e08242428400890f1f1435044859de6055477784390a862e1c18c8e548803082408a814101223bb2104c115062e082430b8eea84130454775831702820824776432d823e00ba18bc141022a0c5c08a81411db61004242832d1dde131c11f804f0ca61b3401785c7023e117403285ab217912163668c5d18b23ba41968eef098e0272200c1150c163bb2196c5e510ce186c774431792423baa13bd195109506ce00e8a04822b04542f381411116050408a827712420c5c1818155065a150c0d984011a76346413581d288030864481839704d6395a196cefd07be351218bc4a912aa27dc18181551d2e34dc771859d1ca506ce0d989031a8109de08a85e7028202447708303087234fc5af82191c06222c77b826b135e078a0aac3030872055208ac115062e12a40a0827712ba3c1476f8e5918ca31a40838e9d00461ce439d880b0e8a41c43ab87c308ea165440984f708a20a3c83084850802148469e4277822a0c5c13b814085ff192c3a987310a1a18cc4414277865a09dc41382ff0a86195c7fa845d09262d0c264871485ff3c3c22e84c7020e1f847524277820e09dc2a18c7f19063bf475284871e1e008c3a082fe84ef041c32b804f0a1619342c180230cc2202c5dc874508ea06cc40987ef04ed198643b8ef88b073a8474d86f70b05193622c8f0e8a17121c30d850a8b23013c82d450b916a395a243c61b1df90cc64079060865b041c74b802321e2394a18bc11502820cb477f80f3062d0cb608a8141090e3b8478581071d3e008c2858ef708ba209c78385111cb5041e32b832d0a1a041c2c883308c8717947fa450b84d6138c78386f70cae013c2c144878baa0502104c6550a0a013c10443178caa1414104c163102d04560a08209090e045418b837f00663a74011837f0066185432985e3094a02c418f8327023e40e403082fb0d82368a18bc4871dea09ac329871d1fe225240588e9d00462ee208ac1410412121c0a0804f0ca6045402786530dde190c18b845d0b062d0c37a85350cd1027604e87ed05fd0c5e027865303663fc418b850a8c873be422e8ff1062e131c3f08e9a8c3709ac27141158c2a0dfc8628115206d142e5dc80231d41121e2438ede899b142c444448788ba1bbc82383171dc63a5c26387e084130504377860b1dfe3b847838c6f18d61b3430d848704123bda18bc50d062e041a243c45d05fe1fb4400809d080e238422884cd09a2121c2c78fde8c3731bc63586cd0f923bdc42982fe8c17050401b8fa08b03158440a456d8fce20d40a344e388ba1604261856d21161bd417d813c897f17947d043df84d6240a0a0c3df028212fc1818d38897f0f7c0a084bf1dda138c779894f08722d7c30d8dfc89c7138c7784605800604ba271c5e710ce182a25fc3df02823b6c25f8e550cba03041da8eef1d320c0400d81b90d563ba225fc1410bce0f7c77888450c150f7e1ef85f11e223b940a084bf1e1a181478484e30a86) (ReplayFast.packedGroup 6 0x153c0e5404592e2120c5af8065055a257c05f825d0946011404282d681ff196c200408387aa0272037c383009900be08f806f01061d3c01740fd8a060502064c5f11ca1020e037834720fe020a04ec1bf0191020e04183bb013a358407e806e813b01bc07e8d5b110a0bec13584d881070eec04e806f01fa00bc03780631ab2196c0048017010644e482d409d87760404017806f00c6002400b811d099201a40a886cd110a020c17d81b301fe008c5c98b8f013a0e3208ec0630012196c442808305f606cc2068d1682030eec017806f00c6002400b80630012221404182fb028e06cc26490750626221417d838100c634bc62280230fce1fbc3bc87770202061c372817d030606a42a8811d09ea07b20a3c88505f6347c10c81e508ba17c43d687a916163a043f6882b028e175a07ec3951109020e1c08063037e14044b586e50aa2020c07e82c482fb018c2ab81c102f9065e10387410f5a076a07fc7450e7e3e1c85e87ef0ee6099c22d8457081203fc080851f032e11041ae40af8702221403181bf175e0e94372406fa0fe00bc1eb802f040a19641a08505077602bc196861109062d7c7d085f30c7e0a4c10c801d0e8206cc3da806e865b356403d8d64815f0cb400e82190c2230642418b5f1f4201c421585f3098618fc20480af05261f9c17d87b3121621d2196c659068214140ff8343004617c41964205805e08141ebc61500ca0f5a102c3bb040a11e46b083fb1ea511e6017820509062d7c7f885f31fd211e400e847288f3356c03d8d6a87af002403282ad09060f5a1fdc65b08f10f5e12e8ab10fee02fa102c20507ae196c01783fb10ae1844803840d1a6211e600e905a87f70f5c32d820507761844803810700f60f7c6b243d7840a0fec02683d70fba17c4254854b07fe106c30d8e5087f70134102897307ae041c2f883df1a4d0eee42b802e840b00bc02683bb040a1bbc1fd43bb840a20745e890f707750fee2eb87dc840b0194106420384c616da017c02f040a03bc02641db83b6080c0ea42078416081c2c6805a879b007468743539c4e01d46f74185835206121a6c823089d0d1e2ac84790702158402442059fe200bc02685e50bbe17740ff888520ea0e041a3910f079a1c7c38e83350a02306401f855108320fac188402f805e047e0588ff0805f081408f802f0cb2430c87b8519069900be08f8205005e07fc32c90c3076a343406c852c805f0814861811f040a00bc1a6c65903fe0ed46f882e90046416c712402f823e08141c8834d0c2a15ac0178347097e0c4425983a7179a18e4147434d8cb20ed435883c71bdd0d0e32c83b505d234c41c88d2e865b14b46b242e98ba200dc422411f840a430c01087410f5a081408f86590be21bbc13d852d1d120d0c6b2427b8cb2141419e82e9097901b60368fdc823f081486182050cb207fc13d80210e8a19641da828f0a8211d427a850502b2146408f415980420a541a68fcd02b2202a13dc3b50a8214142e8423d9b9609946b2420586a609ec11e8205065a389a102c65b04d6240c5dc8d0f06060814717435384f608f419680210e821f1c0b980210e8a3fc435886be84f70fec11e832d07ee1bbc13d8e2504d6240c4b98d0c84f713341a980230e6a435c13d8df50a1a38f2266c7351c511296009812e865b0184106c65b065901be037820c88cf0c0c687423da0fe08f2200d10f05ed0fde21c8bd0847b08f41fb8dc71c5e008400087591f0a3a121fbc3f71af20fee010881e87ef0fdc23186190ff21d647c28de087ef008408c42fd8be23db209dc13b04b508f62398021047a378c6bd86eb05fa3e14896891c85fb14e429f851b08be2fec5ff86cd099e3e1413a875b0eba1d643d488390ff2079c311857b10960bf42b8423d8046008411e83d71ae108f62a2845f07f615145a18de51bae0bfc11e437b860225d212bc74504ad0d7e1bf894486bb281421843538e8a200c3a5402784ea009c246434d80420a54323434b8042341a1a1c21922de3db219fc293017d0c862328d7a85c7130c4a6406f85f601ba168c01d0042343214dc023004237c211ec5f11bcd06be2f88f56823f3d5c2cd8ebe822b00741fb406f862621d2026c11500de047c0264195865225820a9c6cb213a0d4c17a413782ce02c4307411f825e02ce001810a809b0134037811500b3126426d405586020ea2026c11500de01342548055098a179c21c812f0506428416880130c6216a459c850f0b920a14848405580de013425481150bd619442f1834d0872126411e84e50759013602c806f022a02cc02680550bce04bc14190a1002618c423a81af0422085c0f186290f5a1ea42f188011efe20ac32e84531e1608a46d2404d822a01bc77b865d082603cc21a804d080a15dc72b84f521a234ea059c06f022a3b840598413009901562f586510182059c2f18ee11dee34fc1a6826b00aa3a7a05ac4f922a902ce08a8ee11a6e104c07984351d2e101472984f521a10166037865b022a121402c811f01663b947868e5f01ee0652059c48505c602cc0a984f9016a04dc10b85fa832b3b9477d8ea31a8609ac02a411f971a01ba05ac07b1cad02ce03d8e9a80b302cc861806e80ab006c24c8bb8809b03cc202843506aa003c21d87cf0696109402a805905b602d4026819481670d7c77b406f822a01bc25480b3023e))))) (q (q (q (ReplayFast.packedGroup 6 0x45a420440a1886a13ac2818b1b014105b61de81b682430ccc303411b81e6197417c893d0ff61222087c3350301029e05383c1066a0fa41c240c181e619741f040a785ea0e6c18883e3070901d66b290191d1100de2a4816080571754015803700ea02dc0b6403781e60d1401b85d30056008c03a85f1018238ca03ac03707fa03cc1a280b7006e00ac0ff811b006e00ac0ed85e90ba619747fa80210e8220e43da85f101e63db47b881dd0dee2a9c14a83f91f9a372c131835b002207e417c8217121500de053802b005e01d47d085f1006e385203ac0a700ea3e84015802f03fe430c1a381b505d201340be893d02420d6c7968eab062a043a0bec611218a3e84058827a824300bc32c812101263aba090c0b10411029e0798345014d03ee47d8310814f03ec0be802b0cba17940538ff50a12048471983911c5505f601585f10cba07a405b80fb005637dc1918e3281f705f401581210cba243c30980a7004219740ee81eb01f63cb20f5c02101e6197482d41dd81f63d5a0bec65d005607a40ee865d03d205f429141e98506401c21c86290849077601581db0cba008407985f11eda3a2418085b70366416c13a823d1ead076e015817d8042030632e80fa814f03041aa80a682db17c46fb4169878e07a20a0c6f70af504862f8802a81e30df4033816d09762eaa070c03b054205a2053d0ed01e102464258463010e029c64b402b805602442f482270c5e04341ab865d0362178c0be80a5924a181a048c02b0bd23e8401581eb012202dc070409180560244079865d020600ac0f58121007e17a40ed87450e7e20ec428877b023605047a48d4f1e8e02947a2411b81e6197409984e109ba0d0460c81dc814b39c437b8aa71b66004405282fb0cd61a6434d811a83b717a432e85e301e6184c0a08f3c812302440ed4141887200544fd836707da19240a041eb805600fc32e80b701b203ea0f4c8030f99076e32a8ff306ae14140798025067a1b1421f85690d59072e0088024824300fc2e9908d1c3503862e98eb4807f048401f4057914a367a01fc00d00ae0022015c03f00560382049c07b1d5100ae0dd90c300ea1964254802b012637ac6958eab0dfe08aa049c02b0376430c32c81cb01f607ac707402b8376430c03a86590952076c01586b904d6054430e8bb88057076c86180750056081c75f402b837601d4254845d02ee024c015874306a5076e0dd90c303b607b41a3804d03d23894103c093005507b632c804f0a5a0d0428181bb0b72024c18b41eb868e01340f4c43507ea13d41df41e582a21d020edc6b90c1a1d045b7801f1a19038601f90c300ea038475a8ea705d20e4475940e1807e430c03a80e10cb2076c282807b03c9038632c82e91e7a038470c41e59e8e038471041db9f4202c432c8340829b192c0a641a786921712061c23f01850666148841883230fac16641558cae139a044c2c90111049e2df8126819f033c0aa4163a03a107a0a9c5e90d05023e058808e805f077c017414d8bd20642078c0f103b503f627e80fc808b184c022414b92c2157c18241418932024422282830182193c60c81da823b013423a8549101503ee027852c81c3412c2c9406d80362792032c31107462ab201fc65d007e0ed40f680e10606179c06c81b91d6638647a08f131a9a39bc3a2873b10061d6c071841d1dd236c40328013043e01b40a640e393921f32070c03f03da197407980e1023a03ec071850508d6058c211853508560f9a08ec65d076a03cc70582091d4d038e070865d007e07b41da80f301f601340718e231c32184c28c845d0e8a0e242f1886b01b2387c04587f90dee069c41982750af5038e32e83b501e6038c3098389041230ec75e8c371d763ae42a4845d0dee0f9c22888550a2e1fe43ff84d11066217c2bd861f0dae09cc248840f0e2220ba071c65d01c503ee32e811d1c32197407d811d8c26040615b85e281f719741da80e381e6082475940e18cba00fc0f683b501e63cf475a8f491c36184c2f182b7009a412c07d880306b621ac17b82f9220a018413040a181e610143178345086a19741d0817d03c9021626a8480807f07b432e83b501c2382c78e8ea7010a013401f83030bce351c73184c500cb197407984f509fa12040ed84c3049900fe32e83b51d4e382c00f803f029a02840f4403f9e2a19741da84fd007e109423a81eb10ba153c171403f8a0613f478a8ea71c16007c21e803f00ca04747318dab13ca3c62070c65d03da03cc070804d068219741da80f309fa14141c8810101820c0c21c815301c60d3c4d441019d6a3d240428e1a81c31974079834103da083c32e83b509ea13f4281842103d611ec2a78065020205044a680030986052c0708199040d083e14781e9084a10e428184fd09ea19741da843d007e153c4a684c3040f0e4410241e9843e0534211852b0aaa153c0f4414181e6153c0a0894c840b3ad46a784811ce1049e2be8127129907b60798345080a157c21a84fd0cba0e840a981e583ca10840f68631165907b6210821103da17d431485e283db08b431e41e5884a07942f986010bc618ac10841e596e618ec10785dd0c0d076e1f2854f07e5072e00f87e282fb1b2c84e913e82a34354698414784820476078811c828316140e5411d8a9e24aa080c54f050d02161b280fa80cb017c07885bf0336) (ReplayFast.packedGroup 6 0x52a106c1750216083427c806b08ba2d246ef420d80d638aa0bac10b0d7205d20cfc831078905d60ba810b009e067c10684db009e09041168ec506520cbc0b2819d10ee08a2120c1951db200f40538d9a841b013c26d819f041a1e6c7b2420d803e1cec3e182490e9601320cfc06b0bf218442428ec5003e1cfc0008fb30fca067c106417582ea08ae35c810a82eb042c12082471086013c3e9804d02ea093400c822b1d863d8c6ae80a710f63702126c10b0f021b447b1422b90ee08aa123c2470482042c03d848508e600640dd8d2e848f042c27c801f0c2204c41898797009a0e0444282fb0c22013c4408f8b0a6a085c7bc81988483042c1538249009a090411dc19500d6184c1538691009e0ffc10882150abe12ac10b8325098200ec1b5825b0476098c0f187af08361db2120c4f918621e5a11ec329065e06540b2819d1c5108be6fc81951c5908b676381791ec908ae6af822f1d8d08a676181791ec108364878f60840f131c1b282071741079680d83c310e9061617d835b089105d642080aa8217042c02c8e2f030a17e40e484db1c6a3894077854302ea38020c2c10b00b238bc71981851c6a150c0dd8d0d091e37c4194824f042638c410b83971bc1061603583731c49016602c814282c7219c058820c829f007c0c2410b821604b632b83d10656085410986350c6e1abc30184248217042c0a781431ea62d8c0a7814302163b2486f812c829f042c0a1814f02c6150c0f28b630a861e6c0dd82311a6107960dd82311ab1058e0a18f711eb206ec6b3801910822d8c7678881209613e44ae881301de3a2c05590c71edd050e21c90a102860eb459c824f0c620a0a0a1c12f087230642e4828506c209b2085c14f03920a9c30982490216050c4b08b39009a000c10b8313064a157c31e829706d6096c1318601037604bc21384f503c61e5c0f287ac82230ca4088414f823e121430885f90cb604c4377884102c60bec170910f03321c7c29a8b4708ea18e41088217093d01ae08f901d0c220a9c1bf814300d6111a09ac123024104b63068f52822308540968111029e17042948134843f00640be421d8a8a0dea0bac32b16a610440ba87c70e1e2044297893e841f3aac6a48f2d09363cba104c45f2295081e4068f7f16b105b613480de819709ac0b690628157243c05583250636032c11d412182421822102c07b1c29061627c821d030a22020f0c1e1069507b62a4891d15d63ed20f5c4c90771078600c801d1c15076e73184c91e29070639f80011f661f9425784f5084e10ac2b3406580ce0df427888fb00c906c60099020834f1944080419d88fa275a038c31f00e1066e686801f02a105f63a2817c828f00643a290b31006051a0bec813100610e426290a109ea11d42578147889e130c22a826c826700743684127898e201a02bc48300ad046e2a18230813b10f404e410f8992201a07ec5431239039e2648e78817b2e1c2bc40b784d20912053c54308be06dc5f6914a814b150c3c14085807e3c5203ac01f2096437c00088030f8e1d64048406da2063bba02bc06300560b1421480bd03821492024c5f11eed00f6030810a805702dc015885b007a161c015403d8056011401e905f005619740798049068213d40ed90e101fa18bc2f485e3014a043c036805700ea039c7288ed91b363b5c22f84d521ca269c20587e9105608a202bcf571d9a359402b8dcb16de0c4c3e382f906b61bf2036c0851b7239dc6aa8ebb00da3d3a01ec03d009203cc32e80a702363b141c88eae823719740798049007a029c073c65d0645029e7ab8ecd081a3cb2042cf4700ae0c4c27540759d023b147b08dc30046279202bc0751d9901262f8802b008a029c01580f30092438432e862f0bd200fc1a085e309ea03f42e580a5021e039c02b80630a9e25342ad84c306b602146c98eb308be046a042c02b010a117c093848102363532093ce6f023743941a6824708ea0cfa02bc02b01e6438401f85e90cba0d0431785e301fa0294087905f00ae3af474c8d931c8e046c75c40578cba03cc1a084f5010a117c46f8127003642ec02b85110f8621ac7a841279aae34e46a9811b8a9213544d3408599ea360c0428db6821f03cc270813281830d944e840a78be200ac079804921c2197431785e9007e0d042f184f501fa02946a78eb51b6639c400d80f30cba120480c84c30626253417c85350a9e0d6c4e88eea814b17a4111822703621b2c05240a18a920d9448640998a920d947da407186120bd2024c02b008a17c401ec1db01e61974015834109ea03f43748049014206742418b5f085601c483381470a9e05f400b80c1129a066c1ad83770986043c1f882890132031410284090fd23dfc053824504d63a9c01e8e62814f0e446a340718b96049c07980a7121e24ac270807104aa17f408d81e1070a0ad4320419d83b602840f58f3c8143076c024865d01e602820bec0f300c6153c1b6819d030501c632e85e509c20c34346404980561974079834101fa172c09384f50a9a01c4024856309860d6c1bc81a7040a07ac2418b5f1fe2184421585f30c7e0a4c0be824683d735341578eb2834f13ac18d81a7053e00ea053c0f30cba029c060408184d602020f4c27104ea3c4a0eec011110d076e42b802a836f117c7ce891c836b447c21b418187a6070c1e586b482fb)) (q (ReplayFast.packedGroup 6 0xb6001802b09062d7c4c88083005a16c20cec003010e118c42582931462325a0cac49701a1020e0df8b5f0906020a07ec0fd1d05062e07e8e94814f029c2a186a510ee007467e418184f207e4167825882eb17a40ee414f80ce09f41b88aac828b43dc698413190e21a8208fc3650a923e6a08dc543134d042e00e867881ff00841e640fb824a188a078c021003a344a013c463004d03862f88e4081570ffc882408b81de03c2038c64b00e101be0238f16807b077c01e40478db2016201bc03701c2022c01b8e1300b2382c055804701f6383c22c806f0a1103ee0558059006e382c2f889211c29022e0238059006e382c2f888271c29011e02380ab0dde3fc401b8e0f1c26131c0458d7508be269c38c840b0a6a37ec0cf87ea808f02ac5c680371c1a02ac7098ddb008e14d42a28dfb006e0e0406a8204815700dc70b80ab1c1e22d46ed40ab806e385c02c8e0b1bb6150c0238e1302f20784368404780b200dc7058165037a0ebc683403780b200ac07f8f17004239a401b8f210c2602ac07f802b006e3c8430980591e2e008479a80fb1e52042c0d3804d08ba011a085c0ff0056016478b886f005603fc02c8f17006e3c8407d84ef03b2184c32b80a3020e01340c589551d5a06ac0988a7a820319442f58ff481f704044374037805603fc73480591e2e008401b8f350c2202ae7f88bbd0df61cdc7944037805603fc02c8f17006e02ac794886f00420512055c0cf10dd00de01580ff00b23c5c01080ab01fe00ac02c8f1710de03fc01580591e2e0a540108657020e3ab401b80f9009a36bc07780130606042c7e6835b01f640da07fc059023e398c08d80ff02ea3c4c377814f1e3105d60ed8f151cc601ec878885d1e36007c23a87311d4d03fe3088e63076e3c6407f814f853a0dfc7f88163009a02c40308545128a36ac17d897481ff3c4c7318611076e3c642658611076e3fc4058807b1e36041c38e8ea701fe007c1dc804c8237016408f8f1d029e046c78a81db0925046e78e81790236351a0a7cf1d0a86398c78c84cb063206f4404881308ea1f940a7828d084a463478a414fa062351a035c36500d5047e08f86ef004205d4368814e82f317ac0b3411f82ea00844bd811f1fe205d401581d9004226141dc8745109e013440990e9078905d6010817c81ff0e0407f4165a1ee204c18c4157890e3f2a08fc0210056047c0ec8331029f008479790f11cd9052e2a1814380421a92098c1c50301047e01086d10e8a131479c8e6d1026071a088c54309be32aa081c0871faa0b7a080c5e7111501be29a854500de0352051c657020101ae0d58ff880b301ac015805880d700f403580a301c300ac70840a380d600f405186ff01260384197832902ca067479481d90376352c00c90fe81c300f403580a30826024a055cf2903b243fa051c02b003e00f403584731e51024e0158eac80d700f403580930bb6383a049c1c90bf20cac04985db1e5e3c7c10a84db052603bc01b804c812705e42ed8eaa80d7024c051803d00d6081470640a3812600f470b8e0f014637ec0708deb01563852070c04f007a12140ca83291c2e383427582070ca2384a051c03d0126385405182491c1a383c05582051c2d02ae27c845d2295028e01e80931c1e013c6f5832f065205940ce8e13166221dc70b4093807a024c051804d01563abc070861102620c4c00f879717ce3eea070c79b1e7502ae796804f065e12140ca83291e4a05940ce814a81473cb405188431d5d028e0278b31065e0ca479d8165033a21dc79b4093895200f404980a301c2040c0558527041d02ae070801f0ae603bc3cd884101563ce2070c0e11e5e150c0dd82311a91038608f80e11a56046c75840e181de0ca41978165033a25dc3ed40a38952024c01e804d01c2028c0888f2f1d563c7c85f8156822300f4254809301c2255408f81e5009e044208fc4a90cea0ca429340a3832a0a9c3098eb11d56028c03080a71b21038601e809312aa2322049c143007a0384242806b0126047c035817509f2007c83a8313110a0e040e1814f216615d402f84c900ea36020e1cff10aea135a0bac07b1e3d038608f901d090a184432d8143007a01340e1817509d60c6c07083eb06de265c2fb8199074e0e9427789770a6a11fc258855d101217243f2850f054a13e41d6918d1d5505d6026848502ea22c469541e5846234aa0bac1751192047c4aa417589f20134464879712aa0c4c0f2414b9e5a3cec77282071e6d00f6015803c8217017c250896c807b00f40ba814b1be60ca408589610419052e08585db007a05d4085814b049208320a5c175007a08a408582ab045611d40a5820c8457202c00d81bb1a1d08a60ba803d021601ac106c6b91c4d00f60858175041a00f43288643045203ac19484ea807b042c0ba822b041a00f411686b907fe3d6c73e81cd06021a9a116c6b91ebd00f60ba810b032a092401e8ed1009a366428d8e4c845705d4085820d00d61214114c6b91d810836421810a82eb042c35c810b009e136c0ba820d045208ac6fb8e41065213ac32888771c7908ae1068175045208bc085804f047621dc11e8dee845308340ba810b00d6121435c8dee841b08ac085804f09b605d4085820d045238ac72080a7007a35fa114c175041a08a471685430376123c685422989f209240268bc908ea) (q (ReplayFast.packedGroup 6 0x97c1e78043046e00ea03fc01104fe018425d807f0bba0adc047825d02ea06440d5407f80c212ec13f8011020a0774576917f0bc2060404b82db00760dd44c782a90792026c07282f90b96118203bc37d02fe23ec0e7406b86fa03bc033818280c7008400e8d02805b00740118d32804b01ac016806300ee013c0128011001a01fc6c28d1f13d603f203fc06300d601dc0278025001a004401684c9116a37140858d5e80ef018c035802d00563d7c03b8011004a1b3c36a845d05ca21aa03bc02d0056018c1878dbf00ee130c07688ec80ef00b4031806b08be00ac0858d5b001a00943f086d480c701ac016807700c639fc03cc8771d05018e031806b00ee00b401585d3039a124c04c8f6280c7174c015802d00ee073403584931ec6371422f844b0cf21f842a28021003a3b1c77e8e2d1abe018c0068f8c80ef00b4015806b1ebe39f47ad807700f23d6c73e81e11ab501de13190dd07ba0502035c02d0ba63d64035802b1ea601dc07784fb05723bd203bc30f00563d4c2a1802512de00341ad8d5921ee204c43980a720c101ae0158f53039a39ec7aa85431622059423a828f1ab100b6035830f0ba6077c016807f00ee013c01289ab12de0044006831306b6020c4a58217073e021c00e8cf1120a34a43cc8208810f013c4d58349061e25bc1e08025002219440438d8d08be14ec0df8e60810f013c06080248107013c187896f06b600940068263048a3dfc39d801d1a520c3c027896f06b6098c47f407780fe00ac7488077002211740414077861e19440158d8908be020c0018005001a26ac4b78d23078201dc4a58349037e028472d407786b63624131839d048a40243e384750eba01dc62780c51bc6412405f4083861e17b401281fd0d2e098c08f407f9d1600ac742807f001a348400e80c080ff0c3c2f68025082a07f43b080871cb100b6035830f0ca201fc016804f004a26ac4b78011001a0f04041801d013a252c1a488b51a02117c20181bf1a890276027830f12de0d6c13182450ed61f1a041c04f004a003400884c9018219e404e402d80fe01ac0168011010500b603f806b08e6020c002830f12de0d6c006802b003a008c07f8cfb1ada34cc0f68107005a34fa041c04f004901fe035830f0bda174c015807f01060044012841503fa03ac4ae826307f21a94011913b0b5a37c2041c30f01be0014006896f06b603e46e680831acd03e6187800512de0d6c0068543018200744868cf881bf0c3c2f6802b004a10540fe80eb0a6e257413180df1e0a3b3c011811881bf1a9401180df0b7503062a1830f000a25bc1ad873b066221b4053c4c303421b6a03fc06b061e17b42e9802b1ed601fc0088025082a07f430e8eff010f098c238407f80d600ac2e98dc700fe00346b08005061e25bc1ad8083803a044a03fc02b004a105430e8023018101ae043807f00d6020c0538e950be23a4c083803f1c9e349485d845d0f860342053c0830022013c7c084c710ee37a401090fe810700440278f810992026424980831c7d0266008804f1f0221dc01f80991a2a020e01090f080d7021c008807f0ba6020c7438e8b0a8617c47448657020e17a40e48e4b0dee029c6f0815700d60d6c72c80ef03860be41938392814f150c028878302623962041c01101063dbc2a186a50042008c718821b1f01020e008802b099617c40418f71020e17a401f8ecf1ace0ea40b282fb12ba03bc0aa40838996020c198880d0042008c1058f7f082216ec7c0800900be3802043c07f010e029c07c8d8b1d2a062c4018209051613d44c88de481f3131c40388771b19029e07c803f014d03e607484c9100e374a074c4c910ee201c01f809d9a02026600e90f0810f01fc2e980871b0e3a2c2f880991d11021e0438f6f1b9217c47b68099820e00fc89d848a810f17c40438dcd1ee2041c01f8ecf1ace071c5b7807502ca118c13888e501f220e429e80fa810f132c2a1808306622c440b2880d102611d43c4803f00460b4467c81450132109404e8d3c80ff174c04380e9002200ac03f8e911d1a17a40e485f11d1e195c02782c30dee05546f182fb0616040c8268fcb04c60d6c0fc838f05f1040e22e87c70f7e1fb4419882918ea187c335842b082d01fe2e9808701d20044034802b0bd200fc0818cdd1eea337c6b4801d0be23dcc0838ed116de42ec22e804f058643fc3e387c3089e24c40aa8e37099e134c826886b085a0bec23b85bd04de07c403f4103807e1354008802b058603fc87f40e980563d9c7b5803f1ac200743a088710be23da40748eff12ba0e62074c02b020e3b24742803f1ac200743a087c70bd2004402f80ef00a2055471782fb209a01fc131818701d207e2043c02b0ba6021c7b38dcf08be00fc4318d68810f00ac0ec80871b123a4405082710dee396c0a08103107220ec14a875d10021d1c6f18091833a0142043c03f005613540f2845f134e0d3420587e90eb61f0c2c78f7f04e2021c04881250fbd079667d81e1803a1cda0ecc5d3005600fc6e38f6b1ac217c47b481071d922dbc37b8839154d03067b58eff12ba03020e4c5e9060e08e40fd413186ca04c20e3c01d004634d20e2c1071ad5070e185896c837f07bc11a896d007506ae183803a8303017c00882b706fa12ec576817f131e06041e4803a80bb01747c6419f809e3afa041c5430631) (ReplayFast.packedGroup 6 0xffc07d8935213503ee0158e730396360c07d85450a8639545658e78823f39c47398935100d0466308863e821f39bc08c810f1e7904661818d4d0872109c21284f508ea051c412411386b61b7a061c0ef0185042e0158f4b02063d1408583031aa5042e0158f4b02063d142c3821f0179040e01589330fb503f615d83b1070e1eaa07dc45f036e2fb456640f988aa32aa074c7650179038602280bc81bf0c3c3a8403382b60614019401f803e008c05e40d98c421a540f340778bd201dc09082d315f10336111813f0421014e112822301b2084c0fa8053064a0332069c0df00b2274c11180ed01a60c2c06ec227224204d45bd40d380b2174c07c826300b203a407680e1096a274c069822301f60c9415f8329019a037407e84c70206046c6b9410389d211bc6bf8839031d03f602c83510642189441c83370fda0fbc8c640fba242016207cc059044e07da069c0e91c76390402c80d301c203b61878227095a2dec39281cb02d625ba069c05901be12d468a912106260ca46f480d31bf103a607680e901c103b6577805881d30164111865f13a6089c2f49121095a2dec0909011024503760158e2f1c6a34346f8854301b902f605e80e91c3502f605e80ed01c102f62f58ff1087200ac70e8e230a8602f2021c043061e0532076c5e7087200ac70e8ddd0996109423a8b111fe2388a074cddd08ba00ac2c58e1c81c30384074803701c2016470f802f1c7e00ac1818e3702663442074c015004a043470f40e19c62038470f802b01b638fc71b88b51bc9038607480e11af903a602c80e580220432070ce31005638dc1ec880681bf17a402c40db804a00bc01b40d9844a1472069c4f90b85030e02f87bc8183011470d40bf85622dea053c0b105960bbc2f1406586b20162024c0471e2500760328045003a07fc42b804880cb00840118df9020e0382024cd57002e357a013c5f1004a009c06780171eca184c487402780ca00ac0248439014e005c5af82830606009421284a517a218a4318804d05ce37146af80271c59029e0128b5f006d019601285e7002e01944458f268143011401b4065805600bc07a801700ca184c7af4065802e041c0178303038e01946af8e831ec6086409540658cae0094032804d013b27247dd40979d72132c72340938b0e0c0c06c802b02fa3ada031c4931cf200b4878404b9c4200646aa402d831a388a00bc017005a0f7c02585f1004a018c0498097013a14c46894097804a027408381ff01b2195c2c8409380c6012c2f8802b004a024c6b58e39051e129c23a81590099024e015802f004a041c049828f094e11d402681591c7605a46f94093805e343c6b6826b02e6138c3df8d6910660502031c04b0be200bc01280630126025c6b2809d92e6129c02640978606004c0888d6e812700ac7b483031ad5018e0258063005e14c40498303094e110c5e88e008127343468a80130221018e0838657005e00ac03180210126358424c905a81270a5401580250606129c7b58ec9009a25740b040638056119c717404b809617c4017819700c6013c0498d7f02963752049c657020e09ac82d83f9004635ca031c02b004a35ec06183f880970f7c02585f1032e018c6e5830319fd018e0178657020e009403185370536025a031c1ff0606340406c86d08097065c025405d8546036a016c01707be005c017802d00ba013c049879f1f06018c3688d288127215c02e802f16be10ac0cb8d010a860f9a02ec05d00161e6402e85f1005e12946b28d67020e150c89d907080bb215c0cb858719f100b62f880170056024c02e800b038a00b4239405d80160172049c8570125026e3f8809a812700ac0cb8cfa80bb00ac2c38d60809700ac0258cfa8017002c253805d0b59012e01583031b8d005e04e85f1004a00dc00b804b009e3e0c012803716be10ac049801d20b1024e43f8d1a8097009401b8b5f085600ac799857f0126416200bc09d004a00ac01b8b5f0856012c012803710ae009401b8b5f08560ffc00b8051009a028400e881e814333cc2a281b6813b009404e80bf0142007405386ef01821b4479740c1804a161c01b40bf90ae00da053c025006e264427a85871cce3cac87b916c814300dc2c38d48813b00dc01585871e51012e0128037013e08fc6d7845f036e41e42c7804b024a165a04dc7c70f5a09a441e80b68133009402640418eae0102049c0250046024a04bd05b1b59023e18081b280c717c400e802300c6345c2bf8d268117008c245408788be36fa03fc65b0c2a01fc1bf886701620bdc18381f3027501fe185827d12d1010e187813d01da0bac02187050a261b84226836301a600ec11a895080ef17a411a81f905b20482012d05f0049010e32d8379064e0bca012c043004a17b40b74043807e010a035c2b700ed010e2f88025005601fc047804300d6025c2f4808b1fae009403f85f1010e397c0748f0c811703fc7eb8f731ba22794747406b804a023c03f85f10056184c03585e90ba63f5c1688dcb09163dc2035c6130bd2174c7eb8f68808701fc045814f00d6184c5ec82e704f20f3c313803b00860c74178406b8b7e169c0d1806a812f184c012408f808a0092043c545010e1cec1dc87c3123a19b2043c021003a345443b8d108107150c225407780ee04142f0818080ef08cc1be8067011612ec03b85e105ce)))) (q (q (ReplayFast.packedGroup 6 0x13c1fb803c802b011c2f78ff11d0600ac73e8047002a0442027c0991dd100f60158e7c807300f405e400f85662dea004cf15002e3c7a001c04f0072000c00482210c260a9c4b0800f03fa045c12d400f80060a9c2558009044209f4007404f8166000a01cc5e90011003e01d8009017e000a004c0650007000c0308009009a08fc00787d3009d003e035800f00060184004804d0c26011405e80a90a8a042c5e882310876347410e8cf4801f0184050400980c2028411f8009009e0a74031845d0006018401c811e80130a7403180030012118c06887f90f4e20cc13a84b90c46085c2c4400980ce0024007806b00060a74031854319ea08c407040038056000c02c806b08c636d202cc061005601bc001806b1b6a011405e876506063542001c045047e013c22e802b0c2602f4030806f047e013c0588177003235440018db500b2253c4d3890f126902c611f804f00560df4739845d059602f40bb80191aa2000c3098db5034e09d44e7810a80c30184058802b008a02f400c80bb807e3542058c5d3047e11cc0274061847e077c2e98060815b00540044005800a04aa053c005039501c60028070813f001482d409d800a066204dc00512dd025e0028f80810b00144a24081800a404203fc00520390026002800880ef001417b4073817a042c00c851080b3127402c80db006e001432d80731e7e0d7c17d827503cd01ce002809a80c700ac000c0630002174c78e40019cf2018c7a68073017a00046ab80f702f2042a039c58700c73d240158f4d0fb600ac0738f4c80af089c03b40558bd20372025c0f1009500d601580d280070014132400180023d0402b80548003027c02a8001000636ec07c803480ab00640158f4d1e9204940e04003800a000c031402d89960152001c02b060601fa000c0bd0006004c00780151b76355c0168f1d1cf200140008759018e015c8508f4108ea09a428380ad00e60d6c0d48187031205ec779407f9e9a01fc016809c80ff3d340408dbb00fe39e2040c0051f8d01fe2a2807f100627242d9407f8312015c7a082690ebe1e3c3a3807302ba016c06281a90526181405d405780563d3402b83f71de5015e0158f4d0606355c02b89f71d7a006c0be40578c2601ac0d3843906060a0c25b8dbb08c6355c2e98f1d00ae03a2035c0050361018e57e8ef280c3013c022803700c209fc03580631fe501ae0158651126602ac84d4063800a1784129825122ba0022030c037017a018403180190e8a204c401807f00d6092c040845f01a243c473c40819b06226c6dd407f8a8a095c0f58d8280d700ac6cf8e5504ae2794098894e80c701ac68e84c900fe018a035c00500d617640858735024e367a030c005006e01843de404f9e7a013c01580811e861514219829d1dd502060158f431b6603041188d4f007e00ac7a18e71014204cc3998eea809f001479e802b1e8601841328d4f02c610cc040404384623892003c4cb0b3100160278043000a03ac07980b111160214003859e810b025c027802f008603ac00280b1111616d2003c005009e010c07580b11116032400280b11116013c02180070be21682003c097000a001c309812905de097c1318651009e010c07580b11116151c0e985f11dad013e0758043027a013c0424097800a184c09e80ef004a010c075800502e2029c05881050bc6364c3288463012e1a8a077c10d0009029e021813d01d603cc75b80250dfd010e09e80f3008604d40128e73025e001407780b1000e058c30980a70212253c05e81ad1b6904d6021813d000a03cc00381351ce601bc3098129014e1944177801f1e96080c12f41358046010c00280f30162001c44586130252029c32882ef006e097c13185f11d1e16dc7b9412f808604f407780f301323bb2021c0430ca204a600280b11fe9010e24c804f025204bc02182fc825f013c24c8129025e010c81e412f809e1264094800501de02c4265888b004617c41dc8f0282531264027813d01de03cc49a8eeb00863d1c8948fb312e6432c6a7410d825200da021c0050162222a002c005021a013c09a80b1093204ec077812f009e04d424c8eeb1ce2010c6d981891e7a03cc05880050a8e0d940b684691e2a24d41878afb02bd04de2a2843708c61cb2021c04f026a03ac021808589323ad2021c007008604dc021812f009e04d40778f3d1dd600cc0424043825e013c09a80ef09323cf47758e711a9e00cc00d8b6f1e2a1f1c0218f4709f244bc2a98313034a042a021c0ef025e013c09a84991dd63cf46a790cb1f6600cc78a8135025e013c73880ef1dd603cc00282010086042a097c135027a03cc002812f009e3d0a09ec005021b043402341358932013c07580f3002e067c01180ef1dea207c7a941339e2a0a7425484330c262f640d382630216074c738408184620302019c03305da0202019c1df00f600cc4b98d4e8067195c0198eb5003604d40198eb5003609ac09984ff016204ee7f88f48826b3bac077905a8267195c82d413195de042a092cf4d09923d2203dcf4700f63d22091c45d085d047e0158e7308ba0494723811f1cee13e40918acc823f398c01583ff0262360c13a84e3023d04c622e804f02560abc68e412b9f06007c0bb412581f600ac73981071cee0b54091c02b1ce615142a1804d1cf201ec14e8e6e81f700ac739804f08ba) (ReplayFast.packedGroup 6 0x2ac42a840b0a8a1fa405c8d9e8043197c39a806c800b00ac01280010056000c01080251ce6020422e80231b6a11b41388005061e075c0424005800600140158db504e224cc277834d0fbe2af423a864520920462011c0250022029c04b8072804300ac01280ba803b0d6c187809a802f00540158025002e007445a8d83014e24d4249401d8a860094041811b123a042c26187ff00b20c3c1b4885f022601da00bc02b004a005c49a810b003a0bec353401d804a005c08580030056009473986f721ba1fa441582df0af636d413180111301005e0158003004a029c1878db50136117c1ad90e50df90056001802b0012011c78a845d002a01bc01b805116be120c21584070fd21d6c7bf87c3033a03442288dab000214d402e83810c22027200ac04700123b6c015800900de011c78a81db0fb9002600b8002800b08fc001c009000a000c0128029002a184c022801d0be2008c02680a3034e013c7198e891eda150c0108532804700ac00280030052002400a8967003a17c40228023020e050c7194023800a011400a800300120a6c40f801d80560054004801d1ac200140228003004a00dc2f88e851ed2222c04786bc803b00ac0028003002a01140048e2f004200a47b580250c2617c47b480a3023a0a3a00ac303000a000c0228613002a00a407a85f103fe012c3688026802b00ac00280030052009400a804d056e184c022810111162f6401b82630be23a3c7b98f7705060c0432286f701b100560028003008a00a400a81b90009005601585df0cae059c07f8745100617c40718f76801300140158003005211cc01085f10012011400e8e39116a379a004c0030042008c0838015001201146eb4015805601146f94009800600a445a801c800b00241ff8031000a21fc00440058056001479080251e7e03b401580151d8200241ff80051e42009479f803d025a088c7ad81cd09de00fc11380552242356c0a4830b057e04e4392896313120eac06b401580560014790802501323cfa004c02b0012001479080251e7e0ecc7a94009801200540168f3d03763562016c005009217bc0b383b31a990056004802d002a0014004804920be3d62016c0090a86005479e86d90085005600285d300910026002802500fd001600280150065001601680051b7a00cc0ef80470012004a016c1df008e004c2f88033000a0c0c0178d8519ee370c08380cf1b2a00b46e0402f8606077c0238013005e009c0198587022a122a019c02b000a077c02380131b7e00cc71389850f5a00e4246807c8067161c01581df000a3d4c0328047002600cc0118849126100e601580051ea6019401c81df008e004c01980230b46138c7ad8511007900e601581df008e23b4009403380563b040ef8047002600ac2f881071eb900162528033000a00e408380151d7d00e60ef80470026008c002802f00721b447ac4039802a0016015803900663d4c01e81df008e004c011865708ba00146ad821902721fd47ad80710ea615b402082dc807300ac7608107006700ac0ef8047002623b400a81df008e06bc009401580660ffc00a810703be011c009802f0be222d47b2403387fe077c0238013005e005401988b51d8d00ce1ff801503be011c43e80128063005473d40138056077c018801300723d0c01980570a6a10cc2a1838101aa01ea02bc02b002600c401c8e711e8609ac0e987830216194402b4039802609ac02d85870072024c05e865721be015a02dc1070073016c01c810b002609ac2f390a11fe20a0c23a80630c8a1bdc2a18621233a114a02dc02b0072042c009826b094a42846da8e7308ea09dc831403980b6161c01c405b80b6004c328809e80b700ac00986510bd609ac00c805702f235447f880a500c5004e01580031e7e01ac00180311e7a00ac00980031e7e179c08880a0806300ac001803100b63cfc6d8845d0f2239bc0338ee9116a31144c6805f00c61fbc29a888507021ddc17d88190671016e0ef811f00d2018c45a805a80d3016c135865b00f21324034407983be047a034c28100ad016e015805b0ca2196c0858063019639ca02dc26b10a6015e3d687c703ce015c1224031805611940ef800303d201a403c805b0f521fa40f3840b05f624cc018883b0e8e022c05b40318f52079c0f1833b08ca1fa42038623011200c439d405b88ca1d6c7bf882b192e07443498243016e188c7f18495057a0e2c1d8805b05822c3419d8fe480b7119464b82bd092a2ea441f88470f961f5414c911300b610c43f68517081500ce0158f4300663baa029c0530a2a0c2c066808c81433fc4031409986524482003c54706ca001a045c35b0135021e023822704221094318815280ff00dc022848321423c7a03cc02b00063cfc035c10f1b61019e26480fb023d016e3e387ad03aa064c05b80fd00b50196015808680c3066c00d815080b3196c32880630106042a02bc2fb06b601da027c0a31ee100a601480da802b013c00a803d0be200947328e81005e0bfc7418e490046048a027c015004a00f473d8e650bae00bc2498e82801307fc0128009005e3d642f88f57020e022c75f40159cf600f400a8e6f009e39fc03c804f008e088c03f83db110a020401dc0570075013e0768046802b00ac00a8e571cfa15140238227058e2d9c68f8231006900560158015009e18b473d4015802a)) (q (ReplayFast.packedGroup 4 0x4484000400f8002003c00a400b8016003621580868017165c0014007802a0004001812d0132001c005800d1aca34c486b84f91ace150c05a914b101a1dfc231836519f2030c69e400d8006002c04c812d001a3a2472590d709f2006c7458543016a122c8a5880d1b0e1dfc06183651cb100360058099000e1b640968223006a018481888130da2003432f90c709ea10a421383330bd2089c2b28b7a801b04b411180ed00aa02047b7400b805602640038e851d92358400d8b6f0f8e00ac001873b0f861d6c0728dc7036a01d477f80910069001e111800d044a014a002c12d0446089c2f4912103ee0c94185803a800300ac0008015004a0014053810b0022002c7388935000e129c77540078056000c7a185450772001c0de801f1e9211d486b8eb50e623d1a008c025014e00440158d4f1e86042c7388935012e02f400c90150a660ee4427853508663bac1e28ff0800b009400b8d4f000600ac0128db304e244147a18e71026e2d0477580bd000a3d242198195121a007449a4005805600947388acb110a02bc49a82fb0009005e001802b004a36cc138910508da3d0c06f8e71126a13bc09b8195157a3bac7a4888503e63fc2002c3a91d69000600a801700560014012800100422b2c0814021804a0084085830f014e02141ad80670006) (q (ReplayFast.packedGroup 2 0x77c000c003006e161c0004003800202b43028001800200440078015000e003401582c7000a000c01a845d2222039467d40038006165c00584650526191420387e90f8602545b9400b8b4a000a002c0e500062dec14982270bd2088c09680ed0242001431882630852090c00584f50f8e19b44344011802a) (ReplayFast.packedGroup 0 0x90006004c0004003808e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34836 : (runProg 6 (evenMask 217) (s34836,get4 s34836 0) p34836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h37 h50 h51 h54 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34836 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3668,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z942,Z5159,Z942,Z942⟩,⟨Z1723,Z6158,Z1723,Z1723⟩,⟨(R u116 Z2673 116),Z7072,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u99 Z2021 99),Z6346,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2991,(R Z7236 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4850,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1327,Z5671,Z1327,Z1327⟩,⟨(R u99 Z2224 99),Z6730,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3181,Z7450,Z3181,Z3181⟩⟩,⟨⟨Z668,Z5025,Z668,Z668⟩,⟨(R u89 Z1511 89),Z5950,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2385 112),(R Z6903 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z5190,Z1016,Z1016⟩,⟨(R u99 Z1796 99),(R Z6196 u74 74),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7105,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z305,Z4744,Z305,Z305⟩,⟨(R u119 Z1181 119),Z5389,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2071 112),Z6400,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3026,Z7304,Z3026,Z3026⟩⟩,⟨⟨Z542,Z4875,Z542,Z542⟩,⟨Z1394,Z5733,Z1394,Z1394⟩,⟨(R u48 Z2261 48),(R Z6754 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3252 119),Z7505,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z719 u74 74),Z5063,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1549 96),Z5984,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z6934,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3463⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3827,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5243,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u99 Z1853 99),Z6248,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7172,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4767,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1212 32),Z5478,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u97 97),Z6468,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3078 u52 52),Z7336,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z580,Z4912,Z580,Z580⟩,⟨(R u32 Z1430 32),Z5807,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,Z6790,Z2311,Z2311⟩,⟨Z3325,Z7577,Z3325,Z3325⟩⟩,⟨⟨Z765,Z5093,Z765,Z765⟩,⟨(R u96 Z1599 96),Z6044,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),Z6979,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u81 81),Z5270,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u54 (R u37 Z1932 37) 54),Z6302,(R u54 (R u37 Z1932 37) 54),(R u54 (R u37 Z1932 37) 54)⟩,⟨Z2958,(R Z7201 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z401,Z4803,Z401,Z401⟩,⟨(R u89 Z1281 89),Z5591,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2168,Z6644,Z2168,Z2168⟩,⟨Z3140,Z7404,Z3140,Z3140⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4982,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1481,Z5860,Z1481,Z1481⟩,⟨(R Z2345 u101 101),Z6841,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3384,Z7685,Z3384,Z3384⟩⟩,⟨⟨Z894,Z5128,Z894,Z894⟩,⟨(R u96 Z1643 96),(R Z6102 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R Z7043 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3697,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u51 Z954 51),Z5164,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6168,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7081,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R Z1143 u118 118),Z5309,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2038 48),Z6352,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2995,(R Z7255 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z519,Z4859,Z519,Z519⟩,⟨(R u89 Z1337 89),Z5687,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2231,Z6735,Z2231,Z2231⟩,⟨Z3207,Z7472,Z3207,Z3207⟩⟩,⟨⟨Z676,Z5039,Z676,Z676⟩,⟨(R u32 Z1521 32),Z5958,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z6910 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3445⟩⟩,⟨⟨⟨Z147,Z3760,Z147,Z147⟩,⟨Z1021,Z5203,Z1021,Z1021⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6226 u74 74),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2816 119),Z7115,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z318,Z4752,Z318,Z318⟩,⟨Z1188,Z5422,Z1188,Z1188⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨Z3038,Z7308,Z3038,Z3038⟩⟩,⟨⟨Z551,Z4884,Z551,Z551⟩,⟨(R u89 Z1400 89),Z5745,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2275 112),(R Z6763 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7524,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z5067,Z724,Z724⟩,⟨(R u96 Z1559 96),Z6004,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),Z6944,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3491⟩⟩,⟨⟨⟨Z182,Z3832,Z182,Z182⟩,⟨Z1070,Z5256,Z1070,Z1070⟩,⟨(R u116 Z1860 116),Z6268,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7176 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z356,Z4773,Z356,Z356⟩,⟨(R u32 Z1219 32),Z5501,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,Z6488,Z2145,Z2145⟩,⟨(R u116 Z3093 116),Z7355,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4926,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1444 96),Z5813,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u37 Z2315 37),Z6796,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3331,Z7596,Z3331,Z3331⟩⟩,⟨⟨Z774,Z5100,Z774,Z774⟩,⟨(R u96 Z1603 96),Z6052,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),Z6998,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3525⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1101,Z5277,Z1101,Z1101⟩,⟨(R (R Z1971 u101 101) u118 118),Z6311,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7208 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4807,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1292 89),Z5618,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2183,Z6652,Z2183,Z2183⟩,⟨Z3151,Z7411,Z3151,Z3151⟩⟩,⟨⟨Z650,Z4992,Z650,Z650⟩,⟨(R Z1489 u25 25),Z5866,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2350 48),Z6866,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,Z7752,Z3395,Z3395⟩⟩,⟨⟨Z920,Z5140,Z920,Z920⟩,⟨(R u96 Z1648 96),Z6110,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7052 u74 74),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5175,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,(R Z6176 u74 74),Z1755,Z1755⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7088,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R Z1147 u118 118),Z5342,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2047 48),Z6364,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R Z7277 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z529,Z4865,Z529,Z529⟩,⟨(R Z1359 u74 74),Z5707,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2247 48),Z6745,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3223,Z7488,Z3223,Z3223⟩⟩,⟨⟨Z680,Z5053,Z680,Z680⟩,⟨(R u32 Z1531 32),Z5966,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),Z6918,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3451⟩⟩,⟨⟨⟨Z151,Z3764,Z151,Z151⟩,⟨(R u116 Z1025 116),Z5217,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6236,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u119 Z2823 119),Z7134,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4757,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u119 Z1192 119),Z5441,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6440,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3049 u115 115),Z7319,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z562 u67 67),Z4900,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨(R u112 Z2286 112),Z6769,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7549,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z738,Z5071,Z738,Z738⟩,⟨(R u32 Z1574 32),Z6026,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),Z6959,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩⟩,⟨⟨⟨Z187,Z3849,Z187,Z187⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z6290,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7186 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z375,Z4779,Z375,Z375⟩,⟨(R u96 Z1235 96),Z5531,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2153,Z6544,Z2153,Z2153⟩,⟨Z3109,Z7380,Z3109,Z3109⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u96 Z1451 96),Z5834,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2331,Z6811,Z2331,Z2331⟩,⟨Z3339,Z7631,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5106,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z6064,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩⟩,⟨⟨⟨Z267,Z3871,Z267,Z267⟩,⟨(R u54 Z1105 54),Z5283,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6324,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2978,(R Z7217 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z4817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5634,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2187 u74 74),(R Z6714 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3156,Z7421,Z3156,Z3156⟩⟩,⟨⟨Z656,Z5007,Z656,Z656⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨(R u48 Z2360 48),(R Z6884 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3415,Z7768,Z3415,Z3415⟩⟩,⟨⟨Z926,Z5144,Z926,Z926⟩,⟨(R u96 Z1652 96),Z6120,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7058,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5184,Z992,Z992⟩,⟨(R Z1760 u97 97),(R Z6184 u74 74),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u54 Z2749 54),Z7095,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z297,Z4740,Z297,Z297⟩,⟨(R Z1173 u55 55),Z5368,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2061 112),Z6392,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3007 51),Z7294,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z534 u9 9),Z4869,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1383 u25 25),Z5723,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2254 48),(R Z6749 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),Z7498,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z697,Z5058,Z697,Z697⟩,⟨(R u32 Z1535 32),Z5974,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),Z6925,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3456⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨(R u116 Z1030 116),Z5236,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6242,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u119 Z2833 119),Z7156,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z340,Z4761,Z340,Z340⟩,⟨(R u32 Z1203 32),Z5464,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2115,Z6448,Z2115,Z2115⟩,⟨Z3055,Z7329,Z3055,Z3055⟩⟩,⟨⟨Z567,Z4906,Z567,Z567⟩,⟨(R u32 Z1420 32),Z5785,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2304 37),Z6780,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3319,Z7565,Z3319,Z3319⟩⟩,⟨⟨Z747,Z5078,Z747,Z747⟩,⟨(R u32 Z1578 32),(R Z6036 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2465 48),Z6969,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3512⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3855,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1089 u81 81),Z5264,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u54 (R u37 Z1927 37) 54),Z6297,(R u54 (R u37 Z1927 37) 54),(R u54 (R u37 Z1927 37) 54)⟩,⟨(R u113 Z2936 113),(R Z7192 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z380,Z4790,Z380,Z380⟩,⟨(R u96 Z1242 96),Z5558,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2162,Z6566,Z2162,Z2162⟩,⟨(R (R Z3127 u53 53) u57 57),Z7397,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z4957,Z634,Z634⟩,⟨(R u96 Z1458 96),Z5849,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,Z6819,Z2340,Z2340⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5118,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z6092,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R Z7038 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3875,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1122,Z5292,Z1122,Z1122⟩,⟨(R (R Z2002 u35 35) u55 55),Z6342,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2987,(R Z7226 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z475,Z4831,Z475,Z475⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5645,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2205,Z6721,Z2205,Z2205⟩,⟨(R u54 Z3166 54),Z7431,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z664,Z5019,Z664,Z664⟩,⟨(R u89 Z1505 89),Z5895,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2375 112),Z6891,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3424⟩,⟨⟨(R Z932 u81 81),Z5148,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1656 96),Z6132,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2669 116),Z7067,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u51 Z943 51),Z5160,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6160,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2674 116),Z7075,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6347,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z2992,(R Z7237 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R Z1329 u25 25),Z5676,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u99 Z2226 99),(R Z6731 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3190,Z7451,Z3190,Z3190⟩⟩,⟨⟨Z669,Z5027,Z669,Z669⟩,⟨Z1512,Z5951,Z1512,Z1512⟩,⟨(R u112 Z2386 112),(R Z6904 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,Z5192,Z1017,Z1017⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6206 u74 74),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7106,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z308,Z4746,Z308,Z308⟩,⟨(R u119 Z1184 119),Z5397,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2073 112),Z6402,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,Z7305,Z3031,Z3031⟩⟩,⟨⟨Z544,Z4876,Z544,Z544⟩,⟨Z1395,Z5738,Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R Z6757 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7509,Z3260,Z3260⟩⟩,⟨⟨(R Z720 u74 74),Z5064,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1556 96),Z5990,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z6936,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3464⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5247,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6254,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7173 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4768,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1215 32),Z5479,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨(R u116 Z3080 116),Z7340,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z588,Z4916,Z588,Z588⟩,⟨(R u32 Z1431 32),Z5809,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u37 Z2312 37),Z6791,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3326,Z7590,Z3326,Z3326⟩⟩,⟨⟨Z771,Z5095,Z771,Z771⟩,⟨(R u96 Z1600 96),Z6046,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z6980,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3862,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z5271,Z1095,Z1095⟩,⟨(R u54 (R u37 Z1934 37) 54),Z6304,(R u54 (R u37 Z1934 37) 54),(R u54 (R u37 Z1934 37) 54)⟩,⟨Z2959,(R Z7202 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z403,Z4804,Z403,Z403⟩,⟨(R u89 Z1283 89),Z5597,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2170,Z6646,Z2170,Z2170⟩,⟨Z3141,Z7408,Z3141,Z3141⟩⟩,⟨⟨Z645,Z4984,Z645,Z645⟩,⟨Z1482,Z5862,Z1482,Z1482⟩,⟨(R Z2346 u101 101),Z6845,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3385,Z7686,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5133,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),(R Z6104 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7046 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u51 Z955 51),Z5167,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6170 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7082,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨(R Z1144 u118 118),Z5310,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2039 48),Z6354,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2996,(R Z7256 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z520,Z4861,Z520,Z520⟩,⟨(R u89 Z1338 89),Z5692,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u99 Z2232 99),Z6736,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3208 u118 118),Z7473,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z677,Z5040,Z677,Z677⟩,⟨(R u32 Z1522 32),(R Z5962 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2399,(R Z6914 u74 74),Z2399,Z2399⟩,Z3446⟩⟩,⟨⟨⟨Z148,Z3761,Z148,Z148⟩,⟨(R u116 Z1022 116),Z5208,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1818,(R Z6230 u74 74),Z1818,Z1818⟩,⟨(R u119 Z2817 119),Z7116,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z320,Z4753,Z320,Z320⟩,⟨(R u119 Z1189 119),Z5434,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2084,Z6421,Z2084,Z2084⟩,⟨Z3044,Z7310,Z3044,Z3044⟩⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨(R u89 Z1401 89),Z5746,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),Z6765,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7528,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z735,Z5068,Z735,Z735⟩,⟨(R u96 Z1560 96),Z6020,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),Z6946,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3493⟩⟩,⟨⟨⟨Z184,Z3842,Z184,Z184⟩,⟨Z1071,Z5257,Z1071,Z1071⟩,⟨(R u37 Z1873 37),Z6282,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2921 113),(R Z7178 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4774,Z359,Z359⟩,⟨(R u32 Z1221 32),Z5505,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,Z6490,Z2146,Z2146⟩,⟨Z3101,Z7359,Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z4927,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1445 96),Z5814,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2318,Z6799,Z2318,Z2318⟩,⟨Z3333,Z7615,Z3333,Z3333⟩⟩,⟨⟨Z775,Z5103,Z775,Z775⟩,⟨(R u96 Z1604 96),Z6054,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),Z6999,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3536⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R u54 Z1102 54),Z5278,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R Z1972 u101 101),Z6321,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7212 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4808,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1293 89),Z5621,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2184 u74 74),Z6708,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3152,Z7413,Z3152,Z3152⟩⟩,⟨⟨Z651,Z5001,Z651,Z651⟩,⟨(R u89 Z1497 89),Z5868,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2351 48),Z6867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,Z7753,Z3397,Z3397⟩⟩,⟨⟨Z921,Z5141,Z921,Z921⟩,⟨(R u96 Z1649 96),Z6114,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5176,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1756,(R Z6178 u74 74),Z1756,Z1756⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7092,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z294,Z4735,Z294,Z294⟩,⟨Z1148,Z5353,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6374,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3004 51),(R Z7290 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z530,Z4866,Z530,Z530⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨(R u48 Z2248 48),Z6746,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3232 u55 55),Z7489,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z693,Z5054,Z693,Z693⟩,⟨(R u32 Z1532 32),Z5967,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),Z6919,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z1027,Z5224,Z1027,Z1027⟩,⟨(R Z1844 u52 52),Z6238,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 Z2827 119),Z7135,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z329,Z4758,Z329,Z329⟩,⟨(R u119 Z1193 119),Z5453,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6442,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),Z7320,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z4903,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1406,Z5757,Z1406,Z1406⟩,⟨(R u112 Z2287 112),Z6772,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7550,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z739,Z5072,Z739,Z739⟩,⟨(R u32 Z1575 32),Z6028,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),Z6961,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3500⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3852,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1078,Z5261,Z1078,Z1078⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z6292,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 Z2930 113),(R Z7188 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z4782,Z377,Z377⟩,⟨(R u96 Z1236 96),Z5537,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2154,Z6560,Z2154,Z2154⟩,⟨Z3115,Z7381,Z3115,Z3115⟩⟩,⟨⟨Z621,Z4941,Z621,Z621⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,Z6815,Z2333,Z2333⟩,⟨Z3341,Z7645,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5107,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z6074,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),Z7035,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3872,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u54 Z1108 54),Z5284,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1976 u118 118),Z6338,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2979,(R Z7220 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4821,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5635,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2188 u74 74),Z6717,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3157,Z7422,Z3157,Z3157⟩⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨Z1501,Z5874,Z1501,Z1501⟩,⟨(R u48 Z2361 48),Z6885,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3417,Z7830,Z3417,Z3417⟩⟩,⟨⟨Z927,Z5145,Z927,Z927⟩,⟨(R u96 Z1653 96),Z6122,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2666 116),Z7061,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1001,Z5185,Z1001,Z1001⟩,⟨(R Z1761 u97 97),(R Z6186 u74 74),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u54 Z2750 54),Z7097,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z298,Z4741,Z298,Z298⟩,⟨Z1175,Z5375,Z1175,Z1175⟩,⟨(R u112 Z2064 112),Z6394,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3008 51),Z7295,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z536 u9 9),Z4871,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1388 89),Z5724,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2255 48),(R Z6750 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),Z7499,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z706,Z5059,Z706,Z706⟩,⟨(R u96 Z1546 96),Z5976,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),Z6930,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3458⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3817,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u116 Z1031 116),Z5237,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u99 Z1848 99),Z6243,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7157,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4762,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1206 32),Z5473,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2130 u97 97),Z6454,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3056,Z7330,Z3056,Z3056⟩⟩,⟨⟨Z568,Z4908,Z568,Z568⟩,⟨(R u32 Z1424 32),Z5788,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2305,Z6781,Z2305,Z2305⟩,⟨Z3321,Z7566,Z3321,Z3321⟩⟩,⟨⟨Z748,Z5083,Z748,Z748⟩,⟨(R u32 Z1580 32),Z6038,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),Z6970,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3514⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3858,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1090 u81 81),Z5265,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u37 Z1929 37),Z6298,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7195 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z382,Z4794,Z382,Z382⟩,⟨(R u96 Z1244 96),Z5561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,Z6568,Z2164,Z2164⟩,⟨(R (R Z3130 u53 53) u57 57),Z7398,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4964,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1466,Z5852,Z1466,Z1466⟩,⟨(R Z2342 u101 101),Z6822,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3375,Z7670,Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5124,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z6094,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2487 112),(R Z7039 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩⟩,⟨⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1124,Z5293,Z1124,Z1124⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6343,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z2988,(R Z7228 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z478,Z4839,Z478,Z478⟩,⟨Z1307,Z5649,Z1307,Z1307⟩,⟨Z2212,Z6724,Z2212,Z2212⟩,⟨(R u54 Z3167 54),Z7432,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z665,Z5020,Z665,Z665⟩,⟨Z1507,Z5902,Z1507,Z1507⟩,⟨(R u112 Z2376 112),Z6894,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3427⟩,⟨⟨(R Z933 u81 81),Z5152,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1657 96),Z6141,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2670 116),Z7068,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z945 51),Z5161,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6162,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7079,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨(R u48 Z2032 48),Z6348,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2993,(R Z7250 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z517,Z4857,Z517,Z517⟩,⟨Z1333,Z5678,Z1333,Z1333⟩,⟨(R u99 Z2229 99),Z6732,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3191,Z7452,Z3191,Z3191⟩⟩,⟨⟨Z670,Z5028,Z670,Z670⟩,⟨Z1516,Z5954,Z1516,Z1516⟩,⟨(R u112 Z2387 112),(R Z6905 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1018,Z5197,Z1018,Z1018⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z6208 u74 74),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7108,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z309,Z4749,Z309,Z309⟩,⟨Z1186,Z5414,Z1186,Z1186⟩,⟨(R u112 Z2074 112),Z6404,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,Z7306,Z3032,Z3032⟩⟩,⟨⟨Z545,Z4878,Z545,Z545⟩,⟨(R u89 Z1397 89),Z5743,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2273 112),(R Z6761 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z7510,Z3264,Z3264⟩⟩,⟨⟨Z721,Z5065,Z721,Z721⟩,⟨(R u96 Z1557 96),Z5992,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),Z6939,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5248,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1856 116),Z6256,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2840,(R Z7174 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z353,Z4769,Z353,Z353⟩,⟨(R u32 Z1216 32),Z5480,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2141,Z6484,Z2141,Z2141⟩,⟨(R u116 Z3086 116),Z7341,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z590,Z4919,Z590,Z590⟩,⟨(R u32 Z1432 32),Z5810,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 Z2313 37),Z6792,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3327,Z7594,Z3327,Z3327⟩⟩,⟨⟨Z772,Z5097,Z772,Z772⟩,⟨(R u96 Z1601 96),Z6048,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z6981,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z5272,Z1098,Z1098⟩,⟨(R u54 Z1943 54),Z6309,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2962,(R Z7203 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z404,Z4805,Z404,Z404⟩,⟨(R u89 Z1286 89),Z5603,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2176,Z6648,Z2176,Z2176⟩,⟨Z3147,Z7409,Z3147,Z3147⟩⟩,⟨⟨Z647,Z4988,Z647,Z647⟩,⟨Z1486,Z5864,Z1486,Z1486⟩,⟨(R Z2347 u101 101),Z6846,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3393,Z7687,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5137,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z6106,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7050 u74 74),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u17 17),Z5170,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1749,(R Z6172 u74 74),Z1749,Z1749⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7083,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨(R Z1145 u118 118),Z5312,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2044 48),Z6356,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2997,(R Z7275 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z521,Z4862,Z521,Z521⟩,⟨(R u89 Z1340 89),Z5704,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u99 Z2235 99),Z6738,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3210 u118 118),Z7486,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z678,Z5051,Z678,Z678⟩,⟨(R u32 Z1523 32),(R Z5964 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R Z6916 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3447⟩⟩,⟨⟨⟨Z149,Z3762,Z149,Z149⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z1831,(R Z6232 u74 74),Z1831,Z1831⟩,⟨(R u119 Z2821 119),Z7117,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z322 u5 5),Z4754,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u119 Z1190 119),Z5436,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6422,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3046 u115 115),Z7313,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z559 u67 67),Z4896,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u89 Z1402 89),Z5749,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2280 112),Z6766,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7529,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z736,Z5069,Z736,Z736⟩,⟨(R u96 Z1561 96),Z6022,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),Z6949,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩⟩,⟨⟨⟨Z185,Z3847,Z185,Z185⟩,⟨Z1072,Z5258,Z1072,Z1072⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6286,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u113 Z2924 113),(R Z7181 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z372,Z4775,Z372,Z372⟩,⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2150,Z6492,Z2150,Z2150⟩,⟨Z3105,Z7360,Z3105,Z3105⟩⟩,⟨⟨Z616,Z4932,Z616,Z616⟩,⟨(R u96 Z1446 96),Z5815,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,Z6806,Z2327,Z2327⟩,⟨Z3335,Z7617,Z3335,Z3335⟩⟩,⟨⟨Z777,Z5104,Z777,Z777⟩,⟨(R u96 Z1605 96),Z6056,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),Z7000,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩⟩,⟨⟨⟨Z262,Z3869,Z262,Z262⟩,⟨Z1103,Z5280,Z1103,Z1103⟩,⟨(R (R Z1973 u101 101) u118 118),Z6322,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7214 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1296 89),Z5623,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2185 u74 74),Z6710,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3153,Z7416,Z3153,Z3153⟩⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨(R u89 Z1498 89),Z5870,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2352 48),Z6868,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,Z7766,Z3399,Z3399⟩⟩,⟨⟨Z922,Z5142,Z922,Z922⟩,⟨(R u96 Z1650 96),Z6116,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),Z7055,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5178,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1757,(R Z6180 u74 74),Z1757,Z1757⟩,⟨(R u113 Z2725 113),Z7093,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z295,Z4736,Z295,Z295⟩,⟨Z1160,Z5362,Z1160,Z1160⟩,⟨(R u48 Z2050 48),Z6376,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,(R Z7291 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z531,Z4867,Z531,Z531⟩,⟨Z1380,Z5720,Z1380,Z1380⟩,⟨(R u48 Z2249 48),Z6747,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u55 55),Z7491,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z694,Z5056,Z694,Z694⟩,⟨(R u32 Z1533 32),Z5968,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),Z6920,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3811,Z159,Z159⟩,⟨(R u116 Z1028 116),Z5230,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 Z1845 99),Z6240,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u119 Z2828 119),Z7136,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z330,Z4759,Z330,Z330⟩,⟨(R u119 Z1194 119),Z5455,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2110,Z6444,Z2110,Z2110⟩,⟨(R Z3051 u115 115),Z7322,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z4904,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1411,Z5759,Z1411,Z1411⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7551,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z740,Z5073,Z740,Z740⟩,⟨(R u32 Z1576 32),Z6030,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),Z6964,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3505⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3853,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨Z1924,Z6294,Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R Z7189 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z4784,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5540,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨Z3121,Z7382,Z3121,Z3121⟩⟩,⟨⟨Z622,Z4942,Z622,Z622⟩,⟨(R u96 Z1456 96),Z5840,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,Z6816,Z2334,Z2334⟩,⟨Z3351,Z7649,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z6076,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z7036,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3873,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u54 Z1114 54),Z5287,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1977,Z6340,Z1977,Z1977⟩,⟨Z2984,(R Z7224 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z471,Z4828,Z471,Z471⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5636,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨Z3158,Z7424,Z3158,Z3158⟩⟩,⟨⟨Z658,Z5015,Z658,Z658⟩,⟨(R u89 Z1503 89),Z5883,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2363 48),Z6887,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3418,Z7831,Z3418,Z3418⟩⟩,⟨⟨(R Z930 u81 81),Z5146,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1654 96),Z6124,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2667 116),Z7065,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u52 52),Z5186,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1762 u97 97),(R Z6188 u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u54 Z2754 54),Z7100,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z299,Z4742,Z299,Z299⟩,⟨(R u119 Z1178 119),Z5386,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2065 112),Z6396,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,Z7297,Z3009,Z3009⟩⟩,⟨⟨(R Z538 u9 9),Z4872,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u89 Z1389 89),Z5727,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2259 48),(R Z6751 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),Z7500,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z707,Z5060,Z707,Z707⟩,⟨(R u96 Z1547 96),Z5978,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),Z6932,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3460⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3823,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1036,Z5240,Z1036,Z1036⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6244,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7170,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4763,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1209 32),Z5474,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2133 u97 97),Z6456,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3075,Z7331,Z3075,Z3075⟩⟩,⟨⟨Z573,Z4910,Z573,Z573⟩,⟨(R u32 Z1425 32),Z5800,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 Z2306 37),Z6783,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3322,Z7568,Z3322,Z3322⟩⟩,⟨⟨Z749,Z5088,Z749,Z749⟩,⟨(R u32 Z1581 32),Z6040,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),Z6972,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u81 81),Z5266,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u54 (R u37 Z1930 37) 54),Z6299,(R u54 (R u37 Z1930 37) 54),(R u54 (R u37 Z1930 37) 54)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7199 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z391,Z4799,Z391,Z391⟩,⟨(R u96 Z1245 96),Z5583,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,Z6641,Z2165,Z2165⟩,⟨(R (R Z3131 u53 53) u57 57),Z7399,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4969,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1475,Z5857,Z1475,Z1475⟩,⟨(R Z2343 u101 101),Z6826,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3378,Z7671,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5125,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z6098,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2507 113),(R Z7040 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩⟩,⟨⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1126,Z5298,Z1126,Z1126⟩,⟨(R u99 Z2010 99),Z6344,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2989,(R Z7231 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4848,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1324,Z5652,Z1324,Z1324⟩,⟨(R u99 Z2217 99),Z6728,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u54 Z3175 54),Z7433,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z666,Z5022,Z666,Z666⟩,⟨(R u89 Z1509 89),Z5907,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2377 112),Z6898,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3433⟩,⟨⟨(R Z934 u81 81),Z5157,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1658 96),Z6142,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2671 116),Z7069,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u51 Z946 51),Z5163,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6166,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7080,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨Z1142,Z5308,Z1142,Z1142⟩,⟨(R u48 Z2035 48),Z6350,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2994,(R Z7254 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z518,Z4858,Z518,Z518⟩,⟨(R u89 Z1335 89),Z5679,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u99 Z2230 99),Z6734,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3206 u118 118),Z7471,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z671,Z5037,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5956,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),(R Z6907 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3443⟩⟩,⟨⟨⟨Z146,Z3759,Z146,Z146⟩,⟨(R u116 Z1019 116),Z5198,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6224 u74 74),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2815 119),Z7111,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z310,Z4751,Z310,Z310⟩,⟨(R u119 Z1187 119),Z5417,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2076 112),Z6410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z7307,Z3035,Z3035⟩⟩,⟨⟨Z548,Z4881,Z548,Z548⟩,⟨(R u89 Z1399 89),Z5744,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2274 112),(R Z6762 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7511,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z5066,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1558 96),Z6002,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),Z6943,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩⟩,⟨⟨⟨Z181,Z3831,Z181,Z181⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5253,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1858 116),Z6266,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7175 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z354,Z4771,Z354,Z354⟩,⟨(R u32 Z1218 32),Z5499,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2144,Z6486,Z2144,Z2144⟩,⟨(R u116 Z3092 116),Z7342,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z591,Z4921,Z591,Z591⟩,⟨(R u96 Z1440 96),Z5812,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z6793,Z2314,Z2314⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨Z773,Z5098,Z773,Z773⟩,⟨(R u96 Z1602 96),Z6050,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z6994,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1100,Z5275,Z1100,Z1100⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨Z2965,(R Z7205 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z405,Z4806,Z405,Z405⟩,⟨(R u89 Z1290 89),Z5610,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2179,Z6650,Z2179,Z2179⟩,⟨Z3150,Z7410,Z3150,Z3150⟩⟩,⟨⟨Z648,Z4989,Z648,Z648⟩,⟨(R Z1488 u25 25),Z5865,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2349 48),Z6847,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z7751,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5139,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6108,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7051 u74 74),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z5172,Z967,Z967⟩,⟨Z1753,(R Z6174 u74 74),Z1753,Z1753⟩,⟨(R u116 Z2680 116),Z7085,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z292,Z4733,Z292,Z292⟩,⟨(R Z1146 u118 118),Z5318,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u48 Z2045 48),Z6362,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2998,(R Z7276 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z522,Z4863,Z522,Z522⟩,⟨(R u89 Z1342 89),Z5706,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2238,Z6741,Z2238,Z2238⟩,⟨Z3211,Z7487,Z3211,Z3211⟩⟩,⟨⟨Z679,Z5052,Z679,Z679⟩,⟨(R u32 Z1530 32),Z5965,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),Z6917,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3449⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨(R u116 Z1024 116),Z5213,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6234,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u119 Z2822 119),Z7130,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z323 u5 5),Z4755,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1191,Z5439,Z1191,Z1191⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6424,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u115 115),Z7318,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z560 u67 67),Z4897,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1403,Z5750,Z1403,Z1403⟩,⟨(R u112 Z2285 112),Z6767,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7530,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z737,Z5070,Z737,Z737⟩,⟨(R u32 Z1573 32),Z6024,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),Z6952,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩⟩,⟨⟨⟨Z186,Z3848,Z186,Z186⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z6288,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 Z2927 113),(R Z7185 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z374,Z4777,Z374,Z374⟩,⟨(R u96 Z1232 96),Z5511,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨Z3108,Z7361,Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z4933,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1450 96),Z5816,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,Z6808,Z2328,Z2328⟩,⟨Z3337,Z7630,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5105,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z6062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3566⟩⟩,⟨⟨⟨Z263,Z3870,Z263,Z263⟩,⟨(R u54 Z1104 54),Z5281,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6323,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7215 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4816,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1299 89),Z5624,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2186 u74 74),Z6712,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3155,Z7420,Z3155,Z3155⟩⟩,⟨⟨Z654,Z5003,Z654,Z654⟩,⟨(R u89 Z1499 89),Z5871,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2359 48),Z6883,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,Z7767,Z3412,Z3412⟩⟩,⟨⟨Z923,Z5143,Z923,Z923⟩,⟨(R u96 Z1651 96),Z6118,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2558 113),Z7056,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3710,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z989,Z5183,Z989,Z989⟩,⟨(R Z1759 u97 97),(R Z6182 u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u54 Z2748 54),Z7094,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z296,Z4737,Z296,Z296⟩,⟨Z1165,Z5363,Z1165,Z1165⟩,⟨(R u112 Z2058 112),Z6390,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,Z7293,Z3006,Z3006⟩⟩,⟨⟨(R Z533 u9 9),Z4868,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R Z1381 u25 25),Z5721,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2253 48),(R Z6748 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z7494,Z3234,Z3234⟩⟩,⟨⟨Z695,Z5057,Z695,Z695⟩,⟨(R u32 Z1534 32),Z5970,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),Z6922,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3455⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,⟨Z1029,Z5233,Z1029,Z1029⟩,⟨(R u99 Z1846 99),Z6241,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u119 Z2829 119),Z7155,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z336,Z4760,Z336,Z336⟩,⟨Z1195,Z5459,Z1195,Z1195⟩,⟨Z2113,Z6446,Z2113,Z2113⟩,⟨Z3052,Z7325,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4905,Z565,Z565⟩,⟨(R u32 Z1419 32),Z5760,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u37 Z2300 37),Z6779,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3317,Z7564,Z3317,Z3317⟩⟩,⟨⟨Z741,Z5077,Z741,Z741⟩,⟨(R u32 Z1577 32),(R Z6034 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),Z6968,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3854,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1083,Z5263,Z1083,Z1083⟩,⟨(R u37 Z1925 37),Z6296,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7190 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z379,Z4785,Z379,Z379⟩,⟨(R u96 Z1241 96),Z5541,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2159,Z6564,Z2159,Z2159⟩,⟨(R (R Z3126 u53 53) u57 57),Z7395,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z628,Z4947,Z628,Z628⟩,⟨(R u96 Z1457 96),Z5845,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z6817,Z2337,Z2337⟩,⟨Z3352,Z7650,Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5117,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z6090,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),(R Z7037 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3874,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u54 Z1115 54),Z5290,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1992 37),Z6341,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2985,(R Z7225 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z472,Z4829,Z472,Z472⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5637,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2193,Z6719,Z2193,Z2193⟩,⟨(R u54 Z3163 54),Z7427,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z659,Z5016,Z659,Z659⟩,⟨(R u89 Z1504 89),(R Z5887 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2364 48),Z6888,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3420,Z7832,Z3420,Z3420⟩⟩,⟨⟨(R Z931 u81 81),Z5147,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1655 96),Z6130,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2668 116),Z7066,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1015 u52 52),Z5189,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1763 u97 97),(R Z6194 u74 74),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7104,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z300,Z4743,Z300,Z300⟩,⟨Z1180,Z5388,Z1180,Z1180⟩,⟨(R u112 Z2067 112),Z6398,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3022 u57 57),Z7300,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z539,Z4874,Z539,Z539⟩,⟨(R u89 Z1390 89),Z5732,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2260 48),(R Z6752 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3251 119),Z7502,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z717,Z5062,Z717,Z717⟩,⟨(R u96 Z1548 96),Z5982,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),Z6933,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3826,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6246,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7171,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4766,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1210 32),Z5476,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u97 97),Z6466,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3077 u52 52),Z7333,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z579,Z4911,Z579,Z579⟩,⟨(R u32 Z1426 32),Z5801,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2310 37),Z6786,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3323,Z7571,Z3323,Z3323⟩⟩,⟨⟨Z761,Z5092,Z761,Z761⟩,⟨(R u32 Z1582 32),Z6042,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),Z6975,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1093 u81 81),Z5267,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u37 Z1931 37),Z6300,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2946,(R Z7200 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z392,Z4802,Z392,Z392⟩,⟨(R u96 Z1247 96),Z5586,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2167,Z6643,Z2167,Z2167⟩,⟨Z3133,Z7401,Z3133,Z3133⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4981,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1476,Z5859,Z1476,Z1476⟩,⟨Z2344,Z6828,Z2344,Z2344⟩,⟨Z3380,Z7672,Z3380,Z3380⟩⟩,⟨⟨Z883,Z5127,Z883,Z883⟩,⟨(R u32 Z1642 32),Z6100,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R Z7041 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6345,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z2990,(R Z7235 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4849,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1325,Z5658,Z1325,Z1325⟩,⟨(R u99 Z2223 99),Z6729,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u54 Z3176 54),Z7446,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z667,Z5024,Z667,Z667⟩,⟨(R u89 Z1510 89),Z5946,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2378 112),Z6899,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3434⟩,⟨⟨Z936,Z5158,Z936,Z936⟩,⟨Z1712,Z6143,Z1712,Z1712⟩,⟨(R u116 Z2672 116),Z7070,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34836 ok34836)
