import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855139796094808195088) (lf 90117) (lf 90117)) (node (lf 104465417232550) (lf 9372080988917983051816) (lf 104465417232550) (lf 104465417232550)) (node (lf 100344827939109294114897932) (lf 17248206870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 6567788570245471715350) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 9297915701458217795608) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9297996781644673400884) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 1157559257807093828) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775440055) (lf 9002893898167406329882) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 120407194837147) (lf 9371846795140289593372) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 9298140900131284402234) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9150562459341049888920) (lf 7748326142271943819276) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067180253) (lf 9224254840246463135794) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12081004709) (lf 8043744273325080887326) (lf 12081004709) (lf 12081004709)) (node (lf 1515681) (lf 9372081032898448162936) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9076491716680959082510) (lf 17114587295) (lf 17114587295)) (node (lf 3440961) (lf 9076897092324469669996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751668241) (lf 7600833256674315042832) (lf 2751668241) (lf 2751668241)) (node (lf 11879686313) (lf 9298077842039919706156) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 10805788698) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161131920359472) (lf 9224173760060007530518) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295474329) (lf 9371900836136794882072) (lf 14295474329) (lf 14295474329)) (node (lf 105015642742935) (lf 9297996782744185028662) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 17248698450) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306077785) (lf 7231925407792333471780) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230797) (lf 9298140883638609985564) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8043744296414825070664) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 9002812825677532119052) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619870) (lf 9076861031641613434930) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 57727112241189) (lf 6715398561528040243240) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561924391109) (lf 882794047046451212) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 9224173755661961019406) (lf 2105565) (lf 2105565)) (lf 3539291))) (node (node (node (lf 614411) (lf 7896107262643771342864) (lf 614411) (lf 614411)) (node (lf 102266796671155) (lf 7896044228741662457902) (lf 102266796671155) (lf 102266796671155)) (node (lf 122059751022734) (lf 909818394999078950) (lf 122059751022734) (lf 122059751022734)) (node (lf 16309182643) (lf 8707809041183276679190) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671562903) (lf 9371657643955939688476) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 7986667543) (lf 17248977012) (lf 7986667543) (lf 7986667543)) (node (lf 69827243499579) (lf 7231925408891845099558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798350) (lf 8043555122140730982430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 115458116829196) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9224317900536851087428) (lf 3482023) (lf 3482023))) (node (node (lf 3959791627) (lf 8043618178033072422952) (lf 3959791627) (lf 3959791627)) (node (lf 128107132035269) (lf 747686058359308302) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8560235084195285319694) (lf 1908841) (lf 1908841)) (lf 3408249))) (node (node (node (lf 112161729937549) (lf 9298239956233342550032) (lf 112161729937549) (lf 112161729937549)) (node (lf 12148170917) (lf 9371873826633658515502) (lf 12148170917) (lf 12148170917)) (node (lf 16174948557) (lf 1157554858552557618) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 7231871359099246788634) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972878685320454294) (lf 7379517370382741323804) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8254890043) (lf 8855355991966666555450) (lf 8254890043) (lf 8254890043)) (node (lf 5973385289) (lf 9002650696090946486284) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 115459861659686) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270353) (lf 7600959365160463040542) (lf 270353) (lf 270353)) (node (lf 499769) (lf 9372062998708729348180) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 7231799294908138962958) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 9003074068540780544074) (lf 3522845) (lf 3522845))) (node (node (lf 103915460010125) (lf 9150512894450206359592) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 1107963581577830414) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 137448483930126) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473791)))) (node (node (node (node (lf 565253) (lf 6862900443329807499280) (lf 565253) (lf 565253)) (node (lf 104465350049934) (lf 9297942734051098345516) (lf 104465350049934) (lf 104465350049934)) (node (lf 121509793849541) (lf 1157560354231730198) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 8707610882799672016918) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957263) (lf 6715398552731947221016) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 9371873829932193398836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327672045651) (lf 1157540566511796298) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 8707809043382299934746) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119857371906203) (lf 7896134290838605381660) (lf 119857371906203) (lf 119857371906203)) (node (lf 1126004372998078618) (lf 9372026955618059157562) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 90169349013516) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 111062620389426) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3624206375) (lf 8855419026968287068190) (lf 3624206375) (lf 3624206375)) (node (lf 2105505) (lf 2105377) (lf 2105505) (lf 2105505)) (node (lf 778273) (lf 8707601871202370748430) (lf 778273) (lf 778273)) (node (lf 3547567) (lf 9224480056511715786868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 39584029343748) (lf 7600842263873569800208) (lf 39584029343748) (lf 39584029343748)) (node (lf 16174686377) (lf 9371927868729675431980) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898083468) (lf 1157562553523453978) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011597390000) (lf 8707745990788493377558) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14228357272) (lf 9372062965723380514840) (lf 14228357272) (lf 14228357272)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482325) (lf 15570575464) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445145505848) (lf 8560172045895129923620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9371909869724328706120) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 7748515293456293724172) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708849987774) (lf 9224471013028577312818) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 101716168335525) (lf 8855220874082240544808) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839118409) (lf 1157540562351046668) (lf 5839118409) (lf 5839118409)) (node (lf 1777825) (lf 8707745986390446866446) (lf 1777825) (lf 1777825)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 9298059812248247402512) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053390700723) (lf 9371783754641110941742) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965263) (lf 1157554857747251238) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 9224317875248083648534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429659287) (lf 7895963154052764991516) (lf 14429659287) (lf 14429659287)) (node (lf 12416639157) (lf 9371909859828724056118) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1157562559563251828) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140459) (lf 97867675353126) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122606218076311) (lf 7600878300367170224158) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9371909873022863589454) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 9003056020057410568204) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 9003074065242245660740) (lf 3408145) (lf 3408145))) (node (node (lf 3892674570) (lf 9371783751342576058408) (lf 3892674570) (lf 3892674570)) (node (lf 127557309112516) (lf 909805195020738574) (lf 127557309112516) (lf 127557309112516)) (node (lf 66527500509225) (lf 9076743918260092289038) (lf 66527500509225) (lf 66527500509225)) (lf 3539321))) (node (node (node (lf 25840603766799) (lf 5829873772398985314328) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 9150548926545760272430) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 1157562555134066738) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 91269800181786) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029859676187) (lf 8855256896282189807644) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840795) (lf 9150512904345811009594) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 6124994649384040972300) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019261) (lf 129753513033766) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 9298059819944828796958) (lf 1319057) (lf 1319057)) (node (lf 401441) (lf 9150666042126304673878) (lf 401441) (lf 401441)) (node (lf 8523604047) (lf 8707538820807587446798) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 9076897073632771997770) (lf 3490079) (lf 3490079))) (node (node (lf 846773498580074636) (lf 8855392010868080934952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491853515) (lf 1157509776696098838) (lf 128657491853515) (lf 128657491853515)) (node (lf 1117024664621220008) (lf 6125012669280108625942) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 6198790635077291409424)))) (node (node (node (node (lf 1237135) (lf 7895918111459421437968) (lf 1237135) (lf 1237135)) (node (lf 3288702993) (lf 9297996777246626889772) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 882794047985975322) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399415980) (lf 9224119716864478986262) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 97316511015053) (lf 7822320290746845429784) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669491) (lf 9372026952319524274228) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262711230532) (lf 1157554860163170378) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372063017957968232630) (lf 9076843004048964386842) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9150503904843137646664) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 7748380185467472363532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889002893577470046) (lf 8707809056576439468082) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 127005338443943) (lf 9298239963929923944478) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734143692805) (lf 725162012774154252) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 9002758783581515202574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391829))) (node (node (node (lf 1812045835) (lf 9371765723749927010320) (lf 1812045835) (lf 1812045835)) (node (lf 31889461510195) (lf 7600869301964008489006) (lf 31889461510195) (lf 31889461510195)) (node (lf 6375989323) (lf 1157552658589745188) (lf 6375989323) (lf 6375989323)) (node (lf 16846332147) (lf 9224254824853300346902) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 6862900449926877265948) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7822347328837284118582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401683) (lf 1126027460996972648) (lf 5973401683) (lf 5973401683)) (node (lf 136905641238745) (lf 9076707901557701165092) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 7600815249972386922526) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 9298276015816687157320) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 9076680866765797359628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 9002920942854914785348) (lf 1056889) (lf 1056889))) (node (node (lf 828759099802173604) (lf 7379517376979811090472) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 704584) (lf 17248124940) (lf 704584) (lf 704584)) (node (lf 1925351) (lf 9224254820455253835790) (lf 1925351) (lf 1925351)) (lf 3375473))) (node (node (node (lf 2804103266384421666820) (lf 9371864802941729341456) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 64324987412517) (lf 9298059828740921819182) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 1107976778603741222) (lf 7583965257) (lf 7583965257)) (node (lf 68177774944308) (lf 9003074039953478221846) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 118209782210711) (lf 6862963500321660567580) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 9298276005921082507318) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 6051171644292049518604) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578660539) (lf 8560172046994641551398) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122608365592719) (lf 9297978755151535980574) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 134149814779916) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 9076897070334237114436) (lf 3408153) (lf 3408153))) (node (node (lf 3020201997) (lf 8043681228427855724584) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 945844441963970574) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 9076842997451894620174) (lf 136905372803303) (lf 136905372803303)) (lf 3441021))) (node (node (node (lf 351306060776202250) (lf 8043483061248158040088) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 16443154597) (lf 9150666020136072118318) (lf 16443154597) (lf 16443154597)) (node (lf 6040485971) (lf 945863682545041476) (lf 6040485971) (lf 6040485971)) (node (lf 66528440148023) (lf 8707664928194223816730) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673615371) (lf 7896044218846057807900) (lf 32437673615371) (lf 32437673615371)) (node (lf 103916399648923) (lf 9371900854828492554298) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885015) (lf 7748308127873434304524) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 137450094542886) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 24191940468740) (lf 7896134291938117009438) (lf 24191940468740) (lf 24191940468740)) (node (lf 1564849) (lf 9372062999808240975958) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9224047654872394416142) (lf 14967070927) (lf 14967070927)) (node (lf 3522863) (lf 129756465823826) (lf 3522863) (lf 3522863))) (node (node (lf 1062952877763625100) (lf 9150548923247225389096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 1157522970835828758) (lf 42336231399437) (lf 42336231399437)) (node (lf 137454793089226) (lf 8707556839604143472662) (lf 137454793089226) (lf 137454793089226)) (lf 7822104113566684741648)))) (node (node (node (node (lf 1677860869) (lf 7600815242275805528080) (lf 1677860869) (lf 1677860869)) (node (lf 7583703057) (lf 9150485875051465343020) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 945844442769276954) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 8707664925995200561174) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 9371846792941266337816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322675) (lf 7896044233139708969014) (lf 135802505322675) (lf 135802505322675)) (node (lf 14832804051) (lf 1157559258209747018) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 7748380198661611896868) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958028) (lf 9298122869240100470812) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107757) (lf 9298086864632337252424) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139035) (lf 9076545758776975998988) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002893308837950) (lf 9224317890641246437426) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 12282355879) (lf 9372080983420424912926) (lf 12282355879) (lf 12282355879)) (node (lf 41786274258948) (lf 738678858970333196) (lf 41786274258948) (lf 41786274258948)) (node (lf 2105567) (lf 7748434229762512535566) (lf 2105567) (lf 2105567)) (lf 3359063))) (node (node (node (lf 122891) (lf 9150422809263519252496) (lf 122891) (lf 122891)) (node (lf 102816619602099) (lf 7896026214343152943150) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439694991) (lf 1157559255659610148) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 9002920917566147346454) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9371873831031705026614) (lf 3825655833) (lf 3825655833)) (node (lf 7986667603) (lf 1108015261510713452) (lf 7986667603) (lf 7986667603)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 52228882882575) (lf 8855193846986918133790) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 9002920912068589207564) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 8707809066472044118084) (lf 2105593) (lf 2105593))) (node (node (lf 1044936280432255142) (lf 9297978760649094119464) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 598085) (lf 725162012908371982) (lf 598085) (lf 598085)) (node (lf 16577798375) (lf 111060204470286) (lf 16577798375) (lf 16577798375)) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 8855391997673941401616) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 7896134300734210031662) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 909824992068845618) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 137449020801046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774806) (lf 7822203199355556839452) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 9150485882748046737466) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951382) (lf 7748272099076415275020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372081034555501134010) (lf 9076680881059448520742) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 9298122900026426048596) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 9224470992137856385036) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 9076743951245441122378) (lf 3391773) (lf 3391773))) (node (node (lf 90673421238059478307602444) (lf 9371864816135868874792) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 49483124137994) (lf 9529729038) (lf 49483124137994) (lf 49483124137994)) (node (lf 136905372803273) (lf 9076861011850404134926) (lf 136905372803273) (lf 136905372803273)) (lf 3359103))) (node (node (node (lf 13892722831) (lf 7600770210677578252312) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508531) (lf 9372062977818008420398) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605361377491) (lf 1157554859760517188) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672231) (lf 7748515301152875118618) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 405340461017030666) (lf 7896107269240841109532) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 138001528610995) (lf 9298122885732774887482) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 9076473701182937939980) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 8707746006181656166450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98967590600869) (lf 8043735266125826129950) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548465) (lf 9298276025712291807322) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 8559982882616152113166) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 9076897078030818508882) (lf 3424567) (lf 3424567))) (node (node (lf 4228243495) (lf 9371927866530652176424) (lf 4228243495) (lf 4228243495)) (node (lf 59928551661581) (lf 1157540563022135318) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9224065673668950442006) (lf 62129722466349) (lf 62129722466349)) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 81924) (lf 9297861653864642740240) (lf 81924) (lf 81924)) (node (lf 96768768655502) (lf 7600842279266732589100) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912724082885) (lf 1157559254720086038) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 7231871356900223533078) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973581) (lf 9371702677753190219800) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258023) (lf 7527172400960118521908) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1157560357318737988) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 9076680874462378754074) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073885339) (lf 8043699236229295472668) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 9371927876426256826426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 84671790792716) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 7748542335944778924082) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 8855401012569777553438) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 88520082333708) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 9224065669270903930894) (lf 778333) (lf 778333)) (node (lf 3473729) (lf 9224480052113669275756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899151889) (lf 7895981161854204739600) (lf 4899151889) (lf 4899151889)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 17248239642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279994892218925104) (lf 7453367393773962166294) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14295670937) (lf 9298239960631389061144) (lf 14295670937) (lf 14295670937)) (node (lf 135802505322663) (lf 9371783759039157452854) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368581) (lf 1157559258746617938) (lf 14564368581) (lf 14564368581)) (node (lf 66528305946681) (lf 7453286336677250744356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12684861581) (lf 9371927859933582409756) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 8855401035659521736776) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 9076599801972504543244) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118619838) (lf 9224434984231558283314) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7046766631) (lf 7379481348182792060968) (lf 7046766631) (lf 7046766631)) (node (lf 13691846853) (lf 1157532865769537548) (lf 13691846853) (lf 13691846853)) (node (lf 1810593) (lf 7453367389375915655182) (lf 1810593) (lf 1810593)) (lf 3375457))) (node (node (node (lf 1155085) (lf 8043681215233716191248) (lf 1155085) (lf 1155085)) (node (lf 1089973376620331187) (lf 8043618181331607306286) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1712209) (lf 1157536166049300518) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 115458787917846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985504407) (lf 6715371533333206204444) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 8043744286519220420662) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 17248993398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69277555056698) (lf 7748434242956652068902) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 86441664369572614550765582) (lf 7379481342685233922078) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855392031758801862734) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 9002956940865608237068) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795))) (node (node (lf 3959808011) (lf 8855274917277769089064) (lf 3959808011) (lf 3959808011)) (node (lf 128107668906181) (lf 801729253887852558) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 8707809036785230168078) (lf 66528037642313) (lf 66528037642313)) (lf 3424633))) (node (node (node (lf 112161730035853) (lf 9372026932528314974224) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702322573477) (lf 8855392014166615818286) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 17248436274) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 7748380193164053757978) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 4228341811) (lf 9298077849736501100602) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 9076437672385918910476) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 9002956955159259398182) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 7896107270340352737310) (lf 1319071) (lf 1319071)) (node (lf 499745) (lf 9372081013107238862932) (lf 499745) (lf 499745)) (node (lf 6376054863) (lf 7453160223793056235534) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 9224434997425697816650) (lf 3359007) (lf 3359007))) (node (node (lf 130304812884133) (lf 9298086847040151207976) (lf 130304812884133) (lf 130304812884133)) (node (lf 129207314800843) (lf 1107974028549603342) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 9076897040647423164430) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 7379409277394614468624) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 9371765739143089799212) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 747686059164614682) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 91269531746326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957261) (lf 7600842268271616311320) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 9371900851529957670964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 1044946175029739594) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 115459056353306) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 981886983952629915) (lf 8855364982673246896156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 9298276008120105762874) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 6567788564747913576460) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872510601273245884) (lf 9002920932959310135346) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3624255527) (lf 9150566932148176764958) (lf 3624255527) (lf 3624255527)) (node (lf 9445588753034933305504) (lf 141303619682337) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 90169483231246) (lf 761945) (lf 761945)) (lf 3391821))) (node (node (node (lf 39585103085572) (lf 7895990169053459496976) (lf 39585103085572) (lf 39585103085572)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 747687708901818404) (lf 1695823) (lf 1695823)) (node (lf 1153054011328954544) (lf 107762206408726) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14228553880) (lf 9372080980121890029592) (lf 14228553880) (lf 14228553880)) (node (lf 9076653869361651925158) (lf 9298059833138968330294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 17248878696) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955257345633878072) (lf 107763145932836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044242358287) (lf 6420223629252828135454) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 9150666034429723279432) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 8560172032700990390284) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 7748542345840383574084) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402149) (lf 9150368779262130241576) (lf 128104447402149) (lf 128104447402149)) (node (lf 5772001352) (lf 1044923633632083980) (lf 5772001352) (lf 5772001352)) (node (lf 2105553) (lf 107761669537806) (lf 2105553) (lf 2105553)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 9371846788543219826704) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 7600959373956556062766) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 11141390374) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 127553416003606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782161559) (lf 8043537106642709839900) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9371927874227233570870) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 1157562559697469558) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067163835) (lf 9002812839971183280166) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 105014032031887) (lf 7822239229252087496734) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9298140911126400680014) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 9076842996352382992396) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9076861041537218084932) (lf 3440913) (lf 3440913))) (node (node (lf 3892690954) (lf 7527172394363048755240) (lf 3892690954) (lf 3892690954)) (node (lf 127557845983428) (lf 909815644944941070) (lf 127557845983428) (lf 127557845983428)) (node (lf 65978214719528) (lf 9224317870850037137422) (lf 65978214719528) (lf 65978214719528)) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 6715317487938654404632) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9298122879135705120814) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 909834887673495620) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9076545766473557393434) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397643) (lf 9297978754052024352796) (lf 32437539397643) (lf 32437539397643)) (node (lf 8254873651) (lf 9298086856935755857978) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 6567716507153875517452) (lf 8120901657) (lf 8120901657)) (node (lf 68727731888189) (lf 9076861025044543668262) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1351717) (lf 9371846796239801221150) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 9298239994716249522262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 82472901722126) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 9224471026222716846154) (lf 3522847) (lf 3522847))) (node (node (lf 1062952877965025444) (lf 9298113868637915480104) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128657491869899) (lf 738678859641421846) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846266603) (lf 7231817313704694988822) (lf 16846266603) (lf 16846266603)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1368207) (lf 8043492064049366286352) (lf 1368207) (lf 1368207)) (node (lf 7583703085) (lf 9371783753541599313964) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 1157532866709061658) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 7231925400095752077334) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697059469) (lf 7896107267041817853976) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 9298276004821570879540) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 13557309514) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150697582724241866934) (lf 9224434971037418749978) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237069837) (lf 8855392004271011168284) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 8560036924712169029644) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577470014) (lf 115460666966066) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12282306727) (lf 9372026940224896368670) (lf 12282306727) (lf 12282306727)) (node (lf 46734412128261) (lf 1157507577001721868) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827037) (lf 9076545759876487626766) (lf 1827037) (lf 1827037)) (lf 3424597))) (node (node (node (lf 106507) (lf 7379535378184181071888) (lf 106507) (lf 106507)) (node (lf 3624304691) (lf 7379517380278345973806) (lf 3624304691) (lf 3624304691)) (node (lf 5302214671) (lf 1062939682818326564) (lf 5302214671) (lf 5302214671)) (node (lf 16443662547) (lf 7748542320551616135190) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 7896134305132256542774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587159) (lf 1157562558757945448) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 8707809048879858073636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 7822176178857304195102) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 9372062992111659581512) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 9224254819355742208012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 9076707919149887209540) (lf 1056881) (lf 1056881))) (node (node (lf 8560118009301034123428) (lf 7822239234749645635624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 704590) (lf 1157559254048997388) (lf 704590) (lf 704590)) (node (lf 1990887) (lf 7748542316153569624078) (lf 1990887) (lf 1990887)) (lf 3408241))) (node (node (node (lf 2804103272981491433476) (lf 7896134284241535614992) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 11363464596172608782372) (lf 9371846805035894243374) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436416017) (lf 1125991177113255974) (lf 5436416017) (lf 5436416017)) (node (lf 65978550091828) (lf 9224434968838395494422) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 14429905047) (lf 7527046286976412385308) (lf 14429905047) (lf 14429905047)) (node (lf 12416622745) (lf 9372062982216054931510) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 6567680478356856487948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138005018534075) (lf 8707745999584586399782) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8191210140627843104918) (lf 9371765731446508404766) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 9372062995410194464846) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 135249326424076) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 9224471022924181962820) (lf 3424537) (lf 3424537))) (node (node (lf 7315234853) (lf 8855337967672552390696) (lf 7315234853) (lf 7315234853)) (node (lf 50033081294923) (lf 1044923633766301710) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 9224416950041839468558) (lf 136904835915977) (lf 136904835915977)) (lf 3473789))) (node (node (node (lf 351306061715726346) (lf 6420178589958019465240) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 9002857885867424759972) (lf 9298239972726016966702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6040502355) (lf 1044942876494856260) (lf 6040502355) (lf 6040502355)) (node (lf 69826975031351) (lf 97866870046746) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859659787) (lf 8043618171436002656284) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001394393267) (lf 8043744288718243676218) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 8707538819708075819020) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 7453367409167124955186) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 28589986979844) (lf 9298086841542593069086) (lf 28589986979844) (lf 28589986979844)) (node (lf 1564833) (lf 9372081014206750490710) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 6567734522651896659982) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 9224435001823744327762) (lf 3391797) (lf 3391797))) (node (node (lf 8707709976289488437388) (lf 9298122875837170237480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 882794047717539862) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 84672461881366) (lf 1941613) (lf 1941613)) (lf 7895891089861657165840)))) (node (node (node (node (lf 4899086341) (lf 8855193839290336739344) (lf 4899086341) (lf 4899086341)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 1157540563290570778) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 97866601611286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936845490254913678) (lf 9371864807339775852568) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 1157560357721391178) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 8707610890496253411364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361549) (lf 9371909845535072895004) (lf 10537361549) (lf 10537361549)) (node (lf 8389107741) (lf 9371873840927309676616) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 7231925394598193938444) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 8707908135768241799218) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1035927981531660455) (lf 7379472340983537303592) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 46184320770052) (lf 747686058225090572) (lf 46184320770052) (lf 46184320770052)) (node (lf 1826977) (lf 8707664921597154050062) (lf 1826977) (lf 1826977)) (lf 3424599))) (node (node (node (lf 5033287691) (lf 9371783738148436525072) (lf 5033287691) (lf 5033287691)) (node (lf 133602945179827) (lf 9150404811357684154414) (lf 133602945179827) (lf 133602945179827)) (node (lf 122059751022794) (lf 1125990077601628196) (lf 122059751022794) (lf 122059751022794)) (node (lf 16577880243) (lf 9076707893861119770646) (lf 16577880243) (lf 16577880243))) (node (node (lf 47281013456919) (lf 8043492070646436053020) (lf 47281013456919) (lf 47281013456919)) (node (lf 8120639543) (lf 7896161326730020814902) (lf 8120639543) (lf 8120639543)) (node (lf 5839151127) (lf 1157560360003092588) (lf 5839151127) (lf 5839151127)) (node (lf 69827377979483) (lf 134151425392676) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431767) (lf 9297915704756752678942) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 9371927886321861476428) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 9076707888363561631756) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 115461874925636) (lf 2105585) (lf 2105585))) (node (node (lf 1044936280432255140) (lf 9371765736944066543656) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7047094345) (lf 1157507577135939598) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 9002920913168100835342) (lf 15638257831) (lf 15638257831)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 9298113855443775946768) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622771) (lf 8855364992568851546158) (lf 12416622771) (lf 12416622771)) (node (lf 16174948559) (lf 945853789087875122) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 9224470997635414523926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393367) (lf 7895990175650529263644) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 9298059835337991585850) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 8559928838321111941132) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 9224254833649393369126) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270367) (lf 9150422816960100646942) (lf 270367) (lf 270367)) (node (lf 516153) (lf 9371909876321398472788) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 9224479999337111142412) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 9224317903835385970762) (lf 3440925) (lf 3440925))) (node (node (lf 97318390243469) (lf 7822347321140702724136) (lf 97318390243469) (lf 97318390243469)) (node (lf 49483258355722) (lf 10805690382) (lf 49483258355722) (lf 49483258355722)) (node (lf 136905372803241) (lf 9224434964440348983310) (lf 136905372803241) (lf 136905372803241)) (lf 3383707))) (node (node (node (lf 11745353871) (lf 7895918115857467949080) (lf 11745353871) (lf 11745353871)) (node (lf 34638307680295) (lf 9372080992216517935150) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130461395) (lf 13154656324) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 8560172040397571784730) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 405355854179819530) (lf 8043681221830785957916) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 138001528610971) (lf 9371909862027747311674) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 9224047653772882788364) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 107764085456946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98967590600869) (lf 8855392005370522796062) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548449) (lf 9372063002007264231514) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 8707556835206096961550) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 9224480037820018114642) (lf 3522871) (lf 3522871))) (node (node (lf 3154436111) (lf 9298239969427482083368) (lf 3154436111) (lf 3154436111)) (node (lf 59929625468941) (lf 1044923634303172630) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792233005) (lf 6125057705276382412822) (lf 68726792233005) (lf 68726792233005)) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 106501) (lf 6198817656675055681552) (lf 106501) (lf 106501)) (node (lf 104465417232526) (lf 7895990184446622285868) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323595) (lf 1107967979624341526) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 7748380190965030502422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 6862963498122637312024) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258007) (lf 9371846808334429126708) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 1126007669787672644) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 9224254827052323602458) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073901723) (lf 9371864809538799108124) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261210) (lf 9150666026733141884986) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195859) (lf 6125057699778824273932) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345131228) (lf 8560199075189475590194) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724216359) (lf 9298122870339612098590) (lf 30239724216359) (lf 30239724216359)) (node (lf 1450145) (lf 141302814277665) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 7231862345302922264590) (lf 778329) (lf 778329)) (node (lf 3506497) (lf 135256305746036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282961) (lf 7379481334988652527632) (lf 4899282961) (lf 4899282961)) (node (lf 16174686381) (lf 9298122878036193493036) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 1157559254988521498) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 7748515298953851863062) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670941) (lf 9372026936926361485336) (lf 14295670941) (lf 14295670941)) (node (lf 135802505322647) (lf 7896107283534492270646) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443449557) (lf 1157560358258262098) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950943288) (lf 97867541135396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832345229) (lf 9372026939125384740892) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 9150548940839411433544) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 9224173754562449391628) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 134152364916786) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7046766629) (lf 7822203205952626606120) (lf 7046766629) (lf 7046766629)) (node (lf 14228717765) (lf 909815644810723340) (lf 14228717765) (lf 14228717765)) (node (lf 1777873) (lf 7748515294555805351950) (lf 1777873) (lf 1777873)) (lf 3408225))) (node (node (node (lf 15944059559941) (lf 8855337954478412857360) (lf 15944059559941) (lf 15944059559941)) (node (lf 133053122248883) (lf 9150422825756193669166) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465229) (lf 945847192018108454) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 9002956946363166375958) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 7600815248872875294748) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 8855401025763917086774) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 17249026170) (lf 135804250415315) (lf 135804250415315)) (node (lf 68177976049722) (lf 8560090982201348735014) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 87421577519247) (lf 8043591150937750011934) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 9150548944137946316878) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9076743917160580661260) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076843027138708570180) (lf 3547567) (lf 3547567))) (node (node (lf 3892690988) (lf 9150422822457658785832) (lf 3892690988) (lf 3892690988)) (node (lf 1044953874766045380) (lf 882794047180668942) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642281) (lf 115458251046926) (lf 66528037642281) (lf 66528037642281)) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 9372062961325334003728) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154611) (lf 9298113871936450363438) (lf 16443154611) (lf 16443154611)) (node (lf 16174948553) (lf 1157559256599134258) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 8560036932408750424090) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 17044376608779) (lf 7896026204447548293148) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341787) (lf 9371864826031473524794) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 9224011624975863758860) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 9076743931454231822374) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 8043681222930297585694) (lf 1319069) (lf 1319069)) (node (lf 1056829) (lf 9298140915524447191126) (lf 1056829) (lf 1056829)) (node (lf 8523604055) (lf 7748308128972945932302) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 134153975529546) (lf 3408159) (lf 3408159))) (node (node (lf 130303739076749) (lf 9371873823335123632168) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 1157562552718147598) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080992019110232232) (lf 9224470993237368012814) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539327)))) (node (node (node (node (lf 4630618117) (lf 7526983229984559317008) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 7527109346167288709164) (lf 3288719401) (lf 3288719401)) (node (lf 112713566560397) (lf 801729254693158938) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 9002758787979561713686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5436219409) (lf 9371765728147973521432) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407757334) (lf 9371909858729212428340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200349672429731908) (lf 1157552661139882058) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9372063017957968363734) (lf 9076743924857162055706) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 119859250954395) (lf 9298086840443081441308) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124077) (lf 9372062984415078187066) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 7231871351402665394188) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 9076707909254282559538) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100617059377319) (lf 9298140884738121613342) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 725157614727577612) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 7231871352502177021966) (lf 729169) (lf 729169)) (lf 3457357))) (node (node (node (lf 39585103151108) (lf 9371756716550672252944) (lf 39585103151108) (lf 39585103151108)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 882795697723179044) (lf 5436465227) (lf 5436465227)) (node (lf 9445818463007429755056) (lf 9002893895968383074326) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14228553884) (lf 6346391615862070296604) (lf 14228553884) (lf 14228553884)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 1157559260223012968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554793) (lf 8560199067492894195748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870935) (lf 6862945487022662680606) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 9298239987019668127816) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 107761535320076) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 8560199085085080240196) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289445) (lf 9297942731852075089960) (lf 128104984289445) (lf 128104984289445)) (node (lf 5772001352) (lf 1157554856002420748) (lf 5772001352) (lf 5772001352)) (node (lf 1712289) (lf 9002893891570336563214) (lf 1712289) (lf 1712289)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 7600977371862391160848) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 8855337970971087274030) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 17248337958) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9076843001849941131286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 9297915703657241051164) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 5534662810227242549260) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 9076599816266155704358) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122606218076303) (lf 7896026205547059920926) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9371927887421373104206) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 9076861010750892507148) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 135253084520516) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 127557846040777) (lf 909805198712061966) (lf 127557846040777) (lf 127557846040777)) (node (lf 61579698176040) (lf 8707908115977032499214) (lf 61579698176040) (lf 61579698176040)) (lf 3391869))) (node (node (node (lf 43433863553039) (lf 6862891440528599253016) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9371909855430677545006) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 945863679390810145) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 7231925402294775332890) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029725442059) (lf 9371765730346996776988) (lf 50029725442059) (lf 50029725442059)) (node (lf 67623924949019) (lf 9371873833230728282170) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 7231799293808627335180) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366109) (lf 134151559610406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29140078338053) (lf 8043699237328807100446) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564861) (lf 9372026971011221946454) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9002686725987477143566) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 9224480033421971603530) (lf 3457325) (lf 3457325))) (node (node (lf 1062946280693858444) (lf 9371900844932887904296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 1157516373765963798) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7748326147769501958166) (lf 15906726091) (lf 15906726091)) (lf 6715299469142098378768)))) (node (node (node (node (lf 1368215) (lf 6715371526736136437776) (lf 1368215) (lf 1368215)) (node (lf 3288670225) (lf 7527172396562072010796) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 909815645750247450) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 7453286328980669349910) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114910844559501) (lf 8855337958876459368472) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015642841255) (lf 9372062981116543303732) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368595) (lf 17248632906) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957162926262) (lf 135250265948186) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020239958042) (lf 9371900838335818137628) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107765) (lf 8855365006862502707272) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 8707610877302113878028) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 9002956961756329164850) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127005875314855) (lf 9298275992726942973982) (lf 127005875314855) (lf 127005875314855)) (node (lf 46184589230149) (lf 725164211797442572) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827033) (lf 7231925395697705566222) (lf 1827033) (lf 1827033)) (lf 3473749))) (node (node (node (lf 5033271307) (lf 7896044212248988041232) (lf 5033271307) (lf 5033271307)) (node (lf 3892740147) (lf 7600878309163263246382) (lf 3892740147) (lf 3892740147)) (node (lf 12322848423588720623630) (lf 1157554857613033508) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16443662515) (lf 8707773012386257649686) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836387863) (lf 7600770212876601507868) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 9150512902146787754038) (lf 3825655861) (lf 3825655861)) (node (lf 6376054867) (lf 17248911468) (lf 6376054867) (lf 6376054867)) (node (lf 9445854497302006923448) (lf 115459727441956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52231030431771) (lf 7895963155152276619294) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9372081006510169096264) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 7748542315054057996300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 9224281871739832057924) (lf 2105599) (lf 2105599))) (node (node (lf 1044931881915957412) (lf 8855256902879259574312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 1107974028415385612) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 8560199055398266290190) (lf 1990891) (lf 1990891)) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 9298086833846011674640) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 9298077843139431333934) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965201) (lf 1157562554328760358) (lf 7583965201) (lf 7583965201)) (node (lf 68177573347380) (lf 134150485868566) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 963870386419859607) (lf 8043555121041219354652) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9372080996614564446262) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068054) (lf 7231763265011608305676) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 138004481663163) (lf 107763280150566) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191210140627843104910) (lf 7379535385880762466334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9372081009808703979598) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 137448349712396) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 9224480030123436720196) (lf 3490073) (lf 3490073))) (node (node (lf 7315234829) (lf 9298059825442386935848) (lf 7315234829) (lf 7315234829)) (node (lf 50032947060747) (lf 1157552657113350158) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835915945) (lf 129751902421006) (lf 136904835915945) (lf 136904835915945)) (lf 3506557))) (node (node (node (lf 10671497359) (lf 6715326495137909162008) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1157552660737228868) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277286588502) (lf 9224173762259030786074) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 50031738740763) (lf 9297996768450533867548) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393243) (lf 8855401027962940342330) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 82472767504396) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 7748515314347014651954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 28590255415300) (lf 9371873817837565493278) (lf 28590255415300) (lf 28590255415300)) (node (lf 2105535) (lf 9298239996915272777818) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 7231817309306648477710) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 135254024044626) (lf 3424565) (lf 3424565))) (node (node (lf 1433647) (lf 9371909852132142661672) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 909815645481811990) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 9002704744784033169430) (lf 68727060930637) (lf 68727060930637)) (lf 5829873768000938803216)))) (node (node (node (node (lf 4899151877) (lf 6420241635954756255760) (lf 4899151877) (lf 4899151877)) (node (lf 11879702697) (lf 7600977387255553949740) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 1044923634571608090) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 9002812831175090257942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845490254913676) (lf 7896134288639582126104) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135801968418983) (lf 8855274924974350483510) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916741) (lf 1126010968322555978) (lf 14295916741) (lf 14295916741)) (node (lf 66528440295513) (lf 91270471270436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684861595) (lf 8855419025868775440412) (lf 12684861595) (lf 12684861595)) (node (lf 12685107381) (lf 9298113886230101524552) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 7748434228663000907788) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 127555295051826) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 9150359772062875484200) (lf 1384489) (lf 1384489)) (node (lf 46184589205508) (lf 1157516373094875148) (lf 46184589205508) (lf 46184589205508)) (node (lf 1810649) (lf 97866064740366) (lf 1810649) (lf 1810649)) (lf 3359067))) (node (node (node (lf 221195) (lf 7600959357463881646096) (lf 221195) (lf 221195)) (node (lf 133603213615283) (lf 9297978763947629002798) (lf 133603213615283) (lf 133603213615283)) (node (lf 999913480378728590) (lf 801732001794506790) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315731) (lf 9224281846451064619030) (lf 16846315731) (lf 16846315731))) (node (node (lf 47282624069655) (lf 8855148809891132719132) (lf 47282624069655) (lf 47282624069655)) (node (lf 3825639465) (lf 8855392018564662329398) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1126029660020228204) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 135250937036836) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664234464075638292494) (lf 6862963501421172195358) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 9372026965513663807564) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 9224281840953506480140) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 9002956971651933814852) (lf 3416479) (lf 3416479))) (node (node (lf 3959808045) (lf 7379535391378320605224) (lf 3959808045) (lf 3959808045)) (node (lf 860233) (lf 725164211931660302) (lf 860233) (lf 860233)) (node (lf 16577781927) (lf 9076707889463073259534) (lf 16577781927) (lf 16577781927)) (lf 3539313))) (node (node (node (lf 94568470151309) (lf 9371900831738748370960) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 9150512897748741242926) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 1044932980890206258) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 90170288537626) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563877015) (lf 9297942725255005323292) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 8707502790911056789516) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 111061815083046) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270365) (lf 9297996769550045495326) (lf 270365) (lf 270365)) (node (lf 516145) (lf 9371927890719907987540) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 5682272792713718054926) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 127556905664586) (lf 3473693) (lf 3473693))) (node (node (lf 130304007577765) (lf 7896134297435675148328) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 17248141326) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 134149948997646) (lf 132506789159081) (lf 132506789159081)) (lf 3408255))) (node (node (node (lf 13892837519) (lf 8043492068447412797464) (lf 13892837519) (lf 13892837519)) (node (lf 34638307680279) (lf 9371765743541136310324) (lf 34638307680279) (lf 34638307680279)) (node (lf 133055269994707) (lf 17248583748) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672183) (lf 8707745992987516633114) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 405355854314037258) (lf 8855337961075482624028) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 138001260109979) (lf 8855419042361449857082) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564270233) (lf 6125012663782550487052) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 9002893911361545863218) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11544101029) (lf 9298113863140357341214) (lf 11544101029) (lf 11544101029)) (node (lf 2105533) (lf 9372063014101892137072) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 84671925010446) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 129757942218856) (lf 3375425) (lf 3375425))) (node (node (lf 11142112670088899641358) (lf 9372026945722454507560) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114947140) (lf 1157554856673509398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68177238007852) (lf 7231862349700968775702) (lf 68177238007852) (lf 68177238007852)) (lf 7895909104260166680592))))) (node (node (node (node (node (lf 303109) (lf 6346391609265000529936) (lf 303109) (lf 303109)) (node (lf 855780697969049742) (lf 8855220876281263800364) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082829) (lf 1107974029086474262) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 8560036930209727168534) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473615) (lf 7895981166252251250712) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 9371864822732938641460) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995625029) (lf 945866983227408458) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310323383) (lf 111061009776666) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 102265185861787) (lf 7822347314543632957468) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126003273486450842) (lf 9298239979323086733370) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694859) (lf 7748371178268217606156) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 8707773027779420438578) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3087335463) (lf 9371909846634584522782) (lf 3087335463) (lf 3087335463)) (node (lf 2105521) (lf 141303082745889) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 7748371179367729233934) (lf 778321) (lf 778321)) (node (lf 3522881) (lf 137455329034356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899282969) (lf 7527055287578597376016) (lf 4899282969) (lf 4899282969)) (node (lf 11879653521) (lf 9298140892434703007788) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898132620) (lf 1125988427864424474) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 8560172038198548529174) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12080873624) (lf 9298275989428408090648) (lf 12080873624) (lf 12080873624)) (node (lf 135801968320663) (lf 8855337975369133785142) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 1157554862176436328) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950812216) (lf 7453367401470543560740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 9372062967922403770396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 9298122893429356281928) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 7453367388276404027404) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061709118423230) (lf 137450899849266) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 97318121824421) (lf 7895990182247599030312) (lf 97318121824421) (lf 97318121824421)) (node (lf 14228750533) (lf 945844441829752844) (lf 14228750533) (lf 14228750533)) (node (lf 2105561) (lf 8560172033800502018062) (lf 2105561) (lf 2105561)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 9150485859658302554128) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053390684339) (lf 9297996778346138517550) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465225) (lf 1157552658723962918) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 9076743922658138800150) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 7822176177757792567324) (lf 12282175639) (lf 12282175639)) (node (lf 8120639513) (lf 9298122883533751631926) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 1157560360539963508) (lf 119311441748119) (lf 119311441748119)) (node (lf 69277487677498) (lf 8707664934791293583398) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 105014032031895) (lf 7379517371482252951582) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 9298122896727891165262) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 127552744914956) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 129755526299716) (lf 3383707) (lf 3383707))) (node (node (lf 3087368202) (lf 9297996775047603634216) (lf 3087368202) (lf 3087368202)) (node (lf 118761216090308) (lf 1157532865903755278) (lf 118761216090308) (lf 118761216090308)) (node (lf 62129453998121) (lf 9002956941965119864846) (lf 62129453998121) (lf 62129453998121)) (lf 3506553))) (node (node (node (lf 1171471) (lf 9372080975723843518480) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 9371900848231422787630) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 1125997774183022642) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 8707610884998695272474) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 32437673631771) (lf 8043600157037493141532) (lf 32437673631771) (lf 32437673631771)) (node (lf 8254906427) (lf 8043708259921224646714) (lf 8254906427) (lf 8254906427)) (node (lf 8120901705) (lf 6051207673089068548108) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 127554489745446) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319065) (lf 8855337962174994251806) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 9371927891819419615318) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 8559964868217642598414) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 135253487173706) (lf 3440927) (lf 3440927))) (node (node (lf 130304812884109) (lf 7896161319033439420456) (lf 130304812884109) (lf 130304812884109)) (node (lf 128656686547147) (lf 725164212468531222) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117020816129196200) (lf 9224480000436622770190) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 5829855753602429288464)))) (node (node (node (node (lf 4630814725) (lf 7822131135164449013776) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 8043618180232095678508) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629963) (lf 1157522971104264218) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416012) (lf 9076545764274534137878) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 82209907429036952849072140) (lf 8043618169236979400728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 9371927873127721943092) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262711230546) (lf 1062960573539254346) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968363702) (lf 9224317877447106904090) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119859250970779) (lf 7896161312436369653788) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124061) (lf 8855355999663247949896) (lf 4094124061) (lf 4094124061)) (node (lf 104575551798932480008470554) (lf 7453232280287582666764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827243728959) (lf 9224281861844227407922) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 11745435815) (lf 9371927861033094037534) (lf 11745435815) (lf 11745435815)) (node (lf 46734412161093) (lf 1157503178955145228) (lf 46734412161093) (lf 46734412161093)) (node (lf 663585) (lf 91268994875406) (lf 663585) (lf 663585)) (lf 3359055))) (node (node (node (lf 1006739467) (lf 7379517363785671557136) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 9372080991117006307372) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465167) (lf 909817295487451172) (lf 5436465167) (lf 5436465167)) (node (lf 16577896691) (lf 9076680872263355498518) (lf 16577896691) (lf 16577896691))) (node (node (lf 116560313417880) (lf 6715326497336932417564) (lf 116560313417880) (lf 116560313417880)) (node (lf 9076626847213796245654) (lf 9371864823832450269238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1108013062487457896) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 111061680865316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915351) (lf 7379454321087469649950) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298010295745849426076) (lf 9372026963314640552008) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675210) (lf 9002893890470824935436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 111063828348996) (lf 1056893) (lf 1056893))) (node (node (lf 128105521160357) (lf 9371729708147047514152) (lf 128105521160357) (lf 128105521160357)) (node (lf 639048) (lf 10805673996) (lf 639048) (lf 639048)) (node (lf 9445732885817342951584) (lf 9076680867865308987406) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297))) (node (node (node (lf 1623439588072972435460) (lf 7896125277042280857616) (lf 1623439588072972435460) (lf 1623439588072972435460)) (node (lf 64325524299827) (lf 9150485876150976970798) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 1157559255793827878) (lf 5436448785) (lf 5436448785)) (node (lf 68177774944340) (lf 129752439291926) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14429708439) (lf 9371702679952213475356) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 5682236762817187397644) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578791611) (lf 9224173768856100552742) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 122608365592727) (lf 8043600158137004769310) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325175) (lf 9150666037728258162766) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 9224434963340837355532) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 137452107808836) (lf 3490065) (lf 3490065))) (node (node (lf 7315267629) (lf 7896107275837910876200) (lf 7315267629) (lf 7315267629)) (node (lf 1044953874766045380) (lf 1157536164438687758) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 65977744687144) (lf 127552879132686) (lf 65977744687144) (lf 65977744687144)) (lf 3416479))) (node (node (node (lf 43433863667727) (lf 7895909108658213191704) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 9298140893534214635566) (lf 16443220149) (lf 16443220149)) (node (lf 5772050515) (lf 945863684692525124) (lf 5772050515) (lf 5772050515)) (node (lf 69827109511223) (lf 7748434236359582302234) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 8254873627) (lf 8043735281518988918842) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 7453160222693544607756) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 135251071254566) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 28590255439909) (lf 9371864810638310735902) (lf 28590255439909) (lf 28590255439909)) (node (lf 1564857) (lf 9298276023513268551766) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9076473702282449567758) (lf 14967070935) (lf 14967070935)) (node (lf 3457327) (lf 127557442535506) (lf 3457327) (lf 3457327))) (node (node (lf 1062952877965025420) (lf 8855401018067335692328) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 801729254424723478) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 8559982887014198624278) (lf 16846250187) (lf 16846250187)) (lf 7600743184681767469072)))) (node (node (node (node (lf 11141300366) (lf 7379454313390888255504) (lf 11141300366) (lf 11141300366)) (node (lf 7583703081) (lf 7896107278036934131756) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 1157536165243994138) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399170220) (lf 7748434234160559046678) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 936836693155233932) (lf 9298059816646293913624) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015642841239) (lf 7379535399074901999670) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330785989) (lf 1098989370558283850) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372058511608756486326) (lf 7231871364596804927524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736280076) (lf 8855401011470265925660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 9150512912042392404040) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 91268860657676) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893577273406) (lf 9076743938051301589042) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 15503532199) (lf 9372062969021915398174) (lf 15503532199) (lf 15503532199)) (node (lf 378344154973380612) (lf 1157509776025010188) (lf 378344154973380612) (lf 378344154973380612)) (node (lf 1827025) (lf 7453286324582622838798) (lf 1827025) (lf 1827025)) (lf 3490133))) (node (node (node (lf 1812062219) (lf 8043618164838932889616) (lf 1812062219) (lf 1812062219)) (node (lf 3892756531) (lf 7822239238048180518958) (lf 3892756531) (lf 3892756531)) (node (lf 114912858300559) (lf 17248321572) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 111060741341206) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 7822131141761518780444) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 9298086854736732602422) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470487) (lf 1157559260491448428) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 127554355527716) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696838159) (lf 8043537107742221467678) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 9371873843126332932172) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 111060070252556) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 8560235113882099269700) (lf 2105597) (lf 2105597))) (node (node (lf 1044936279962468516) (lf 9150404808059149271080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 1157562552583929868) (lf 7047028805) (lf 7047028805)) (node (lf 16242262246) (lf 8707773007988211138574) (lf 16242262246) (lf 16242262246)) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 9371873810140984098832) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 9371864819434403758126) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 882803394304573490) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 135249997512726) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101206) (lf 7453124193896525578252) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9372081034555501134042) (lf 9002893904764476096550) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8191210140627843072142) (lf 7896044219945569435678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 8855401042256591503444) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 9076897039547911536652) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 115462277578826) (lf 3375389) (lf 3375389))) (node (node (lf 59926403915789) (lf 9371846801737359360040) (lf 59926403915789) (lf 59926403915789)) (node (lf 42886054371338) (lf 1157554856136638478) (lf 42886054371338) (lf 42886054371338)) (node (lf 128108608430249) (lf 9003074035555431710734) (lf 128108608430249) (lf 128108608430249)) (lf 3539325))) (node (node (node (lf 11745239183) (lf 6862900447727854010392) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 9298276001523035996206) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361361107) (lf 1062957275004371012) (lf 133605361361107) (lf 133605361361107)) (node (lf 65978684325942) (lf 7453367395972985421850) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 50031738707979) (lf 9371783744745506291740) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 9150548933142830039098) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 9002686724887965515788) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 8560172053591711318066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 7896161313535881281566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 9372026973210245202010) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 7748326143371455447054) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 137453047332946) (lf 3359031) (lf 3359031))) (node (node (lf 3288719399) (lf 9298140890235679752232) (lf 3288719399) (lf 3288719399)) (node (lf 59929625468997) (lf 1157536164975558678) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930605) (lf 9076491721079005593622) (lf 68727060930605) (lf 68727060930605)) (lf 6420169578360718196752)))) (node (node (node (node (lf 4899282949) (lf 6862963493724590800912) (lf 4899282949) (lf 4899282949)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 1062938033081122842) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132188794928) (lf 9076599807470062682134) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12147990681) (lf 9371873814539030609944) (lf 12147990681) (lf 12147990681)) (node (lf 135801968418967) (lf 9150422830154240180278) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416787) (lf 1157554860700041298) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295481) (lf 9076545771971115532324) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832345243) (lf 9150566931048665137180) (lf 14832345243) (lf 14832345243)) (node (lf 12685107373) (lf 9371900862525073948744) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 97865930522636) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578693311) (lf 129754318340146) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 2751782949) (lf 9297933724652820332584) (lf 2751782949) (lf 2751782949)) (node (lf 117111747322053) (lf 801729253753634828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 9002812826777043746830) (lf 1810641) (lf 1810641)) (lf 3391835))) (node (node (node (lf 5033385995) (lf 7822320286348798918672) (lf 5033385995) (lf 5033385995)) (node (lf 133603213631667) (lf 7600896323561772761134) (lf 133603213631667) (lf 133603213631667)) (node (lf 999913480378728590) (lf 882796797234806822) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315699) (lf 8560235088593331830806) (lf 16846315699) (lf 16846315699))) (node (node (lf 47282624118807) (lf 9297870667660967264284) (lf 47282624118807) (lf 47282624118807)) (node (lf 3825639449) (lf 9298113876334496874550) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 1157562559026380908) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 137449960325156) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798358) (lf 7527046288075924013086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9372062994310682837068) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 8707809035685718540300) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9076743947946906239044) (lf 3449251) (lf 3449251))) (node (node (lf 3154485259) (lf 7600896320263237877800) (lf 3154485259) (lf 3154485259)) (node (lf 7047028805) (lf 738678859104550926) (lf 7047028805) (lf 7047028805)) (node (lf 135255501365414) (lf 9224281842053018107918) (lf 135255501365414) (lf 135255501365414)) (lf 3375481))) (node (node (node (lf 112160656195725) (lf 9298122862643030704144) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058227) (lf 9298086850338686091310) (lf 12685058227) (lf 12685058227)) (node (lf 14027432137) (lf 1157552659529269298) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 6567788572444494970906) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139161) (lf 8043591149838238384156) (lf 14564139161) (lf 14564139161)) (node (lf 4094124083) (lf 8043699252721969889338) (lf 4094124083) (lf 4094124083)) (node (lf 5973401625) (lf 78074720927756) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 8707809049979369701414) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270361) (lf 9371783745845017919518) (lf 270361) (lf 270361)) (node (lf 516129) (lf 9372026969911710318676) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 6567716508253387145230) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 9224416983027188301898) (lf 3490077) (lf 3490077))) (node (node (lf 130304007577741) (lf 8855364989270316662824) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 1157559254183215118) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835670185) (lf 135249460641806) (lf 136904835670185) (lf 136904835670185)) (lf 3441023))) (node (node (node (lf 927837191354318991) (lf 8855193843688383250456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65425170161715) (lf 8043618184630142189620) (lf 65425170161715) (lf 65425170161715)) (node (lf 133055538430163) (lf 1098986072023400516) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775440087) (lf 107762474844186) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 102815008792731) (lf 9150485866255372320796) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 9150566947541339553850) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711884953) (lf 7231817308207136849932) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 9076680887656518287410) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12080971941) (lf 9371900839435329765406) (lf 12080971941) (lf 12080971941)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 9002704740385986658318) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 135255768875116) (lf 3408193) (lf 3408193))) (node (node (lf 855780697969049742) (lf 9372062974519473537064) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344237589254090412032012) (lf 10066599958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68177036410924) (lf 90170020102166) (lf 68177036410924) (lf 68177036410924)) (lf 8043483056850111528976))))))
set_option maxRecDepth 524288 in
private def p32073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16641be83750146029444688ed211a0c1429a8aa3159603bc35f8c28a0ff17ac2da87350e722b4c39b8ad50b560e241c3838306fa0dd43238649158229f405180a504e609244468305211a41fc04e81bb106200844dd508d8e6a1ce456984eb02be1cdc56a88ed0a8a0c6c07181150eb21cf43d2873b159e1cac2d58389070e42343028aaf00be113404d859100f201d455c856b12a5423639d87370e6a16ac2d383870706185c843841f079e06ec556802713751db62f580430be61cd439c8ad30e762b3c39b8ad506fa0dd40b581e514160604109831903b209843b683010e822a8c3ae90890c8e2b0405180a5111a23b40af908b8a8a0462844ccc905d63192843d07f0086170439a873915a61cdc56a873b0e56282c3088617063216c42da83ed083e17841da9081210a198433180a3014a2234476815f058e13ac2a286ab02323fc43e05085990230e4841c00f0731420639a873915a61cdc56a85a70c8e41a4560507f8e6a1ce4569873715aa1cec2d585a1070e0df40f486110c2e16c42da85ed0bc210941cf86611582191c83d507d975a074461a507b97661cd41c3837d187207a40e88a0aa0e318f483850798c7e0bf4124507780760f5a504c635141141d617e8106a0e7046c0a28108a0e31cdc39a86d70a563e5a837c38706ea005400881fea0db1cd42be85aea0d708840bb81b08ab71cc426e855b0b2141a622f9050942f285c08c5067837206dc1108180a0cb1664220415586ea16640aa50638c760aa2830c5910e2a094c3d1505f8ee6095a82ec4ab0155416e4b08530a0b30e7c05650578c7e0912439c06d00d621ca82ac6310b6d414e10d81eea0a30e7c1e34a4b88b215c48248a4b0b5e0f74827c4f5074d4136142823697472e845d1838aa0970e7c2a784248c5b1cec31650498a8e15241d3487990f201a444550478efe0daa822c2750465292e22c843c92c311ec23e863d0a69250e4b0806d00d6250a4b0c96100d2292a15ac2b506d5410e0bb81ba9ffb1a3c31c84d08d2b3ff434646918d2216cc34a504185520ac481fc63b048d40f63a287aea0731cfc3e14a178b221d643e787a48a6f26ec1a089a0866714dc19944b3942e286439884b28667156c81c422f866608ba81dc1650aae016c093503989b611b42c8848d0f4a40de3e787908f571d0c3d585908fb30dac7fa82b58efa094e3ed87d8845f0c2c15a822f06d6094c3b987cf0efd40d627d86b4a06717ac30a503185f20a54817c63f049140b62ef86b69ff33fe43b6502b8bd6184a814c221064a05dc0f450278bde108a812c1672002169c1c55023883e07aa810c11904ae1d6c3e28774a03f18dc2db501d82ee406e1928272a03316ec2db5017873e0f3a80ac5eb0b6d404e1339011835205fa803c0a7200e02b2807c17f201b0b5c803500b839a071a804c261048d401e27c9000a00b0984053500382ce13f4070500182ce03827ffc19302fd3ff62de80169ff70b5c070471986363fca25bc72d0aca1c62259c4b7096616427fcc7b90eb93fde39685690e313fd639687189fe71cbc2a2836b02321dfc7f8c7cf0eb13fbe399862106d61edc3dc87829fdb1cbc39985fc9fd7127423f4fe98c72120207ec00101f93f9e31d85b68f331f6c3cc4a558f621e3e3ed878e940f09c40c049c58e6e281c52a49c3870e0dd410049bd8e761ce44e289bd0b86270a7e1c6391f853f960fa81869fc700e47f0c1fb03953f7e130817e9f9f1cec39c8fce9fbb04ac07e4fdb88660f6a7ecc73b0e7217847ebc3b5075d2b3639d87390b8e17245664fcf8b8e17245b44f9d89720eca7cbc7370e6a0df41ba8f9d1f2e1b7436b863f05fd3f0600781749f2f3e5c7e08f9d0b6e18fc6314fb18c7e16da7cbcfb11f2e32827e5c73b0e6e3f2a7e2c40d074d3e5e7ce87370e6a16cc36c8fc50b4216647d885310e723e7c16e85031846330401e84710906122c7e78c7d074e10347cb4fd58b7212e46634fd3891611c27e2cf9d0e6e1cd42d98fc49fa312e42394fc780962eb27e0cfb11f8e18c431b8fc118363f446524fc19f8230946638fd185d23ef27e0cfc9030608b41ba838305563f027e7c73b0e6e32d47e58c7c9f83140c39c873704663f042384fcd8cda11ca7e5c40b0c1d3f261418cc29f8f08b47ce87370e6a3f161be837505fe1b627d8cf9d0e6e1cd431e85271f621b627e1c7390e6a0e0c1ba868d0d1e13341544fc18c9619345684fbf8b56169c1e385e89f7b0a0c11b4fbb84a208d27dcc49d01593ece39c8737093e19827d8c2dd0a061cec39b837d06ea0bfc611803d1f62183c65a8fb31f6f07340e44fb3984600f47d981c89f6b12741d34fb383a63e8461b4fb1992a3ebe1f68faa9f5b16e46614a798ce629e27d5c04107b13e9e3388b5294131ce439b82630cc5281e39d87371412281a7d2c3ef07b13e767ce85b50b623e947d34fa985d208da7d3c73b0e7206240ce85e3034632aa7d2c7390e6a3e8e13a868f19860a0c1248c6294131cec39b85f90bf629ca503ca090bea281a7cec5ef0bd632541be837505fe308c01f82dd196a07247ce81cd1f4309840c04f9f84ca198a7cec1c91f37074c61b4f9982f630da7cbcbb11f2b07540e44f938082072a7c8cc23007a072a518c7390e6e28c452e864914bd3e3e346829f09a13e362de868e9f17114410b85c70c41) (ReplayFast.packedGroup 6 0x4c04d4a0b89d6426a4ddc38706fa07a24a9c38706fa07aa446c111039a17dc0238065175920c61c38605870606e209dc13b00861cd44a9888d15922ab42d58389070e008c851413b8e6a1cec5678ac9155a114439c8ad30b861cdc56a8831141617dc39582130c461edc3a087a90f061ed439f87530f661cf43ac8acb0c0a32dc3248a7d12a62234163815f1376139c05280d9027623b2418c7350e762b3c39c8ad315922ab42e186050e6e2b541c3837d20be192453e8831155e17d465381eb21131cec39c81770bd1417e39a8acb0e762b3c302873715aa32dc2fa8aaf10631cd44a9888d15922ab401190991061254e4dd87350e762b3c39c8ad315922ab42e184e70c0a1cdc56a872b070e0df485290890146028453e88ed062a0b0435589530f8207cc39e816b20bd42264dd87350e722b4c39b908915a9429656589bb0e6a1cec567873915a6181439b8ad5141617dc65b90898c924222565c9bb0e6a1cec567873915a62b2455685c308a21cdc56a872b0c8a2b2c2f085b30cc6429450582130bee0c6431187b30e7a1f3437d8545014a23b2852cacb0e721cdc39d8ac90bc216cc33185bb0bd20e0c835495380861cd439d8acf0e722b4c5648aad0b86139c39b8ad50e56426c4a985f5106201645574acb8c8a26ec39a873b159e1ce45698ac9155a170c27386050e6e2b542d585a1194e17dc2fa8a0b155e2b2c214804300b2016c41888ed12a60b1c160888d2113028c53e4acb895626ee56483a50e6e1cd456a873915a62b04323873b159e2b2455685c30c0a16ac2d385a1070642045578429008626ec84e8cb70bee282c02c805b106223b45659088937716842d586050e6a1cdc56a873b159e2b245569081155e10a4021873915a6170c1c38383194e17dc505805900b620c44769089058a0b044dd904314f9427639d87390e6e19842d985e0a10317d41c78c7895931cd439d8acf0e6e2b545648aaf0bea181465a50518b4e16ac1e34ac9a0a218148408cb7213a181439a87390e6e169c2cc86610c5e18cc65d8c9f099e12e4564509d8b4e41a2828c5ab0b4e41441e349538e6e1cd456a831b0a8a1cec56784550432058439c8ad30e560e244a950898e6e1cd456a831b0a8a1cec56784550432058439c8ad30e560e2432384e312a71aac3e087c30e7a1cfc3ac874b0f4e045c047859101c604cc033815512a5414639a873715aa414439c8ad30e560e341cf8ac10c8e138c29e8aa30b821aac3e0873d0f22124209dc0b10e6e1cd456a872b0b320e241ba85450636164408b836b0276038c0a98952a0a31cd439d8acf0e6e2b542fb8a0b0e722b4c2d3838315970b1416382c11376223453e906b002a4002302d0890c0a17cc39a873915a61cec567873715aa1cac2d385a10c22183c8288acb0b16163427184e709d62b04556888d073e12b432280a111da0c6c37d87cd0e7a42643d98831191308643114acba0a21cec39b86050c1e42242f987350e722b4c56a872b0b4e16842cc909d0c8a191c3248ac114fa12b405180a508162234476815f0a8a0c6c852873d0eb21f3408a86f901c614c4565850b0a1a3222852c7350e722b4c163815f0e56169c2cc87510f82036435480b1098219ac2698ac8a13b42242f987350e722b4c39d8acf0e6e2b5439585ab07120e1c84e88ed02ba151418d909b0df60d9c3e687d50e7a1d0c3d9875f0c46046422a804321470274418509d8e761cdc302860f0c2242242f987350e722b4c567872b213a1aac3e1873f0f6a426441890a184321154311509f862a1bea84ec2c70582223404f8a7ca1370c6c2a286ab0df61f04848c7cf0f99414639a873915a642444dd82c508d61cec39b86050c1e18448448ad50e56425c560909b20a21aac3248a7d213220c401080a3111942662d58389070e4262828c72b0e6e1cd456a873915a64224235909113760b1484b8ac10e76181430785ab0b4e139c8288aaca1371cd439d8acf042e1cdc302860f0c2242242f9872b0b560e241c387c30e7e1ed431184551062426602c809ca12f191c271853d0d5640de24790370f814256007839ca1234244849c6331f65424639a873b033a1cdc3028611039a42241c1909114fa40740bb86410b6e424c0b78c30a1271cdc302873b0c220e0c2dd906aa1231cd439c8ad30e6e2b54846c6491981422639a873b159e1ce456985c3155a33262e08aa38b56169c1e6476d8f8a1f420d9c177036518162f987350e722b4c39b8ad50e5633240b5876d14fa060432483150582181412b8aaf0eea150439f87d10df51db666490870eda17ac2f685b10e6a1ce4569873b159e1cdc56a85ab06fa0dd41308301154642243238ac1211a412c30b81771376178c2e28c5ea11b1cd41ba837d06022a8c39c8ad30e762b3c55685e10b86317e62f82eb1965421e2da90858e721cdc83dc2710cc533262f585b50be61cd439c8ad30e6e2b54395837d06ea41ec8468a7d0cc6192418a82c1199242143028aaf0a821bec3e8873f0eea095411682eb06022a8a842c7350e722b4c39b8ad520f6423453e86490b6a198c39d8acf0c2e421c1f6841f195a170c842507b8bda16d439d87390e6e16ac2d0838706fa07a430b842520f641fe2558660a0f741fc83d508d8b6a1ce439b908d0cc241fc660508f80224002846c5eb0bda1cdc39a8ad50b42)) (q (ReplayFast.packedGroup 6 0x1bbc09b82c51106029a428c73b0e6a2142441c6570e761ce439b85ab0b4e0e241c3838306fa0dd481280110192031c1e3809b02762ab42d385ab078e191439c87350706419c34a8b3313fe009443246958b4e16ac1e3873b0e6a0aec34a895313fa009443146958e761cd43958b2f13ae240459485f50b8a137484d4657870e0e0c1be8375002a4092162c49f0dde191409b87390e6a169c2cc838707060dd413882650146195c16280150026134434a82ad0276220c37881ba9107169c2d583c70e761ce439a872b0bd2226c2fa84e70576254c4eb8901110622624a9c5c3077231d2273c7390b4e16ac1e3873509cd0b1639d87390b56169c1c3838303620b147df83ce858b0e0c1c381b10e721cd444d85f5058a139e59988a9004e27fa162c383070e06c444d873b0e7217a439a872b09ce275c4808899058a220e2e28a0a89cf0e0c1c381b10e6a1cac27385c31862311c0cf88cf11060b1c84d489b8e761cd445289fd004e2cba428c5f50bf628aa3bac73b0e721cdc84e85e1014a2a1a378c73b0e7216ac2d38387070606c41e385bb0bc11bbe25583a684ab16ac1c48387070629f40d841398c920c5412a86ab0ee61f3c3e041378e6a1cdc5a086ef087e1cec59e81370bee254c5114137827200540098136827310fc3778c350e6a0e1c1c189d8826f1dd42e0873b0e6a2cf42d583870712026c42882190e56115431187b70e821ea43c187b50e7e1f0c21f8bd7170e1ce459f8737168216641c1837d06ea2ff48128157113625bc27582c7027204dc35585910de20daa59bc6351f3d27660d88c49033e276252bc281027524161c386ef0e6a10fc39b8b410e762cf41be81f3144617dc83e47758dde1dd421f89528eeb1bbc21f87350e722cfc39b8b410e762cf41c38383144617dc65385c503762762377c6ef04e22cda377c6ef0ee922361c383750402004c10247758e721cd459f873b167a1dd44ec85c519551bbe39a8739167e1cdc5a08cc10c8e2ce459b888d0e762cf43ba89d9042e0b14021843f070e0e0c1ba8ae50bc616e41008a57196a1bbc13080a50556241409d815d06723fca59bc77502fd2ab62f08a878b66198a3bac88d0e6a1ce459f873716821dd43248647150e2ce40bb80a500c51dd6446804302d61ce439a8b3f0e6e2d043ba8851155a24140318545063605dc54382c115a705748104aad911a10fc39a873716821cec59e805515591dd621f87350e6e2d0439d8b3d0eea05dc51185f704e232da3bac73b0e6a2cf422a821902c22234021816b0e722cfc39b8b410e562a1c18a82c115a6226c12b87730eea1cf439f87490efe1d6c047836b166e422c4824b3780ce1ce439b87350712046c05081550cd225bc0988c2495a71ce439a8b3f09d60b0439b8b41062a1cec59e845504320584446804302d61cac2cc838906ea095c3b9873d0e921d443bf808f01b20dac03380b1026e055c4b7488d887e0e1c1be81ef111a1cd439d8b3d087e1cdc5a08aad944617dc5038cb6911b1cd439c8b3f0e762cf456985c513b22cdc428843f0e6e2d043248647150e2ce40bb8a23111a2ab259bc5ab07120e1c04e4ad3887e1ce439a8b3f0e6e2d0439d8b3d15a62a1c62f8c6102ee2cdc51189050bee32dc05286471671318621f838706fa07bc0be4c5f8e6a2b4c1388a86966f1cd45698a87087e1cdc5a0873b167a16ac1c4838702ee288c04e888d10a12b9639d87390b7606ac2f14ad395ca10fc39c8735167e1cdc5a0873b07060dd4125864915a632dc504866318c216cc31785e3197606ac59b8c4895a71cd439b8b41087e1cec59e838706fa2b4a59dc22d07060dd42dd85b9189e331c59bc2ab050604ea572c37d087e0e1c39a873b167a1cdc5a08ca715a717dc0f78a22887f1ce439a8b3f0e762cf439b838706fa0dd430b843f15a62cdc30785b10bd607a481485e31412276418085c518be2b9259bc43f0e6e1cec30b838706fa2cdc0f487350e722cfc39b8b410c8e2ce421f8ad30e761cdc30b873502ee27642d58389070e027442880210146226a59bcad3087e1cdc39d86170e6a1ce459f8b3d137605dc4ec860f0b8a16c42f18cac95a71cdc39a8739167e2d045438aaf21192b26041801317bd26ee39b873b1376185a557c73b0e721cdc33185b50c1d2ab60528904887f1ce439a8b3f0e6e2d0439d8b3d087e19245438aad155e17144ec443f8e6e1cec30b81e50e721cd459f8b3d070e0e0c21f81bb13b21714656860f0b6a2b24331443f8e6e1cec30b80430be61cd459e872b0b5616641c383750b82183c2f585ed15a6241402a885102c2086422a86230f761d0c3a7808f00ce081421f8a5700da2cda569c7350e6e2d0439585a10b320df41ba815d0a8a0c6c37d87d50e861d7c08b80e3060a14d457280ef16752b2639b873b0c2e17cc39c8735167e2d0459e872b058a085c2e28ac900aa24142a2831b21361bec2c687d30c462b2e3a087b695931ce439a8b3f0e762cf42e28217058a17cc395885100be115431187b50e7e1f0c35584e3014a2ce2557c7370e76010c2f987350e722cfc5a08b3d0e5616ac1c483870c8e2ce405280a3120a226c0ae8545063604643ac873d0f662ab44ec82170042188c4288449013601e459b4aad8e6a1cdc5a08739167e191c59c83830e76185c05285ab07120e1c835805f14fb) (ReplayFast.packedGroup 6 0x40942d385ab078e1cd4021805b00ae139c44c81b91136254c42584550965139e39d87390e6e17842d886108967058427186470e761cd416384b3011e008c10c8b2e8967058429e87390e56169c2cc87490e961d3439e873f0e821e443e687530f52123c37d80d908d60c6401184d109650d8e199838f0a7a120c39d87390e6a16ac2d38b7d06c6161c45484e5015202ac3b08b3d0086104c02d8057023628b44328213132e004c49383c709ce20c42d885e0932f1ce439a872b0b5616641c48155087a265c5a9856b00d6164404787a10f512cf63b087390e6a1cac2d585a107120e1c1be8425024e17b40718927155e02641f58b5310ca04040818997161a15ac03583370b22050459cc3590f452abe2d59064924f1cec39b83830026139c83586108ec31cd439c873b16fa16ac1c48387089211545578b5310ca104c03c80988b1b1d4c3e287a68b0f0d8c39c873506660e3c29e858d124e0c6c3b085868f431d043a647618e721cd4493873b16fa1cac2d585a7070e0e0c1be8375152a265c1e3902516660324270845116e2159c50b80430f421d8254ac5a707061db23d0c5ab0b42109439c873502522ce408483dd16a51d862d585a1084a0f4439c8735152a265c59c8b5307ba2dec07485611826045424587610a1e1d143d04b398e721cd42d585a7070e0e0c1be8375078e409459980c9166f0ea45b84a958b320e241ba80c102a5161e39c873506661634493831b06c614f424187370e5616842cc837d06ea1bec3ea87430ebe0454071858713b219843188633060614cc58680ef16f5163639c87351446027c54a864d0b0f32042d585a7078e1ce439a83b916650d8e39c873502ba057c49388a91446027c5c5864d15290cce1c787390e6a16ac1c48387083e0d8c1998161013a2192199c7390e6a0d8c24183a5071e107c2d38383066616142c684db09ca2dc44548b3701c6161c80047638e8e1d8c0a045878e6a1ce439d8b7d0e5616ac2d38389070e02c406580c5013a0f3409d899710ca170419d8586966f1cd41b187390666136c5b884e5115216342c2873b16fa120c1d2838f083e102c29e872b0b56169c2d0859907120e1c1be8127124e0c6c59b85350d721be43e6873d0f6602741e688650b82322259bc7390e6a169c2cc8b7b166e135c268863908fd2cde39a87390e762df439585ab0b4e0e241c380b10196031404e83cd0276265c43285c1067603a42c3c2190c4604fc246c7b106b31f6c3b1433386c60e3c205838d0a7a1cac1ac8b3706662abc2c84333871e0e34205836306b2120c20f85a107120df42c3848d024e0cca246c7390e6a16ac2cc848d16f62ce44cb856b08762d4a59cc5a707060404054876d81824002246c7390e6a16ac2cc855d0ac22d4c4cb807d08790cce29e87390e6a1cac2d0859906662dec298853508d61ae424686f90eda1e4a199c4830e721cd4395859907120dd4199856116e2265c0a980c501512cde29e87390e6a1cac2d385a10b321e8c3d287a70e8e1cf439f87630eb21e443e687530922123437c864d08d61ae454a852f16f61afc285850708da14145868115182e2dc449380ff09a2027c4cb80b1115204fc1ad80d886b31ce439a853d0e56169c2cc837d06b20c6c1888319124e2c34516903b01c6040c07f8b7b132e1584557859106661e8c3d28b710e8e1cf43b18791027e1234058846b09a12abe39a87390e762df42d58599089211545a9886500f210f21b1c483071e107c205838d07da14f439d87390e6e1cac1c3837d0c8e138c24887910f261cf439f87a50fa21bec1b18aaf0cd2198413885b503d21842557c72b19322ecc01a83d7085a10c42c8438f89060e9c1c74aad877a31d21c7c1f30e6e1cec09b860f0b6233043238695071e31f234ac73b0e7216ac2d38694871f1ce439a85ab0b4e0e341c783c516652a1e39c87350c5e1a34257846e94fb327c25c8cba90a3169c2d583c70e761ce439b85e90bc21bc42d9907a858b1cec39b873510a20b145bf4a0b85d608d24ecc7390e6e2cda441c09d10c51dd62e489fc83e707cc4418a230eea1bbc4ec8137070e0e0c5058a7d04e206ea441c73b0e6e183c2da888294171bbc3ba81f3144622644ec81370e721cdc2d585a70b320e241c3838306ea2abc334849f14fa06ec0dc81970326421c00a80130b6e419409d84d102ae18bc1f38a0b1976320c1f78c9a94fb16ac2d383cf0e6a226c27385f512a6329c517c5c513ad288e39c87370142027c33448998b56169c1e7873b0e721cd445288a912a622623bac6ef03e616ac2d383c70ee9282e39d87351446261c5b680b31415288e39d87390e6a19c405b8b7d141717d45fe49d98e6e1cd439c8b810e762dfc2d585a7078e1dd44a98b34937719c45b6496f8e721cdc39a8b810ce22dca441c7390e6e198c0528660858b17e451741f3858a1bbc39d87390e6e16ac2d38387070607cc13890070cc605fc00a85b303721a561e385e083e704dc34a805f137607ca34ac7370e6a1ce45c0873b16fe16ac2d38255140217141e385e9195507ce39b87350e762dfc2d58389070e0df404e81f310ce28bc02585f917590b163778645026e1cec39c87350b56169c1c4838707060df41ba82c5015202b432b8271204a06c400880c9018e0f1c04d813b213a017c34a89bb16fa2ccc8408b60858b))) (q (q (ReplayFast.packedGroup 6 0x328c26884bb16d9095e3e382558f5a1d520ecc20f0c4501de39d87390b56169c1c1825704aa0f1c03b85e10bd2139c2dd906b0b4e16ac1e381d904270ee463e41d98e721cd41098b3280ef169c2d58255078e095c199873b0e721cd41c48387071e2cbc5998b1f08022e146568649150a0294051890111320b1c0ec89d7042e0084425809d0136010c38c807500ee25ac19f8a5283b309541c785a70b560f1c39a87391666095c2008cad0c922a1439d8737070e0e0c0dd84b303b21842200c25504ae169c39a85ab078e0e3c39c8b330e761cdc1c383830ec206ec0dc81d90c1e184484c84b303ca212c542864915922eca0ecc7350666169c2d58255078e2c7c39c8b3304ae17b40ec8213a11a2a120ecc16b0e6a1cec59787370b56168405281771202185c50d815d0a8a0c6c2128213008607647fc839684ab1ce439a85ab0b4e0e241c3838304aa0f341d1841f013a10045998865004a27fc0dc87390e6a008c32b88a8880316ac2d38255079a0e8c20585990876095c12a85ab0b4e0f341d2838707120e8c20f809d0802102c39d873519560ef4597884b02c2086439a873b165e11243958cc1192a187c32486a108621edc5428741014a1ea448085450b21100639d873516362d4442b85c3195a008c324889f01462a2212ac2570e761ce42d585a70b320e0c12a83a3074a17842f484e7081612742dd85b9087641ac26783fd0e6a33046508cc30c9212e454643fd8e721cd45998b3716a50956199873b0e721cdc39a85ab0b4e16842cc825516c241a424e81370c1e17ac2f6843b0a5e2d4c5bd83d319290d86009820084ab170412b83330e761cd439585ab0b4e0e241c3838308f209541fe843f083e41a404e8b5f16b621740b084550432188c3d987b50f6e1cf439f87410f9a1d4c3e1878308022a2c1b0855b0a760b1c15d88a10276032c800453b8e6a1cac2d385990d5219ac26b80b101b214ec450455b8e6a1cac2d3838309d61a8c45090010a77027c06280cb122a25fc09d831b06760daa1b0c7350e561004545855b0df60d8418d86ab122a13ac29d455b8e6a1cac2c585450d562454163853b813e2282200c6490582161c2c586aa87fb17041c682570e761ce439b85ab0b4216641c4838707da185c1d3860f093a16c42f585ed0876178c29786a507fa1cf43d98b8908020274814908d0e761cd4395882d19122a42200c7370e760fb430b85410e721cd439585a70b320e1c1c1804303ca10040d8878d0e821d743e98587072e14ec26884cf054e1a3a29dca8d014a246a1cbc31b02310956199825708f217041c6873b0e721cdc2d585a70b4216641c483870a7641a424e81370c2e183c2a085b10bd617b421d85e30a5e1a941fe873d0f4a1ecc1cb809d03ca09521cbc4dd0e761cd439583970ac616440b083690c46218a1cbcb4d10ae05841cb43fd8d4a150439a872b0f161f342c3855b08020ff402183d320522a22352c73b0e6a11342228b508ab71cec39a8b77151e11348148043080114ee257873b0e6e1cd439585ab0b4216641c4838716be0e9c205841f013a21740b084550432188c3d987b70e7a1d043ac87a9072e2d7423e852f0a6217ac36c80e3020624542a2831b022911e62e0873b0e721cdc39a872b0b4e0e0c2d985b50bc6183c3088fcb20d242645af885d02c2115410c86230f661ed43db873d0e7e1d043e687c30f5211e45ad83970ab62d7435c863f0da640745788a8b0616192437a44798e6a1cac2d38599070611e4267866b0c761a1480e813b15160aec32486a488f31cd4395838308f219045ae901d0a762a2c2c3c649213d156e39a872b0b4216641c184dd072e2d742978641203a2a2c32482c10d550e5e29d855a84af0ccc39d87390e6e1cd439585ab0b4e16842cc8389070e07cc12b84ab0816107c1d28b5f16c2198404e83cd0c5e18c4319885d0b82133c297816108aa08643118b5b16ba1edc29d87410f52156a12bc7390e6a16ac2d383c710a20e3c12b8b32871f0ee4556425790a2169c2d583c713b207cc32283330e761cd4395838707060df41ba8b2f071e06ec0dc816b04e242140c08a850c624264160831504ae0c04425877315ba058410c873d045e1dfc09d836b031a0cd4529438f8b4e16ac1e3885103e60fb43b08c7500120e5a1b1cc65189e0e0c1ba8c030552295a199c38f06c6191c19984830e6a16ac2d3859907120e1c1c18375078e026c2c384e70e9632b45ef8c81077e1d8442581b9031e0054832815712851d2e39d87390e6e19842da86108b0f16ac1c38389071e026c19985a7078e0d8c271864709061cd439583830b0e195c80080c9018e04ec15d874b03721d3404f876118ea426c1dc89008ec31cec39a87610b861dd23b0c73b0e6a28bc597474d87060e1c0dc85a70b560f1c39c87370e6a19a40bf8cad1902313c61c819f076e275a3a5c4e30c8e120c39d87390e6a1cac1c185c1213a17842f4909716763f5483581391519161e2d385ab078e1cec39c80ab0b0e17a484486f08b0f169c2d583c70e6a2264259889b12a6212c01089d689670e1c1c19042871f0d8c199838f09061cec39c87350b56169c2d08389070e0e0c1be837500ce004400983c7204a02a405584b3084a02742f6858720d6226c2f489531096275c01088988b0f1cec39b861089670e1c1ba837d0706) (ReplayFast.packedGroup 6 0x1cdc5bf831b0a8a05742d08599072e045402480e3120a10a4255849d0a66328c2858b7681131cd439d85ab070e0e2402a809d10c61f343c887590e6e2dfc18d854502ba1ce45be872b0b42191c27186fb0be60e5c2488049071a10a4482408795ca1cd439d85ab070e0e2402a809d10c6021439e878b0eb21cdc5bf831b0a8a05742d0859920a20e341cf81370092113c08b8b9d07fe038c7cb83d1176e14d421f40858e6a1cec0ae873916fa1d4404288a509d60b1c06c4085870e0e0c1be8375204a015439a873b0b560e241c388830e6a1ce439d8b7d06322db426e87a50eca1cdc5bf854502ba1cac042835b057604ec06189930ace16440448142810b1f0439a873b010a2a4439c8b7d06322db426e80870f4a1dfc3b2873716fe0c6c2a2815d0e560df41ba836b0d461a9c338813b0186264c2b383370b222c2411c82ff01c6022409e40878e761cd41b38215042227f451587350e721cec5be872b0d46021c35543198e6a1cec0428a910f821dfc39b8b7f0636057402a873916fa1cac2d58389070e0314065899302760aec19d836b0d46028c04e8b5f10c6138c10a82110d5627f451580878b8212ca042c77f0eca1d4439b87350e762dfc18d815d00aa1ce45be872b0b560e241c382c10ee6229418c858509ba2db429d80c50196264c09d833b06d6050c033809910c6021c39d87350b4e0e0c1ae80850286264c0629000810f1cd439d873916fa0c6426e8b6d0b0a1d443b988a505821dfc3b2873716fe0c6c0ae80550e562e4c06280cb132604ec19d836b010e050a18cc7350e721cec5be82c10e6e2dfc324872b0f821a9c33586ab0ea21dcc45287750e6e1cd439d8b7f0e722df4324824b07060dd43bb8c030cd2127c18c813b13b2195c15447778b821cd439c873b16fa092c08880550b560e241c38383013a218c02489050eee1d8400a81b88eef16ac2d39059079d1dd62e087350e721cec5be82c10e6e2dfc324831b0a8a0e1c1c18ad302d606ec0d289fc8ee70b040ae84eb01b11d4e31d868e8e971cdc39a873b16fe151429e8925014a2d7a18cc7350e721cec5be85a70b32302426989ba862b1ce439b849b0c661982098c7c50ea502363c0836a80ab1cd439d808d114a1cdc5bf837d02620c6c18a8319124a2a44515811b014a40ec02a88630046008459789fd154605dc1d386f082631cd439d808d0e6e2dfc09885450a7a15044928b5f026e015c43186d38e6a1cec45285a720d204e60118b2e82631cd439c873b16fa023445282c709d61cac369813100261d042e081390d521aac33586450d4a1d2a09cc7350e721cec5be808d114a0b1c275815f00861cdc5bf872b0b4e16641c4838306ea1f043e3873d0e861d643aa839701b2249408d8153132602d40598b6d02761344154846b045a425c09c874d96be029454847418b56169c1c3838303720f3444d46a58e761cd42d3859907060dd426b82b102672db405b813a82631b4c39a87390e762df404688a509d6057c021872b0b56169c2d0859907120dd40ab8993026604c43a080b516da10f426884d716a218e47d9874d0ee611d424e8b77084604dc1e986a519222f3c50b82c500d6249402a88628ee7023439b87350e762dfc39c8b7d16be02a4323811b184a04ac5ef474d8e6a1cec39b8b7f00ef17cc03b47418e6a1ce439d8b7d011a229416384eb02be010c39b8b7f0e5616842cc8bf701b21d2c3a886450e7a1d643e683970dee249435c811b0a6a2fa421fc50d16ed04c639a873b0b321b4c1ba838902ae264c39c8b7d011a229416384eb02be1cdc5bf872b0e9a10343a08b6d016a2eec06c874b0ea21d4c322873d0e7e10fc3c089250236016c02b8be91456218c098821106d51d0639a873b0b321ce45be808d114a0b1c275872b0b4e134426b846b0cd61d04322849f0d4e40dc5af475d8e861e5a3a0c5990e6a1cec1ba838902ae264c3a684130b561d0483287370e6a1cec5bf838706ea2d441f585ef040a29d40378bdf17ae1b945f2474d8e6a1cec2cc83750712055c4c9808d114a07cc3a580b516da2abc3a083e48e971cd439c873b16fa023445282c709d6057c021873716fe300c06c86470c921d445af8a910e7a02943ac839712491d0639a873b0b320dd41c4815713261cdc5bf873916fa169c26884750a522d7c3238c2517be04ac60141338e6a1cec2cc83750712055c4c9873716fe1ce45be85ab0b4e15842b5856716ee2d445b684d1087a11d429483dd16be07cc3238c2502662f7a369c7350e721cec5be808d114a0b1c275815f00861cdc5bf872b0b5616641c480b1002203643a887530e7a1cfc3ac87a7072e249408d815513261b4c2c8856b08822d42369c7350e7616ac1c383890136218c2d385990896114c2278b51165e04dc21e840d078d023602187370e6a1cec5bf873916fa1cac2d58389070e14ec54a80c701920044273899302762db404d892502b60aec19d84dd0ace218c2a2831b0e32023450b46a38e6e1cd439d8b7f0e722df4323864916be028c54845878e8a1dea2adc7db0eed139e39b87350e762dfc39c8b7d0142288c5af864709cd14ee1c3838306fa0dd481244e78e6a1ce439d8b7d018e032409d869116da19c466344798a661ae437b443f8e5616ac2d087590f9a0e5c37d8043080317cc214433398061cec39a85a70b32)) (q (ReplayFast.packedGroup 6 0xe1c1c1801300220f340dc80e1166a280401388aa8923103402f4479955e1cd439b83ff10ce11e483787370e6a2d5453d806d17b911e639b873516aa0ffc43383890b320dd40ab899900d62f7221fc7bb08031eb43a743ff871216ac1c3809a86cf086422a808e86c71ce439a85b90d190d76317868c86b712ac1d240c38d22030a199c62f063316e42db42c583a630c215dc5b50cc504f62a28397027a1bea061c7370e6a25bc0618b7284af057c16384eb01b2095c35541f38a8a0c6c37d8115027b1f5409cc7ad0ebd04ce31785b6818702dc604407780ee248c47b80f5118101de03b895f01d22c0a044c08905de0ba4634408b8e8a1daa044cc2905d6303a042c0450e721cd458685c5139101de07780e7131d015613881e8808b022402a804501162eca022c08500aa1cd439d85a10e6e2dfc39c85ab008a19a425580770851011639d873500aa16840228925014a2d7c3a5873916fa288c45282c709d60214044873716fe1cac2d585a700ee10a41c68491074a1e441e6873d0b821f04355408b8e6a1cec2d583870712015404e88630112020c5ef87350e7616ac1c3838900aa027443180890116229401089fd010a0e0c00986d300220d8c0d882610155022e39a873b008a24942d383830115021639a873b0b560e1c1c48055013a218c02289250b4e0e0c04289fd00422294045c4e72001022639a873b008a249439b8b7f0e722df432386490e99021639a873b0b560e1c1c48055013a218c04281f30e6e2dfc39c8b7d20522a443248bb301062f7c03b805503e62ecc09b8cb707f232041d3849d00220cca042c13700aa1cec39b87351456185c1628fc6808b015439b87350e762dfc39c8b7d0b560e241c3838306fa0dd404280b1013a409443188a5008a04dc024802113fa07cc5d98649152240a430b82c51759011639a87390e762df41c3837506fa0e0c04280b1204a22942d5838900aa027443180450e6e2dfc044864716be412c09c4089811216ac02a80450b42109c2f987350e721cec5be838706ea0df41c180850162409445282c709d60e2404e886302221cdc5bf872b21362ecc01180210b82011c59789fd1456412c25980ae811316ac02a80450b42109421385f30e6a1ce439d8b7d070e0dd41be8383010a02c481288a5058e13ac1c4809d10c61cdc5bf831b0a8a057439585a70b32191418a86fb0f9a1cf43d287c10d4e19ac2698b6d097a12fc5d4808b0b210116042813d0e761cd402280e301861ce45be838706ea0df41c180850162409445282c709d602245bb85290a5a1cdc5bf831b0a8a057439585a70b3204543ac873d0f822a8c2e086ab0d521914324866b1522190c269823b0265030e39a873b070e0dd41be8383010a02c481288a50b560e2402a809d10c601140448b770a52169c2cc813d004227f455185d709a2030c5b680b5132504f639a873b070e0dd41be83830162409445285ab0712015404e813910c5022604280b10e6a1cec2cc838906ea02242ae856116a2264c03e81568113140c02281110212038c1e880850e6e1cd439d8b7f063615140ae81150eae1d1c3ce850f08d602242d885b50187166405883750712055c39d87390e6a169c54a8013114a134434686a48113166404280b106ea0e2402281110212055c03e83ea810f0e0c1ba82a90b7a0ab2022c3d1010a02c402a873b0e6a16641c4837502a6264c0228b7701d215845cb8087114a1cd439c873b16fa13ac39b8b7f063615140ae80550e5616ac1c48387022a1d6439e87a50b22022c44140878e6a1cec1ba8599010a02c41c4815313261584074873716fe0c6c2a2815d06fa1a8c08a8c250eae1d1c3ce85110d721afc58489d90605011639b87350e762dfc18d854502ba015439585ab0b42011404488a50d460454612875f03e61d0c3ea86fb010e1002044c0450e6a1cec1ba8599010a02c41c4815313261cdc5bf873916fa169c2d080b501662db409d808901862d7c23a853309a617bc34286d881870b1c275831b0a8a057439c87370e560e0c1ba84830c8e309408a866904ca1d6409e82ac8113021439a873b06ea1664058838902a6264c05a873916fa13ac02285030e6e2dfc18d854502ba030c0448b5f0c8e04543ad873f08e61e4c24740458e6a1cec1ba8599010a02c41c481531326039c58480c30089022639a873b06ea166404280b10712054c4c985a7016a02cc5b6813b08ea134c3458088827b1cf433587c10d4d030e1be83750bde0c12022c7350e760dd42cc808501620e240a98993010a030c39d8735010a03942d583870712015404c886302562e3c0228002818702c439d8735070e0e0c1be8375002640944528741016a02cc3528b6d027616e4044c6850b6d021e18d85450e5616842cc8645062a11e2042c7350e7601541c3837d010e02140f48a2a810b1cdc39a873b16fe15140ae80850e7a1d641cb80550b560e241c380471105021e042873d0eb21cdc39a873b16fe15140ae80550e722df42d58389070e0274431808916be030c3248a91072e011c5158177010e028c44d408780aa1cd439d85ab070e0e2404e88630e6e2dfc2a2815d010a1cf43ac8397009224140448b5f0b4e021c80b40c38e761cd4042873d01122d7c3e687590e6e2dfc18d85450e561bdc37d85f30d721cd439d85ab070e0e2402a809d10c6) (ReplayFast.packedGroup 6 0x1b123cec7370e6a2ca459086bb164d1e4639b87350f221e3457d86bb15f11e4639b87350f3a2bca3b7c73b0e721e42345cc4d18c60a0460041fd9986130460041418ede07f2043c1410d16021c2de87350b6616c439b86d905fa20b67cb8c4c810f0dd434587350b6616c439b81410db21b5c39c85a70b320df417f852b17ba004404384d10d211a2e1dd868a8f9b2acc3378b448f731cec39c8b690cde2b123b7c4b909822fe213cc73b04f11d8602083da8d1705042d887350b661cdc36b8503189a330c8388fd1194109e64f78fcf164505061dd814083fb329425d8c08832b1ce439a80450ec220b42e38b32828306540fe81410ede2f743e6829f0d161ee42dc8cab198a09e4650476389760eca13cc5b9154620c460084bb04f21d8c35d84728f9b16cc2d887390e6a169c2cc8691048a0044268852907d61f3423f48518b8a171c52747cd80fa0294084479194e226a42e48a4c8edf0dd41c187910ede0ac23c8c195028233145ee80110f211ee62d9852909011e5e26083b28f2316642d384d70e6e31346618c0109820a1c09d8ac70d762b0c294847319411dc600884d68edf00445ee41fd83fa0eee0098bdc84f31ce439a804516e217144fa41fd8f9a2f720cac37d06ea0c143cb879103fa16f42e085b30e72169c2cc8cc30e8e2a8c124829b032a135c6008085137a130442e85c515ed07f60448f910112318c4288c630f2216f46618b890112218c0c187970b820df41ba830510ca1c3c40f820f03fa1dc43b787890f721ef43c18aa3041e1c3c39c87370e56219c13c866f06d62c2c56c86e90776197a433ca9f0b862a5a432c5c10e721cd40228b0d0b862a8c56e48638f22004c5f2485d8e761ce42d38599160a19bc3368a9d15ea0a6c26b481f8e761ce4582866f046d1e463cb879106fa0dd41828747189a17042d988311546091c40f89bc8f2302243c882750f8f08dc63147918f22331439a87390d2212bc61187c7099a328442bc50b08e51e5e5ee80130f2d214613a82368f2f1e442dc8caa8f230dd45ee837d060a1e443cb47db8b6609223cbc089189a330c7de8c628e9712ec23946218e761ce43108acd154e171455446218e761ce44da89b70b8626c21fec1a30311050664a874b0b56166402086210b7210ec5ee81410fb63314655879707f9213602087370e6a298452f86bb07b505065ee8cc50fb616e42de88311956010462681f907fa0b740a08275047206240e481a1039a3e620a0c3fd0b7a31342dc8aa3106219ac2d9873b0e72091440f81411097277c4f085c3139905064168b8901c61cdc2188ff70fc61eb43b48141077a275449786bb020a2742416c7390e6a1d844ff43fd8b7a31342dc8aa3106216cc39b824704921a2c1fe881f137a1af44f18763104f0ea44ea481f8342098461b47db8b7a1f3666280110f8f31346008c630f870bac3e0c281046d18865ee80130c411ede260828515651b4e39c87350da51d8e39b89f31f9e2c9a1fec76107f918863a58bdd0e721cd42d585a70b320e1c1c18375040233142df85c10876004426b82b10c42330c369c6d30ec619bc3368a388ec71cd439c86d3027619c4536462187060dd400882b10b32169c26b8cc30f6e1e44071873b0e6e1cac5c48c4d180207dc0fc8287098204ec5628ac715661c3435d842d1586188408287b10ec625323dbc37d06ea0c046268c6318020a0c17584c115311e9e2e189f08f3b2d9435e8b668f2f0b740e547918b660e0c1ba87908d8f19cc363479184920044158478d8d821afc061478b8f022d3435e8b4a8eff3254020874703951d360d181868e9716c439d8737192a1d2c30783ed0e991d2e2d085990a6a0df41ba83050efe1d1c39d8737196a1d2c5078afd0bee2c023c0c7370e6a2b9c57686bb15d51dfe02081cd0e8e07223bdc0410eb11dde01e81c88eeb01040e4477380820f5a3b5ca0d0ecb2344024881e8ebf16ac1e885a1084e1d4450e475b870e019c1ba820507a216842cc837d060a14d43a3875b0e962b9a3adc3d10b42166429a838900ce05543a5895900de290a3acc3ed07ad1d565d881d519691d465d883f319691d3e50786bd144d1d367d5874b98461434662474798460bbc6624745904e2134037880c8e87250c41e47418e66085c2e386228133088c04c473f8ae61ca239ec579099d1b4e51d8a7914d11a96141818a879711a4115809a87930f242d283ca8d47117c2a485ae8d0b1ccc310465f841e187a32bc65f0aa21c1a2ebc73705aa196c359458d871609640f445618c7612022a1c31b0df114ee2c083550e521c9c287c6370b724052273c5930b2e109a25fc4ef0aee11642d744b38b222ce40a144798c1a0e9a08cc1610092150c08c43638c66127c23f42a9858e13ac109c5910b1a0362061c0c30e6e1cd42d585a7078e084c59a40e18c6e1b62061c389070611e400885a701c2004c259873b0e7216641c383750552030c15885b90c76178c1b181b109a2098424e80aa81871cd439b8389070611e400885a701c222ac259873915aa030c39c87350b4e166426884d70c8216e434742a98e6a1cdc1c4838308f200442d380e11156004c25985c10e722e042cc837505522b5425f80b716e6134426b85b91f8512fe27582c702be1cac06c8bf117da1d5414187ad0f8e1aa2259c4790e6e1cd41c485ab0b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x91a4aac3d7076a0fb41d1495387e60f5a4a6c265048d21e6125824690e7142423947cf88660eca3e2c11b01591e8e56587a28f73001c0ba458d864a163213cc66b04f10aa60af82a8827b057409e453b8e6a14ea0f9c15d03e51ebe43988788e33057438c47ad810e3f6232fc7330cbd1ea63dc80448a871cbc2a141d98e6607621cbc15d072d1e9639c902c8d571cc435546a98e621aa208bc15d022d04560ae81148e2b1cb438a47178e5a1c5a388c72d0e211c4e39687128d4f1cc435346f58e5e1bd2047c161011d188e399862281b3057c06c46f78e5e1bda37dc72f0df51bce39786f28df31cbc37c461f8e66187a3b4c7ad0ed11e6e3e2879a8f271f143c947798f8a1de23cfc7cf0f3d16463d785908f471ea42c847858f4a16423c1c7a30b210dae3c2836a8e831e0c1b5413f82b604fa0a1c15b028505062f7814088a311443a0473f8e6a1cfa32bc7370cad24b639c9034813305a404c4927863e414a1b3c16106cd23de39990a091a313d483448ab85a241aa454c2d1203902760b4809c812f05a404b409b82d2026a093c165024d055e0b1815682a7058c0a9462b8e7618aa314c73b0c51227e3998f8a911717b47e5470b8e6e1c2a35bc7390d6d1ca639a87288d6b1ce435a46b38e721aca393c7350e4d1c9639a87248e471cd439147218e6a1c82384c7370e111c1e39b87068e0b1cdc38243cb82d20f2a42ec32b20751e1e1b58591207a1e1a428c11b021921360038170903f004470c47db83a6071a3e6c19f03111df63be836a8f130dac3c487868f1704a40874781802237fa3bfc11b015a0434378c4830d8f140c2384209846e1b1c239420384060dc410446d380763f6a302cae5010e1cec39c86f10bc504ee2cc85ab0882330c5ee889b02750e2631985b682ab055462642b1989a328464a8507056212bc23942b1810e1cec39c87350d2209d42f18257833a0622044c0870e721cd42d38599011104ee09d87390e6a1f32070c7370e6a03820cbc7810f1a1cdc39a878a82ab3f2463141418e6e1cd429686370dad022631d8f8f0d1d021e0448197010e1dfc36985c102a9021e04481970282021c03385b10b5616642208257113631344b58851136e1f6a12bc0870b3216ac0338441070e050404485b107060ac44b5838904ae17040dc43898b6616c439b873505fa1b62158c087114a16642d5806708821cdc1ba8387040e297c39a8a610b621cec1be82b1060a28fc1c486bd0c22280c4558cbe871316cc1be837505620c14123808902aa170412b8177113d0ac60a080870b6616c439b87350dae41c4493896e82ab0e1c302808882771ce439a81551f4e04ea0aac66d0ce62ad2044c08700ce0e1c1ba82b10b760814044899711ed022615885bb19560ac42cc85ab010e019c22081410b6202244b5899711361882044c37d06ea21343bf8301056216642d5808700ce11042de87390712055404480851986318c40f88d100de256c2e2892c909b0ac42cc85ab010e019c22085bb132e2134493889b0c4232aa426c2b1132e0e1c1ba808700ce08142dd88f7056216ec65582b10282265c2cc85ab010e019c22085bd0b620e241be8375032a188444d806f12d61d1c6618155060a21744de85c712a90ac64d482b10da61dfe0a085b30b621cdc39a837d06ea1b6436b852b05fd1b4e04388a50b3216ac0338441070e0dd40ff81410b621cdc39a838306fa0c043bf896b1136298452f8a3f0da61af42dc8ccb0556254a3bfc37d06ea0c0404388a500ce0e1c0ff87390e6a02245228a49195622a43378fac856326a40a0808700ce16cc2d887370e6a16ac2cc84410efe25ac12b852b0dad095e2cc85ab010e019c2208735070e0dd40ff88a51136298439b8a5f0da616e412b82b08da725fc62342b19936213466542578b3216ac043806708821ce452e872b07060dd43358953129a1b4c15889b514b202c411c80cb1462095c445477f86ea16cc1be877f124e0c1412489b784ea22a604388a5115126d639b873514c2297c51f86bd031631523bfc087028216cc2d887370e6a226c3bf86d720e225be281896f18851dfe04388a50efd26ae13a82dd049126a61c38375010e019c0ff88a519921dba4cbc5bb1545212e34d86768c431cec42586210b92171458a46218e761ce45a785c7162d09e60ca85a70b320e0c1ba84d70562188413c497f810e226c0a085b120e232cc64686bb12df00ec1ed496b8a520faa4a9ca35129b1ce439a8a610cde2972493c1410b6616c4491c7370e6a149c36b46218ce61882369c7390e6a29843368a5c82831b4c2de8923002a0502491c6d30b32169c2de84cf032e16ac2dd8cab0b4e0f3413c47cd8f9a2d22482c7a719852046036806f102123de655876f8e721dba425c73b0e72212a468c9bf0b8a2ba2369c0870da616e44528c4d0e9a32aa428c37d06ea3e5c18246d38da6330a3b7c76f10a226ac2e189a28da7169c2cc84cf010e019c1c3837503fe229436948ab8e761cdc52d85f714bd1b4e36982751153062c62648a583f6313244cc1fb031509e639c8279113122860e981c8913f16c439d8737070e0df40f581e90826183a3d3c4b9194109e639c82791f9e1e9a44dc4331929226613c8b250b8a273a441c7390e6a01145bd85c513f1219e39d8737008a2dd435e8afc90cb140c23948638dca) (ReplayFast.packedGroup 6 0x1ce439b8a5d073e11cc33085070c6232fa543c7910f3a0c541d28483032a327c0438a8714fa11ba3cec791077a17042d585a7078a424c0ca8c790e721cdc3ce86610906421456c8c348f3b06542d385a10b3218bc31884cf14fa32fc297879c97d31cec39b8b0f0bee2c4a5f2c4b908dd2f7e650890508dd1e462d385a10b320df41ba8bdf0c5e18c43198635099e14bc18089050f2233125efc7390e6e19842418c95077a2f7c63e83ef07292f7e39c873720fd272e44189ca979f2bc43464bb7877a0eba1d5c66d07551d4e04387390e6a1d4a5bcc8a517b919de142867693ef0fb41ec49c787de31f2441c17703d502164e380850f1a220a4e3c73b0e721cdc4fb878d0d762c1c58585c5138d27de39b886716f217144fb86bd13812de639c873716f21af457f4ad9801e0e6a0a0c1cd038903861be837501c2050417f46758d3619d2491c63d124522361db83ae832b22340ca483d810e16da3d6d0910f091dbe28384728dd74004055469587ba14ba310c00f02e10146017805087770bac11b42bb89160e72158c20f0cbe1ec43dd87bd04a61e243d586eb0e2d0656043873b0e721a540ca85e3033a0aec62683bb17ba18842db82b10ede0622158c6370c720ac4662476f989a330c14380111801188615d83870e721cec04381950bc60e0c34a81b1189a3254020819d0e6a16d42f5862103021dbc7d181888edf0df41ba82610601188666281cd1156188451a82468c43318c302c2eb03910eee44d87ac85771a5415d889b07750aee0ca8ae50c0a1a5464a87390e76021c2f18737070e0df415d81e9083e183c2da8013010e1ce439a85a70b32064c00a868f09ae04ea15dc0410e761cdc3ac861684f3001400141958d2a065464a41f9847206020caccab0b56166434a843b0be61cec2d382bb1062004400983cd0ede09e46268bb70c4206541de81f913a610b47fb865f0fc32b2c3f042bb857616ac2cc869508762f7444d8bdd195616ac2d38387079a026c1d183bd083e20f40418bb08577169c2d583c50d2a1cec39c873706fa0dd463e8c9519560edc15d8c37179e0e541cc800d176207945038611030233042f58261198a318c18082eb15b6191c56c4bcf8e761cdc1f683f10c2e07945d842bb98fa0edc0078bcf1982069439d87390e6e05c40b981cd04960aec3084bcf801e1cec39b839907360fb4241848b0c1e32842da8af108f928ae0078bba911717b420983e68d2b1a5444585ed0e761cdc30783ed08260e3c5158bcf18f928ae1c3838306fa0dd45158ba28d2b222c0438694939307444e44bd78066071a418c01310612f3e0068398978f00345ddc3b707312ede65581a318992ece0cf81a5188d2eb62f683e69753049c19380aa974f18fc804432b865607ba5cecbc5178e16ba5cbc63d0a5611fa2e5c69b0b952e4e0ce8178971f3edc0be4b8b8b2a0f325c3d091208d2e1625e846e9703120c281847e969707ec5a54b7d8bbe19925bdc28303112dde31e8fea96eb0a1c0c44b71890611f25b6c3a7090619525b4c52b15b92d9e04d806096cb02440dc4b1b864a086c1c5454b8dc21b642a58b1a96c32ea45d3838a96bb306c60c838a94ab29543424b5b877a173a5a9c69b0b9d2d462458654969f1a6c3284b4d839a2c540be4b4b962a0104805817c94a718fc12e8a52968b08943144b4185062cfe0c4819d159205fa59ec3b91ae92cee1dc8d94967309d40c44b3789720ec259ac2b50e2d28b61df8a2c9667073451a4b2f84c60912134c1af04d205fa594c11100a5026623180988d971b2c3334b25893a11f2591c3ef07392c8636f86d9069e1cfa58fc6e10dae0c8c3854b1b86521c2a58bc2cf0d652a461f68a9092ab0ee451642b388662552157c2b306de0aba4aac955075d2c560ce8186961312bc50e4b058c7a16da581c69b077a068c2e74afb89062be6004839c95ef0ec457ac3b515d52bc625783b095db140c7f54aeb893a0e92574cfab07da0e9a573c49b08f92b7631e848095a7024402e49d18236214408480a9015a0bd417d816313a12b3602080029593092c1194ac785fa2142562c2ad03352b0e0848165024216ba55ac50907b52ace35985e293af0a144eb4a71897229c423746dd890611c236dc6dd0b6a1b6a557c0bd004e0622556c1d3109b067c4264aa980ea03040ab4aa78ed20daa1d6c42b07592a8e237800307220ec254fc25102e92a761f783d6953313c43594a97876a120c1d24a95833e061a2e4c6770b920622548c50307b12a3e0e98174951b07ec0e34a8b876e0ec2544c6770cea1cb419e89b50e2d2a161de83b094f314247d5847114eb0fb4538c483074d29a634d865294bb0e8c52dc3b507612966004800294af120c2374a5385e6091a51fc2f5147d293e1349010949307d40e34a4588c6026a51fc2fb071528ee27f80aa947309b40c04a3585ba0722518c41d074d28be1a68156945b0fbc515c0090731289e25c87ce9447092c11a4a1d87720ec250dc0091bf9285e132895a9407074c4ffc1a5109927e602089f1800e000a43cc1c902ea0b7443c49e1841e0232028c083000a01424ebc25104652746169838a9393002c0b849bf85d226a24dec31f03dd26ee245846e936f00446c749b58f561f8a4d4c2350392092c0e68180932f046c031497f83aa0fcc2ff496f897221ca4adc63f05fa)) (q (ReplayFast.packedGroup 6 0x318c37282eb16161ce439a823704ea1a4411a84af0c9611ba065c155010a16d409d80870e761ce466180d1019618d46608fcd0d36140c65585e1076a0fac21583aa8197330c068866f01961f1a068c0cb010a1ce439b837d06ea034466086350602082458540d18196330c0ca8cb502aa11ac66280850e721cdc2d385990c8a1b943218b0b047e2b4433984cf16dd032e6628cc30e1a1c3c0aa808505ba1e3435e82e105de0bac631863519823f34065824104961942065ccc302aa11ac04287390e6e08ec54980cb0f4e2dba065cb890e721cdc39585a70b320e1c1ba84d301a2032c058829b132a229c1008c4d027e0afc53b81f7154d08260ca8cb502aa021466286bb0dca065c31a8cc082ab02140ca8ca10c66330465a8085194218e4662864118c60bac1be837506021ce439b86e516160554661869b195505561be8375010a328432083010c721cdc1c1820915ca0aac0aa8aa084130df41ba80851942190418081950e6e0e1c0f58f9b142107f63728cc0839f28644c6419799860824631408981d223d2017c02f000502160ca8cb5198a021404486e513b23302044c197010a06541c3837d03fa07ac7cd81cf02763314044834107c9022639b8a21079e01845d883f918fa0e9c24e808912090f3e2d5859900f211020fec197027602141e78fa1039a0f7c1f2842b039200e45ee8011002607f41d943df810a3e840e681ce879f065c66283418a061b120cbc087010a16dc6628195070e0df416e8247032e0d0413081ea86830b7409d80870b6e1d1c1248cc50f1a1cdc1a08f9b037a05f40c989c314de0f844e243418186091c09d80870b6e331439b874f07c214a4650824b13b2330432a848309160e9c63e41978f1a04ec0ca8735070e0df437286bd1982011409b8a091059021666280850dca330463187390e6e198c1258a0b198902166628c6305d60df41ba8301032e065439b8387142207ac3628737198a0bac508873916161cec58380c317121cac281855f039e2b8c29c844d079e021430e81770cc62a040e28cc1049a093c1a086a10f0d0f3e39b873b160e030c5c480870e7232ac2f18ae502ee270c62686631502291c0fb8cc1049a093c1a08fee839f0fb42ff41978276065439d87370b56169c0e6883d1f36318c1758755039e05f42fd8b070bf20f7c1f0840d032e2c0463e855d10622b9465583cf077e2b6a418c7370e762c1c224813b07a20e1c1c189c3148e22940dc84350b8229522fdc13b0e7617dc2fd804515c21aec1f08866905b07ac2fb83e114511d7e32084808eb715b41a190608ea71b54083468b917202cc43740b5915e02d443545a1920625b40738ade87ff14ac084438f941a234c073893e862b22b44a080ef12790b1609c8114850f06742e7413791fe04da0d8c1c90bf61b1209dc13b002206c418a80870e761ce465582870bc504ee0d8813b039a32540208b79038d06c61be8387032a04ec0f58c950b56169c0098ae5062a0f345ea8ca708661dcc1f683ef074631d209dc1b1062a04ec5728caa827706c418a801507fe0e3c043873b0e721cd42d38599058a178c0c9813b1ffa135a09dc7390e6a1a4409d41b1836205f40ce85a083630e3c18a81b08b430ffc39c87350b4231343458b390d211a2e59c813a8b4316ac2d3873b010e1ce40be8387070606e42f083c707fe005c2cc80c90ea6133c2d58599087a32540ca85a1093a0e9c0548427023620b43454753819e034c2d58599087a325404387390e6a16841be83750d1e13343a986370a5e0c04087868b8eb62f721ffc38f010e1cec39c8013062a06c40be883107fe296c2f041b1810e1cec39c838707060b140d885e287ff004c00881fc871f0ffc1c7817d0022004c143c19d189a30040c482750d160a1c3a98cc283fb12bc51281fc871f0e3c1ff80870e761ce41c3838300260c540d885e318610e3e043873b0e721cdc2d585a7070e0e0c1ff8013062a06c42f183cd1766266c4cf899d000e0e3c4e583a5095632b21ffc5ab0b3210f464a819517ba226c1ff875f0ef6018253ec1d302e1289604387390e6a0e0c1ba869120c61a3250fc2eb1fc5286658080e71241285628683d8939719240b949c789160e6a482c7370b4e1664267890514490b160ca82c5194d257e12587c491ff01142fa80c2897b12f42394847806e3f723cec52907d110a6214811b02111d4635d895e8e9310341f345f98bf217dc5714711893e11f2218c433075d10b62199076872f0ef421583ae862b0c543c88c95032a16ac2d08397084e0e1c1be819503de1ce439b872b17621d445c4877303aa04dc216843114421c4450f43978b560c543ce8c950f220ef42e087390e6e169c02183cd07460fb45c48773085a10cc21889c713962cc42fb86ed1432016c02c88ff108e0d9c3a48ff1072d272e2e085ab0b4e0f345c483a307da1dcc2168431138e10cc5ee87370d36171466189cb106227524e5c0870e721cd43728cc50c6e2f3a4e3c73b0e721cdc3958045165a2cac388c6e50dda1a6c35089b50e210c5618a8cc08f3b32543c88315077a33042d585a1032a108c2d385c1078a271c0ca873b0e721cdc1c3837d161e2c4c5888be90c92171450a89cb15051e460ca8cb486bb19045924315992a1e443ce8315150e2fb40ca80870e721cd4257835d14f92fb60ca8315193e) (ReplayFast.packedGroup 6 0x136c4da4ac38b82177c3428ad70f7613a43d5495d8b5a0e142ed862c8d8300844e046bb82c6059436086bd039d02260b181650d7602244ae4ab588ea17ea553c63b04912a861788246951b00e4546454d82ba0584019804e89c7138c32386a6820304042a6812695270b5432e86b69513088c04e4a8789f212b2541c40b07d12a0601e800294ef00fc55a4a6f8c6e17ac3704a5b87d2115c1f54a558bd618c437e86de949715242134a4780663e5251fc45b0c551b9e00486e68f2315241d2845f0f2128964b58529142716d42404a11848e0b241244a09881a0f924cdc5ef163d19c61a281810ce205fa2ccc4570c7a0c1c31e8add0b3211fa420c4930749131e24a84c708f505061e7857107d10216281808502822104020899a93a306ac2f2499b80221d2c5fa4841939605060b4816502820f7402f88411335224e7eb83a2908305041ee816502d2017c0088141085602141d984bb141105060a085a9010a28440b48011070a284c4e88381002606e42d683cd02ca21042488a24908316a4235859b09a2282425d83bd02d2059c42088930042273a512c5a9010a11ac508859b002213441c28a1313a20e0400981b90b5a0f345128c3f17e612ec1de81a3139d289650983e707da28920a0c16902c6284403f81f5142627440b2803d006630745d5810713b20b740a04a2985ba08d2508c03914260f9c1f6816902ca266c2488a1113a22f4c512c0011775284e0b4816507c20d8402f899a86c305a40b1838506e60d8403f4a0980662e424e8c0850a0628245098a09010a11ac2d4859b02c6059c5108039144a00444e84a2582ca058c0b3852d020e289411c80a6944b0dec1b983009443133c06a499b8066266a509c473097212ec6034a098b7228242db4a118b52166c2d685a300722e72504c0850c76168c2cd846b0c6e14cc098c16502c60dec1b9860c810b04c40b4816302ca00f40198a09092227640e6805f07da284460c810705ba0212508c03d000214a43738c1094130e041bd838506e62d842948b9493b305a40b2805c93a300f45de41318262272e0208039179527160b4816500bd04c6098816902ca017c4cf41318262010401e8c1493871ab433141318262267e0208033174904c6009813102ca058c083816900ba07341f6816302ca0dec2d1838506e601046438c6b07fe107c180838b193a323c0f586410eae325c24d82630ccd1d5e37285fe826305a40b285ad0b460e34211842500ba07340f2804118822134617408587020dec1c28373006600e42948b6117a202140b4816302ca01fc1ee805e822b045409f83590ead023606c81310119267631a8244933700e45c641f183ca06020f6c1ed06f207c226cc21908aa1a1226ac4d90b2a13524cac069067e050a4a0c2cb043a06340dc49238b02055a482c50b08e1240e20683a291ff078c0ee80c291eb076c0f080c28caf0ca432b48d38dfa1b62453c60b02f922962dd85e488f311e4334489d8b7a407a44dc4bb08dd21ee24180a8812f06ac2dd83cb012e119c2f2486f835616ec0be83cb03b61794435c4670135219e22e8571088120f608d81069063104c0f28060905b36743e3c4331e111ea624180aa8f4f06ac16a817e8f4b15cc36887248f2315bc06584ef09da0e923c6c13b0aee0e9427680ca8eab0e9c1f483a309ea15c42a3845901951a762b7869c8e9f118c04e474787e20e6239dc7ad0ded1ce628384708e6f0604168817c8e6b1194315472b8a9e032a387c17d0e1b0c940bf46e98d1e1a5c27886b68dcf0ee41cc46a38a0e0f6a34fc4c909011a7627781548ceb15242124671859619be110831f018519460d585bb0bcd19260d5817c8c8705940b390048c3700e4001460d8602041a2fdc16502ce02a22fcc16902c6059c44e87f300d621ea2d7c64108f916ae30886130652155438345a78b62185430884610c551666276858d8aee032a29cc3490aea04140a944d3876219c40c444bf85020622244c5ef07d1121627886b4889b133431c847c87bf0b643d241178a8a42447f886f905de045a160c2c10c921a9a1e7c40b17590e2e196860d0e110e1e115809c87071804314437d8246029a1bac4ff0d6d0d0629383e88613107c1d143078a92153c23f42e180c6017c111809a824b1674092827f893208fe05680a905a64002022c045163507f602289d0832f01145614195808a28fa0aac0450d4504ee02284be826f01142c640e1808a292a065c0450b5d030e022838a810f0c1c1b68308808b0114065863119820e0c061813b008a17bc0708375010e0aac00a82ac810f021c3c881550d3604dc061813b008a17bc49180e10d72169c2cc8b89099e2f7c3d3848509121ea433a84730c36157c5444087810e1cec39c8cab0bc20ed40aa8b37026d055609d80450bde030c0708cc2826f04ec02285ef12463282065c0c3027601142f787370e6a0df41ba86d70db214b417f40c3827601142f780871f6102160fa81c4808b021466281950e721cd4395838706fa0dd40aa80cb008a030c0fe862f0c6a0c0465a8b891986318c09b85f70dd21b9c1758fbd161a284c62681eb03de0164572883b1956086422a8237032e1a7434f827f0a0a1e1a0fec0cb018633140ca81fd196908261f680d188560f9a065c37d06ea0214065863b060218bc0aa8cc5032a1ce439b8cb51982))) (q (q (ReplayFast.packedGroup 6 0xe1430f82c30bba18aa08bc16902c602bc07280e710260c3c04485f302ca113c22a85a10586181c30581cf062a011c08b43138c6e4052188c5450df50396057816312b203940b4883702ce006444742c588aa1e8c47b42c382c6059448e80e713110b0605785a907021ad41d581690bb617641608021004e210a160c16302ca232c0738936855302bc1548afe839f02bc0b18165039d0aa60b1816510f909562de85b6842b0fb444941358432187a097c2eb00660722096c5ed08260fa2089c6351299042e35685e281ef03dc35f86bd131d03de3a8895881e70b141b540af82c605940858c208113058c0b2810b1842022405780ef81ea03bc07b816502d2058c3fa8167003221a2057c163015e02244368165116203b406cc16900322022057c16902ca0224074808d8ff203cc00c886c811302bc2d6838509c6059c057888f01122bfc27582c70a8205944798169106e058c4ac815906f6168c1c2812d14321c2438580d9011a0c4c18b8a7f141e008444189c081b3059c4478169106e058c4ac816506860cfc19d807714862a6c160802112822702046c08d08aa08643c3836b0226100412a836702560362046c219011904b610c84eb058e0c6c096808d826a04bc046412d8636151422a821909d60b1c3c3812d055102262a080af02ce223c0b288f302d220dc0b18959011216a41c0815906f6168c188821505860ae415f89c1153629fc4ae828b15fa01dc22a856d0ac21c2c35983df143219ac56b854509d21d6a2b0c167111e0594479816312b20564322865d0cb62bbc50c853f09ca1cea2a0c0af0b5a0e1439984e38c522bf210ac0af02ce223c0b488370d8202bc2a08311042a05a441b808912ba138c22a8afc8a83058c4ac816506860cec03b828b15350c460b280af11e6058c4ac837b0b460c4c18d8a7f06222862271c167111e05944798169106e058c4ac85a902b20dac82382552122008c56b83df09c62bbc29f84e50b8a1e1a271c6450cb228642a286f6842b05a441b8215043227044ae8afc89b316a40b182c3057e24dc4a2865d07bd03ae2d4838102c61f943eb87150cd61acc322865901d50cde2cd83730cf61ca2188c65b0e150c360b180e702d2204c18785a90702175c35a8b17089626342e086450dee1f4c56584d88517166c1b9867d0e5103ae37b898c815f02bc0b180e7075605a440980eb0033006400140af82ca0dec2d1816705162484385830d0cb61964057430d8b460dec0b2828b12421c2c0b188bb066e05a43ff83ab0b5a0e1448f82c709d60c44316891d09c60c3418588d511be150401088ca8a830dec1c2888289c705940b487ff043213ac16387310c8a05643c487c90d56170c47d85a90b5a0f32188c165123e1cc42d1837b0e121c2c318864502c622ec19b81690ffe05642d683850b821aac31487c9123a08643c4830d0616235446f82c10dc216c444185e28583166c1b986c906661ca2145c16302ca22ec19b81690ffe0eac2d683110516247c16384eb058215042e084e30dc61b6c27582c70e5e166c0ac83730f121f242b045418dc60b1c27582c10db61cbc0b281690ffe166c0ac85ad070a0dcc316891d04321e241b587c904aa15042b0c6a90cd61ca22a0c7d702ca0e142d6862d123a1b8c04481630b46170c47d85610dea1be434d86470a8232e448885a10c6e0e7c81386de8ac305941c285ad0c5a24742e188fb02d21ffc22a84eb058e1cbc0b188bb02b217d42d085610b22171609780d88ac316a40b285ad0a7a405c48842c18e5e05940b487ff02c622ec044859b02b216b41c28373197a0b0439280770ada15842e0862d123a086459a456182c6059445d856d0e5e05a43ff81590ac2247410c84550f121e1c3e486ed0d5515862d683850c510b06397816502d21ffc0ac85ad0cd60b042e086a90f921e24271c211043223545a2891c858319ac0448cbd0e5e05940b487ff0b52058c0ac85ad0b460e143168cb1123a08642e185c50bea17dc3c488fb1196168446a87e50f921c4c35384e3058201dc322891111be22a41cf84ad0c760924344856085170c44397816302ca22ec19b81690ffe0eac04485a9070205642d68385051601dc3be862d0d6a1adc48e866b0c8a086438987dd0fca42443c486f7057e14f446f865d12211df60b281690ffe008c01088fb0bbe232a145c59b06e61ca4188872f02c6059445d833702d21ffc1d581590b5a0e14335867d11ce02cc15c8629123a0864174877d0ab60a2a436c16302ca059c43680e910ed022635c859b06e61c9c044487d923e039c4c5444b81ce15144c643ab82c605940b3887d01ce21c2044c5a306f61ae4384816902c605942d6838502ce01dc35d8089106e223c1d58219042a2bf44e0862d0bba008c56b43ab82ca23cc2d1837b0d721c2458085450636058c4ac856d0686059c4478169106e1cb40ac85ad070a26d41b587890fca3fd43358a9315fa18b41d58aff0bb22b5c22984e90f0d0eae0b288f30b460dec35c8709160215140b189590ada059c4478169106e1cb40ac84eb0f56114c22583aa952705643c487bd02ce223c0b488370b520e0422a84d90f0e170427586b515fd26d60b189590ada0d0c0b3888f02d220dc39685a90702056416182b9058e0afc4e08a9b15fe29fc4ae8afd08aa2b0c35a8a930cd61a0c5778ff515e6) (ReplayFast.packedGroup 6 0x112a3c8c791074d04f6397813c95fb18e42a0420f8892083a0a0c5ed02810ac639782b095e70b740874aef85a609ca3c5c2dd0f152b9e08d80a695cb035c3d44ae388661d8a570c221065a07ba56fc31f05fd1b5e37e86d692f30a044bc4add88ca2d1256bc2e904692b464da8a80817f0a0425d8473017e1f02561c3b90d812a8e2dd8a9d8bde415254dd0010b3a049a549c111049602b24e1c62f13852a0e37e903290ef0dc417f47518bde21da1eac5ef0ea1070e1408003046e070c0c540f587aa000a05fc0f5017d29fe564866694ef16e480f439189720ec41c8846e94df288c58a817e948b13b43494a4382fe06040d488f494331cb439786c2941f179c1148628936b12ec4da846e938317b419949bf8c5e1ab43304421846a108436242558c5e09524dac3910d81253e284803f08e2253c1ec498f83ca281a4c6c2270135262e2d986fd14aa1b642d383710e7d262613181f0930307ec6e24979959207c24b6c3550e512596318901491ab1bf446a8a5492bb1bf43334959850622624a7c393000525362988018928b00cc66b49418dc618521b3c5071fa50c0e1b985a306f60c0c1b349378af21c9a458c2851161248e14082851dc9248609580be923f092c0ba45338b3e165c22f853307c923ee31788fa81173fd40a1808b0fc9247628183ed07c924462f7901e91f71ab4332412182420b82346c6ad0d1923ce35681810cca03ae075866291cf0dac065851707c9237e2f78fb091ab1b5c1a5872891970a0459f448585aa121245dc4850cc922c66fb82811cd510863718420911f17bc58244218496199a20cc4190841220e296812c87ab00041ea839c90fb0dc40f548778a5a0fa2438c00f0c35054e1a4815290df12bc3e7486d8b2a055a432c4bb10e5210e2198a76908301041f783d9154611b41c5483782ea07060e0823490271b0471a480987de28aa3aac12b0ea91ffe00587d48ff30fe40eb80528faf00343eac03300051f261fc839c8f4b142c3d1c2ed10c51e1e01880028efb2e4c0c4477789820a1405f475b837205e23aac4c1017d1d4629683ea81a30fb406883ae8e831a642e7473b85de1dda389c1d30c011c2e74282e91e011bee24186f888d311a43b146f99fae0e8237bc2ed1f751bd61dc89c68ddb0ee41d746c9853a1a4a014c08100511b0625d83b08d7b164c2ce84d08843108406546bb823602a2355c19f02e517ee25685fa8d53167c2a782e08d37089411580608d13017452280628cfb0c940f5432784e60c9c054467b85aa1ada33bc2d309e6400232dc11101f517d619383250bea0de419383250136017232cc00f034a05ca323c29d033518b600a889b1ad9187e37282ef0d89181e37286548c0300f417481c888030fbc20045f788460b822fac06308c601722edc34501850dae203836a8bb31a6c33b45d7808229622e2c2511f76000c0e081748b1b0fac52d858c8b87059c0b280a68b4307d40cd4591820e14d22c5c43d0ae215dc3af456183ce077c0614543802a35b22a0c29d048913ae004845489d30fb437344e38a8e153c1f444df807e000a26cc0c90155134e1d98469885621941f5445587720e6a227c3b7166d112e29382a90b320faa21fc48b17c906fe59c824482e306fc0b844018a1200fc1ec43d587aa11c21efc00f00050eae25d8a8a87170fbc1ce839500022a741d48aa2870f0ba47dd438385d63eea1bac3b915b10dae20880ca86cf14cc00c434389061f121a0c03d1aed0cde01e8a58862f12ec4dd431588e24254187c50307da0fa2159c03b05650c3601e89be858b1ccc16242e582b61d6a04bc86f012d0b1e3aa83e6827b0c6c09e42c38c662b9a074c21901d1083e10786848283102c0a041f38e5e07ca085c5b9021506de2f68a82836b06dc1bf81b485830f0c42042bf84360e0a154c5ef06810a2e32090088423059c7fd41cf8a8a150a0acc355124504e627d83de826b0b6c1ba411988d20e1a08bc34b0f4903de2aa838a81e3190412440ef8c82091a076c4d30b9d03ae19685510e1103a622a808f087e04d2073c4c10761039631d829f0489036631a8664815f07940be408d8b62100c1d1845907cd0066057801901de0064057808d01d203b4436816301b1023600c80af02c605944588169011901de00680028033059c0b2807710e205a43ff88f3015e058c45d80f10031022633c85b680ef02bc07280eb01120b9403b408982d2058c05780e501ce204c04481650e661cbc161898d0c0e18244b6806500922e0a075c16902c602bc07280e7102602242cd816506e6084410c83150586180430480eb0e4e1ca431b86de81d705a40b180af01ca039c4098219058602240b28211062a182c4b686090896073c18785f301ee150c3ea8139023101de0b180af01ca039c18783ab02b205941bd85a3022e16142c584df09ca13ac274898112f20aa44b2833709b201dc3c480eb0d721aec32c8706822f058c05780e501ce0eac04485f302ca045c15c82c7057e253c1548945051601dc18b81cf08961aec2a187d50f96094c1a1856513021a0c160830d05850d0e0b48163015e0394073881302b21eac22a8715058619ac1604317811216a41bd85a30bae196c5378706822f05a40b180af01ca039c409830f075605643a090471596008c08b8021015e03940738163126e259404485f30b5a)) (q (ReplayFast.packedGroup 6 0x7e60b4816301a61b74041881110a506f60b385a90b36058c510838506e6081c00a81ff01a605a444c8b8d0dba202c41181bd03a220d40fc8bbe9017059c405888700420622405c165037a07440238bbf03f223c236ec16902ca236c41580471409162e103859b02c605942d1858b0a6241d4297458b8022081c10286dd0b5a162c1c28373002a07fc6208bcb03f62f2c0b489d9174a020c60988288dbb004436e80850a063f6a36ec2050a061b345e286dd162a2e3236ec16902ca3ebc03242078dba183410346dd9016081e281820718b605940b386dd0151202e1bd837305fe081c281880b173e20743668c59173e2c5462b481d840e30342d4816902ca16b42938c6705de1b3462b83c7077220cc47780470e75202e366820718ae1d1640589c48dab124460042078daa081c0b1816502ce1d1413a8ac90b851fde10280648e8b2fc406a46d5845a0dec1b9801918060bfa366c16502ce1274054443d88160e8a181c48b06e9081e00880151042081c0b181650606041c16e843c860708b41c0837b070a0c0c2dc8afb037225345ef816902ca0dec1c2817d0b2212441e781ee887b2fa411a4207845a16a42cd816302ce1d143fb85a90b36058c0b285ad070a18bc00a8011020e042440e86d50d9a14b41998205087a0f344ec85b7040e169c60a8a4b0745207611681308fef208440e822d0b5216b43fb88d0840f0e141b9820693970ef45e948d1879a0d6a410c22d0b52166c0b181670e89207611685a90b36058c0b3881d0e8b1d14510481d8b52166c2d6838506e620741e28015002230542208207840e1d0c5ed481d845a1fde2dc8303860624444a64753855603523a2c38106e6005415545918b52168c2fd413182620c0e2cd8302887705a40b1843b01061d1221dc16902c610ec2c88753009a201c037881c8ea705a40b181650fee01bc3fa459182c60594025806b009222b221dc43b00922f5221dc16902ca208402687fa855b0e041bd838506e60ee45d1420588760ab42de8bed02d205941bd85ad070a0dcc4e58205154a06ac5fd858f149216443a9901503de18a402f85e313a21a0c468847c954b0e141b989cb040a2a944e58bda954b305c6544a498c7218dc5fb49cb802610ea156c43b00260ab23dbc52f02110ab65ee843b002a272c0e68a4906e60e041568bed08762fec2d485ad079a166c26b837307020ab43db8bb917862f8c5e9828509820ef455247b78f6e10cc60b8c8a97f706ac2dd819a8f6f166c2d6843d0b52135c1b98381055a305c62e8bfb0f6e32ba60bc5a90b3616b41de843d079a1d0a0dfc19d02ee06fa60ac3b9077a31ca609c4331925303e0e687749813058c0b28106980f0dec1b988249807058c0b2810897ab058c0b288d700d222d221dcbed180607942cd85ad08760d841c28373040205a40b28c9317aa312c5ed8baf086607ec46b80491051300e1bd838503de30060b4816500be0fb42cd85ad08760d845ea8c9297eb166c1bd85a306e62fd25fec2dd0ee92fe614283ba97ef166c1bd85a306e60c042978018929b166c1bd85a306e62532306c16302ca0dec1b983ff0c192fd6182853500312f763218bec8ea716dc2cd816302ca0dec2d183850bd607bc5ee87530a6116462cd816302ca0dec2d183730602164400c4bed97da0e141bd89c503d12fc623a80a897db13a41c2837b03d607a420f8c2d000e13a41bd838503d607a420f8acd18d5253617f894c97d3092c2e14bdf84e6170a57dc59b0b5a11024a1c2710b851fc601387f08e8705a40b18742904b190c17f480b87da05940b38afb01511d0e4a18743104a01bc405474382d2058c3a14bdd8b52166c0b1837b0b5a0dcc00c819705fd2f562168bda979f037425280a8977b128c25380ca81bf037c0554bb38c7609125d8c2d9175b08840dc4b3586960c12597c635165d1f860d4825902fd1e7e27b80aa81b312ac06c468589f2035233dc17f0cde0602323c2611649163e2de8646832709840bd4179832605e2191c3230609162631d8f8d166a13c433d45418c761502288c22701390da62b4872d04321f621afc7850f3e144210fc58f06d20d7c2c486850fc21c5a02bc057043d0cae110832a973b08e426680a50219176e16485da8b9312e414185c9166d0a46148825b04892b960168ae507352e4e002861a9713029c0558553024d2e0e00386aa96f335dc6d9850d1b9516362c68b790a12142c79a4b799e821434795458d9d0a39e42838e76899b190423f444d89c61632072c44d099a0a7c07280a301a92dbe3058b44966b18ec14e85bd0d2d0a3e147825b04812cc6083834d04912cae76d86e51da52c963208244963f18ec31f87228b0f161c3f2421f8aae049a0ccc63504c609143388246831f18cc583847c82171ab431785bd002606640c7868f02160d4c10f8204963706ac0bf42bf835616ec32482bf0335184e31886670cc213ec16a86b488bb017c22e807905c11546309860f065b0cb42a887068b1b13b42c64b178a8e13b42b780ca960f2c1c1d24a3b9476199258ac03516270fc41ec4b1188ca183a587c34906012c36180834902112c2e34e840902760faa583c3a70d3a11fa395c3a5074613b439549b5936a070a582c27102fd2c0603e810e95ff046c344453388b214ca162c16105891d1e006874685cb1cb4172444b8bde) (q (ReplayFast.packedGroup 6 0x32e00c80ca81870064061416380121bd2098c29f154d021602c8a88809b17ac44e4019809a02146018018808f1a2c4724019803205940b481310922011a098cc01008f013401e8046809b013400140d3881617b4307404d803205940b486d50262001402680071731013600c838106f60e141b986cd0c8600145b081630746013400c83a50906034c5c28bb482c70dcc1c080190d9a0dec1c2800516c2012c069404d8b720132098c00500320e041bd838506e61b345b08bab01a602ce1de86c0809b04c431b85ad0b46244480a842680970ed436040498906226a00ccc7b001231ec00c83ed0091011e0198b948033012c2e180b3009a1d44023837b070a0dcc02181630a06006441281e882c7012c0b38c570096058c059804d0ea23044174820682cf012c0b18bc5016601343a88c11006e166a0b1c04b009a02cc0b180d2808f012c059804d0ea23044069804702562f140b1c361055210ac3b18c6e809b0134025816902ca08140328ba107ba31ac0b184df1821011e025816902ca01940238ba082c702cc026816302ca41d2026c2050096059c5d08c5718d605a40b1816506f60dcc026848918220bfc1748765071d12260258c6b02ce2e840268035091231fc2d48002891302cc32285910a5628d400c404d809602cc0ea8c77150601343068590809b00d462b837b06e6304417f82e90032140c1ec804d01f5012e004804a82cf05a40b287f6809702cc025875101a60e041bd838506e6059c24482a90a061d2c5ae41678f0e02cc02589c50ea22a045ca404b82d205941028065133e000a024c16502ce21ec1ce4047809205a40b18165009622cc023880c809705a40b18165009a012c3fa443b8a0e0f62059c43b0166170e4e28ba0816710ec05980330b370f7400144bd8a0e12f2024c16902c6059449f88ad0092201a1eec00b07b910ee3eb8745175d0f763218c2c81f304ac07c40b386f60dcc180816302ca041c5fa843b0b460dec059870706e60c0400c85030b3631fc6088c8507ba218c63b85ed0c2a0734300459b86f60dcc180859a88770dec1b983010032021462b8077087502ce1bd83730602058c0b28107016516a6006800b140e30b2059c37b06e60c04059816902ca166c02f8ba08b3700640428a588877315c3a28b9e81670dec1b9830100320214059807718ad02ce5fa80190a060f740598c11184e10ec37186c4887700640428fb70876307c2c5c5ed0c2902ce1ee8bf50032140c2c58c850b3602cc36285ed1281166e021837b070a16a22c5cbf507ba010c1bd83850b1617b42cd85a9928607a22cdc3dd0032140c0b481650c2a1b8c362859b03a21daa2cdca071875162e021837b070a07bc21d860103a2281c619443b87f2075450640b381a6058c0b38c7703aa08dc49e80b311090f7617482eb184d0ab637d847081a7034c1ee8b9101a605a40b2874513b20ab45f943e380160f860e8817487bb034c1ee80d307c22f9c2e1824b0c862b5c5f743e181a6170c60482dd07c2288c5f743e181a6300c042864307c22faa1eecbeb0016170c12583dd02e90f860b18165020e0b740ff402f801600ba1eec0d303a22faa156c4910409081e0698c11178a211c5f941f9806a254a0dec4830b5d034e00a81f9037a0814069801905ba27645cd8fe300222e320fcc011037a010c4cf81f901a6006416e820703fe2efa103c1f9002a06f4021899f01a6006416e81ff1fc630aa0ffc1d1039107e6069816302ca04240698c07003106f6069801906e60dec0b1816502120c142f785ad00220fac2cd844081cb26b44f1806f1275034e008858b040e0dec1b981bd0c8214a429383050492039406982ac81cb03940de80150b16149c294837306f60c141c281ff1782302c62982ef156a05a40b18a4112ae01a441a40e5840e00542c581bd02c60394293852906e60dec18280ef095e0ab40fc8c50855b16bc24186410a520dcc1bd8527060a092413a88990c861b345df8375178907e61b9837b060a166c392816902ca2f046058c5305de07e45cd84910e8a30fa0fcc5a9070205a4041883b0cda09943598838837b081c00a816302ce06f425780d5053e07e462284b918a107e60b38163040e06f425780d5053e09d40fc82ad09722f8a156c16702c612bc06a8275113107e644c8bd0837b081c00a858b02ce16a42cd8163037a09d4510838506e607fc0fc863b07620ed415683bd07c232a20fcc63b07620ed44e583b907c22f120dec207002a162c0de829f17b60e141b981ff03f218ec2d4837b0b5a17e41e685b906320f742f683e303de10ec5d745f9870a0dcc0ff863b070217e415683e1037217e40b386dd0bf6222401089a08dbb05a40b387ed004e20522fdc16302ce01a4011887487c316e41ee83a2855b07e431d82ad182a0f8c1f045f982d2058c4178a3300d2251a1f0c5a90b460ccc2fd42ad86f60e143a18c15055a16e41ee83e7087617b40f743dd87c216da0fcc5a902d205942d6849105c21d141e383dd07c22f143a18fe70b7230520dec38506e600540ff858b0b52166c0b4816302ca16b40b38a21037a124402f874507ba034c61f8bc5078e17e40fd8743004620aa0dec385040e0dec0de864303d106f60b385a90b36058c510838506e600540ff858b02d205940de8bc1173607e41ee80d301061ff4411804d109d) (ReplayFast.packedGroup 6 0x42441b28969075225ca1b2c53d0de504fe4cc81f31181045626d815b0ace0cec313813f01160d6429f811506ca1e0a3b3c7ef0ace21a405c833b027e1d9c3b487790fc615b44f6821314cd21a647181f3157d1fbe45b81f312f9189e397853d0c4d1dae08b81df06e218c437e86610bd62b7c2d78fe70ed619e436b47eb86e21e123f3c59d0b4a10923d7c2250c5506660cc845f16211e161328ade8ed7152429885970849189e3c290910de518962c9854911a90ce605c820e85130adc0c2833905110d4e1a980448c0717ac37e8631044a059c06186df0db21c7c38e85190c06169431286b48c071dac31544b78bd61bf431886d90dae15242ba81050a610f162a4856f0195066627d83c4816f1b5c52a871f033102d63d787ef0fce01bc3f54047808e02d405c80b710d1022e4868929117e2374475833d0115111e3398603096d09be4a4894712a2158c223872f0e69045e493826504de189c493826504de2a0c2f586fd0c2211843188661127a152406586b109fe1abc2db81170db2262c43b49198a7e14f448c498b820602a208bc5eb022e262a49ec5eb0dfa18c433086d714aa0d2c04487288c4f2a0c2f586fd0c2211843188661124e0b542ca8a0d0dae1c7c49e86270185283654185eb0dfa184423086310cc214942b986d90b6e174443bc8770c5528260ea8050940b147c06549e1823a0bc408346778cee11f24ecccd103aa36224e5c40b209e10f24e2c40b079e050422c49af88c22dba22cc3a7074611642cc49a1876e03445dd499f84e202b24aec0850a22255e23383a292a7148c504494d823601723edc0390fb51afe22f84fb078d00b6004802d01ae1afa4a1c6fd0c21250615483ed177512de33984b68d2b16542ce8694927f238c4878673122924f638d86b506fe18aa448c33f011520fe75481a31d2d1fc62b1856513c90b6e27f82db0d6914de29b833d067226ba3cdc79b0fe220fa3cdc0250042224225bc33d096d180e3cd84c28b371554301870886c30d842b784170b3524de2cb85a509a124b620180ca924f18c44ae48ff974e098414f90568daf18c42f586d691eb09c45038b0517621992478c6930d1e0d2c49b48ef84c20a7c12248e78a4e0d8a45dc3a508be109a459c29d20f122b62da8664912716cc332488986de0ddc12d83008f9300343e44887876e205454548858c82190a43dc63d0c8521d6241847a8e8b15ec3a247418e821a4a429c1ab1609154e2a984ac909f09944ce484784c240fa3acc49f11761c423aac2650a811c9e1748f928e470a143aa46b784c215021a8caf108f505e61308178869b0d141a6810685e71b541a8810682f31f841458b25068a0dec0bc4243850a08ca10ec0010c09064e061837b032306b40be418d831a08740c88192843b06341a98b1f0fc2087439389370e46165414e86c90c922cbc35b421d86a6090c179821d1fbd090e1a98b1f201106361a987e10436030c1b9837b124e011458f8243031a1c3a179c2f301861f84100403b886600ec3ac83a68ac30c742b0483b8ae2115c06547218e4215cc2bc847a907313ec359483589ee2912346c5b90d190e7e24e8feb0b6a0fa41cf83a4906712ec42b44898af615fc512439f873e11fc23d85b509110b3e16786810ba624b2417c88b08261fb2415c1d1038d08ee11c823b164120a614982a306f5209614183fc90470b5c0dc479b8f361f7a410c0ab05920c9e19380aa903b04243a2810c902b12bc5b8839a90230de41bf8272885b0fbc216480d87f2420a405c3af04120e620d8c2eb0361201e049805e8fef2ea405446778cee02a23fac4f301511fb608d845c8f5b10cc6d247a99412103421588928e4b0fcc3ab456d8aca1c9228ac5ef0a290a36030812684270adc0c2828c82bf057c29f8212811715b4037808a891b00443b2420f841e01bc19f848c8f230cec2b581428f1b125c1d34205868a0812388c6330e210c4618d83108e6b05742a287ad039d08a611485dd0e691e1e1e183a48ed71ac406544b38ad612ca3b2c2db09fe40023a2c34902ad1d0e06081588e1b153c22f80ca810b118c04241ed844a182c0f7870d03d91cae27f82db0d651c9633987148df71ccc4f041158ace02e408a46dd8bbe04e435a862f0ccd1a7e31c869e836b1adc0da81b90442281a36ac31d068e030a366c23508e2193436246bf82e60e6c12587a881c30f3c0db80e108791a7635f81c88d1711641e6467b87ce19c607083e88cdf10340b44493892613f41d2418f8936063a246c48d028515760fd80e88a2b14541f444458aba11141e984348cdb074468a4643893a168a306c52b20f22e744ad432182120c8418045fb808200cc68745f98aea15ec3af45db87820e8a2e1c63d20290b461bb82d1171116b674782eb1cdd16a652b80a8872b0edc1ca45a38b4611f20ccc31d0185006600c81988b470064583459b80321caa2ccc0191779113600c844c831f00640c7459180322c5a2b0c0190bb5122600c8b0a8897006433d44198032290a1eec01908310e3e00c88e6870b0064225436b80320daa1c0c0190ac10dee00c88f486e7006447f436180321a72163c0190f210a7e00c8670840f00642cc4205803219ba0cac0190f1905a600c82c6808b00640224167803206520aac01902a904ee00c813a826f006409b40e1803203820b2c01920d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9442a406f80aa18c437e86610bd616dc2e9806f165a0ea45b5406f8c621bf42f5866100aa26fc2db85d30c1e1ac411d80e5022a008c2e085f302be0d6c037415f90920ea442f406f842e04fc3d8878f00de03a653583a914a101be224806d086a03a41e8806e82b71b7c2b986d8827f112431141158bd618c42ea85b681cb115c41d81650dad008e31886fd0cc2015435889bf0b8217ac3078927022e0c9416a85f30c8a1ae407285b70b76174c044823b027e1b6436b804502aa0f142b7844308c6135c0588115018a0d24061820b0046056c4f58a0113aa26e446688810e5a138415c89e30ad2057a0adc3650622231a011c7d31596188c4e9887f0046206a09fc5c10be61ae429d83530af21cf406584d7172e110c23180b110ba045608a8583027e1ecc84886f313c615ac49d413f827e15ac40c88f713bd04fe49c81d91255045608a88c5139a20644ef89db13c6151427082c4822b04fc08a89fb135a083c49d413f9266269410789e8822b04fc1b286270f9613841ac892f1346265440b40e580aa18c437e86610bd603942e985b681cb18c437e866100aa1ac44df85eb0c1e045c49382d50476039420283d50196148405b87eb14a9039631886fd124e17ac33082d500aa26fc45280890b82183c08b85f30c8a1ae410981990886118c0728353027e04544ee8935139e279c4f9856b05b5045608a85630ace24c208ac15b022a209c4f1415b936624cc4d289db067227a209fc15b02c22012072c199088609bc02a82130c621bf449385eb0cc20b544df88a50112170430781170be6191435c86d9008a055429b821f0fe20394155872f056219cc46189b1027e26ca158c2b113d9087e4ee89f5139e279c4f989ef043e15a416dc4e10c4d066602a821306b609bc37e85eb0c1e26fc11d8631124e198416a88a501121ac42e081170be6191435c80cb0ab215cc29286d910ba011429b80e5084a010c1c0805905f201fc16d89dd126a269c4f7882d0332083a16dc2ab027a233c33988c28557280433989b884df015437e85eb0c1e26fc11d8631124e198416a81170dae295446a834b0b2e0e040a1423b8bd618c4312421380aa1bf42f5860f0c6214ec23e84b6811308ec5908345055501161a3804480df010c21240558dfa17ac3078927022e0c94318866105aa01bc35a82db0c261654044821308261ca41b880548427045c1ad87e700b602a20d9c8e10ce624020ccc28514fd0556081885c81131bf42f586310db21b5c330892705aa01bc35a85a50b3a184c242860f022e02241b881df0f0a14b40a1c35b0849022637e85eb0c621b6436b85950b3a249c33082d502ce0224209810588fa14c2044c927022e0c9402a406f8dfa17ac3078927022e0c9431886610d5e0414044806f01170f7402a406f924e18c437e866105aa045c2f582550c1e1abc082808903660c94061871d0db20bec42e86d70a9220ec1a486d50ac20cc433585f30c8a1ae42ac856f02aa03940cc82b7017201bc058876480df136c045815d0a7e084c0a1899914f62dfc0378733089212ca0a1c72d0e2a1f8c3b487ab085e11240a1899084272adc5aa8a5f0e2a161c10940b989b60d943e5825306b2156c38a82e504de056c05c81430c4e084c2178a6084df1cbc460899304de25d2172c72f157223b41378ace856f0c9416a80c3066219143b280b1056e0d943e5825306b21c545a4898714da01bc0a142b794d626145b98891168d023e1b2813d0fa6242446d87fd117223e43d0806f041a114c0474199864a0b5406183310c8a08640cc897716b22d5c55d890f02b61cbc1888217056e0c6c5c3421984320adc1728715122a299c5b18b5f0636084c3bc815d0df50b963ee87df21221de410988d9039e299210ccac1129628dc4488ab083330c9416a80c30662191413881e9008601640cc88e3027a2afa0ccc0b9056e203c45b897d12f6086438c40e581ca279c4d9893301720662072c2b10e2a1f743f190910ed20d944f989b9127603944f180b90f210ac64fa8a0113ca27f446784db0e5e09be2248734833327b449989a51122276a0aac9270c621bf43308117064a0b542f5860f0d5e041404480c30e3a249c31886fd0cc20b542f586d9022e0c9406182fb10ba02a2082c405081e032c290871b0dad022608b83710c621bf433086af0bd6183c493808908361054065871b0db21b5c292878480d322d43fd806911ad022631886fd0cc217ac08280890db1045626d8626820b18c42f585b7020a045408b82210436077c31886fd0cc21abc33585eb0c1e17cc32286b90cf21a0433f86d703321dac28c81031076038c212844302aa2d645938b7312321384172415582b607cc46488f912122394487891711b6246c15b84e10ad60cec1584105822a045c0ef86310dfa198435785eb0c1e17cc35c89650cf219fc36b81990ed614640828103107610944c189711172261c4b1898512ee110c3998569027f138439a41158c621bf433085eb0c1e12bc3b58089022e18c437e8661172e038c110821b0d5e17ac335860f0be6191435c86d7096e14642928103019620ec0aa8443022a1a042db41158ece136c08a856d027e14f4137456d89b6056c2b380b90c4e2aac1d48ab6822b136c08a826f02b6159c3138ab7147a224456a426f84de22ba08ac115027e14f619e856d0fba) (ReplayFast.packedGroup 6 0x15f40ad455983a22a322a8c48b0ca514665058ef2894312847e2449b8a321e7222dca130f39108628184208587116c1e7413b893604ec16142ed85da08d209dc13b074110de2f68550863710dc18d45459e1e1b94783453f8a6e12742a4857120b514f62d988930a7a1982298c5490a610ca607b87090652060229ec3290e1114ee19281ee8a6f127423d45318a9e11ea28cc5b508fd144e2da864280d701ac69f81d11d6501ae0ea806a8a2308844de44f38196125e24b8a3089e3074c54644e58cb602b2207c4091259046620783e6813b0274288811906fe2aca22cc40b08b2222a1f4c5ed07d1138e54b8b3682b3141c238850709062ba2072c15901c9138631c8642896f20fc25b81a51da105c60b8818689b7092418e82448563146c158440f881e101406544d18e160bbc1758e6c899f00e401e8d74868300e41a044b7833e20fa0c8c191018512ce0d381a90185123e2768684890b18c437f866288cf1b0454b889a82db05b411a421d82fa073410e445389ee16ba228c6e316a1111e2608a1c888706945ad442f9fc626ac44c44258972215a1f9c25f15410f1624e803a8383003c00181c11f810ea6296810e813313cc1e2405980b202621b4c2cd20010d961758d9a86b3376c2198f6286a713bc268433f8012186a19dcc0f00b9054e03f801102a603fc02f433994b60fa420780ca8663138c27a831b8872032a188c5ed1fcd0bfe1f98a0885e7010401c8d9685cb10343a842db8146099c80183a4858b283c2f042b99b5607ec76a42b78cee02b2158c51301950aae128825281db0ef40d180ec851333640e88d8684df09840d9c8471fbe2ecc0d9818084a70694003817284770dc417940f9806e03e20b0c16106d1084e2528a3a808f084c023421f8aca111a0dac2d90369086614e858882b717ac0ad4213816222c208bc117030102d62cb80b4841f00fc50a420b8b7a1b2206fc26701bd081617b8b3083e716ec4e841e98d2a06620ecc529073d073e317868c81b3099406c41b3859608120ccc5491075059627a870c82bf16044b6415b8c6223520aac6ad0c5e198419488fa821716e4085819a82871a4c2bc868e827f0c2420f81e5015e07c4114902b022d04f6233898c822f05f41d383a30cae08a430b4105926e1642074caaf0761039634b868f0d7a24dc2bd84f1019502f600e80bc818b00d421d40b993b207440e98cdc816f0ba40e540b58b4a24dc15284ce811f13b43fa408b894a0082037c6fd0cc501ae0e98d0680d3204480340559c8e0a0c70b40479bd20a0c6fb40239baa337c1fc8daa804318c437e85eb0cc2045c0108225004616dc2e88a3e8047045c0108927064a18c437e866105aa089406186030bd616dc2e8862b0b3e165c2d286b50e3a19fc36b832504e211f40f4888b0a61008631886fd124e17ac3308055137e183c358802102b61b7c36c873f06e2045c192808a804318c402a86fd137e17ac02380210dae15e446a4021808e18c437e8661124e0b5408b83250bd6183c02a86b1137e08ec0728045010a16dc2dd80890ba6045401185c10be6191435c83c50ade1b440aa8443099e135c2358b97016201bc0348165016a14fc03580c5016e123c3ca8acb011e218401088a2816f1394270889680d701fc03540b5963a009442d406b82ba191429f806b042e04fc3dd875d091e13845288199109101ae4c88b2d10c229cc5bf833f00d6138439684b280d302c42f98545039e1f2c3e887d306b2156c3c98acb016a023c034848f0b0a13844228a4d132a259a034cb4312f62af40348858816b02c42f980c50692030c105862315be08b405a8a6305122af205ac48f09ca138444a406f8162191403780c50692030c10580b7016a23f205bc6230f621ecc12990910f360d940b2892911d60cf42b4871680df191403f806f016e0594401819911b902de37983650b06244c48388d9041e22da037c7cb0fa60d64565806f011f085c311406f921623a445e880100d301ac3c840478c621bf4330892705aa045c2f5860f00aa26fc11d8045010a16dc2dd80890b8217cc32286b900de011c2218597080a2354368815500d2023c49f83650fa62b2c08281670416188c49288e90ce6245a047c6fd0bd6183c3188055137e08ec08b8085008e10142cb88d500de17cc322808e80d31bf42f5860f0c62198402a86b1137e08ec0728117010a084c46a85f30c8a01a4047c1f301c60412034c07f1ece377c2198068808f045c37e85eb0c1e02dc0aa8055137e08ec31886610d62032c290857301d2156449382d501ca0114042806f0b6e16ec04485d3022a008c2f986b906b61094021838103be0cc4322804701620354047821901720ada047c13d127e0d9404787d303662b2c22880b5804a2002023c13d00fe1d94023879b1ad6023c05c80b5004e06ca05bc6fd0bd6183c318866100aa1ac44df823b124e0b5408b80cb0b6e174c36b80b70e3e077c0a186fd0bd6183c318866100aa1ac44df823b01ca249c08b832507aa099417f40e98a7615d436b406f924e18c437e866105aa045c02285eb00aa26fc2db85d30c1e1ac411d80e5022a008c0b280e90196156403740e98dfa17ac30786310cc2015435889bf047603944938117022a008c2db85d305aa16ec0228165080a084c03f815f01d206660368d8f04e2067c6c541659632)) (q (ReplayFast.packedGroup 6 0x1e1600481c28f070b74145435d895e0d723bcc4af08f51dbe29483628edb20e42f1476b844e1a22393c0090e4d1da60048eaa8ecf3a5c0058d0c8ebb34bc2ec8d2a8e8b001c50d4741800a33fa39fc009000a343239ec009000e3a8238ac0070e291cd60048d948e6700240028cd48e5f0024701472d80120014676472b800a348a394c0091d811c9e0028d1a8e3f00140048d328e3300140048d308e2f3b640068d188e2b002474b470d82fe2eb40c0470b815a0cae0bf832b03011c26133817e841f0fbc10746ff83be21aa37dc28512411bae0ce8b5284d318cc1388269093e084c37546dd835a2bfa2c2c5b50b09155631788f2823f167408f4323801a1fe206cc0d9064508ee1b7823a85a30b5c16843298aaa0ca219cc5ed0671116e294845a8b17102c2c545f788121e321b4c0c706d111d62f58942820b11d4082428d89fa1db205fc28d017d0a4631d829084ff0024572415d85b21b72044c2c9011103ce0ae80f2823f047c13f43bf8b2e17da015c1a3077e28b4015874c8df309ac80141a188e229d41ec4171800606840b846f38022384a36bc0111c291b5641e86cf80ea2532365c0111c491b26102838115a6030a33cc525029a04222bec48312bd15760088e328ab300447274535897212ec717450190f63702278c41f0612046c1e082e089d3046c2958b6907fe2144067874488b3120c35d43c38a4a28ba1d0c7c515ce107c54342cf951e36da144cb090e21081e369850310de120206cc63f01b214d4427835b059e4152066c1fb0e4d00c60e983a0805f0e1401780311d6901ae1e18902805f00c40178289019a01ac2968751002210341ea820707da1b9c33c8e2480d7033429683d50ea2081c0188d410062033429683d50ea2081c01784591e7606dc035803300160f543a8852d07da01f4594810888b312840664289805e00c406683d50ea214b414682071e2503361c2869d00623a2a017c385005e1a7401880cd1aee1d441f6840d0dce3692066c0310d3a03344388e7901c213c4744402f806211641ea87510a5a081c144803109d2116429683d50ea2081c0fd802f1a52102c3ed8d3e819b0f54296842b00720332274c4a108b31a7401883851aee1564680403188b200c43a883ed081a067c3738eaa89cb1d8c70944a189d21d4222ed083212a0ed42418500806311642f78031081a1d24215845d0daa145222ec5ef08b219c4018c0310d6a39fa11bcaf3046d11660cf8d09085f00cc13c40cd83f6072c3c580cc851b14b41ea82fd1601067e4f88001033e05c205fc52d07aa17bc05f828c874318fc43c428d8c7e0bf4146857d0dc10a3683c82fd145e043a066c03903f601ca05fc52d20f20bf4066810e806f00cc6674031817e11ac01880370a2a16542d2859d085e08b407185ef081a1d2425084590b32117403c83a10246139414640bf88d610bc34e85ef0aba02fc0688dfc8abb11ac0088030806f11ac21780310d3a2a041748011000a1f0467340318bde00dc33886c9006e17bc338869d0062000a01bc42f0d3a2a0401b82e900023f8201bc0091b0900c6018803719a110be34e8eb5085e1ad436585150bde157436746d589461be2367c69d0bde00446fe8469897611a2365ca810d931a740028d0889a712e426946b58bde0342217c6b50d3a17bc338842f066e3612217c5ef0d6a19c434e86c9085e3a82364c03714b11ad634e8ea50d3a1ad4668800515011ad601e863f03f61ad444c4083810601c235ec4510c211ad64d581ca8abb10343a484a308561be2068c3b901a21b9a28ac5ef0a2a0f9c1f5852106d5145621c831b06d61452272c4fd03d60dfc193416d807a05b2236c48308da1392016c19f077200b2156c40b036e0f3c281842b055900ae2e6855d00551abe1dc880a8a4f149c5bb416d85d205b234ec03d13e10a26144884c8c43074c0d0862086630cc4338c903081a19c43a4433192063f143a4808d06611a5e0cf8b748d2b074443c46938982212a346c19d0b1d1a1631f901482db000c0b681c883770c141b78371068e06ec2c7468188661bb2333c2510f7115e674389f91cb90c8e25580d904ca044c2bc83230ccd166e20f83a68a6b12ac13286cb02250c1e31c8306899309d43a04307893a3fac23e84af09920ec429a83b5060e0e820aac3330dde12ac0aa859b137d012e02583a28cff18ec47882488cf30a043e64393808210ec00183930e7119ce16e86728cef074c43c4673849640fa330c4bb0edd196e1da835a8caf10ec53a87388ca700d4001462b8d3a17fa313c2eb0ee910be31f842e8c4b12ac01045ab86e616ac0c044798496282a1a9c271140e12ac23c420b8d5a18bc2de829d002a082c0a1893706a60b12311c41f14b9185e3ab86e507da2db2309c24b1705180e25c8a8489c7138c5f245d386ee401a2e8c4b914391706125824288870edc007844304a60e6c34c824b090619922c8cbfb008a19222c4c2511705161e0e98fc08b0b1a3c3678b348b070984077429f83563f7a077cb25053e03ba2c0c3b501cd15e61b78581068a2ecc4ce85788b030dbc81f81130af31cac3cf86b28adf373c2198f5c8adb0a0c1408e3a8ad7010421d43218642043a2b4c37106f20c022b3c31d06011596283850d1cdd113631c847f089a3fa22adc55b05d60ba4749455b9e460bbc738415b8dae) (ReplayFast.packedGroup 6 0x337a041c0b90c36042c04187730bda000c019865b0b8a280c0aa87788cb7196c271862c8cb7196c360477987d6336a3b9c25508d2134c3164083954614b41ea85ef01051db63578778868714b41ea804d02b50b3e1a18374836f089c4a640b98c3606dc05c8acd059d18b600a8d6e860700546b842cf9b76094416783831b7d0b3e1298db502560b3a0dbc10b0172186c5668dbb1b6609441818da30ffe335c1298db509e20b3a05cc10b017206dc1c2861b0eda126c316476d9b5a126e1dc852906ea420c24183ed093506de05c810b0c361db40db862d06060e0c6e5462d870636c20dbcdc71bca161467081b704961f14241862c8edb1dcc12881c10bde36943b6877989a636ba3b9c75107da1b9c6d6476d8bde22720dbca0b1bc902e630d810b017206dc12887ff1416110a2e2c3eb19b9110e1f58ce4836f37942c283eb19c102e62968751036e103405c8a9f0faa3382085c00702162a0430d8d7285530b0c1e641a58b6a04e2085c007021504ee2058fb48217186c5408579034a35dc15486330b8a360c0858d7b027617b46ba8389088635e22e2c8e71aed0aa62bc8d7f0eda17146bd82a9025635d44a08d788b8b35fc1288a8e834b17146bf87791b06042c6bd85ed01c2095459e877282170eec53e801504ea06740d28d5d1af20a140858d808ef317bc5518d79077a22743b9cb371b011db61c18d828ed31e54001474d8bde19c2198c5b106610d261a4844c8e931aec57787c48df312ac1ad87c50df21aea391c633093e0ada369c1eb15fd1b4629480fd02360424244881c8ba707ac33e85d280d30dfc03446c789fa0f32351c041128911b6482846d10ad1a563e284f915cd1a162058750871316ec1c445fd8a5a0f54084857f1039170e0a2810689e70b04279406f84d601ba2d4c7950391162e2c587af01a5161617581fe818b0fc4062445b829a14ba226c301063a174a0ffc03303fd0f96019869487871db42f243ad85020ff2188c52908990b16294896b0f3a296c22085930912076421441f98b3a1654297408394b611042ca88d080e718f409c402f805e01cc6c587690c3501ce0178769010601cc75582c503f200f40198e5d1a1214a41dc8fe90d3e12bc262836b075a0f92162ceab1d7a00441dc80e71bfd07e63b4800282730024099c3b9102a0ec2095c5bb0b8503f6294811b098e042424480cf06d6116a066c5ed0265020e0178eb50106033475540e9878e0b12066cac31bfd020e0178769000600e409c4081932e2ccc42840718b720c42017c071110a01c40178ea50b0a37fc040857905d2020c3e08e9c810715e417480730026362c391812b1d7a03f431c8aec810301c42c2802f1d5e2b340028d09093a1aec3e28aeb05a6400a039cacd1d5d01c675a80cd005e3abc0388e5d0a1216a428480110da6362a038c02f1d5e01c46ff84bb00e63a743308ebf20f209d4074407380822b340028d090236004c6c584330d463afc83c8ac7078641d2038c02f1d5e010400a8e9d010600446c5843303f601c4039808102522534599883c810700bc75780151d3a010468480111b1610cc0fd8082819b3a9475a802f1d5e07e472e8509019a16a63a58dfe819b00446c580cd002a3a720fcceb5005e3abc2c28dff097607e474e828101d107e675a8dff097601042fe83db0d46140c75f80130f2e3af42de8637202a3ae40fc8d0902362074084859501ca0a4c80085a88bfb10cc0098d8a8b0b00bc75780d9005e3abc2198138820b041426b857b021112462dd8684842b00fc2bc4035806a09e206cc2150ee500be01780d91d4a1b442c284910a4e3afa248c2eb0b0a063c2488eba8b0b17f475a85851d7e17bc2178d090e9210ac7ce889d1d79161675d82eb148e161468445fd9d6a17f455185ef113a3adc3018ebc8bfb3afc1758a471a12240c1da8eb50d8200546ff42a988160aa22c2c2eb10c6140c3d4449190c6140c1cf41d580660754302438f8d620b12158c6e50bf900be06c8e9d005e3a920ddcaeb05820f042fb80cb0562132c29b402f805e3afc17587c11fc637fc09cc0111b1503661c7863b0922036436385bd053a06ec80c824909b6190c2f78585060a0d1c2c78139074a120c72e8eb5120a3afa363c38f0c76124406c822d037a16e418c864311be17b472e8eb51d763afc75c861f8a16187a339cfc509061b1c3d44491892202fc4e2838f045a06f403581551d763afc75c8d09006607540e486730c2d1b464e28eb8871f221475a84e31d7901ae206806b12060fac3f683c1071e10e44a9449180260fac6c58b931a110fae206811b0922255c17041bb853a16f431d81bb1766092400985ef153a0864368871b07d6296c22041bb853a18ec26d81bb049104ee20585f702750f3e3bc83b2827704ec1e741bd9d3a06f475b83bd0e9a07ec6c586c10f010d7624e8fc4837b3ad40de8ea4823317b418d8118837b06f41ae8eb68fa30f3c4e5868b087910760e68a8c837b3adc7558769077a06f21aec35d150906f61d884af037a0e6a090c41d02411c2e138870a8f9b07ec53747cb801a2b322a9c0ab0aa6029a3ddc7c11c49015649180551c091ece7588ead104a3a8a3d5c00f001a34123d0c1d50e491e7e0e9873a8f370bac1748df88f2b010401e8e868f2701040198d3a8f230294195478d861a3a1a3c5c2670185))) (q (q (ReplayFast.packedGroup 6 0x20419e84431b3a1e946be806b03aa337a221cda1061a360c2178442867b17cc0c182d1010209bc3bc867b1bb90b46334862c81630b4438640818be602043b380b1067a0ff42b285f301621d9c19e808107fa1a844658f151e061b9422c897f04ce34740bf878785ae2b9a3b3c0810eaa119c0ac8e368eab119c72c433d83061c22058c08101620cf41fe87550acb1dcc2b24755810202c419e83fd035e1a843aa88cb1e051d563e184599e2a1b944bf8d1d0236401c12582db08b21952350ce171c66391417580410dca218c281897f039233c40e6811b10a20604084831d161d0ff678c88cb1c910cf60d785f304de09847ef9007033a0cac08d833d07fa38cc5ba8f5887fb1a845ba8f7907fa3a32350ce451bda0ff628682c2867b39245ba8f7a8163020405883fd067a1a843ca86571d0e142c17788631e161f0471c46a18d420564392c467085e33ba350c1af0236401c125826d0326052c41e810905ba140c43182351c3a198478543fd810202c41fe455f8656401a1fec7670eaa0ff42338e3d006a33ea1fec1af0236401c125826d05b6064c35d814b090620f416e823511363882058c1af0be609847ef8181200e06740e6832b023602c210fc7390e763a1a058c18904ea090416e85a8810317cc0c1855f01021c2436280110162371c6e08d990dca0bac3618a8507fa068c1de821f0d42173a040c55f01021b140088db31b8e01046cc86e505d60c346bb897f039233640e686ae8103157c1308fdf030206740e686c5002236cc6e380410eae0b0c39283ed0a062de40408cd88d8b00446e5455f8abe00440ac8db88abf00446f0433d82b22f245e68dbb1b2e1b9417584e30d862cfc11a8a6f0d8a157c19e8277049e07dc3ec467f84c20bdc33f4781967209023bcc4e31bcd1dce186876f919637b23aac755119637e453c8e3c8edb092c57347679b42232c6b845659e2a3c0c73782ef0aca218a3aacf0f14f239d2076cf0d01da3c123a0cf6d1ebe2094787462d940e2c14316822110451c26130818102fe1c3411082cb05ae0dbc1bb81ef04822b9c182467b84c23f7c0c0819d039a06243ab827507da09141d185b50cf50b0e0c4886304ea0b0a37fc6cd005d1b765c98d368c2f05fc0be824b039a185a334c4ab06b62c1437782710bbe0ca433446cd83f62d3454646af8dba05f220ec41d03010e3e2d2838e80df18c40374055845a015229fc53f1f6904862cf81208d4700243a0468d8f561d9a33fc1af0895196601c86a28c5b09c482e45c589f63a620d7c1af0e11025e04b8082804b05ac01244fb8026020a0aec4fb02b9168617585070d990efe2c983be8b170bac366457d8612107c08d805f0dfe265a07ac00901e9106e20d84a7074d15462018409093716643c380ca841713045424083805e0096041802509e2082c6d584478c8204e21f2c79513e1082e0418885004905ce00583e481cb126c07840258afa00940728db3008205ca012c025001e2b342be802501ca020c1058dbd02c61d546dd420b8ba200920b9c3df004903962be85510106082c6e480150b7a0a7431d80e5004a003c1c68bb304960ee40b988b30cfe1d9432c8dc100e21ab46e1858b101a33620b9c63b053a092416e8bb304960d040b9420b8aa215f410584470049154601280830b4221c42e285bd053a19fc14e86991766092c00a8551158635b432c86ad1acd171601288711586174431645a1804a003c04180bf0b42005414e8bb3205e092c16e88710b8a05cc01e8d5c8b8b12ec14e8bb30496003c4dd8173007a1d546bf45a18106009443880bf001e17445408d808b171aec08d88350212145c256457d90e200960128dab09e3001c30d44d5877a34aa012c0070049126e16e88a0804b009430d8dc4841700546b240258106009431d829d0416186c26a83191766092412582dd0afa17c424d879509e21a8a2bec8b30f2a05ca26ac0151ad612ec181449b81060b740b9420b81060a7430d849b00e2082c5d9824b0b7a244400a84671ad235c46b681d30c2d126e3e8801508ce359c5018d68804b126c01280278c362b346de4025804a186c59b83b506121a8c00140258c3615f42dd84b9166e0ed46ea8a7d033a009c01285e7114a00543b283cb09aa1fca2bec0030082180c6da449b89c6186c00a8d6f13e2226c01984831f8a338a1a1c6031acd0c0e1d98a850add0ba631a8676839715d40ab4173839605cc0fa868c859f15d429742c385ba090212ac0d30586162a0e0c3bd086103ee17480fb152608d2041c083005d042e3ea8d1a806f00f401b4083800e2b34041861b1b2e042c041861b0382076424d8d948383020c30d8d9904aa2cec0e042558106186c6cc81c1076a240c3ea8cd283831b0400a8d5e817318e409c4083959a02e404186330216186c3b7818f0266368a041c61b0172042c04182551b460ee40018ad9038215f4351425584aa36942e28dcb05d61abc1dd85b10bda09d42d08dc284ab0d0c16785ed04aa1db2167c00300661dcc2d8830305d60eec11a8275049616846d482cf19b916860e98a7d038a06742d043039b620ee436083028ee711a43578585802a35821a1c34315461d441f6858503a627fc3738da68b0b37345158da88107186c6dc861b0172042c04185c51b96161432dc3eb19b117161a18aa31b86280c6e041558faa) (ReplayFast.packedGroup 6 0x140c12583ed1f5603b43a0814f85d608c2063c057009612747da83a508be049c0c180c7084e155c2888017019202a2063c1af093a0e947da845f0b0613840c785130836126c390820302ba031c28f847b0996005a063c0870fee400c063814f06ad05762d58373045205f2093c49d0bee07643fb8127088606ec801405780962214025818f093a057415483e5002210f409283770e92015c0588fb5082e02de1d284ef079902c624e8aeb1f6a258420b8b8a80af012c57583b515e2012c0ae82a9093a063c1f28011087a0ddc3a48307024a0e9c160823f00ae02c457583c1019614dc29f857500fe07d429b8503093a0e9c1f685790f2a02da058caeb07820b0406583b515e20aa429b853f0aea01fc0fa8215064e02c21f2c04b02ba0aa424e83e50aa2190c20d8fb5082a0e9431c83ed0a0a0f3427785370a063eac3d945058a0a126a1f2c04b093a0f942a88fb5082a0e94363861301551546025815d055214442578af68a232bac7da845f0a210f96025815d15d60b041e083e50836032c282c4e7029a147c008832106de10f2273c49d0fee049c008900287cb012c2708aeb078212741d382c102ba0aa427387710a2102de1ec80b71d450c9e2b6818a855312742fb801103b210f41ae812786ee1fdc09382d301590576025818f093a05747da859b082a0e9415483e508860f3419388210152131c2778377020203521f2c04b02ba3ed4205841b082a126c01782a9099614dc28f83e48553060c00b415d8a0a012c0ae81830552005a288cfb5149614da282c04b02ba14142018fb48a0b07642fb818f093a110c19380ab0fee0dfc33e840d16cd110e3638aea82bb00bc025849d031e060c00b81bb155a057221ec18f093a0c9c2499000855312741d383a508be0f342ce8595098e037427784270d76416a10ac49d074e0fb457583c10a6214dc24d85030a3e08541ec415d805e057415482b31b350aa601d802f0b12375a0aecf070b123d82058ce150d2e3c32040c15d0935012e02589c50096050404082a91c86232c05842a98282012c09f8081055110de4658e33006a33c2058c141009602c409f8f03006a3472058c1410096271405843a38022390a1a9c7d51a7908060088cee82b3004467d406b80223932025c14102d601ac0254141833e00ba058c26102fe06740a0826f010204fc0c180b10e1a0b2c16b8241014e02ac07f84830946005c0ac8e4316ea3dd20acc1830e1a0dbc0c0817f027e25740ee820100fe10ac345889b07461dec71b41418836057424d8141010204fc0ac82a91c863c4c3e18f7685530aa42178d368553010415486610006001467a42a9885e35520acc1af027e106c1308fdf0302401c0ce81e306e6049c17b8780810302040ac80d304f7102c4e5843d074e0aa421b415984f600441a981590d9a14146cc4353827e19641a986cd04f2335a1fec6cd1b2d0d4e09f8659169604fc32b83fc84f7020409f801101c2004432c827a852f0bdc120427b84c2060c0c081cd0e1a28d4147415d882a176a0accf5b1696372a040c9c5010204fc0ac801102b9095e0028d0282bb04fc32c815d05d6000c3e68247800a337a0aecd9d16963c220acc01102b236fc01a8ce482b32d2c5c98d3c81a712ac503835b160a1bbc138835301ee0572040c1af0836098400c8fdf030207340f183730e0e0a5c12082dd0cfe16a421e85dd01a5012e0ac8081048e09ec02588cb1c81012e02584430066095a221c46719e509ee78884671c310566123801104f60564175865a809710340258e4e867b15441d183a707821662163c107021e029404f82c701a905663668dda8103091c040833d0102110c0ac84671c690cf6008833c810302042b244439e221f0c720425784ae1f0c13c8cf284af09e46a74247830619a438481af048e004422142478cd2091c2da826102fe06043388511048209d412b817e8cd3060c38481af04c206041378669200e0cac02d811b07460e9c33d83b509063dc439c88128cd30044334467b9ee63d8c7c1896f1d2519a6130841d04c205fc0ce826f1b8636dc6ec84b910e635ec33f87808cb71f346ea462d8cb20722123c261048d0cf619e8041007236da2b2ce5311963c8a282ca1f1b8911663668d9c87fb09e4672433d867a1b346e1433d8cae1b346db427b8d9a366a040c6cd0022376a035c6ff005e01ac13d808085a3232c175830d1f7a18b46fa427b830617cc1688709002209ec19e83fd1196390a1fec4e3119618b472a433d9e260ad62338e1a84f71d541fe40b1816205fa040c5f300d6060c16880810e12378413d8d9905d60c34523865b1aed09ee6ee8d9d167e09ec13b8b410dca0bac4318a6f046a2864361850503ee093c7fa8bd9056901ae0d781830be60b44040833d0022110c22c83fd0be606bc00884431e26232c3b9806b03aa33c222cc5f3035e0044221818305a211642b28f2505d619a43e08a4719ed19a6206804b1ca915962f981af0022110c233856509c618b659f827b04ee1b94175886314321b0c11a8a6f0a0a3fd412781f70fca2ffc3c445658022386a22cc5f3035e110c22c88cb061a37e4035842f19f511662338e2088870984803832b081a05a42da824791de091a19ec1830be60b44040833d1b96371c33d8d9903aa0c3466c806b1aed0cf62f9818305a237740c185f305a2)) (q (ReplayFast.packedGroup 6 0x15602a80e9160a067450381cd04e2062c54681fb0312232c141806b042b0edc13f406b80d637420fdca07039a2a340fd88cb1c8600446e241fb8cd6281c0e68b05033a2a3413886310c8a06244658277039e22341db8a8b0b9e12c434c86a70cca1efc241878f08e211141ca41cf9b9e0044725418b960a067402581159196068408a414f9fa6122c1e98394826b099c06d8ae680ab03a409a8055029e1ad40c58f6f076e3dd407383a2831700440e7414f80963d347a185c91e7501560258135029e1ad402a414f83060ae40c582831e9904d609a80e9029e17bc00880d10bde012c79d84691c55053e0a78011039e3d5c4aa8f70839f26d42ac89551c6d053e02580111e860eb47154135809604d410a86cd02b904d60a7863701d204d40ce817f02fa092c133837b0e3a28a42a585b1208a1ba209ac0e9029e062413a8187030626040e7811b026a0b7411a824b02fe1c343e280a701b6403209ac83d10a2140c2388473090612bc35d81350e861a420e7c18703f605761868d7c829f053c0ce817d039a2cfc0c28659038d053e0c381fb02b904560c182b9030d03a60a78631160a09c408a80e9029e2c141388a07009602d40e786310bde41542ea86650cc6129428a8ae0839f2c140ce8b7b00962c140ce81cf1eea2c140d682710c6206bc109823102ce095c80082470155095e0a285c3107a0caa123c1af201a401c573832a84633d9c4a78e94839f2dec7a640e9829e2c14138863101d2045637e81150cc503a60a7804b016a2c140ce8a07039a2a345bd8dde816b2c140d68271035e18c42dc88fb0d5a129424280c30e3a073c34780b501d1053e0a7823111962d040088e568463053c11888cb0b7224442eb80111c6d08c602588cb03430044715414f829e17bc53b804b046206845a08dae846317bc53b8229046225647ba423192b217bc53b81631f0908a65a0804b1e9908562f7852d0ea20f5452d84410afe164c214414f809601540a7850f169606840c182b90d4a36ba0a7c5eb14ee1b346d98dbd1b76053c5f242038d9a36e20d0cddd1bbe10fc6e240558d72012c02a81a1169637720d0cb4b1b5637146ea848b071506460d7837b0d5d015602a81518d9a36ea02ac0550d9a053e6d9848b1b4501563c680e30d9a36cc6d18bc9179a36dc373846f08e20fd41fb84b509620d7a025c04b10f6067c02a802e813f119c2718e1e80ab027c02588ff00aa3c4a04fc04b013e23fc02a82b4813f004404f4055833e0154017413d823619e4054859914621aec1d2849b0d8d03b62f7866e80ab027c02a804b01be004418688cb1be5037e008811b0cf202a42cc81008153105c40340558096067c0c1805501da00ba02ac19f005e012c04f805501be004421b804b013e015406f801108ce02a439240df8a5a17bc3a883d514b6102421c807d0636166408780df05ba0bec511844a815300d467a4055833e00bc04f80a9002204f43b7809f0022060c02a8fa8827b138c18688cb1bed02a602580a90bde27140b4812714ee10242018599074a1b1c3fb40a98f2a0c3412b8002813f012c0cf802f11fe027c0a78d9c813f012c0cf802f0152060c04f82e50d9a36e400b80411b8a046c0d0850310a2042416e80c10eda08d2081c1db06f6059c0a3883c8143028406a409f8306012c0cf802f013e03b631881910205027e04f804b027a053c0a882030cb203b4271827919c5080e025809f027a053c0a880a9072e0f5209ec13d01c2065209ec04b015206543a88403024e11041ea409f8096067c01780a9030604f404f8195829e057204fc1af11fe14b43a8833d08160f5400b85770afe043c08482fb0656027c3a9413d809616e4488813d02bb19641238002827b012c2dc891105661b72081c4ab11e90196052813d00c902a602581030e9a02a40cf802f11fe1b346cc8d7314f2365a054c04b033e00bc08180a9033e00bc0ca86cd02b906561988910832312ac1ad8b0504e22df20aec15d061a35da0aec78d14f235f2081c1030096067c01788ff08b102a60a7830d015103b60768dc882a314042718dd0829f067c37f41278c6e164c290871b1335040e0cf802f0d9a0c342178cce81db2c0c6e340a99b02138c6bb409d86e6064202bc189030e09d40fa83568097012c24e8057013a03b400880a902031aec16d87c481530274025849d14623ed420683a508be02a41e684ef016102a602b804b1f6a127404e80ed0022031c16d80a910ba05f40ce826d04ce160c04384e103060abc1d2845f09e6064c0a887211fca0d5a076c04b1f6a027424e83a508be040c076849d08861aea076c04b00ae3ed404e840d093a0e941da83ed0b0603b402081008207012c02b849d074a3ed422f809d09e6060c00b84cb0a6e147c281840d07da160c7d580ed9d0e0c341fe40c79f6a060442e8fb8813b012c02b849d074a3ed422f83ed0b0613840638127013a0f3422184ef015614dc12580110a063eac07687410ada053a04ec04b00ae3ed424e83a509c2117c06382c10c8616cc0c7809d020612741d28fb508be160c008811f0936053428f8321021e11ec1a3819500fd040e025849d074a3ed406383b509ce2bc4298410187b2140c1a840c780ae012c24e83a51f6a117c06383cd0306160c2708443015613bc29b859d0fee02a4081826d0202005c163812704ea) (q (ReplayFast.packedGroup 6 0x73c5ba855c81eb080407a804100aa09840f8817f033a09bc20e821f0a0e3e947c08dd7097a0044728421f9f1237945ba82b4840309840bf819d04de087c7b48b750402054210fc261030205fc1378055091608bc24581cd04c23f4c10f850315ce214416b82f706f508be5f28f6c83f708bc0fd8f12845f091c117828b80820a0e17589a884ef062c5488996848f07ec118c2831e0507ee030822f07260184117811503f607c4125823114163c2a118c1f10496282c36682471b2d07ee0fd81511e16232c100c0111c7107ee030822f022a0154025848b120a3a1c0fd854507fa2d441258277040206020fdc6cd016a015446581fb1c6a00446db422f822a018402a822f1eb63c641188f7300aa3c644bc8b4b0d8a3922118c04100aa232c1868b4b1f4a392474782c31b9508be08a8061045e015407a8f291696232c16340f5891603d2117c0551ed601547878055061a1b344658fd31d0e36fc1618e3c83f71e942388e870363140c0c5c11b161a214205ac26d03c20602030c18b009604540fd80b5036207940f880af0496098479d87370082060c50586cd087636541f68b6500c106c6020804b02d606c479e8c6d18e23cdc79c86e505be3bd4130826f02fe060479f819d039a172c5a781890392187411741b18096015436680410306141c21d81b104c205fc0c081cd03920b7412082cb0e1906c61f681b10b160a2c77c826710c605fc3c384d0816b07ec0258115016a0b8c79c81f104c23bd417589791fc608c471242e380963cf43668da505be3bd41308181039a080439d8e7885bf012c3668da505d6232c18688631c4a39e4161c50320e502d60fd818b0082012c08a82c303ca07c4130843b07da265c05a42c3831607ec283804b022a0b7c1308fdf030206740e687390e76120c3e28e81058639f216fc18b03f6141c0d780410096015408a86cd08760fb414581b19dfa06c47a4428b8b163be46ca886305ba134441e899702960dea0fdc04b00aa1b346d8828b00aa012c130826f02fe3d540ce8b7503f50a2e3668db11e02232c0fd418b822a012c02a8f3503061b346d1818b02fe06040e6873b1d0e2b9c10081db104508063e28ae7023606bc1bd814b200e037425685470211062e12582610a31045608a804114b2062a08ac11504c205fc0ce826f051634ec5ba841d04010a2e3eb818b822a09840bf819d04de012c0c58f3f05162dd4712428b8096062c08a8261083a08c60088da48317012c02a811504c209bc118828b1a6634c420e8cd5097a062a145c0350463012c2178d26822b08c408a828b1e161f2c690428b80aa1b34789848b11360a2c020836700ee3492145c6d71b2d08c608a823105161f5c6a1428b80aa08c408a828b0fae0e4c6ac42c79bca0ad60088e5a85171f5c69c4231822a08c436688cb0fae33640088cf08507232c2ae81ce84630154245823100821ce45a588cb00ee05660ac8ce4846301543eb8d3d143e232c100c20119ad045602a804b022a3d4c77e8f3d1e62141c175874b0f9a38b40088dac822b015402581151e023bcc77a81f700221984709411580aa012c08a8d271a521684699411580aa012c3668231022a01540258f410f861b2a08ac04b00aa1b341188033022a168402580550e3e000a08ac04b00aa3cd43e18114846336c46d185a11b4907ee0088e3080f32a6c803406b80d6222c03c8830837308840f78ae106ee270c0dc405580aa0e1402a81fb0c1a09843ca8b2504ea0a2c16e82308453127c4cf41fb80aa18f40258139034306844658efa83431b340d08daa822b004471140b59df60c3473f405591fe0152015c0090055015605a80551e2502d647f8229016a07ec02a818300822d2c4a780770506367473981151a3d0a0e0d782831ce6347c08d81f103ca2b4c13682af8186059c154c14b10790a0e6b98cd303ca1aba114c0b503f601544208f1e816b07ec05a85eb01a2015478440b5845207ec02a80b50d6a09de782825787561b5a05ac22903f61ad402a804b04ae02d42e88f0c84af3c2c123c3170dad08a602a845883f707ec114863f04c22e9c16e824504ea0104118c1c9039a1df2114c055042b012c77d41fb842a015402588ff03f5085602a88ff009607da0fdcef30bde00442348e1283ef1b346ca41cf8d9a36ca0d1c039006633320c3c039006633520c2c6590005053e1bd817c822b07c40f280af0236099c56981b881d30dcc0be406b911620c4433812c80ab01540748115045201ac18686cd1196092c2f98b41046a08cc3eb82dd05be0b8c13b814f111a0edc0c2819d015e33e40088ce2830b061c2e785cd03ee1cc4224865f0f7a1e245f080111809053e6a58e4d1ba23a440a2883c80d717cc0bf8181033a073454688cb0312061c13b828300d622341db8a8b0ac6173c2e684dd0892197c3d887b50f1e1e6481c84350986053c353411580aa17ac0748637022a0614125827104ce232c36681cf033a02bc0be837314521c7436c86e30346092c0fd8dc1002238fa0fdcb510fae35220e7c66b0bd617cc0c4818704ea09dc0e7888d076e2a2c2b185cf0b9a12bc34c84dd0c32112432f86910f621ed438e879920720dcc26186bd0d4d0616074817f033a06040e68a8d119608540e7411580aa012c46586cd022a0674057817d039a2cfc025818517ae33540c5c01119d9) (ReplayFast.packedGroup 6 0x45202bc04b00ae0154011815104d206bc03088cb1c620c341758deb1f7a38bc06280a7016a062c08d851f025e401a053c04b02b1015e0118061021600441348125016a01540538087035e012c0ae80ff018a002409c83b90b660e6c50e8399090612bc1f6896108f6165c2ca85730aea1acc1e385e10bce1a6c0ce80570185042e053810b02bb03fc068415180220182085c79500960c343518002814f015401180a700c2042c05a818b035e004408d9007001204e41dc85b308ee0e6435d83ed091a400c4cb88a90bcd04be08d8011023e16c42da82b7092a032c049894d00be22a422f84610bc9042e01180610022047c07f80c502160456025801111961cb40018b410f25042e294896b08560c6c24a83ce81ff069401140f78e66000c01e81870fae333a030c06100960682030c45900c203dc5a5815c81ef0184011830d1d0e033e0d280d0818b18e418c4061818a01840118055030601dc0c585290406010402a8183018a018403b818b0a063e94020802300aa062c29485030d9a09dc1ed81cd03ca0d641b281c8818b008c02a8183014e01843578191016a062c0e681e50a0614a400b8147107a0b743ba805502a22a346df88631b6d01860118055030601840ca40a784d2028624f827109b21c4203cc271065608a2030c529002e131c03c833900c101e629484cb091211ec190810f02120d1405040618a520b142da848108fe033c3c88108806b01e45c44023806a012c79d8061004609bc011803500963f7c0ce8f4d16ea38aa030c023006a01540258183014e012c008826f04c210746d78055009636c47ef819d04c210940c48d7504ea19fc1204035806a008c130806102fd029e00c826102fe1c341b7837705ae0b2c14783050aa6029c05580ff091d01860c081bf0b6a0342011c02300c2012c77a80551e820bac06280110f7503160258ef500aa3d0450f8da480c3008c789802300c2004400481c31c850186011803500aa060c0628a07160a09c40e6819d01ee01ac030841d16f6372207bc41d19b204bc6e540c5804600d402a80c500d60cfc6e38dcb1b861bb417586e70856247443140c58046002419f87d519b1008e01a802301ee2c140ce827100aa012c0c180c5083a36540088e13021607c40308b751dfd0316582819d04e201540258183018a07c420e8115002201845bd84bf1c5d04560c18db105d60ae453740c58096015408a8b05033a060c00880c516f638bc38c81c281ef008c07acb05033a09c41dc827e818b281c58282710c5e06e44e082130bda23d40da84a90cc6005c18d80f707cd01861388b05140e18bc2aa80c48047008c025806101ea384c02a804b021602d47808833097639b40d8847282171c9c08540f58096008c030801103ed0186030802300aa012c0e780f5119638c207ac05500960bac1dd82350502092c716858b0a1603d46f541cf82b20a040e183bb0e3d05662178cec822b061c08a82831b6104563e682eb172634ca030c04b00aa008c01a8011022a056403586cd1b6236a417587a5046a01846ba4159830e000c38f8a1f0e6504567a98a1f1b59008e011811502c62b0c70e41158096004436687350dea367a011c0350046045405a8035136a0154025830d02b23f4c281812d031637e41688df082b3396c6fa82eb144603d208ac0110d9a03ae0b18ddc804726d4025802300221cb400180330dea33da011c04b0d9a1ccc075848b1fa60e7428183ed07d2012c01140eb8fae338203bc37906ee09b40e74061849603d201ac061003201dc02a8061140e00d40f281cd009603ac7818ef51e323c4402083ef0c563e92075c07700aa01845038035016a073413880eb00820c340e482dd02b216b2075c0770461031638688f505b203aa03bc05500c2281c01a81e5016a0734138804b00ee2a3406281150082072416e815909a2156c1f784010ad639d20acc7c5031620f425482ce822b012c1008ef2818b015450381e5039a09c402580c500820454313830d03920b743bf88411d2504560208a07039a09c4313830d1d0a072416e877e818b015405a830d1d0e1f14378818a80ef01540308a07006a07940e68271009615545468077022a010406281590a0e3e946cd8f21097a207a0acc9551e45031650381cd151a01540258f011dfe03146ca41159e1a1744779407780aa0184503803503ca09c42aa81cd00ee189c08a8b4112aa3e0a08ac05500962d047aa4077806a018450381af00aa07941388555016a012c03b811502361f140c59007095214bc00883be80ef2d047b6403580ee3c4c0308a07039a07ec02086050069031625e86f280ef07ec0308a07039a2a3401a85070c4e01dc0628cd30e960044675407780c2281c0e681fb006a189c10a403583f6010402a804b006a349403b8f00806b0154030804b0e3e07ec50381cd151a070c01a815883f7018450381cd00aa07ec69a8f03025e3d6a100cf0504ae365a0fdc061160a281c0e68055009607ec1008a8d043e365c1dc86c10dad087e0ce81cd05d618b40e48033002212fc677411585d60452100c04b00aa281c0e681fb00120d4a0fdcd271de604bc79a41cf83c21d6a08ac79508da3a1a07ac7c515ce13e425685470a9e062c0f0899680c3045403081fb04c209bc0bf80f5039e01041308181039a05fc0ce81c905ba1e020e7c19d1eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x7de0fb90008493271476e4247959a3b72119c2b3136d08661598d8e8423003c03341a5834a0c420e5c1d30cd9064e24183a5076a092c3258192834700e4141418d823609840bf8ae703020b5c1bd82f7069a0902083c0391b1d03de08681cb020d03862198edc81b3038404180d90a82063458d80f6831b038406c84bb01062c6c237848307620ed41d2825681ff16ec07f418584ba098c31d82770432063412441558b4a1acc32840f79b82082c6e440e1848e00540418d651ade09840bf81ab06850366130808280ef033403b82550056020a066c20f010601dc12a80d90b7a0334070898f0cb1038603b82550106038400c8d9c81b301dc12a8083131e020c03b8255041e036400180d30e6503861418de081b301dc12a808301b2038400c803319a50386035898905e50366107807704aa020c07b81ab131e000432c80d90bda03844d0818681ef020c057817f0496005414081a281b300cc66d4077802a0554108808300ee095c1d783b1085612bc07b80d91ad503de03585ed12d603da06cc211042a084c0aa80e7010615bc416827f0b7a18e406c81f1015e092c0ce84c904650366399818480ef0854322806500ee03646b582870416138413f42879ba6094466d41558422085404181ab015e00540aa84e102fe05f412581cd01c203641408d630c4e35c206cc213105a03646cb42818486379c1288ce282ab020c0d580af0e66020c0d580af02a908461088281001236aa140cdc50dea36aa13fcde7051636f213bc7e1053a18ec5d98591049109b61de85cc84d30d5408741c3a0260dcc0e1420f809a17ac6e28ddf041e138c6d54211810601942178cde841f12e422789bb1b9e095431890188373046c3e28ae709f212b42c9859f0a2e065c060881c81c7083c071828b0371083e071821312aa3652071c213042a09a40118d8f041e038c0c78da104aa1e841088cd2841f09a401f83d10426083c6b940e384d2144c071411f9f6a127408f88ba84d3020c13f41b9842a25546d840e381c608540dc8de08423005424e8100837306e410782eb03aa218c28182110216335a108c213042a08ba107c03f042a3a1c1458d828373008c6c7803f0372083c0ec81d506ba333a107c03f01a235d418882eb1b5e41342c241b9842a360c4b581d908561bb46d840e38056095201fc2151bc2038c6dc803f00560954134850d0f4500fe0718db9042a00fc108820f1bc100fe0418d8f005e038c6dc803f042a095413486f707be06e2134c2131b39038e071808304d9038e10a8de10426367407182ed0496031c0678daa842709dc134826d010606ac109426984da09dc32080830fc209a42dd81ab20320f0c140865108ca0afc0be829506e62d12140ca9908a61aca13fc04b1b1d09de44281171b1e020c32381171b1e09a412a827505360a742238da71ac21a4c6d7426984d209b608b8d8e84d30064041425787720ef46d3406583e202bc184841f03ca01942cd425584aa008c6c88015005a095c6e38d6d04d2039c2708de284d32bd4016425784d2095c6b6426988ce00b2128c033050500b66d682511b8e00b46c883b90d82150a016c02d1b59094612b8d6d1b5a0ee4073825084af095401180151b21095604181171b21094605c8de2848f1adc041418d831a0d2c259858e8463160c017422f816a062a114c639110d087e6d589551ba90856039887b1b55084e3f0829d15fa163c00c80f1031a164410c4211831e36aa101c009110d0806138875883f700d40e7c295052d03a63f08491039e03a20e1c1c302f9078e0d3817c823b1c0c0f1826d023a0cba0fbc2d305ae05fa0e7c1a706e612cc38185a6838712cc1b98a38837f404c1b981808373012c6d841b5846a3b1a0d0c467034106c60088e0e8343383c0088d92832b0c347314193850e05fa0c8c7d51a2106261c8800281f716c44d040498092001c033c0110c36363a024c06702d6012431c835d1fd6127428182b702361e5407d85788093001c0248edf08ce3822024c1d30e26062437c8175049609443e28ee3009238320c4ce6308ce37a2033c1890c72019c0c8819302a2046c15b8483000e000c41b825106ea3b5a0c9c00700062a043ca80cf1cc1064609c8d8c83133b847058ed50756226c56881631dce120c7348eed0b7223ec35d826b2002400c1c741839502398a033c067002d028624580a082bb344c4468d0c82b30d746744153909e099408983450f8a02b40918304825f39cc1778f26805b00b40974151823600443914141807200f46c1407b80ea024c502810880530a4431c852900520fcc08d875f10a21a7c0618109098a024403d807d06d6054a097c023005d045e0118140822b12bc181410b808226a201bc039006d03fe0d6817d044a0f0a053c71d0dd102861ce830f08e101de2058255074e0cb408b4061a082090202bd0490a5d00a63208299005101560778259032500a617b82488047008c2c180288057028424f8271160a18cc1098211015500a6025802b1df601540ae802300120ee450e839b095e120c23d80290ed10156015815d1e120ee43a38d1e8057012c01588cb02a238aa015c15100ae018402188cb00aa0c3407f8def01a200ac7434055804601540c1805700c201dc0c580298236002409c83b908ee0e6435d83ed01ae00a402f406180c2008c0ae81390c72) (ReplayFast.packedGroup 6 0x15c031811b0b2616542928109029215fc11f83d5095a263c1df4057823602d402b812101761654292885102120bec0a481f715ce099c1bd80c3036e053a05dc11b0176166406586bb01ba040205dc41712ae017a02bc3eb005202d4031827f06020dc457f81cd0236062c02b859701360dbc16e802301760054803824b046a08146ce40bb86763b7204acec710c63b3a041c06310a220f42a3845a80f716742a7823e80c700a408d8063070a14a407e885106920422031c0290236018c241849d0932125424f80830026004403d805d00be0fb40b78129029605341ee809510a20c7c0c5806916d2008c1bd84af04ce2b9c06b8ed5073a02ec39741978e7a1f043a240958236018c24c8495010601ec02f816f029a0f741f6805d0026004424f85030052046c0348023012901a603485d282df046c0318499092a020c03d805f002200a441e83ff0212066403f834708990266428831d0315020e0418063092a126424e811b002e02641df80cb020a07340b7802303b60784083818d146a20f20c6c0c1028e1e2c573416f80c6125424c849d0236020c04c83bf019604140e6801709d205bc573824b0f7200ba0b7c029018220f418f887d0601026600b84e9093e125424e84830052046c04c81cd03ca079c0ef802f0316147c1ee805f079621ac0b78147107a0b741ba82b9038905be0f2802f03be079c0e680290186036c573824b11520b540b2c5e902af3f0425b816e813313a4014899715fe0f741b8851f02920c82041c0830132070c0f2815186e22bfa04cc01509d2018c24e848302360efc40e850308ee02640ab876102a213ac79641578ade0544219821e82a3080c7974105929a118c4cb40998be24062031c7c50d760b4c5cb80290236018c4a68997050e0fb4231883d021202642b3831d0a061c441b887490d12008c064c013012b3eac76e40638f8a1aec1698029039a018c009815100463b741bd814b17fa20f2031c7c50d760b4c08d8063010600540bb837b056e0d3411d85b30335018e01487c5064a073435d80170182032441e871105ba1d24011821a808b0c0407b4029820a018c11e80450a5200a42664045808a20bc140406180960922022c105008a02541b6837704be2784178837d01820182022c063020a08f408b8105031a059441e89e105ba0bdc022802f1b1e065c0ab81b91dda096c061822307da081438a81d31da60aec76f415784ca055a022c11b0212145c05f8011008a2b9c80381bd059a213a022c83d05ee046c08489e104b6030c1118ad3012207a4022807e837b1f145438ae682cb046c0b287c515ce13e40de81b9095a01d4208805e837b18d40ab4165817e04140c6824b04ca3bb414686bb090605944cb83ed005e4254595865482cb0a3435d810504ca097c125818d045a07340f582390446088411285170aea12b40b284f703790a36082818d04be096c125822d023603041468287039a07ac11c83710442089429c80f7091a06f638a85e902ea06f2143c0c10236253403a868920020dc4436428180c6041411ec1171db908e642882f1031a07ac1bf81cd012a046c08481050472051438a9007123e00ba11cc851039a0b74082821b9b1e081601c81c8832f18d411e81b8812b018c082818d0236012c76e840d0501018e0c6811b07a202544ad8239040a086c0cb827f05e20a1c0318503021201d42be86d280c7063411c83d1040a02544ad827f05e2018c0f58faf132d018e04a83d1040a256c10d827f05ba065c08d841f181e018a143c05d2046017a102c239012a2b9c08d8641164a0fcc10282cd018508e61bf8095023608e4122c011200d08e604a8105022e2b9c1bf811b1b1e00e411c850302120304803423993ee088a10dc09502af09143e28ae709f20da204ac3d10236096c12f821b02ae081406180950445055e31f823d04fd02561b8821b012a028c1e8811b047216742d2859501ba13f4143815715a6077c1d28422850f16542ce90750f6d08e604a80a30472046c08480c1023608fa129cd8f0072038607083d684730fb428180950146041408b811b047e0044113cd8f00720f6210dc0950146046c32085af01920ada04ac25f04b6046c35d821b0c82125410280c3044602541ee85f90a3e042204ac25f04b6046c10d8641040a030c11186bb093212742418105022e092c1e8818d0846025402e81cd0e2a05d474b8b231d35086e35d83d10436097c12d818d0236129c2a78197132e088c102838103d5086e35d825f04b60f4408d82270436065c36482388437097c12d811b094602a40658679029a09fc08482f70ae2030c0488ad3043601fa11cc26504be096c08d8197095a08142d280c30846088a113c6bb04ca097c0c6811b044e12b42be825304720a06031822303d508e608d84170196052441e810904720d8406a4253820a005a113c105022e063401783d10d76097c12d824b0236169425184f709ea0b840cb83ed084608141c080c3129a089c11585e90502094c76842818d7613dc276818d08ba00ba111c11b00be088c4cb4197823618fc31a827f047a0bdc3e28ae709f212b42c9859f0a8e153c0cb8aa900bd09fe08d8851107a15d4297859d0a8e1aec060823e820b063427d4029892a046c29486d101fa1d7c014810482a31f1435d82d302a21d2480d8277863a1b52083c011020d)) (q (ReplayFast.packedGroup 6 0xa4011842f1a2d01fe34282191db901f617a82fb013901ee009807680eb004c10782b3009a1a147b384e31ead014e31f8053202a01d481880e909f5014e08b82fd174e13ec014895b04961a3403d80530c1a0bf45d384fb142e3bb405f8edd00fe00a44ad907904960fc468884510c7e17ac36f86d900fa183c1a78225026d014e30682fd174e13ec0148a171dda256c12585eb00a613ec346807a80ff183417e8ba709f6285c014895b049617ac1f681171dda1a34029807b9d2e0f84686405389f61a3405f85fb1dba256c125863f05fa0f6428186df00f61b8c0888b510b8a34440e8805280fb185430884610ce901ee17e810c80eb221431f901512b641e417e85eb00ea1c0403d85bf01021494370815f021d01ee0258ee105fa04c42338e0a80eb022434386d880df13042ec40698f4e178a031c2331c02127427083a50b023b3202ec6071dd9016674b81ff1a1900a60148059129a041402e806300d22b9c03d883d0ad2026c037836f211d01be0348059129a046c03d81050052017441e856901360044226406980b2018c4cb8069020a152406580450a46140c1f684fb1f5608f2031c059008a00a434a806300de1aec252881115fd01be037883d00b201d434a406f80c6017402c8695005205442b3406380ba016434a8069008a00a403186d50d76222418e84a504e501a602e80290131018e27f84fd0d2a028c03180450052004402c824b0b3a01744cb81f90826103436a82dd063a1d2429e838f00d201bc0cb86ab005d01be27d802f03a606d202ec04509f60164082899700ba152429280cb0d2a01bc03e824b07da00a403f8483005e1b540cf812080ff01140148059020a265c02e85490a4a032c296807d0846022c037869504ee1d2203ec13d00df01644cb83ed008a13ec02e852d022e3b74281822680bb046c084807b022e0174037804509f6363c02c8997081a00e41f680e11db901ee02c8105132e25343e28ae70d2a153c065814d0292026c1bf900080df046c084805900ba01bc35d807585a60a1a037c85105f60bd408d810900b204144cb894d008a00a42a7806f018609cc11584a508ea032c211857f07a901be02c837f15fd017608d81090d9e0166014805906da017442882fb0315017603a8575107a0b740378045039a13ec02e407580ea16742cf85470a92046c11f801105c101d6037804500b20db41b881eb00ea0bec2f5883d02960d542be807b0c62234a03dc36f06da0114031802904e606f2037c04500b20db41b8882f03d50166014811b00b201bc07b831f060217f4037811b00b2011427d81cd01ee0b7402e406f80b201bc03e85f500f501f60228059005e073403184fb023601f412588ab00fe0dfc06d82d504d607ac35d857d0d5212b42d284f505c2182c0b2407f808a01f403780590052046c13980c3179e088c0a4836b07da011427d811704a63b7203ac063005201d203ec06f00f7030457340758a5e062a037c04509f60734014811b107a042416e831f060214b402ec11700b9016602c824b039a1ee4022802e80d313ec0ab802e80b30114014811b0f8a2b9c34a805909520044803876506fe0ddc0f5806f060220f4041814d02310166008804500c600a408d806903ce016403d83a080b31f14014811b00be024c02c859900ea19e4180883c80b3046c02f87c500c61a54256854700ea0422022c0290236011402c88510212052c0a2844d00fa076c1bd81fd04ce403c573407d80b2214408d80450212052c0148145089a0bd406f8063132e2b4c503807b0186099c0de405980fa0114011850300b2265c1f680c880b301642ba883d05ba01f40228023039a004c02ec7751db90166022811b00b216742a38011047d016603f8997008a0174048805900fa018c29780cb0d2a099c0b382a906f501fe022805d012201f40318549010a14bc05a8737055d017602c807d0236017402f81e50a9202ec2114059808a018c08d859f0b4a02a4049805f0022115c11f8059095a2b9c8068b0480fb011408d807d0a4601fc203880680ff01fc03ec0450052046c084822f00fa0f5203fc045002600a403580230236140c296851701961a5412582711dda023c03f805e811f011400980230d2a09c4776852d0052018c125850300d607a402c807f80ea20f416e809480b3046c02e804504ce0dec0a5823b00fd011603180290236035c02c805d00be07840c580450a92165c203852e808b046c02c805f0052035c02e81e1031615240ed81e500ae108c291836b011e011406e818d15ce20f42b080d4808b046c02c805f00ae01740f2802901ae078403183ed039a005c022836f069a401c13881770476066c5fd85bd01fa3e147928f8717f2395207ec0fd15f203f4004848b17763dba07ecf470eae3d3a02cc0fd00b2118c0b740fd81ae008c0318029132e088c0f0818b0a06026c2cf85970b4a03f400a818d107a0b7408182710f8a120c08041038052035c0f0818b0a06079402b802300c606f4776824b012b08d404a410188e23b8206bc0570236035c080859d0b4a0b84081881d0a5a108c0f280af0ed62532081c1010b4a04d4081894d02df26340be412185ba08d476087290739040606b811b01fa04d40818997020a032c2a785490d760a1c08440fd80ae018c08d823f103a151c2568271160a2b9c16b900681af) (ReplayFast.packedGroup 6 0x3d1202bc1ab012e19443b287e8806f016400484fb0056004c01b86491e9a015c07b403780b213ec01b8633149e080201bc0590012004c01b8385042a21ec2188f32806f016400484fb0056004c03c80371f6901e6015822d07923d2c7a88f5505d600a409286e5010e1c1456d403786ba105c24b8057093a02dc058402b845a016427d8083006e00ac06f80ff00f2002408a810f0b6618f4047819d034e047408f8d5b1a9635346ab8fb5093a1b941dd82eb14160ef41368193049a0ca43a7885b0d8609f41278161075d047e2608285017b02f4073408f811e05f40bf870f0a76414c1b88ac4822b00dc06f80ff01060024321810f8e32039c00284d481ff138401b8059000213ec08780590b7a00dc02c80df09f6223c18686a3002604545b440df805600dc02c84fb0b7606ac06f8649011e05fc38781cd0a76414c582821d044a03fc5fd871f0bc61a0c5b486010d4500ae01b800100b213ec01585bd06261384087c2830e3d00ae01b8059010600ac087811b89f606ac2e0817e8057016427d80370106046c260811d0012047c575802b0eb9047e2c08082823b001401b411b806e043e0028d52806f000c0198036821b2fec32481f5201500de00180590072004c32c803703b2033c66a40df831e1384063c0690c91016608b80c70106037c086811b027617b401780db0d1a0bac0ff8059021e18e406288871a25046e1e8811b1a0a3a6c0ea81048237036c0e582eb03fe0e0c77683630a52180467e410d81be020c063810d0bda046c12880da8237036c175904d1a320c4408c410d81be020c06380db021a07641288119861a33f2086c0db05d6043401987d71f2a3b4a086c0db1a1a02e4086410f87760a1468c87170fa904361dd82851a3207547754109893e10841b14103934216d444340df818e0d7406f87150052040c7768633150204cc730410386ba00a40678e97070e398206fc02906ba037c004810881bf0d7401480cf15023982063c0c70082000c04180c701be04340118102821b0014004802300fa04261868e6081bf045c4fc80df0c7218f474f8bf91de1037e56686430e29031e041809d1dba1e1402580de8107020c71b80cf021213ec08680c7070a38c2086c4fb021a043c0d18d60821f13ec063c1d90bee1274063835d05b61fda086c0130213033c1c281091c22380c09d8e0903aa0562084c385004600bc72c810905d63eec0ff8e2d06ba33da084c18f0512045c70141059dba036e1c28ef08107010452c80db0106008c7018103851621ec77840fd9c4e0ef421880131ac1036e7158083021621ec1e880fd0f35020e0208a5909f6036c0418e03031e21ec77683831c21036e0cf80da820307b41e140fd802600a408f82b300ed03de7da849d0582217411f40e992aa3b1a070c1171d81037e0cf8ea681bb00a467640db809637f206cc96b0f3a14a421583ed07660e74257887481af003c0eb83f90f9205d432685fe81ab194456e85e281a7119431440cd9c2a3c141058f0c80d301a40d585bb07862b740aa8b4481971694359406980d21e9c56e8650819300a467440c19a2600a4732403f9b9a00fc6bc4069835216ec03440a181423bb42698ecd0666268476240bf80ea000a05dce63015300a468840a78bae3b72051c5f7073e12740ec851b0fee124c2078fb480ff0dbc03f409d80463b7204dc21301b102660148e66812b1894069409184964112047c37f06ee07bc39b408389f637ea03ec0291a1901d6014868c80633b4c01e81d30e263b0403a873b00623b6a03ac16b0e29014e6ba803f1b5101160198cfc801b045c006808f07aa10ac2f5809114ee011403a84a11f3a3b62006c045001a024403a85eb09f600a453b81ab00a61c6400a817f0b821cb2029c46b0c36004c066400d808a024403a80530bd600342dd802920aa1c9c79286f51df500360228117012201d402985eb1d8200a4685800d00fa14b41ea875114ee0fb415d815b1d9501f60298075022e3b040148d0b001a194c76e4045812a045c048807500a601f404183850256011476e8ec10f96342a041c07d00a63c4a03ec095012201d42f5807d035640642dd812b113a00a431880991636404c0e1824b002a004c32483c30cb2182404185031c86090c79f8f591626351204cc091035601d43a888a7010901f608b808f0bd6024453b83851dca02540d7807d07520474094809d0eee051c7024095822e01d427d808f070a220c34681908123024403a8117011e0f542158095176e3b4204ac1170122023c4418075012a1f5c68940958ea20fb41ea842b178e0572049c0291a15024604983d50ea2101427d80912026004c0b383a90afe1102049c013009a00a41818659002a12bc5b4807514b214d479d409183ba078a047c02900ea17ec045c73f000502162dd81ab03e61afc2f1408385f609a436d407f8c6e16f415180a680eb012c03a84fb00fe1894776407f8106014c03a84fb0d0a3b7403f887b010a3b0c77289d704663812042c05300ea13ec3428edd00fe02147668a271b1e022600884671c01021603a84fb0d0a3b7410c808300ea13ec03f8685010a275c7774085800e06c425c80030c4617ea041c075005d02062718ecc80ff01d427d8081022e01fa040c05300ea13ec287887b005e067c3128eed00223b842338e010556381a03ac87b00ea))) (q (q (ReplayFast.packedGroup 6 0x344200fc7e10832097400f40678c36026a031c0390135017e1748eec80bb031c27d40598d6e13ea016c00f00720d040b1802c80af12ac04a870a80ab166420783a680970bac1778e5e80770cfc6c7402b8e2a19da00dc24b00b9003e007804b007603c4592802b0076221400d805f022e015c76e804b007603c417c864109b6003c020805900aa00bc0728ee880b3045c02c405f809600ec427801b022e3bc4776805f1dd1015e08b801b1dd2015c77680db00bf012c01d8b25049603c416e86410c0e2e04431405780363ba4025803b164a092c0c782631daa161c017403b801e00ec08b805702d613ec764405780be012c007802f00c6085401c810d00ad018e02f8117001e00ec00d838500263b7403180e91d81017e08b800f0076006c02f85f11d92003c00d84fb07121924062806880bf033c007803b1df60d74051404b822e012c007803b1d92045c223888500963b5202cced50fae345a02bc00f007600da025c04b09f6003c00d805f00ae138414981ab0546053c007803b00b23bea02fc00f10a613ea02cc7d71a3d012e02f804a80af13ec0d585bb00d2078c0bd82c90786015c06586288097012c27d40578786034c2f3404b801e006c0d5801900d205f2015c4fb04b2164200ec0110049003e007818f003a015c00d800f003a00ac025802f00463b9c011849d10f613841d28ef11dde0ed437586168097006c007801d0056012c5018ee68057012c774401d801e221400e800f003600ac78f8a47002636741598f090a4e0764097401d801e007402c802b1a3d0166009802b1b3a0acc1ae8f08803b003c27d864101de168c1258483003a351c009835d1b9e0acc7ae401d80be063c00e801306ba084c1598f6514d23d9a00ecd5314d23542007c00f00363d0c7a3801d140600ba00ec01d00563bec02c81791a59016600d8f470f06291a00ec1171da9003e033801d002a019c007802f033e0162007c00f00463b9a033c00f022e019c2238ec480cf13ec0078f1d02f2003c3eb8d46806f045c764400f806e019c017800f101213ec31081031db900960128d8e80cf00dc033806f085a038a037c03700de005400e8009020638dc784820b00be3d9a037c0670046363c21680cf0139019e0118013002200742238e01041602e47664037888e00dc033801b00563c7a033c02300dd00de00d802f001e019c27d803702e23ba201bc01b1e3600dc30d8dcc80cf019c08b806f80363ba2033c01b00be005403383b71c9e039c7bf406780363df2026c36f06ee0c14508401b803619043218067022e3b54033804d003601cc00d8641040e3cba026c067022e04ec026807900de3b5203cc13b1a5901363ea800b009901ce009821280df01ac27d4067888e006a032c373096605f202fc29d15fa061427d404d8462006e00d802b00c9006e032805f0036019c017809d004601341458ef080cf00bc011806b006e363c01c808a80cb045c7648067066e0192033c4fb00ce004c03b806b00ca00a43408e8680cf39cc03385b500ca002468f83b90e8e036478440678272019600d8efa80bf067c0b584fb0036017c760800f048e006c0b584fb00be033c760405f809a3bc41758fbb1dda18cc08440598422007202bc04b1dd9006e270804d00ae063c02c801b00ae13ec09f818f035616ec324817f04ce04047da401b84f6006c1e2807a80b3005402bc04b02763b74031804b02763b741598056809b21ec026401b80360332026c0730bd618f402f9019009a019400d80591c263bfc1058ef680b323fc02c4065802a017e01f805989f6003435c83850af2045c38a84df020900ee08b803b00120074015806680af00dc6c7403b803a004401d802f0056015c02582b91529015e015801d00ae06ec76a4057805600ec017805393f23b7201dc0230056007408380530056008c01b8d8f04f2345c1ae849d00763b72029c02b007f008c76a403780220072015c015003b020c02c84fb0056004c00d8639003a06ac2708649012e02bc0bf8029006e017c08880a508fe140c01f833f00b213ec0158013003600740d5864910522fec014817f03ea092c0e68215038e282c0a0403f80a603e473f4037935e0212013c4fb016a404c00fc4b3029d007600e801b00b213ec015800909c20c340148e7e803b186c00f8059002636ac02c802b0026085400e801b0b7a18e42db835d0be1007e30d801f003a016427d8013004e37340718db4804f08a400d401f803a006c31c80590026186c44381a5007d007602c801300ee186c02c84fb0056004c032801b0b7a18e480a80091e9e016427d802b08f207c200dc01d0106016400d811b050a004c00f8027031e095403783bb1ba5009e00f808300b2006c08d801304ae039a00ec08300b2006c14284c100260e1410a86fb0f9e3a1c5cb852b16d213b426b857b046d006e02c84fb0056006c0d58649015e05fc013863d0039009e02c84fb003606ac0bf824b0026007c5058de6803b06ac2dd806901aa1974358847f08fa147426b401b80b200ac00d8013003a0d74013401d80b2006c009801f1ba236bc00e8acd076e16d44058dbc803f006c30d401d9ba2221c6d7401b80b213ec01580130106002400d806b00ca07c40578077049606ac1218f3303823d1200dc083023e016400484fb002600dc1da83bd003a006c00f805715d6) (ReplayFast.packedGroup 6 0x45c00580191dda001468c813f005223fc7758e6b0c3e3bc2001c117001200bc00f84e30006002c01c81a0803f003c0058ee50006003c0058041006600e404e8d111b1e240c00883b501ce381200ac00f0046002c0104013801e0024005802f0046004c00a801f000a00860548194803f008c005800509c63464014830d1cd500560078023001602047614013802a2a04011800b0026138c73540158046002c009802909c610bc68c4013801e008c0058a811cc61f54054400d8dde12ac503827100ae016c056400b801e13ec006800b08ce0c342178d41001e00a4745400b801e003400584671e25003600580151c3613ec00a830d085e37cc0148cf4801713ec130800b0026018a005c00b09f605fc00681808017004c0058067001e0054010801f1b32119c6af401f8c36002e010800b05360a9c15080270056138c395400b8042002c00f82a3004e00ac002846719d500ae00780051a39007e007800b004209d404f8f171c2e130405e400b89f6404c13082950016007c2af402189f641141258ffe801b07340bb8a3504810026010802f001a0024009833f00ed002e0e1836d2026098400a81f10015002607a802b0026002430d80ea80570054007802b04e2293c2af802900260d0452c402b80260024001800f006600e4016802919b10036010802f001a00ac01a803b006206ac00a8fdf0026384c5718d94807700ac0208031163602440864031802a00d4015803110ca03f2018c041000600ec05980310e5900ee73d8279005234aa01ac00f007600d477a403b801e016413080151e7e2c6c712820b1e6d00d6007801300563ce46d282ff1a5200a41868e78805700ac007803b1e7500ae00785bb00560a7c429805d002a38a47128e231c2638b44888e310f4a075406e8dea806300a46f5402b83563f7c77d80130056061c01484ce805700ac08d81ab0c9207342dd8b8f0c0200a42688e8312223a1a015c1ab02fe092c387864920a641145fd400d804200bc018801300ee00e401a80150c9207340f2829f00560a0c3008279001900ae7798d1b005617b41048050806b00bc0108031006a00ee7a183bd0d820054715400d99fe00346994035801e3cac007806b085e34a2018c021005e00d400780311cf200ec1868ef48077003c018804107a200ec2c683db00261eb201ac02f004200c401a86490026079403b8041108609e467f4035805e008401a8031007a0c3473d86031d0500d6018803d2026070c1b6803f131e09c400a8034807f08b403f84d1021500f601e8059006239b4284804107a20f6c00987c700ed00f6018901303860db401e8261002a07c401a403d9cda25bc77f403b8fc240c45298064806300c413081cf037d00c6007801300ee0034219801500560a2c7a087631c6100ae00784e51de90086010803f005d009601181191a1500860178021004a008c05340258046011a010c02f0042003c01180250fae02a2012c00f0046398c39d81cd061a3e847614021805e008c0108905113600946f4801100750096017802900461cfc22a4021805e008404e80230906122c776802b00520094385402b8046122c7768a07039a120c13880ab0032012c0e4803901a2363c24688ac8043003c1c9801d80463b82005c1fb037d001e0228053003a001c005812d0a0617b40158fd31dda0c54241802102a5007600589c51da9002e4f8800b000e00f404c40078016001c68a801d0016001c68a803300623b4c01581891dd5001e018800700921f540158d0d0ba23462024c5ed0062001c038801d1a26343407d8fe68063001c00580310faa3452018c2ad005500962f680d0803b18ec0b9400b82d6002c2f98025006201d403e400b8092002c0088d8f00de0acc76e833111be3bc43cf80291cd1002e007806f03a6007431d86350c7e3bb4778875707da002c6888a711a31002e0e9806f0c7e3bc431a8eed05621e7c3ab8fed0092002c019854d13922f5c0ff83e307f60af410b8335061603cc3c4804f0f7a00446c7806d113e0eba00ec06f0092001c33b8039003901363398ce8809300ac23387ff01921a746f4402b801e3b82012c04502d60e3438a80251de218fc0248676804b074c7e0824b02d60e3438a8a7d00d20114015805f0d721cec67e80731dda18d4089884f0cee01341a28039060a0094091824480e71cec0ce848b0dca0ac44e3864f0c32171c1da86990bd20302034c02900be345a015c00f00be00ac761800f00e500ae007805f005618fc77880a90f3e398a015c00f00be00ac01e80ba805705ac1c6802a80bf05ac1c68715008a00cc06b805e806300c4730404980821ad476e404593f23b74037807b010a0114023c6b51de1011603d89f900d23b74037808507be00cc0b68083004a0eec0228ac300220322022c04501a217b40088049008d02160b5871502da398403ec003006601f2041c16b00720f7c0b680bf1cc101ee03780e102d61c5461e89f900d23b7405085ef0bda3bc4763879f03a629f472f8fc1057a024c01987c903fe20ac191848706160b9c10680f280df01bc4fc80690112020a037c9f900d23b74037807b010713c4012407b8022119c03cc42f19d101be0b68029081a271473381d30dde199c7764069801e3b747618069008601bc4e28edf00e71c4c05d406f801e010c0b587150152060a034c00f0ffe)) (q (ReplayFast.packedGroup 3 0x4004891107aa02342204013801200bc0058b9300490036017800d00110016007802f001210340b485b512063f1427a80030016005c0768331000200a405a853305c20f3402a80a502fe06b42ef81af01860a940a14003801e002401780230002002c4e2800301da240c7e28ef1076a120c00286c100263b7c0d980190035004e0078003000a00240178903076a008c00580430d8200547614005801e002401780230016010c008804d1c09000e004800b005e00440118079001e002401780230016119c2178d10800300240098003005e003c00081170016007c00280a904c223fc73181811de20bbc7db401f89c6) (q (ReplayFast.packedGroup 2 0x5ac000c009005e002c0018001013a008c15984671b1e00447054003801e00bc004800b00390006004800b07a2018401780230012002c000826f000a000c6c7800d1de2004c01b802f0046002400581d51a2d004e01780230012002c5c98d14801b00bc011800900160034000826f000a000c6c781270026) (ReplayFast.packedGroup 0 0x1170006001c000400389f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32073 : (runProg 6 (evenMask 217) (s32073,get4 s32073 0) p32073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h55 h57 h67 h74 h85 h99 h114 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s32073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5417,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1950,(R (R Z6280 u55 55) u119 119),Z1950,Z1950⟩,⟨Z2764,Z7321,Z2764,Z2764⟩⟩,⟨⟨Z353,Z4950,Z353,Z353⟩,⟨Z1374,Z5606,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),Z6560,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3034,Z7450,Z3034,Z3034⟩⟩,⟨⟨Z648,Z5156,Z648,Z648⟩,⟨(R Z1514 u85 85),Z5745,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2292,Z6939,Z2292,Z2292⟩,⟨Z3192,Z7696,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5298,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5872,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z7080,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3616,Z7846,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4805,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1238 96),Z5479,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1970,(R (R Z6334 u55 55) u119 119),Z1970,Z1970⟩,⟨(R Z2865 u55 55),Z7352,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z498 74),Z5041,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1403,Z5661,Z1403,Z1403⟩,⟨Z2176,(R (R Z6640 u55 55) u119 119),Z2176,Z2176⟩,⟨Z3066,Z7512,Z3066,Z3066⟩⟩,⟨⟨Z706,Z5185,Z706,Z706⟩,⟨(R u96 Z1548 96),Z5774,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,Z6989,Z2335,Z2335⟩,⟨(R Z3258 u119 119),Z7725,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z993,Z5328,Z993,Z993⟩,⟨(R (R Z1760 u66 66) u97 97),Z6062,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z7127,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3741⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4862,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5536,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6418,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u113 Z2939 113),Z7378,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u67 Z543 67),Z5072,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2209 35),(R (R Z6692 u55 55) u119 119),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3121,Z7578,Z3121,Z3121⟩⟩,⟨⟨Z748,Z5217,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5816,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z7753,Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1050 21),Z5368,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨Z2628,Z7152,Z2628,Z2628⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4899,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1341 74),Z5565,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2070 112),Z6516,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),Z7413,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z616 u68 68),Z5128,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u21 Z1475 21),Z5721,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2253 48),Z6898,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,(R (R Z7614 u55 55) u119 119),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5269,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5851,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),Z7058,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3458,Z7809,Z3458,Z3458⟩⟩,⟨⟨Z1138,Z5394,Z1138,Z1138⟩,⟨Z1905,Z6161,Z1905,Z1905⟩,⟨(R Z2675 u114 114),(R (R Z7169 u55 55) u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4773,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5429,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1955,Z6288,Z1955,Z1955⟩,⟨Z2775,Z7327,Z2775,Z2775⟩⟩,⟨⟨(R u4 Z360 4),Z4967,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1381,Z5631,Z1381,Z1381⟩,⟨Z2142,Z6604,Z2142,Z2142⟩,⟨Z3044,Z7469,Z3044,Z3044⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5166,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1518 u85 85),Z5749,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2313,(R (R Z6955 u55 55) u119 119),Z2313,Z2313⟩,⟨Z3208,(R (R Z7708 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5303,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1657 96),(R (R Z5938 u55 55) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2460 48),Z7090,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3620,Z7852,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u132 132),Z4818,(R (R u4 (R Z163 u3 3) 4) u132 132),(R (R u4 (R Z163 u3 3) 4) u132 132)⟩,⟨(R u96 Z1245 96),Z5502,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1976,Z6348,Z1976,Z1976⟩,⟨(R Z2890 u119 119),Z7357,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5055,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1407,Z5669,Z1407,Z1407⟩,⟨(R u74 Z2181 74),(R (R Z6658 u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3077,Z7525,Z3077,Z3077⟩⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5778,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,Z6994,Z2339,Z2339⟩,⟨(R Z3262 u119 119),Z7731,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1017,Z5336,Z1017,Z1017⟩,⟨(R u35 Z1770 35),Z6076,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2483 112),Z7132,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4866,Z262,Z262⟩,⟨(R (R Z1306 u73 73) u81 81),Z5541,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z6432,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,Z7382,Z2959,Z2959⟩⟩,⟨⟨(R u67 Z547 67),Z5082,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1440 96),Z5697,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z6708,Z2227,Z2227⟩,⟨Z3133,(R (R Z7584 u55 55) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z763,Z5250,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5827,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7024,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7760,Z3393,Z3393⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5372,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1867 u68 68) u99 99),Z6137,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2648,Z7156,Z2648,Z2648⟩,Z3864⟩⟩,⟨⟨⟨Z308,Z4904,Z308,Z308⟩,⟨Z1348,Z5574,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z6532,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R (R Z7419 u55 55) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z622,Z5134,Z622,Z622⟩,⟨(R u21 Z1483 21),Z5729,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),Z6919,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3167,(R (R Z7623 u55 55) u119 119),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5275,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z5857,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2409 48),Z7063,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,Z7815,Z3465,Z3465⟩⟩,⟨⟨(R Z1142 u85 85),Z5399,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6236,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2680 u114 114),Z7294,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4778,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1215 32),Z5462,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6310,Z1959,Z1959⟩,⟨(R Z2782 u114 114),Z7331,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z382,Z5014,Z382,Z382⟩,⟨Z1390,Z5649,Z1390,Z1390⟩,⟨(R Z2162 u10 10),Z6612,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3048,Z7477,Z3048,Z3048⟩⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5758,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z6964,Z2319,Z2319⟩,⟨(R Z3232 u55 55),Z7713,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z969,Z5308,Z969,Z969⟩,⟨Z1727,Z6038,Z1727,Z1727⟩,⟨(R u48 Z2471 48),Z7104,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5513,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u35 Z1988 35),Z6380,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u113 Z2924 113),Z7361,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z5062,Z512,Z512⟩,⟨Z1411,Z5680,Z1411,Z1411⟩,⟨(R u35 Z2191 35),Z6670,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3092,Z7544,Z3092,Z3092⟩⟩,⟨⟨Z738,Z5200,Z738,Z738⟩,⟨Z1572,Z5786,Z1572,Z1572⟩,⟨Z2343,Z6999,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7745,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1036 u68 68),Z5353,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R Z6088 u55 55) u119 119),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2511 113),Z7136,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3826⟩⟩,⟨⟨⟨(R Z270 u134 134),Z4875,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨Z1316,Z5549,Z1316,Z1316⟩,⟨(R u48 Z2047 48),Z6442,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7389,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z557,Z5091,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5705,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u99 99),Z6887,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3147,Z7591,Z3147,Z3147⟩⟩,⟨⟨Z770,Z5256,Z770,Z770⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7766,Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1101 21),Z5377,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨Z2659,Z7161,Z2659,Z2659⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4916,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨(R u74 Z1353 74),Z5581,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6543,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3009,Z7439,Z3009,Z3009⟩⟩,⟨⟨Z632,Z5142,Z632,Z632⟩,⟨Z1498,Z5737,Z1498,Z1498⟩,⟨(R u112 Z2274 112),Z6925,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3177,(R (R Z7629 u55 55) u119 119),Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5286,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),Z5861,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z7067,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3543,(R (R Z7823 u55 55) u119 119),Z3543,Z3543⟩⟩,⟨⟨(R Z1146 u85 85),Z5405,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1931,Z6252,Z1931,Z1931⟩,⟨(R (R Z2731 u85 85) u119 119),Z7302,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4791,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1221 32),Z5470,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1966,Z6322,Z1966,Z1966⟩,⟨Z2840,Z7348,Z2840,Z2840⟩⟩,⟨⟨Z403,Z5020,Z403,Z403⟩,⟨Z1399,Z5657,Z1399,Z1399⟩,⟨(R u74 Z2169 74),Z6620,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,Z7494,Z3052,Z3052⟩⟩,⟨⟨(R Z697 u10 10),Z5181,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1534 32),Z5766,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2331,Z6969,Z2331,Z2331⟩,⟨(R Z3236 u55 55),Z7717,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u67 Z979 67),Z5312,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6046,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),Z7121,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4856,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1281,Z5526,Z1281,Z1281⟩,⟨Z2018,Z6392,Z2018,Z2018⟩,⟨(R u113 Z2933 113),Z7374,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z5067,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5686,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u35 Z2203 35),Z6682,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3105,(R (R Z7557 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z742,Z5204,Z742,Z742⟩,⟨(R u32 Z1577 32),Z5801,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z7013,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7749,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1040 u68 68),Z5361,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z6106,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u113 Z2603 113),(R (R Z7148 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩⟩,⟨⟨⟨Z289,Z4885,Z289,Z289⟩,⟨Z1335,Z5560,Z1335,Z1335⟩,⟨(R u112 Z2061 112),Z6502,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R (R Z7394 u55 55) u119 119),Z2984,Z2984⟩⟩,⟨⟨(R Z588 u10 10),Z5108,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z5714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u99 99),Z6894,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3153,Z7595,Z3153,Z3153⟩⟩,⟨⟨Z777,Z5263,Z777,Z777⟩,⟨(R u32 Z1627 32),Z5841,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,Z7035,Z2401,Z2401⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩,⟨⟨Z1121,Z5389,Z1121,Z1121⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R Z6153 u55 55) u119 119),(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨Z2671,Z7165,Z2671,Z2671⟩,Z3880⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4929,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1364,Z5585,Z1364,Z1364⟩,⟨Z2121,Z6552,Z2121,Z2121⟩,⟨Z3030,Z7446,Z3030,Z3030⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5151,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨Z1505,Z5741,Z1505,Z1505⟩,⟨(R u112 Z2281 112),Z6930,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z7692,Z3182,Z3182⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5293,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5866,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z7076,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3575,Z7830,Z3575,Z3575⟩⟩,⟨⟨(R u21 Z1159 21),Z5411,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1943,Z6268,Z1943,Z1943⟩,⟨Z2750,Z7306,Z2750,Z2750⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z4766,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5423,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1951,Z6284,Z1951,Z1951⟩,⟨Z2768,Z7322,Z2768,Z2768⟩⟩,⟨⟨(R u4 Z354 4),Z4951,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1375,Z5608,Z1375,Z1375⟩,⟨Z2136,Z6564,Z2136,Z2136⟩,⟨Z3035,Z7451,Z3035,Z3035⟩⟩,⟨⟨Z654,Z5160,Z654,Z654⟩,⟨Z1515,Z5746,Z1515,Z1515⟩,⟨Z2295,(R (R Z6942 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3193,Z7705,Z3193,Z3193⟩⟩,⟨⟨Z936,Z5299,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5879,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z7081,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3617,Z7848,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4807,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u96 Z1241 96),Z5480,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1971,(R (R Z6336 u55 55) u119 119),Z1971,Z1971⟩,⟨Z2866,Z7354,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z501 74),Z5052,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R u74 Z2177 74),Z6644,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3068,Z7514,Z3068,Z3068⟩⟩,⟨⟨(R u74 Z714 74),Z5186,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1549 96),Z5775,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,Z6990,Z2336,Z2336⟩,⟨(R Z3259 u119 119),Z7726,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u4 Z999 4),Z5330,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6064,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7129,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3758⟩⟩,⟨⟨⟨Z247,Z4863,Z247,Z247⟩,⟨(R Z1302 u81 81),Z5537,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2030,Z6420,Z2030,Z2030⟩,⟨Z2942,(R (R Z7379 u55 55) u119 119),Z2942,Z2942⟩⟩,⟨⟨Z544,Z5076,Z544,Z544⟩,⟨(R u32 Z1430 32),Z5693,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,(R (R Z6696 u55 55) u119 119),Z2212,Z2212⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7581,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z749,Z5225,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5819,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7019,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,(R (R Z7755 u55 55) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1056 21),Z5369,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1858,Z6126,Z1858,Z1858⟩,⟨Z2645,Z7153,Z2645,Z2645⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4900,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1342,Z5568,Z1342,Z1342⟩,⟨(R u112 Z2071 112),(R (R Z6520 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),Z7416,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z618,Z5131,Z618,Z618⟩,⟨(R u21 Z1477 21),Z5723,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),Z6899,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7615,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5271,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1634 32),Z5852,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2406 48),Z7060,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,Z7811,Z3460,Z3460⟩⟩,⟨⟨Z1139,Z5395,Z1139,Z1139⟩,⟨Z1911,Z6162,Z1911,Z1911⟩,⟨(R Z2676 u114 114),Z7170,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5453,Z1201,Z1201⟩,⟨Z1956,Z6298,Z1956,Z1956⟩,⟨Z2776,(R (R Z7328 u55 55) u119 119),Z2776,Z2776⟩⟩,⟨⟨(R u4 Z366 4),Z4971,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1383,Z5637,Z1383,Z1383⟩,⟨Z2144,Z6606,Z2144,Z2144⟩,⟨Z3045,(R (R Z7470 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨(R Z668 u69 69),Z5168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z5750,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6960,Z2314,Z2314⟩,⟨Z3210,Z7709,Z3210,Z3210⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5304,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1658 96),Z5942,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3672⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u132 132),Z4820,(R (R u4 (R Z164 u3 3) 4) u132 132),(R (R u4 (R Z164 u3 3) 4) u132 132)⟩,⟨(R u96 Z1247 96),Z5505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R Z2891 u119 119),(R (R Z7358 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5056,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1408,Z5670,Z1408,Z1408⟩,⟨(R u74 Z2182 74),(R (R Z6660 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3078,(R (R Z7527 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z735,Z5194,Z735,Z735⟩,⟨(R u96 Z1559 96),Z5783,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6995,Z2340,Z2340⟩,⟨Z3264,Z7741,Z3264,Z3264⟩⟩,⟨⟨Z1019,Z5337,Z1019,Z1019⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6078,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4867,Z263,Z263⟩,⟨Z1307,Z5543,Z1307,Z1307⟩,⟨(R u48 Z2039 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R Z7384 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z548,Z5083,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5701,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z6712,Z2228,Z2228⟩,⟨Z3140,Z7585,Z3140,Z3140⟩⟩,⟨⟨Z764,Z5251,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5830,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z7025,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7761,Z3394,Z3394⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5373,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6138,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7157,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3873⟩⟩,⟨⟨⟨Z309,Z4909,Z309,Z309⟩,⟨(R u74 Z1349 74),Z5575,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨Z2999,Z7421,Z2999,Z2999⟩⟩,⟨⟨Z626,Z5136,Z626,Z626⟩,⟨(R u21 Z1484 21),Z5730,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z6921,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3168,Z7625,Z3168,Z3168⟩⟩,⟨⟨Z883,Z5276,Z883,Z883⟩,⟨(R u32 Z1642 32),Z5858,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R (R Z7064 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,Z7816,Z3467,Z3467⟩⟩,⟨⟨(R Z1143 u85 85),Z5401,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6238,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),Z7297,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4779,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1216 32),Z5463,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6312,Z1960,Z1960⟩,⟨(R Z2783 u114 114),Z7343,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z383,Z5015,Z383,Z383⟩,⟨Z1395,Z5650,Z1395,Z1395⟩,⟨Z2164,(R (R Z6614 u55 55) u119 119),Z2164,Z2164⟩,⟨Z3049,Z7482,Z3049,Z3049⟩⟩,⟨⟨Z680,Z5174,Z680,Z680⟩,⟨(R u32 Z1531 32),Z5759,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,Z6965,Z2326,Z2326⟩,⟨(R Z3233 u55 55),(R (R Z7714 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u67 Z970 67),Z5309,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1730,Z6040,Z1730,Z1730⟩,⟨(R u112 Z2472 112),Z7105,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3710⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4849,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5522,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1990 35),Z6382,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u113 Z2927 113),Z7370,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z5064,Z518,Z518⟩,⟨Z1412,Z5681,Z1412,Z1412⟩,⟨Z2193,Z6672,Z2193,Z2193⟩,⟨Z3101,Z7547,Z3101,Z3101⟩⟩,⟨⟨Z739,Z5201,Z739,Z739⟩,⟨(R u32 Z1573 32),Z5787,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,Z7000,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7746,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1037,Z5356,Z1037,Z1037⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6092,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2512 113),Z7145,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4877,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨(R Z1328 u10 10),Z5550,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2048 48),Z6446,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7391,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u67 Z558 67),Z5093,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1451 96),Z5706,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z6890,Z2238,Z2238⟩,⟨Z3150,Z7592,Z3150,Z3150⟩⟩,⟨⟨Z773,Z5257,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5836,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,Z7767,Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1102 21),Z5378,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1873,Z6146,Z1873,Z1873⟩,⟨Z2662,Z7162,Z2662,Z2662⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4923,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨Z1355,Z5582,Z1355,Z1355⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6546,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3018,(R (R Z7440 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z633,Z5143,Z633,Z633⟩,⟨Z1499,Z5738,Z1499,Z1499⟩,⟨(R u112 Z2275 112),Z6927,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,Z7689,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5290,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1646 96),Z5862,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z7071,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3564,Z7826,Z3564,Z3564⟩⟩,⟨⟨Z1147,Z5406,Z1147,Z1147⟩,⟨Z1934,Z6254,Z1934,Z1934⟩,⟨Z2734,(R (R Z7303 u55 55) u119 119),Z2734,Z2734⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z4795,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1229 96),Z5472,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1967,Z6324,Z1967,Z1967⟩,⟨Z2852,(R (R Z7349 u55 55) u119 119),Z2852,Z2852⟩⟩,⟨⟨(R Z404 u68 68),Z5028,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨Z2170,Z6624,Z2170,Z2170⟩,⟨Z3054,Z7496,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z702 74),Z5182,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1535 32),Z5767,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z6982,Z2332,Z2332⟩,⟨Z3249,Z7718,Z3249,Z3249⟩⟩,⟨⟨(R Z984 u81 81),Z5317,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6050,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),Z7123,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4858,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1284,Z5529,Z1284,Z1284⟩,⟨(R (R Z2024 u99 99) u119 119),Z6398,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u113 Z2934 113),Z7375,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5068,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1420 32),Z5687,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u35 Z2204 35),Z6684,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3108,(R (R Z7561 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z743,Z5206,Z743,Z743⟩,⟨(R u32 Z1578 32),Z5810,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z7014,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7750 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1041 u68 68),Z5362,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u35 Z1824 35),Z6108,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2605 113),Z7149,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z4887,Z293,Z293⟩,⟨(R u74 Z1336 74),Z5562,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2064 112),Z6506,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,Z7396,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z594 74),Z5109,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1458 96),Z5715,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6895,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,Z7596,Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5265,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5842,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z7036,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,Z7802,Z3454,Z3454⟩⟩,⟨⟨Z1133,Z5390,Z1133,Z1133⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R Z6154 u55 55) u119 119),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨Z2672,Z7166,Z2672,Z2672⟩,Z3881⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4931,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1371,Z5586,Z1371,Z1371⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6554 u55 55) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,Z7447,Z3031,Z3031⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5152,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨Z1508,Z5742,Z1508,Z1508⟩,⟨(R u112 Z2285 112),Z6931,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R (R Z7693 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5294,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5867,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z7077,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3579,Z7832,Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1160 21),Z5413,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1944,Z6270,Z1944,Z1944⟩,⟨Z2754,Z7307,Z2754,Z2754⟩,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4768,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5425,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1953,Z6285,Z1953,Z1953⟩,⟨Z2770,Z7325,Z2770,Z2770⟩⟩,⟨⟨Z356,Z4955,Z356,Z356⟩,⟨Z1376,Z5616,Z1376,Z1376⟩,⟨Z2139,Z6566,Z2139,Z2139⟩,⟨Z3041,Z7452,Z3041,Z3041⟩⟩,⟨⟨Z660,Z5164,Z660,Z660⟩,⟨(R Z1516 u85 85),Z5747,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2307,Z6946,Z2307,Z2307⟩,⟨Z3205,Z7706,Z3205,Z3205⟩⟩,⟨⟨Z941,Z5301,Z941,Z941⟩,⟨(R u96 Z1655 96),Z5930,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z7085,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3618,(R (R Z7849 u55 55) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4816,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u96 Z1242 96),Z5497,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨Z2878,Z7355,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z504 74),Z5053,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1405,Z5666,Z1405,Z1405⟩,⟨(R u74 Z2178 74),Z6648,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3074,(R (R Z7518 u55 55) u119 119),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z715 74),Z5189,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1556 96),Z5776,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,Z6991,Z2337,Z2337⟩,⟨Z3260,(R (R Z7727 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z1005 4),Z5333,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6070,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2481 112),Z7130,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3759⟩⟩,⟨⟨⟨Z258,Z4864,Z258,Z258⟩,⟨(R (R Z1304 u73 73) u81 81),Z5539,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6422,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,Z7380,Z2946,Z2946⟩⟩,⟨⟨Z545,Z5080,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5694,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R (R Z6700 u55 55) u119 119),Z2218,Z2218⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7582,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z761,Z5242,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5825,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7020,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z7757,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5370,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1865 u99 99),Z6130,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2646,(R (R Z7154 u55 55) u119 119),Z2646,Z2646⟩,Z3861⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4902,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1343 74),Z5570,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2073 112),Z6524,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),Z7417,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z620,Z5132,Z620,Z620⟩,⟨(R u21 Z1480 21),Z5724,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),Z6900,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,Z7616,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5272,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1635 32),Z5855,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2407 48),Z7061,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R (R Z7812 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z1140,Z5396,Z1140,Z1140⟩,⟨(R (R Z1919 u69 69) u97 97),Z6168,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2677 u114 114),Z7171,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1206 32),Z5455,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1957,Z6306,Z1957,Z1957⟩,⟨Z2780,Z7329,Z2780,Z2780⟩⟩,⟨⟨(R u4 Z372 4),Z5001,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1385,Z5642,Z1385,Z1385⟩,⟨(R Z2158 u10 10),Z6608,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3046,Z7472,Z3046,Z3046⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5170,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5751,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z6961,Z2315,Z2315⟩,⟨Z3223,Z7710,Z3223,Z3223⟩⟩,⟨⟨Z967,Z5305,Z967,Z967⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7097,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3675⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z4837,(R (R u4 (R Z165 u3 3) 4) u132 132),(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨Z1254,Z5507,Z1254,Z1254⟩,⟨(R u35 Z1978 35),Z6362,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2892,Z7359,Z2892,Z2892⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5058,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1409,Z5671,Z1409,Z1409⟩,⟨Z2183,Z6664,Z2183,Z2183⟩,⟨Z3080,Z7540,Z3080,Z3080⟩⟩,⟨⟨Z736,Z5197,Z736,Z736⟩,⟨(R u96 Z1560 96),Z5784,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R (R Z6997 u55 55) u119 119),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7742,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1028,Z5338,Z1028,Z1028⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6084,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2485 112),Z7134,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩⟩,⟨⟨⟨Z267,Z4868,Z267,Z267⟩,⟨Z1311,Z5547,Z1311,Z1311⟩,⟨(R u48 Z2044 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7386,Z2965,Z2965⟩⟩,⟨⟨(R u67 Z555 67),Z5086,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1445 96),Z5702,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,Z6885,Z2231,Z2231⟩,⟨Z3141,Z7586,Z3141,Z3141⟩⟩,⟨⟨Z765,Z5252,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5831,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z7029,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R (R Z7764 u55 55) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z1095,Z5374,Z1095,Z1095⟩,⟨(R (R Z1869 u68 68) u99 99),Z6139,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7158,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3874⟩⟩,⟨⟨⟨Z310,Z4910,Z310,Z310⟩,⟨(R u74 Z1350 74),Z5576,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2084,Z6541,Z2084,Z2084⟩,⟨Z3005,Z7434,Z3005,Z3005⟩⟩,⟨⟨Z627,Z5137,Z627,Z627⟩,⟨Z1485,Z5731,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6922,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3175,(R (R Z7627 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z900,Z5280,Z900,Z900⟩,⟨(R u96 Z1643 96),Z5859,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z7065,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,Z7817,Z3531,Z3531⟩⟩,⟨⟨(R Z1144 u85 85),Z5402,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7300,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4787,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1218 32),Z5464,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R Z2785 u114 114),Z7345,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z395,Z5017,Z395,Z395⟩,⟨Z1397,Z5651,Z1397,Z1397⟩,⟨(R u74 Z2166 74),(R (R Z6616 u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3050,(R (R Z7484 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R Z694 u10 10),Z5177,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1532 32),Z5764,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6966,Z2329,Z2329⟩,⟨Z3234,Z7715,Z3234,Z3234⟩⟩,⟨⟨Z971,Z5310,Z971,Z971⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6042,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),Z7118,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4853,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5524,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2001 u55 55),Z6384,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2928 113),Z7372,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z519,Z5065,Z519,Z519⟩,⟨(R u32 Z1414 32),Z5684,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u35 Z2200 35),(R (R Z6676 u55 55) u119 119),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3103,(R (R Z7548 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z740,Z5202,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5788,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,Z7009,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7747,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1038 u68 68),Z5359,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z7146,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3828⟩⟩,⟨⟨⟨Z287,Z4881,Z287,Z287⟩,⟨(R Z1330 u10 10),Z5557,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2050 48),Z6448,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7392 u55 55) u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z561 u73 73),Z5097,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5707,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u99 99),Z6891,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3151,(R (R Z7593 u55 55) u119 119),Z3151,Z3151⟩⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5837,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,Z7768,Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1105 21),Z5380,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1880,Z6148,Z1880,Z1880⟩,⟨Z2663,(R (R Z7163 u55 55) u119 119),Z2663,Z2663⟩,Z3878⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4925,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1360,Z5583,Z1360,Z1360⟩,⟨Z2110,Z6548,Z2110,Z2110⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7443,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z634,Z5146,Z634,Z634⟩,⟨Z1502,Z5739,Z1502,Z1502⟩,⟨(R u112 Z2279 112),(R (R Z6928 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,Z7690,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5291,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1647 96),Z5864,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z7072,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R (R Z7828 u55 55) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z1148,Z5407,Z1148,Z1148⟩,⟨Z1936,Z6262,Z1936,Z1936⟩,⟨Z2748,Z7304,Z2748,Z2748⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z4799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1232 96),Z5473,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,Z6326,Z1968,Z1968⟩,⟨Z2853,Z7350,Z2853,Z2853⟩⟩,⟨⟨(R Z405 u68 68),Z5030,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1401,Z5659,Z1401,Z1401⟩,⟨(R u74 Z2171 74),Z6626,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3060,(R (R Z7497 u55 55) u119 119),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z703 74),Z5183,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1546 96),Z5772,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z6985,Z2333,Z2333⟩,⟨Z3250,(R (R Z7719 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z989,Z5324,Z989,Z989⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6052,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),(R (R Z7124 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3733⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4860,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1287,Z5530,Z1287,Z1287⟩,⟨(R Z2025 u99 99),Z6407,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2936 113),Z7376,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5069,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1424 32),Z5689,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z6686,Z2205,Z2205⟩,⟨Z3109,(R (R Z7562 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z746,Z5211,Z746,Z746⟩,⟨(R u32 Z1579 32),Z5813,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z7015,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z7751,Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1044 21),Z5363,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 (R u4 Z1828 4) 35),Z6110,(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨(R u113 Z2616 113),Z7150,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4888,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z5563,Z1338,Z1338⟩,⟨(R u112 Z2065 112),Z6510,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R Z7407 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z595 74),Z5113,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1466,Z5716,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6896,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R (R Z7608 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5846,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z7053,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R (R Z7804 u55 55) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z1134,Z5391,Z1134,Z1134⟩,⟨Z1899,(R (R Z6156 u55 55) u119 119),Z1899,Z1899⟩,⟨Z2673,(R (R Z7167 u55 55) u119 119),Z2673,Z2673⟩,Z3882⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4932,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1372,Z5597,Z1372,Z1372⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6556 u55 55) u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3032,Z7448,Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5153,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨Z1511,Z5743,Z1511,Z1511⟩,⟨(R u112 Z2286 112),Z6933,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,Z7694,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5296,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5870,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,(R (R Z7833 u55 55) u119 119),Z3614,Z3614⟩⟩,⟨⟨(R Z1173 u55 55),Z5414,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1945,Z6276,Z1945,Z1945⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7310,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4769,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1199 u119 119),Z5427,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨Z2774,Z7326,Z2774,Z2774⟩⟩,⟨⟨(R u4 Z359 4),Z4960,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1380,Z5624,Z1380,Z1380⟩,⟨Z2141,Z6602,Z2141,Z2141⟩,⟨Z3043,(R (R Z7464 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5165,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1517 u85 85),Z5748,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2312,Z6952,Z2312,Z2312⟩,⟨Z3207,Z7707,Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5302,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),Z5934,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z7088,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3619,(R (R Z7850 u55 55) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4817,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1244 96),Z5501,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1974,Z6346,Z1974,Z1974⟩,⟨Z2879,Z7356,Z2879,Z2879⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5054,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1406,Z5668,Z1406,Z1406⟩,⟨(R u74 Z2180 74),Z6656,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3075,Z7523,Z3075,Z3075⟩⟩,⟨⟨Z721,Z5191,Z721,Z721⟩,⟨(R u96 Z1557 96),Z5777,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,Z6993,Z2338,Z2338⟩,⟨(R Z3261 u119 119),(R (R Z7729 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1016,Z5334,Z1016,Z1016⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6074,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2482 112),Z7131,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4865,Z261,Z261⟩,⟨(R (R Z1305 u73 73) u81 81),Z5540,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z6428,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,Z7381,Z2958,Z2958⟩⟩,⟨⟨(R u67 Z546 67),Z5081,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1432 32),Z5696,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,Z6704,Z2219,Z2219⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7583,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z762,Z5248,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5826,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R (R Z7759 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5371,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1866 u68 68) u99 99),Z6132,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2647,Z7155,Z2647,Z2647⟩,Z3863⟩⟩,⟨⟨⟨Z300,Z4903,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5571,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2074 112),Z6530,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),Z7418,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z621,Z5133,Z621,Z621⟩,⟨(R u21 Z1481 21),Z5727,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2259 48),Z6918,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3166,(R (R Z7619 u55 55) u119 119),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5273,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5856,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z7062,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R (R Z7813 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z1141,Z5397,Z1141,Z1141⟩,⟨(R (R Z1920 u69 69) u97 97),Z6234,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2678 u114 114),Z7172,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4777,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1210 32),Z5459,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1958,Z6308,Z1958,Z1958⟩,⟨(R Z2781 u114 114),Z7330,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z377,Z5007,Z377,Z377⟩,⟨Z1389,Z5646,Z1389,Z1389⟩,⟨(R Z2159 u10 10),Z6610,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3047,Z7473,Z3047,Z3047⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5172,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z5757,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2317,Z6963,Z2317,Z2317⟩,⟨Z3224,Z7711,Z3224,Z3224⟩⟩,⟨⟨(R u67 Z968 67),Z5306,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨(R u48 Z2469 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4839,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,Z5508,Z1255,Z1255⟩,⟨(R u35 Z1984 35),Z6370,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u113 Z2921 113),Z7360,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5061,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1410,Z5679,Z1410,Z1410⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨Z3081,(R (R Z7542 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z737,Z5198,Z737,Z737⟩,⟨Z1570,Z5785,Z1570,Z1570⟩,⟨Z2342,Z6998,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7744 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1030,Z5339,Z1030,Z1030⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R Z6086 u55 55) u119 119),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2487 112),Z7135,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764⟩⟩,⟨⟨⟨(R Z268 u134 134),Z4870,(R Z268 u134 134),(R Z268 u134 134)⟩,⟨Z1314,Z5548,Z1314,Z1314⟩,⟨(R u48 Z2045 48),Z6440,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7388 u55 55) u119 119),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u67 Z556 67),Z5087,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2236 u99 99),Z6886,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3146,Z7587,Z3146,Z3146⟩⟩,⟨⟨Z769,Z5253,Z769,Z769⟩,⟨(R u96 Z1605 96),Z5832,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z7030,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R Z7765 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1099 21),Z5376,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1870 u68 68),Z6140,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7159 u55 55) u119 119),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3875⟩⟩,⟨⟨⟨Z320,Z4915,Z320,Z320⟩,⟨(R u74 Z1352 74),Z5579,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6542,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3006,Z7437,Z3006,Z3006⟩⟩,⟨⟨Z628,Z5138,Z628,Z628⟩,⟨(R u21 Z1486 21),Z5733,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),Z6924,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3176,(R (R Z7628 u55 55) u119 119),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5284,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z5860,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z7066,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3540,(R (R Z7819 u55 55) u119 119),Z3540,Z3540⟩⟩,⟨⟨(R Z1145 u85 85),Z5404,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1930,Z6250,Z1930,Z1930⟩,⟨(R u113 Z2724 113),Z7301,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z4789,(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1219 32),Z5467,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1963,Z6320,Z1963,Z1963⟩,⟨(R Z2786 u114 114),Z7346,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z401 u68 68),Z5019,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1398,Z5653,Z1398,Z1398⟩,⟨Z2167,Z6618,Z2167,Z2167⟩,⟨Z3051,Z7491,Z3051,Z3051⟩⟩,⟨⟨Z695,Z5179,Z695,Z695⟩,⟨(R u32 Z1533 32),Z5765,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,(R (R Z6967 u55 55) u119 119),Z2330,Z2330⟩,⟨(R Z3235 u55 55),Z7716,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u67 Z972 67),Z5311,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1734 u33 33) u162 162),Z6044,(R (R Z1734 u33 33) u162 162),(R (R Z1734 u33 33) u162 162)⟩,⟨(R u112 Z2474 112),Z7120,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5525,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2007,(R (R Z6388 u55 55) u119 119),Z2007,Z2007⟩,⟨(R u113 Z2930 113),(R (R Z7373 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z5066,Z522,Z522⟩,⟨(R u32 Z1418 32),Z5685,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2202,Z6680,Z2202,Z2202⟩,⟨Z3104,(R (R Z7553 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨Z741,Z5203,Z741,Z741⟩,⟨(R u32 Z1575 32),Z5795,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7748,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1039 u68 68),Z5360,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u35 Z1821 35),Z6100,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7147,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3829⟩⟩,⟨⟨⟨Z288,Z4882,Z288,Z288⟩,⟨(R Z1333 u10 10),Z5558,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),Z6494,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2982,(R (R Z7393 u55 55) u119 119),Z2982,Z2982⟩⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u99 99),Z6893,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3152,Z7594,Z3152,Z3152⟩⟩,⟨⟨Z775,Z5262,Z775,Z775⟩,⟨Z1624,Z5839,Z1624,Z1624⟩,⟨(R u112 Z2389 112),Z7034,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R (R Z7799 u55 55) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z1114,Z5381,Z1114,Z1114⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6152,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2664,Z7164,Z2664,Z2664⟩,Z3879⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4926,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1362,Z5584,Z1362,Z1362⟩,⟨Z2115,Z6550,Z2115,Z2115⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7445,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z638,Z5147,Z638,Z638⟩,⟨Z1504,Z5740,Z1504,Z1504⟩,⟨(R u112 Z2280 112),Z6929,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z7691,Z3181,Z3181⟩⟩,⟨⟨Z920,Z5292,Z920,Z920⟩,⟨(R u96 Z1648 96),Z5865,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z7075,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R (R Z7829 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1149 21),Z5410,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1941,Z6264,Z1941,Z1941⟩,⟨Z2749,Z7305,Z2749,Z2749⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z4802,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1236 96),Z5478,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,Z6330,Z1969,Z1969⟩,⟨(R Z2864 u55 55),Z7351,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u74 Z497 74),Z5035,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1402,Z5660,Z1402,Z1402⟩,⟨(R u74 Z2172 74),Z6636,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3061,Z7499,Z3061,Z3061⟩⟩,⟨⟨(R u74 Z704 74),Z5184,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1547 96),Z5773,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,(R (R Z6988 u55 55) u119 119),Z2334,Z2334⟩,⟨Z3253,(R (R Z7723 u55 55) u119 119),Z3253,Z3253⟩⟩,⟨⟨(R u4 Z992 4),Z5325,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1749,Z6058,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z7125,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4861,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1293,Z5534,Z1293,Z1293⟩,⟨(R Z2027 u119 119),Z6410,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2937 113),Z7377,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5071,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1425 32),Z5691,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,Z6688,Z2208,Z2208⟩,⟨Z3115,(R (R Z7563 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z747,Z5213,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5815,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7017,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,Z7752,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1045 21),Z5365,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u4 Z1834 4),Z6114,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2626 u99 99) u119 119),Z7151,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4892,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1339 74),Z5564,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2067 112),Z6512,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z7412,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z607 74),Z5122,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u21 Z1471 21),Z5720,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2249 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,Z7613,Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5267,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1630 32),Z5849,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),Z7057,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,Z7807,Z3456,Z3456⟩⟩,⟨⟨Z1137,Z5393,Z1137,Z1137⟩,⟨Z1900,Z6160,Z1900,Z1900⟩,⟨Z2674,(R (R Z7168 u55 55) u119 119),Z2674,Z2674⟩,Z3883⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4948,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1373,Z5603,Z1373,Z1373⟩,⟨(R (R Z2134 u73 73) u97 97),Z6558,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3033,(R (R Z7449 u55 55) u119 119),Z3033,Z3033⟩⟩,⟨⟨Z647,Z5154,Z647,Z647⟩,⟨(R Z1513 u85 85),Z5744,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2287 112),Z6936,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z7695,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5297,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5871,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7079,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,(R (R Z7844 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R Z1195 u85 85),Z5416,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1946,(R (R Z6277 u55 55) u119 119),Z1946,Z1946⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7316 u55 55) u119 119),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32073 ok32073)
