import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35050 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 9372026952319524274228) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898083468) (lf 1157559258746617938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 9002956948562189631514) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828892453707908) (lf 8043537100045640073232) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325524299813) (lf 9372026965513663807564) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206611) (lf 1125974681821003784) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 1098969576328708134) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282224793) (lf 9371783744745506291740) (lf 12282224793) (lf 12282224793)) (node (lf 16980091053) (lf 88520081850380) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 882782497476739084) (lf 138003407790235) (lf 138003407790235)) (node (lf 2089087) (lf 1107996566926999622) (lf 2089087) (lf 2089087))) (node (node (lf 14966579355) (lf 9150422822457658785832) (lf 14966579355) (lf 14966579355)) (node (lf 179226167279687) (lf 1157554857613033508) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 1062927584633339918) (lf 1712289) (lf 1712289)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 9372026953419035902006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122059751022734) (lf 8707493781512778776584) (lf 122059751022734) (lf 122059751022734)) (node (lf 1648386740367212590) (lf 90164651507748) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 113811198828687) (lf 9371846788543219826704) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 9372081009808703979598) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996333166656897094) (lf 9076707886164538376200) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905641107641) (lf 1098986069003108402) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028833030774792) (lf 8043537107742221467678) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 78070023462926) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 8707809035685718540300) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 9003074068540780544074) (lf 2105597) (lf 2105597))) (node (node (lf 160531650773029) (lf 9150548923247225389096) (lf 160531650773029) (lf 160531650773029)) (node (lf 114362699776136) (lf 1157560355305472038) (lf 114362699776136) (lf 114362699776136)) (node (lf 1099008066820014244) (lf 9076897040647423164430) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277107))) (node (node (node (lf 84122371432581) (lf 3277175) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154436111) (lf 9298122885732774887482) (lf 3154436111) (lf 3154436111)) (node (lf 14027432137) (lf 6125012661583527231496) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1098968476817080356) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 7379409281792660979736) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 141296773898254) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 6051225687487578062860) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445885018) (lf 1108000964973576242) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 3959676955) (lf 7527172388865490616350) (lf 3959676955) (lf 3959676955)) (node (lf 1548473) (lf 738678859909857306) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 7231862345302922264590) (lf 8523604047) (lf 8523604047)) (lf 3326217)) (node (node (lf 161631833489447) (lf 9371864818334892130348) (lf 161631833489447) (lf 161631833489447)) (node (lf 128657491853515) (lf 137449758998578) (lf 128657491853515) (lf 128657491853515)) (node (lf 876619) (lf 7748380193164053757978) (lf 876619) (lf 876619)) (lf 3195205))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9371873840927309676616) (lf 11879702701) (lf 11879702701)) (node (lf 133055269994707) (lf 9224110701968642834440) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298276040563618513108) (lf 909818389160411174) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537345157) (lf 9371909843336049639448) (lf 10537345157) (lf 10537345157)) (node (lf 4094124061) (lf 74775448305672) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 9224110704167666089996) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372076526007534436538) (lf 9002920942854914785348) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10478020867438799962124) (lf 9372026940224896368670) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 178126521466949) (lf 1157540563290570778) (lf 178126521466949) (lf 178126521466949)) (node (lf 778321) (lf 882783596854001678) (lf 778321) (lf 778321)) (lf 3375385)) (node (node (lf 26940786663461) (lf 9150512897748741242926) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 141303082745926) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 8707745992987516633114) (lf 62129722466349) (lf 62129722466349)) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 15772115117) (lf 8043618185729653817398) (lf 15772115117) (lf 15772115117)) (node (lf 5302214727) (lf 1157560360003092588) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007367613317292) (lf 9076861018447473901594) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789811215) (lf 7527055287578597376016) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 8855401038958056620110) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 8707745983091911983112) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 9002920926362240368678) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429905049) (lf 9298077833243826683932) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 1157559254048997388) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 9224254819355742208012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889919) (lf 1108000964973576262) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843104910) (lf 8043681228427855724584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 48933166964805) (lf 882796790993436705) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 7748542316153569624078) (lf 1925349) (lf 1925349)) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 9150485882748046737466) (lf 12684992677) (lf 12684992677)) (node (lf 5436465225) (lf 6051171642093026263048) (lf 5436465225) (lf 5436465225)) (node (lf 925805) (lf 1107975676205875236) (lf 925805) (lf 925805))) (node (node (lf 927837191354318991) (lf 9371864802941729341456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 9150666042126304673878) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 9224317867551502254088) (lf 16577667287) (lf 16577667287)) (node (lf 1153058410180837560) (lf 115454224416818) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1777817) (lf 7600842271570151194654) (lf 1777817) (lf 1777817)) (node (lf 17114325151) (lf 909815644944941070) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 6051225688587089690638) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 9224471026222716846154) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552453) (lf 9372026945722454507560) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 107760797122610) (lf 1663051) (lf 1663051)) (node (lf 8121098281) (lf 7231862351899992031258) (lf 8121098281) (lf 8121098281)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 9298140900131284402234) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 7453178234893030866952) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 8707773020082839044132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 7379517368183718068248) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 725157614459142152) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 693631313126834188) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140467) (lf 1126029657402867762) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102815008792731) (lf 9371864810638310735902) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 88521021210650) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 8707601871202370748430) (lf 14967070927) (lf 14967070927)) (lf 3293453)) (node (node (lf 127005338443943) (lf 9372062976718496792620) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 945863684692525124) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941739) (lf 9224119719063502241818) (lf 1941739) (lf 1941739)) (lf 3342661))) (node (node (node (lf 1207006484530167821) (lf 3539327) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686313) (lf 9371909869724328706120) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 7453232278088559411208) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 1107976775717503014) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295441541) (lf 6862900449926877265948) (lf 14295441541) (lf 14295441541)) (node (lf 8389107765) (lf 945844441561317384) (lf 8389107765) (lf 8389107765)) (node (lf 104575551798932480008470554) (lf 7453232280287582666764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084797) (lf 9002956971651933814852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14832345243) (lf 7600842277067709333544) (lf 14832345243) (lf 14832345243)) (node (lf 125908377215173) (lf 1098966830100152346) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 1062927584633176078) (lf 1827033) (lf 1827033)) (lf 3522841)) (node (node (lf 2751782921) (lf 9371909855430677545006) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 137449758998598) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429734148749316948012) (lf 909811792090808346) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277139)))) (node (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 15704899756) (lf 9371846809433940754486) (lf 15704899756) (lf 15704899756)) (node (lf 5302181903) (lf 1157562559697469558) (lf 5302181903) (lf 5302181903)) (node (lf 8523751503) (lf 9224480007033692536858) (lf 8523751503) (lf 8523751503))) (node (node (lf 1216014782356914191) (lf 7527109330774125920272) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1499191) (lf 8855419053356566134862) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 945830694041993224) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150697582724241866934) (lf 9002956955159259398182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100066162573446) (lf 9371909845535072895004) (lf 100066162573446) (lf 100066162573446)) (node (lf 8523341879) (lf 1157509776159227918) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1098955282677547020) (lf 6241869901) (lf 6241869901)) (node (lf 1153061709118423230) (lf 1126029657402867782) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270361) (lf 9371864816135868874792) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 141298384814118) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 9224281842053018107918) (lf 1990891) (lf 1990891)) (lf 3227943))) (node (node (node (lf 1188989886728896521) (lf 3482023) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 15906349229) (lf 9371864826031473524794) (lf 15906349229) (lf 15906349229)) (node (lf 5436448785) (lf 639585918575034376) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597390000) (lf 7748515306650433257508) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 44531361898509) (lf 9371873810140984098832) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 9372026973210245202010) (lf 3825639449) (lf 3825639449)) (node (lf 16577716439) (lf 9224479997138087886856) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 137447141326898) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14564139161) (lf 8043591150937750011934) (lf 14564139161) (lf 14564139161)) (node (lf 499769) (lf 1157540562485264398) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 693632412638461966) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 9224471030620763357266) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202318980) (lf 9371765739143089799212) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12175328519692063703115) (lf 141300800766002) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 197920146980904) (lf 8707601877799440515098) (lf 197920146980904) (lf 197920146980904)) (lf 3375425))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780697969049742) (lf 9372080998813587701818) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 9076491713382424199176) (lf 5839167571) (lf 5839167571)) (node (lf 1675407238955171892) (lf 8707809048879858073636) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674566190327676371080) (lf 8043618169236979400728) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 74770146402312) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 9002704739286475030540) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 909834881834991684) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102265185861787) (lf 9371873817837565493278) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105521) (lf 1157532866709061658) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 747675606824828942) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 127005875364007) (lf 8043618181331607306286) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1098986069875916868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 945840589646479386) (lf 1941613) (lf 1941613)) (lf 3260743))) (node (node (node (lf 112710479126669) (lf 7600761199080276983824) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 9372062992111659581512) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045637) (lf 9224119709167897591816) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511223) (lf 7748515307749944885286) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670941) (lf 9371657643955939688476) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 1157560353292206088) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 882782497342373900) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 9076861041537218084932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 7379517376979811090472) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 1125988427864424474) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810649) (lf 882783596988366862) (lf 1810649) (lf 1810649)) (lf 3473693)) (node (node (lf 92919941079177) (lf 9372080992216517935150) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 1107996566926999585) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1107970178647900186) (lf 139104396091597) (lf 139104396091597)) (lf 3359063)))) (node (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 8855364996966898057270) (lf 59926672416781) (lf 59926672416781)) (node (lf 122059751022794) (lf 7231754255613330292744) (lf 122059751022794) (lf 122059751022794)) (node (lf 8523702319) (lf 7453232293481722200100) (lf 8523702319) (lf 8523702319))) (node (node (lf 113809185431687) (lf 7527172381168909221904) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639143) (lf 9150666037728258162766) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406084) (lf 1125974681821167624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147509) (lf 107756837699634) (lf 8121147509) (lf 8121147509))) (node (node (lf 117659959279750) (lf 9371927859933582409756) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819325103) (lf 1157516373229092878) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 8707773006888699510796) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 8707809069770579001418) (lf 1056893) (lf 1056893))) (node (node (lf 1319065) (lf 9298086847040151207976) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 1157540564095877158) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 9224317870850037137422) (lf 15906676901) (lf 15906676901)) (lf 3457325))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460010125) (lf 9298086856935755857978) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 9002650693891923230728) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 9224254832549881741348) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 9372080975723843518480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 9372063014101892137072) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 7231763265011608305676) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630683) (lf 1107996566926999602) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 50029859676187) (lf 8043618172535514284062) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1098956383061966862) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 9002704740385986658318) (lf 6376087583) (lf 6376087583)) (lf 3383707)) (node (node (lf 1026919682631049348) (lf 9371846803936382615596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410416455883) (lf 141303082745906) (lf 120410416455883) (lf 120410416455883)) (node (lf 893035) (lf 747682203894595610) (lf 893035) (lf 893035)) (lf 3506497))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9371864833728054919240) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 7231862342004387381256) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 9003074047650059616292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 417819) (lf 9371846792941266337816) (lf 417819) (lf 417819)) (node (lf 12819325083) (lf 882794046778015752) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 738667309400621068) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134010) (lf 1107993268392083524) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 119859250970779) (lf 9150566932148176764958) (lf 119859250970779) (lf 119859250970779)) (node (lf 46734412161093) (lf 1157536165243994138) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 7748380186566983991310) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 1035923583082487942) (lf 9371846805035894243374) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 111061479538758) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 1125984577425653786) (lf 68726792478765) (lf 68726792478765)) (lf 3195211))) (node (node (node (lf 774704907479523460) (lf 7895918111459421437968) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 9298086866831360507980) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 945830694041829384) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537923153974) (lf 9224254833649393369126) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 116560313417880) (lf 7379481341585722294300) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058221) (lf 1157515273583230988) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1062926485121548300) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345131196) (lf 9224480030123436720196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614550798350) (lf 7379535391378320605224) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 141298250432548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 9002893891570336563214) (lf 1777873) (lf 1777873)) (lf 3408159)) (node (node (lf 101716168319113) (lf 9371846808334429126708) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 1062964968028782625) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 9002920919765170602010) (lf 139104127590573) (lf 139104127590573)) (lf 3318163))))) (node (node (node (node (node (lf 1097860) (lf 3514795) (lf 1097860) (lf 1097860)) (node (lf 828759099802173576) (lf 9372062981116543303732) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695823) (lf 1157560358258262098) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 9076743924857162055706) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980976582788) (lf 8855193839290336739344) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11363716799950966136868) (lf 9372062994310682837068) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 882780298453483528) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 1125991174495584294) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14429708441) (lf 7527172387765978988572) (lf 14429708441) (lf 14429708441)) (node (lf 16980091037) (lf 945844441829752844) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 7453367388276404027404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523833463) (lf 1126010965704917062) (lf 8523833463) (lf 8523833463))) (node (node (lf 122608365592731) (lf 7527172394363048755240) (lf 122608365592731) (lf 122608365592731)) (node (lf 179226167328839) (lf 1157560355171254308) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 1098956382189174798) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 9372062982216054931510) (lf 11879686309) (lf 11879686309)) (node (lf 122059683872910) (lf 9002641686692668473352) (lf 122059683872910) (lf 122059683872910)) (node (lf 1648379043382935598) (lf 909817289648783396) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 783713206245908614) (lf 7600977371862391160848) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16577454263) (lf 9372026969911710318676) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822162) (lf 9224281838754483224584) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153058410315284696) (lf 1107993268392067122) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573028833030774792) (lf 6862963501421172195358) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 88520216068110) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 9002956940865608237068) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 9076861044835752968266) (lf 2105593) (lf 2105593))) (node (node (lf 160532187643941) (lf 9371909852132142661672) (lf 160532187643941) (lf 160532187643941)) (node (lf 118760746287240) (lf 1157562554328760358) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577781927) (lf 9224470993237368012814) (lf 16577781927) (lf 16577781927)) (lf 3309875))) (node (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243471) (lf 9371909862027747311674) (lf 4228243471) (lf 4228243471)) (node (lf 16174948557) (lf 693629112761401352) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 1107975676206039076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015053) (lf 8043492068447412797464) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 141303619682337) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 6125012663782550487052) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445884986) (lf 1126015363751493682) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 6107160603) (lf 7600959365160463040542) (lf 6107160603) (lf 6107160603)) (node (lf 1548465) (lf 747686059164614682) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 738668408912248846) (lf 6375989279) (lf 6375989279)) (lf 3178765)) (node (node (lf 161631833538599) (lf 7896134299634698403884) (lf 161631833538599) (lf 161631833538599)) (node (lf 128657491869899) (lf 141304022384690) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255266891) (lf 8707610884998695272474) (lf 8255266891) (lf 8255266891)) (lf 3227973))) (node (node (node (lf 1206988891270283277) (lf 3539325) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702697) (lf 9371900862525073948744) (lf 11879702697) (lf 11879702697)) (node (lf 133055538430163) (lf 747672308289945608) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513076) (lf 945847186716246054) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990681) (lf 9372026936926361485336) (lf 12147990681) (lf 12147990681)) (node (lf 8389107771) (lf 141296371548168) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 747674507313201164) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 9076707919149887209540) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 9372062969021915398174) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111747322053) (lf 1062934181702803482) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 78070023602190) (lf 761945) (lf 761945)) (lf 3408153)) (node (node (lf 31338833174565) (lf 9371873826633658515502) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 141303619682374) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 9002893898167406329882) (lf 68726792233005) (lf 68726792233005)) (lf 3162451)))) (node (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 15772115119) (lf 9297996782744185028662) (lf 15772115119) (lf 15772115119)) (node (lf 43435743043599) (lf 1157562559026380908) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751531) (lf 9224434971037418749978) (lf 8523751531) (lf 8523751531))) (node (node (lf 43433863553039) (lf 8855220860888101011472) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9150548944137946316878) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771141) (lf 9002893888271801679880) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372063017957968363734) (lf 9076707902657212792870) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429708423) (lf 9371864809538799108124) (lf 14429708423) (lf 14429708423)) (node (lf 8523341883) (lf 1107962482805096460) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 909804095509413900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619870) (lf 1126015363751493702) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1318945) (lf 8855337967672552390696) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 882796797234806822) (lf 4899528773) (lf 4899528773)) (node (lf 1990885) (lf 8707773007988211138574) (lf 1990885) (lf 1990885)) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 9298059835337991585850) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 6124958618387998687240) (lf 7583965263) (lf 7583965263)) (node (lf 140753663525072) (lf 1125990074983792676) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 927837191354310790) (lf 8043708236831480463376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 9372026971011221946454) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 9224434961141814099976) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 129749620408370) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 8043564129339985739806) (lf 12416393353) (lf 12416393353)) (node (lf 9371806279240076607646) (lf 1157536164438687758) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 6125012664882062114830) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 9224480033421971603530) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 9298275998224501112872) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081294923) (lf 10805100594) (lf 50033081294923) (lf 50033081294923)) (node (lf 7583899689) (lf 738675005982015514) (lf 7583899689) (lf 7583899689)) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 9371927876426256826426) (lf 11745419407) (lf 11745419407)) (node (lf 8855378520966094717072) (lf 7748326140072920563720) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768852) (lf 9002920925262728740900) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114908697043081) (lf 7527091320773662916632) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 1157503178686709768) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 7453178237092054122508) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 1108019656671526962) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120407194837147) (lf 8043708244528061857822) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 84671052791834) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 9002749776382260445198) (lf 17114587355) (lf 17114587355)) (lf 3326221)) (node (node (lf 127005875314855) (lf 9372080991117006307372) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688581) (lf 1157540566109143108) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 882790193923768346) (lf 16846250187) (lf 16846250187)) (lf 3162439))) (node (node (node (lf 86321394720901) (lf 7379382255796850196496) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 9298239987019668127816) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 7748380183268449107976) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 1125991174495420454) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670937) (lf 7379409283991684235292) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 1157554855733985288) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 7748380185467472363532) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 9076743947946906239044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12684861581) (lf 7895990182247599030312) (lf 12684861581) (lf 12684861581)) (node (lf 125908377247941) (lf 1157559254988521498) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827025) (lf 1098956382189010958) (lf 1827025) (lf 1827025)) (lf 3375389)) (node (node (lf 2751766537) (lf 9150666020136072118318) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323589) (lf 141304022384710) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 945840589646643226) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3391829)))) (node (node (node (node (lf 1351813) (lf 3178857) (lf 1351813) (lf 1351813)) (node (lf 15704998060) (lf 9298077847537477845046) (lf 15704998060) (lf 15704998060)) (node (lf 6375989263) (lf 5239505895649074839560) (lf 6375989263) (lf 6375989263)) (node (lf 8523751471) (lf 747687701452734500) (lf 8523751471) (lf 8523751471))) (node (node (lf 1216014783430656015) (lf 8043618164838932889616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339772796967) (lf 9150566958536455831630) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 1062924286098456584) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957162926262) (lf 9224317884044176670758) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117658348617862) (lf 8855419025868775440412) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228243487) (lf 738678859104550926) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1107962482066505740) (lf 6241869853) (lf 6241869853)) (node (lf 1153061708849987774) (lf 1108019656671526982) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270353) (lf 7896134297435675148328) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 909818394999078950) (lf 4899528713) (lf 4899528713)) (node (lf 133056612319460) (lf 8707809036785230168078) (lf 133056612319460) (lf 133056612319460)) (lf 3309863))) (node (node (node (lf 1188989886728962057) (lf 3178869) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906218125) (lf 8043708259921224646714) (lf 15906218125) (lf 15906218125)) (node (lf 7583965257) (lf 7453124191697502322696) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 8707745998485074772004) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 9298140877041540218896) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 9372063002007264231514) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 5682236762817187397644) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732002907) (lf 945866977925742642) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1269787) (lf 7379517371482252951582) (lf 1269787) (lf 1269787)) (node (lf 499745) (lf 1062927584633036814) (lf 499745) (lf 499745)) (node (lf 16980353181) (lf 7453178238191565750286) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 9224480037820018114642) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631073957) (lf 7527109346167288709164) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486246156383649867) (lf 115459526115378) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 197919609782312) (lf 9002749782979330211866) (lf 197919609782312) (lf 197919609782312)) (lf 3408193))) (node (node (node (lf 7379454317793297612932) (lf 3244411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719405) (lf 7600977402648716738632) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 9224065665972369047560) (lf 6107603027) (lf 6107603027)) (node (lf 139104933028053) (lf 9002956954059747770404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850316) (lf 7527172385566955733016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 88519813251080) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 9076491715581447454732) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 945863679390826564) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119857371906203) (lf 8043735266125826129950) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105505) (lf 88521021374490) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 7231871352502177021966) (lf 14967038111) (lf 14967038111)) (lf 3293455)) (node (node (lf 127005338427527) (lf 7600959373956556062766) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625468997) (lf 1157559257807093828) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 1062934181702942746) (lf 68727060930667) (lf 68727060930667)) (lf 3293511))) (node (node (node (lf 112711552868493) (lf 7379409277394614468624) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 9372081006510169096264) (lf 3959857203) (lf 3959857203)) (node (lf 12544200349672429731908) (lf 882780298319118344) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440148023) (lf 8707745999584586399782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670917) (lf 7379454319987958022172) (lf 14295670917) (lf 14295670917)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 76970511974412) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245805) (lf 9224434994127162933316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 34636696870927) (lf 8855256902879259574312) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649892996) (lf 1157562553523453978) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1810641) (lf 7453367389375915655182) (lf 1810641) (lf 1810641)) (lf 3490077)) (node (node (lf 97318121824393) (lf 9371765743541136310324) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793800333) (lf 1107996567665557578) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1125984577425817626) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)))) (node (node (node (node (lf 1122439) (lf 3178861) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 9150512902146787754038) (lf 59926403915789) (lf 59926403915789)) (node (lf 999913480378728590) (lf 630578719320277000) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7181295663) (lf 7748380198661611896868) (lf 7181295663) (lf 7181295663))) (node (node (lf 113811198713999) (lf 7600959357463881646096) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 9298239990318203011150) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 7748542312855034740744) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 909834881834975282) (lf 8121131065) (lf 8121131065))) (node (node (lf 1253401) (lf 9372026939125384740892) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 88520215904270) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 9002920912068589207564) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 9002956974950468698186) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 9371873823335123632168) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 1157554857747251238) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 9003074035555431710734) (lf 16443547845) (lf 16443547845)) (lf 3506477))) (node (node (node (lf 92919001325703) (lf 3342709) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 9371873833230728282170) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 9076437670186895654920) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 909817289648947236) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 9372081028500401651824) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 639588117598289932) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 1126010965704917042) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 3959660571) (lf 8855274911780210950174) (lf 3959660571) (lf 3959660571)) (node (lf 1564849) (lf 1157559254183215118) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 9076491716680959082510) (lf 6376054863) (lf 6376054863)) (lf 3178761)) (node (node (lf 1368103) (lf 7600977387255553949740) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 134151224066098) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 7231871359099246788634) (lf 8255283307) (lf 8255283307)) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 8855365006862502707272) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 738665110377365512) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641074869) (lf 9224434976534976888868) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 679963) (lf 8043699234030272217112) (lf 679963) (lf 679963)) (node (lf 16845889723) (lf 1157532865501102088) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978123) (lf 7453223273088327909388) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372081034555501002938) (lf 1126007667170000964) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1286173) (lf 9298140884738121613342) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 945840589646340122) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9371950412022486253726) (lf 8707610878401625505806) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490065)) (node (node (lf 1035927981128999046) (lf 7896134300734210031662) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306155323595) (lf 141300800766022) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 882790194058133530) (lf 59930564993069) (lf 59930564993069)) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 8043492064049366286352) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538661834789) (lf 9371900864724097204300) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771155) (lf 1062924286098292744) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684412239320891446) (lf 909818389160575014) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116560313385092) (lf 7527109337371195686940) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058205) (lf 747686058225090572) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 1098955282677383180) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 945866977925742662) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613844549646) (lf 7600896320263237877800) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762757857351) (lf 90170758578212) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 9224254820455253835790) (lf 2105561) (lf 2105561)) (lf 3440927)) (node (node (lf 6789194545579406164104) (lf 9371864822732938641460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707800064226900869260) (lf 1062964971585765458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 9076707896060143026202) (lf 130307497500845) (lf 130307497500845)) (lf 3375457))))) (node (node (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 7379535399074901999670) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535523139655) (lf 1157562557281550418) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368015970476) (lf 9224317877447106904090) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 7379472327789397770256) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 9372081008709192351820) (lf 12416622757) (lf 12416622757)) (node (lf 134704470319301) (lf 7453367386077380771848) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 7748542329347709157414) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282175623) (lf 9371846795140289593372) (lf 12282175623) (lf 12282175623)) (node (lf 4228341815) (lf 1157540562351046668) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 7748515293456293724172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 1062964968028782662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095695) (lf 7600959370658021179432) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 91270270042150) (lf 1646665) (lf 1646665)) (node (lf 2900074) (lf 1107963581578133518) (lf 2900074) (lf 2900074)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 9372080996614564446262) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 9224002615577585745928) (lf 1712209) (lf 1712209)) (node (lf 1648386739964330030) (lf 945846087204618276) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 927828394321764486) (lf 8043699229632225706000) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16577388711) (lf 9298140915524447191126) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415315) (lf 8707809033486695284744) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 1126007667169984562) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253513) (lf 8043555122140730982430) (lf 1253513) (lf 1253513)) (node (lf 12819226783) (lf 78073983189006) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 9224317869750525509644) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 9224434997425697816650) (lf 2105585) (lf 2105585))) (node (node (lf 160532187676709) (lf 9150566937645734903848) (lf 160532187676709) (lf 160532187676709)) (node (lf 118761216090248) (lf 107756703334433) (lf 118761216090248) (lf 118761216090248)) (node (lf 16510673062) (lf 6125057707475405668378) (lf 16510673062) (lf 16510673062)) (lf 3391797))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702695) (lf 8855419042361449857082) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 7231817306008113594376) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 1125990074983956516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 7379454317788934766616) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 725156514947497992) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 693631311784656908) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705294348346) (lf 1099008059235991602) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50031738740763) (lf 8043681222930297585694) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 1157516374034399258) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 7453223274187839537166) (lf 8523603999) (lf 8523603999)) (lf 3195149)) (node (node (lf 100617059377319) (lf 8043708252224643252268) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 107762944622660) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 9002758790178584969242) (lf 16846266603) (lf 16846266603)) (lf 3260741))) (node (node (node (lf 1207006483456327693) (lf 3359103) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702673) (lf 8855401035659521736776) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446547) (lf 7231871349203642138632) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618382004) (lf 1062940778772709414) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295474329) (lf 9372062965723380514840) (lf 14295474329) (lf 14295474329)) (node (lf 4094074925) (lf 909815644542287880) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 7231871351402665394188) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 9224281871739832057924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958028) (lf 6862972514117985091624) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907840344261) (lf 1062938033081122842) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 909805195020877838) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 22542605918217) (lf 8855401021365870575662) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629963) (lf 135250735710278) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314408012) (lf 9076680874462378754074) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195219)))) (node (node (node (node (lf 1155205) (lf 3260771) (lf 1155205) (lf 1155205)) (node (lf 12483674284) (lf 8855337975369133785142) (lf 12483674284) (lf 12483674284)) (node (lf 5302214671) (lf 1157560360539963508) (lf 5302214671) (lf 5302214671)) (node (lf 7584178255) (lf 9076897047244492931098) (lf 7584178255) (lf 7584178255))) (node (node (lf 43433863667727) (lf 9371729694952907980816) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154597) (lf 9298122896727891165262) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 9076680864566774104072) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957968363702) (lf 9224281855247157641254) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429905055) (lf 8043708243428550230044) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 1157560353560641548) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 945832893065248780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153061709118619838) (lf 1099008059235991622) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270367) (lf 9150485872852442087464) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 882796795087323174) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 9002920913168100835342) (lf 1925351) (lf 1925351)) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3260783) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 8043699252721969889338) (lf 15906218149) (lf 15906218149)) (node (lf 5436465169) (lf 639585917232857096) (lf 5436465169) (lf 5436465169)) (node (lf 140753663525040) (lf 882795691616272420) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1187857) (lf 8855364976076177129488) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9372062999808240975958) (lf 8120639543) (lf 8120639543)) (node (lf 14967038163) (lf 9076897037348888281096) (lf 14967038163) (lf 14967038163)) (node (lf 69827377979499) (lf 134148203790386) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14563877001) (lf 8855220868584682405918) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 945844441963970574) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 693632411296284686) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 9003074072938827055186) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 9372062974519473537064) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829174317131) (lf 17247551538) (lf 58829174317131) (lf 58829174317131)) (node (lf 8120770601) (lf 7453223280784909303834) (lf 8120770601) (lf 8120770601)) (lf 3506491))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 9150666026733141884986) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 8707556831907562078216) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 9076707901557701165092) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114910844559497) (lf 7379535382582227583000) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 725164211529007112) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 7748326142271943819276) (lf 14564384921) (lf 14564384921)) (node (lf 139105067229371) (lf 1126034055449444402) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 120409073885339) (lf 8855364983772758523934) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 141297579343898) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 9076536752677232869390) (lf 14967070879) (lf 14967070879)) (lf 3162383)) (node (node (lf 127004935774343) (lf 7896026214343152943150) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551710789) (lf 1157554859760517188) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056427) (lf 84667093368858) (lf 2056427) (lf 2056427)) (lf 3211591))) (node (node (node (lf 95117487743109) (lf 7379400270195359711248) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653521) (lf 9372026963314640552008) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 8707610875103090622472) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 882796791127900198) (lf 2023543) (lf 2023543))) (node (node (lf 12147990661) (lf 8043492070646436053020) (lf 12147990661) (lf 12147990661)) (node (lf 8389107757) (lf 1098966828892192776) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439131) (lf 9002758782482003574796) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 9224317900536851087428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 8855220874082240544808) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 1107974029354909722) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 1107963581577969678) (lf 2105567) (lf 2105567)) (lf 3391773)) (node (node (lf 97318121824421) (lf 9372026949020989390894) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 1157540566511796298) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 1062934181703106586) (lf 132507057873069) (lf 132507057873069)) (lf 3424597)))) (node (node (node (node (lf 1613957) (lf 3211625) (lf 1613957) (lf 1613957)) (node (lf 15704998062) (lf 9371864823832450269238) (lf 15704998062) (lf 15704998062)) (node (lf 114912858300559) (lf 6124949611188743929864) (lf 114912858300559) (lf 114912858300559)) (node (lf 7583948847) (lf 7231871364596804927524) (lf 7583948847) (lf 7583948847))) (node (node (lf 1216014783430770703) (lf 9297996761853464100880) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633258023) (lf 9298140911126400680014) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482325) (lf 1098953083654291464) (lf 16443482325) (lf 16443482325)) (node (lf 9372058511608756486326) (lf 9224434977634488516646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117659959279768) (lf 9150566931048665137180) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341855) (lf 1157515273717448718) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1125976880844423180) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 1126034055449444422) (lf 2105473) (lf 2105473))) (node (node (lf 1319071) (lf 8855364989270316662824) (lf 1319071) (lf 1319071)) (node (lf 48933166948361) (lf 1157536166049300518) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 9002956941965119864846) (lf 16443613413) (lf 16443613413)) (lf 3326247))) (node (node (node (lf 84122371432583) (lf 3195253) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 8855364999165921312826) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 7748272096877392019464) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 9002893903664964468772) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 9372026932528314974224) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825541145) (lf 9372081016405773746266) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 6124958620587021942796) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002875) (lf 1062960569982206002) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 2080612379) (lf 7527091324072197799966) (lf 2080612379) (lf 2080612379)) (node (lf 96718788214909369626001440) (lf 1157554856136638478) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7748326143371455447054) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9224471044914414518380) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102788) (lf 8043618180232095678508) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1486246157188956235) (lf 141301337702450) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 197920146653224) (lf 9076536759274302636058) (lf 197920146653224) (lf 197920146653224)) (lf 3440961))) (node (node (node (lf 7379454317793767399558) (lf 3277179) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 8855355999663247949896) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028021) (lf 9076743930354720194596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850312) (lf 7600959361861928157208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107355) (lf 74775448141832) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 9224065668171392303116) (lf 14564270233) (lf 14564270233)) (node (lf 138005018534075) (lf 1062957271447289924) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 981886983952629915) (lf 8043744273325080887326) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445588753034933305504) (lf 141297579507738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 747675608167006222) (lf 17114587343) (lf 17114587343)) (lf 3408145)) (node (node (lf 819750800968704134) (lf 8855337970971087274030) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928551661581) (lf 1107993271278157892) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1098962979258777626) (lf 62129722712141) (lf 62129722712141)) (lf 3342663))) (node (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 8043708269816829296716) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262711230546) (lf 74771488718856) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 9002893904764476096550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966516727940) (lf 8043537106642709839900) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107357) (lf 725164211797442572) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 909804095509250060) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245757) (lf 9076897070334237114436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960966121102983182) (lf 9150404808059149271080) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1026937276696404100) (lf 747687708901818404) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105565) (lf 7748515294555805351950) (lf 2105565) (lf 2105565)) (lf 3522845)) (node (node (lf 101716168335497) (lf 7600896326860307644468) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 1157560357721391178) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 7748542322750639390746) (lf 132507057627309) (lf 132507057627309)) (lf 3539287)))) (node (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 9298140897932261146678) (lf 59927477723149) (lf 59927477723149)) (node (lf 114363102478478) (lf 7453115184498247565320) (lf 114363102478478) (lf 114363102478478)) (node (lf 8523472943) (lf 9224119724561060380708) (lf 8523472943) (lf 8523472943))) (node (node (lf 113810124955783) (lf 7822320286348798918672) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577405111) (lf 9372026966613175435342) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 8707773004689676255240) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 945863679390810162) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1261038684137005064) (lf 9372062967922403770396) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 17114325179) (lf 141296774037518) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 9076707888363561631756) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 9076743951245441122378) (lf 1056881) (lf 1056881))) (node (node (lf 1351717) (lf 8043744278822639026216) (lf 1351717) (lf 1351717)) (node (lf 118761216090308) (lf 1098969579348983846) (lf 118761216090308) (lf 118761216090308)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (lf 3162419))) (node (node (node (lf 110511187370119) (lf 3211639) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 8043735281518988918842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 9224011622776840503304) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 945846087204782116) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 7526974227183351070744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 9372081032898448162936) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 7748272099076415275020) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1062964968028782642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6107144219) (lf 9297996769550045495326) (lf 6107144219) (lf 6107144219)) (node (lf 1564833) (lf 1157560353694859278) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 9224065669270903930894) (lf 8523604055) (lf 8523604055)) (lf 3211529)) (node (node (lf 1324087980348211239) (lf 8043699245025388494892) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1053962173398221003) (lf 141303619682354) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742795) (lf 747682205236772890) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 9150512912042392404040) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 7453223270889304653832) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 882796790993535014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 679987) (lf 9298077831044803428376) (lf 679987) (lf 679987)) (node (lf 16845856923) (lf 74771488579592) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195859) (lf 7748371178268217606156) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034554964132026) (lf 7748542345840383574084) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025421) (lf 9371927861033094037534) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 945844442769276954) (lf 178125984563269) (lf 178125984563269)) (node (lf 778333) (lf 9002758783581515202574) (lf 778333) (lf 778333)) (lf 3358995)) (node (node (lf 1035927981531652230) (lf 8043708253324154880046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 115459526115398) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7453367395972985421850) (lf 68727060930637) (lf 68727060930637)) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 8855148803294062952464) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412517) (lf 9298140910026889052236) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 1098953083654127624) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537855774774) (lf 945847186716409894) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 116560313417860) (lf 8043618171436002656284) (lf 116560313417860) (lf 116560313417860)) (node (lf 16980091061) (lf 88520081686540) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 1107962482066341900) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 1062960569982206022) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671579279) (lf 8043618178033072422952) (lf 10671579279) (lf 10671579279)) (node (lf 1468220762757857351) (lf 141298250596388) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 909805195021041678) (lf 1777825) (lf 1777825)) (lf 3490079)) (node (node (lf 828759099802173604) (lf 9371873829932193398836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8707854109071898132620) (lf 1062964969438281810) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9224281848650087874586) (lf 139104127393965) (lf 139104127393965)) (lf 3408225))))) (node (node (node (node (node (lf 1122437) (lf 3162467) (lf 1122437) (lf 1122437)) (node (lf 12550791341) (lf 7527109351664846848054) (lf 12550791341) (lf 12550791341)) (node (lf 52232104534087) (lf 1157559260491448428) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298226494919463764140) (lf 9003074042152501477402) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603766799) (lf 7379481334988652527632) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 8043744299713359953998) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 7748515291257270468616) (lf 14295916741) (lf 14295916741)) (node (lf 140204310323383) (lf 8707773021182350671910) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429659271) (lf 8043699236229295472668) (lf 14429659271) (lf 14429659271)) (node (lf 4228341807) (lf 1157554856002420748) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 9002893890470824935436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889951) (lf 1098993765584617542) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14966579343) (lf 7896107275837910876200) (lf 14966579343) (lf 14966579343)) (node (lf 44535120453701) (lf 141298384650278) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 1125977980356050958) (lf 1892581) (lf 1892581)) (lf 3260709))) (node (node (node (lf 22541666230281) (lf 3162479) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906250925) (lf 8855337977568157040698) (lf 15906250925) (lf 15906250925)) (node (lf 5436465229) (lf 5682236760618164142088) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1062939679261081636) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414786694) (lf 9298077826646756917264) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 9371927891819419615318) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384979) (lf 9002956938666584981512) (lf 14564384979) (lf 14564384979)) (node (lf 1153058410315055288) (lf 111055641034802) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1515673) (lf 7379481342685233922078) (lf 1515673) (lf 1515673)) (node (lf 17114325167) (lf 141296774201358) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 9224434963340837355532) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 9076897073632771997770) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 9298239969427482083368) (lf 99517413531813) (lf 99517413531813)) (node (lf 972891882211803272) (lf 107762944606258) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098313) (lf 738675004639838234) (lf 8121098313) (lf 8121098313)) (lf 3424565))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702671) (lf 9150566947541339553850) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 693629114103578632) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 7748542328248197529636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316511015049) (lf 7379481339386699038744) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 1157502079175065608) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 7231817308207136849932) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040904549089338) (lf 1108015258624950322) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 6107389979) (lf 8043699237328807100446) (lf 6107389979) (lf 6107389979)) (node (lf 2105533) (lf 84665751052314) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 7748371179367729233934) (lf 14967070935) (lf 14967070935)) (lf 3244301)) (node (node (lf 96218610196615) (lf 9372026947921477763116) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921925) (lf 141300398080068) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 9076545766473557393434) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 1207006484530069517) (lf 3383707) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686383) (lf 9150548940839411433544) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 747672309632122888) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 1098969576328544294) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12147957893) (lf 6346391615862070296604) (lf 12147957893) (lf 12147957893)) (node (lf 4094074909) (lf 1157536164036034568) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 747674508655378444) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084829) (lf 8707809066472044118084) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361549) (lf 7379481348182792060968) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342661) (lf 1062934183112704026) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 945833992576712718) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 2751782949) (lf 9150548926545760272430) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 141303753916486) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314407980) (lf 9224254827052323602458) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227987)))) (node (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 9150485880549023481910) (lf 128655344124076) (lf 128655344124076)) (node (lf 6375989319) (lf 1157562559563251828) (lf 6375989319) (lf 6375989319)) (node (lf 7584178223) (lf 9224470999834437779482) (lf 7584178223) (lf 7584178223))) (node (node (lf 1215997190170869775) (lf 7379508356586416799760) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1098981675520925860) (lf 9371909873022863589454) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 909801896486158344) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968232630) (lf 8707809049979369701414) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429905031) (lf 9371873816738053865500) (lf 14429905031) (lf 14429905031)) (node (lf 4228309023) (lf 725164211931660302) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 1062926485121712140) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 1108015258624950342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 9371846801737359360040) (lf 270365) (lf 270365)) (node (lf 5436416071) (lf 91270270205990) (lf 5436416071) (lf 5436416071)) (node (lf 1990887) (lf 9076707889463073259534) (lf 1990887) (lf 1990887)) (lf 3211559))) (node (node (node (lf 1188989885655154697) (lf 3285391) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12684992653) (lf 9298077849736501100602) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 7231763262812585050120) (lf 5436448841) (lf 5436448841)) (node (lf 140753663295664) (lf 7453367401470543560740) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9346855575561) (lf 9150512881256066826256) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 9298239996915272777818) (lf 3825639465) (lf 3825639465)) (node (lf 16577650899) (lf 9224470989938833129480) (lf 16577650899) (lf 16577650899)) (node (lf 69827377979483) (lf 135247849635890) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14564139161) (lf 9371729702649489375262) (lf 14564139161) (lf 14564139161)) (node (lf 516153) (lf 945833995731091470) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 7231817309306648477710) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 9224435001823744327762) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 9372080988917983051816) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 111061479538738) (lf 58829979623499) (lf 58829979623499)) (node (lf 197920146980936) (lf 7748371185964799000602) (lf 197920146980936) (lf 197920146980936)) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3195259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 9372062984415078187066) (lf 105015105872015) (lf 105015105872015)) (node (lf 50033618231379) (lf 9002704737087451774984) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 9224281854147646013476) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6493974569610265067656) (lf 7527109335172172431384) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 747686057956655112) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 8707556834106585333772) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 1126035154961088562) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073901723) (lf 9150512888952648220702) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 882794047985975322) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 9224110705267177717774) (lf 14967038159) (lf 14967038159)) (lf 3211535)) (node (node (lf 100617059360903) (lf 9150404811357684154414) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 1098986069003108385) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 909811792090644506) (lf 1925323) (lf 1925323)) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 7526974222785304559632) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 9298276015816687157320) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 9002758780282980319240) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511255) (lf 7453367402570055188518) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295474309) (lf 8855148809891132719132) (lf 14295474309) (lf 14295474309)) (node (lf 8389107741) (lf 1157559253780561928) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 9224119711366920847372) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 9003074065242245660740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 9150368779262130241576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276964864197) (lf 1157560354500165658) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826977) (lf 1125977980355887118) (lf 1826977) (lf 1826977)) (lf 3440925)) (node (node (lf 101716168335525) (lf 9372062977818008420398) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323533) (lf 1157559258209747018) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1098962979258941466) (lf 130307900154029) (lf 130307900154029)) (lf 3539285)))) (node (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7896134305132256542774) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 630578717978099720) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523702351) (lf 747687702794911780) (lf 8523702351) (lf 8523702351))) (node (node (lf 96216999387271) (lf 9371783738148436525072) (lf 96216999387271) (lf 96216999387271)) (node (lf 11437512784544570728498) (lf 9371927887421373104206) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443416773) (lf 1107960283043250184) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 9224471006431507546150) (lf 2039929) (lf 2039929))) (node (node (lf 117659959230598) (lf 9298140883638609985564) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325111) (lf 747686058359308302) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 7748542315054057996300) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 1126035154961088582) (lf 1056895) (lf 1056895))) (node (node (lf 1319069) (lf 9150512894450206359592) (lf 1319069) (lf 1319069)) (node (lf 4899512329) (lf 945847192018108454) (lf 4899512329) (lf 4899512329)) (node (lf 15906676933) (lf 9076743918260092289038) (lf 15906676933) (lf 15906676933)) (lf 3391789))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577741) (lf 9150512904345811009594) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 8707502788712033533960) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 9076680879959936892964) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 9372062961325334003728) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639513) (lf 9298276037806919712880) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 639588116256112652) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 1098989367538040882) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 8043600158137004769310) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 1098956382188871694) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 8707556835206096961550) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 9224480052113669275756) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682362613892) (lf 7527172396562072010796) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1486246157188972619) (lf 129753177489458) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1925227) (lf 9224110711864247484442) (lf 1925227) (lf 1925227)) (lf 3473729))) (node (node (node (lf 7379454317793767399556) (lf 3309947) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703087) (lf 9150503904843137646664) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 738665109035188232) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641205973) (lf 9224317882944665042980) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252833928) (lf 8043681219631762702360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845873339) (lf 141296371384328) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 738667308058443788) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134042) (lf 1098986069003124804) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 119859250954395) (lf 8855419026968287068190) (lf 119859250954395) (lf 119859250954395)) (node (lf 1613893) (lf 909815645750247450) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 7453232281387094294542) (lf 14966972575) (lf 14966972575)) (lf 3440913)) (node (node (lf 1035927981531660455) (lf 9150485876150976970798) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59929625468941) (lf 1157560357318737988) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792478797) (lf 1107970178647736346) (lf 68726792478797) (lf 68726792478797)) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 7600770206279531741200) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 8855365009061525962828) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544308438262711230532) (lf 909801896485994504) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1684415537923154006) (lf 9076680881059448520742) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116558702772356) (lf 7379472334386467536924) (lf 116558702772356) (lf 116558702772356)) (node (lf 16980091067) (lf 738678858970333196) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 945832893065084940) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345131228) (lf 9224471022924181962820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613844549658) (lf 9371765736944066543656) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1026937276964839556) (lf 90170758414372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810593) (lf 8707745986390446866446) (lf 1810593) (lf 1810593)) (lf 3359007)) (node (node (lf 97318121808009) (lf 8043618184630142189620) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 1157562556744679498) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 8707773014585280905242) (lf 139104127590605) (lf 139104127590605)) (lf 3539291)))) (node (node (node (node (lf 1171591) (lf 3244397) (lf 1171591) (lf 1171591)) (node (lf 11068532865974057410572) (lf 9150666024534118629430) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999913480378728590) (lf 7748263089678137262088) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1648386740367212622) (lf 882795691481907236) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 113811198697607) (lf 8855337954478412857360) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819292327) (lf 9372062995410194464846) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 9002920909869565952008) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 1062957271447273522) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1261056277933719577) (lf 7379454321087469649950) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292335) (lf 882794047180668942) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 9224281840953506480140) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 9224317903835385970762) (lf 2105599) (lf 2105599))) (node (node (lf 29140078370853) (lf 8855401018067335692328) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211803272) (lf 1157559255793827878) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15369543845) (lf 9224434964440348983310) (lf 15369543845) (lf 15369543845)) (lf 3195187))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 6051225685288554807304) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163149394130) (lf 1062939679261245476) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 88520082333708) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 9002650696090946486284) (lf 8120901717) (lf 8120901717)) (node (lf 67627146502203) (lf 1098993765584617522) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 50031738724379) (lf 9371783745845017919518) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 1157562552718147598) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 738668407570071566) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 161631296618535) (lf 9298077842039919706156) (lf 161631296618535) (lf 161631296618535)) (node (lf 128656686547147) (lf 141303753916466) (lf 128656686547147) (lf 128656686547147)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723)) (lf 3178821))) (node (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 9298086864632337252424) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 7748371176069194350600) (lf 119861130461395) (lf 119861130461395)) (node (lf 134705544077493) (lf 91264163135526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 150638596341786) (lf 9371864807339775852568) (lf 150638596341786) (lf 150638596341786)) (node (lf 1126004373065261210) (lf 88519813414920) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195851) (lf 8707601870102859120652) (lf 67626341195851) (lf 67626341195851)) (node (lf 9298289549712696230074) (lf 8707773037675025088580) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069837) (lf 9298239963929923944478) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 945840592800858138) (lf 178126521434181) (lf 178126521434181)) (node (lf 778329) (lf 9224119712466432475150) (lf 778329) (lf 778329)) (lf 3522835)) (node (node (lf 1384489) (lf 8855364992568851546158) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 141301337702470) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7748515301152875118618) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 918828892453732493) (lf 7379454313390888255504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864357) (lf 9371927886321861476428) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330785989) (lf 1107960283043086344) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 1062940778772873254) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671562887) (lf 9297996768450533867548) (lf 10671562887) (lf 10671562887)) (node (lf 12684992669) (lf 882794047046451212) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 1125976880844259340) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872510601273245884) (lf 1098989367538040902) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12819095707) (lf 8855274917277769089064) (lf 12819095707) (lf 12819095707)) (node (lf 179225630408775) (lf 945846092506480676) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 945833992576876558) (lf 2105553) (lf 2105553)) (lf 3522847)) (node (node (lf 792726454291169416) (lf 8043735278220454035508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 1157554860700041298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 8707809043382299934746) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p35050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e0ce87230e3e2a0c3928a810b4e16a452c8991009622a40418193209a06a40d381ab13f61c8c38f8a8305661c8454282e90e4a2a042d489910b4e296481e82830f4a1cbc3b1904f004a013446f84c50245413e2bf857b074e0ddc24b8629180d3e062bf857b1f014136041871f0e4a2a0481e8721150a27042ef8c072097167414680130371020e38f872315061c9454085a714b216a44c8804b115240f43908a850c8a190c4fd8a7b034e06b44e0808301e2242a025c57f06a60d4402580d6a09303745cc50478e421c7c14a8c11208b1b6416e8728a0872e6c1539041852a25da7bac5851eea0eca81fc595200140f6392871f0e462a0c540857f0af640042cb85a7073a296280dc5a9132129fe010800294630d74511d01d034121763b6885d0ec5182651886b714fd181630485890c09020e0ad82170bbe016c0418b068cd72b8c1c58ada8ccb19ac2c5866494430d441a681fd040628460048f5492ef1c7c3928a2112ee284439185a7144528962cd89f3802a0dda4bbc977004a15fc2bd83a4936300340014977a0361c7c3918a230e4a28843908a250afe15ec1a8834d0b5225dc81e8aeb074e08142ef85dd0b3e26c450a81a706c627cc335864515dd40f638f872514421c8c51185a9007e25da81dc0bf0eae1cc481cc765024140de0118002a06b0e04819c35f20633d843e5502f89ca40b62738beca0571d8c08f502985d21bc2813c85d10b501ce2bf835306a201cc06b50258b0a201c39387810349408e3e490218f16069280fcfc3038140763c487c78ff21f1a80dc71f0e4a28843918a230b5225dc2e48351069a406c80e8f9b0409407638f872314461c9451085a912ee169c01f8a10a0371c7c3928a210e46288c2d38a110b5225dc2bf857b0b2e00fc1d350199092217a3b4c7370ed100fe01f8047808e000a801c5910b12400a80bc51f02c940561ae90138b0a1efc808c84d100d403e1a3833f0e520b7a7dec63d1f7940362048beaa01705f40a95009837e401e018878d0e77213439d500588c603bc0a94fbd8e421c7c36b84ff0e511e563ca8fbd0701400e3918721051a198a800c7250e4217242ff4847908e1ed2287c50f02c93f9e101820104d23f9a7ffc56d08413ff619f856d03113fee7f685049ff318d42c94fef887615247fb8fef0b060ee426783768c631c943184ff78a42148c1bb4ff58772106a7f9c7b306693fc631486229fdf10ec20d4fed88be118431e85089fd73fac0458089124d3fae4a1808713a51a4e0d382048d1f1a3c2c786929fb71cdc40248478e62211a287c5650eda21743fe444f8a1e113a0b0cfdb02c11e5e42e8796889f14d42274fe9832e14c403b816e889f12d4227856508e61ff442e87ea9fcf16740dc486590ce21923ccc5c50c0d1dc63b8879895f317143014af795f22bdc1aa4fe582ca0a0c3b788490f4d3f8e31c85929fc317342c94fdf86c60e9a7eec5c50b253f6e3b983350e6a1ee27ecc52f0dfd3f5e14281ef036d3f562058ed290af1fe442b4f978b0a3e5c0df4fd3812a1d443e74fd19e821f627e6c2ef1f993f3e3c88751907e1d42418c5cf07851eae43387aa8ee320c43b84fcd8e32147c19a81650f6621743b64fcb890e118a79fc83f10a52ad6115807894a316742c947f190ce1fc240dc84d1035260614681b892ff15fc2ba801b0006002c00284008d7f0d441a38017002208f235dc57f06a60d4403980d28d671c8438f86b30d6a1aec35f8ab492f31c94391898112f2169c4bf46b98c763cfa359c7210e3e1ae452586b314a11ae635c86ad14913f267dc837e8fa71fe43e94fc78b5a0e027e2c1bf03463f0e7be878c95531c943918aa89f833d9c1bf472d8e5a1e527dfc79507063ef639687d48e9f21443a74fbb83be07a40f38af1170600240da4fab88163eaa7dcc7d30ff21e4a7dbc38507160e4c5eb8af100160dca5aac0d916a93ed600580029f67004c0014fb18bfe30227d7c7250e4616ac2d68a1e955316ac2d68aa89f5b002c7aa4fab8b7a3dc67b885848fb720fc3ed47298e421c7c2e687290dae18f45a6cb4d1f532d8406c8bb4969b03745a64fa78b7216123c5c72d0f153e5639287211f293e9623683608e533e943948bb5169b036c5a64f9b8e4a1c847cd4fa58e523cea7d1c0f300053e8630e861314313e7e00d80029f3b017c58347e9905e1fa27cdc22d0c013e662c28f978f1e21444044f9587c217fa79dc0dd1e753e4e0f381a29f2309040e1472989b213ec3948f7f0b821cac06c8f3d16a93e3e2048be69f1b0e2c1bf4f8b8022000a79fc7230e3e3d6a394cbb10b8213642c2880b0e521f6c79f4f8987a23dda7c3c01301f93e161e88f789f073d043cf4f81807e0e927bfc0d916b13df642687809ef721343a14f798b7a3dde39583b49eeb3d0c3ed47a1905e1e824f7c67513dd3dce3398a9e9ee3203c7b683b69edf3d8c1ae4f6d8ff21f7a395c7df0b0a1cac4074f6b88123da61db83831ecf3d343ec4f65876a0d847b1c7d71ec321343df4f5f822e03a40014f5d8522070a7adc4af0d153d6600f80029eaf00147aac01900053d4e1e683609ea316141c18f4f90123d3642887cc9e971ca47a4c80b0b093d1e5f1840917dd3d1654b861315213d0e41f880a9e8321443c74f3f97622eb42e08f3d88120eda79dc0d916c13ce606e82a51731) (ReplayFast.packedGroup 6 0x12456d851709ba247417783310c92280c073803b000500f6399875880771c8c38f891d0e4a2ae438a857f0af603fc4b1803b073e29c408384bd08662ab429f850f00b213a42bf857507f21c8c38f8171007a054c1dc8a9e89d315fc2ba83f907521c8c38f80ff12c600f454f83b9156604e429c8b5102c611b43ba84e90e6e1fda01ec7230e3e15fc2bd835306a200ec1cf80d714e222dc083801f01122ab41bc8b2680771c7c3918725157200f401d8a8086631c8c38f804909ba247417782e30a2e119c39087150aea15b41a3833f0de2218439a877302c604cc2b080e700060cc42ca86610c6a18dc16f8507149e04fc55945618e461c8438f857f0af619945e98be301fa001c1cf8aef071a29c226ec7230e3e038453d80e314061924001833197c62f4c2bf857b066200f41cf43318e461c7c1c58a7085c71c8c38f818f032224744728a7b01c62b0c3248a0280932b6c23387230e3e15fc1a98351002a165c1fa837506620b8c0c8819311ca22dc02480d685c71c7c198872305c61304472801508ce165c26e83748a6f102454f44dd8afe15ec196c12507490bb6433877685c70cc456d83e1002a0d5c28b871505c60bb426e832d0ac9137656d8357002a0f8419882e308ce0fd42ba8353068e158429b816f09b914de391871f0afe15b429b8ab30dd6258c2a18419153d1bae0a5800301fe03da29bc7230e3e15fc2b685370a722a7c4b1841b013a000a26ec5170e461c7c38a85750ada137455985050a12113435584730dde40643f644dd88ce1c8c38f8715089e14e45568963020603da196c33300050bb628b87230e3e1c542ba856d0ff61ff43ff87390e5e1cc43bb876d0fd6216c3b2847708e61bbc324844d0d56280c2818ab30d6e139427084dd149e058c5ac891d0292038c4b188e502ee0cbc08f42e38e461c7c28b8715068e0cb417782e305da247452789c91fd204cc0a6814900062acc4b18539066615943fd87390eee05da199c71f0e461c9455c857f0ada10ac21b8a9f116e026420d4331802a119c2cb837515b60fd41f08357078a145c39187210e2a15fc2bd856d069a0cfc32184bf08ee1fac3f6872f0e621d8c3fe884510be1bc4375833106660bbc176869d0cda0e9401281230e4e198431b84b30e8619cc4bb8fe7054d1d0e38f891114f62382393c71517c62fbc58485c3180e0ecc3eb87270e8601a2603c405080e159256dc4671f023f9401580830e3e15fc2bd8351069a40042cc839d15b6190c5e983590b52263c0fe901704092b6e2bf857b073a1c8c38f8351069a301c5388bc70b560e4c4d68adb03fa405e0038fe7803a000a7f2c02b0106119c39287230e3e15fc2bd8ab90c863e045e98359073a29b27c0c59713e5301e391871f0afe15ec1ab8359073a29c241ec85110792f36092811693f7001c001402b930227ec003802b00052e061cb866a93972f845ff849f1811264639287210e3e26444e58aba96d740741af4aeb977230241a6833f208527ee0158083207e27ea541c59d036d27ee1a8834d13f63ecc10249fb8afe15ec1d387230e421c7c4e089fb0bba29cc55e49fb8afe15ec1d387230e3e2f34575839713f629c253dc7230e420394071866494e7169c53949cb8bc2272a015c98114f6006c01549918e4a1c7c4c8402b804600042bf835306a2007c06a857b0afe0e7c391871f069a3f9c5418a71135a22dc015866a950715ec2bf839f0e4a1c7c541866b0b4e26a401588b495071c9438f89fb14d929ee4c0828d0036008c53d402d8e4615ec2bf839f0e3e29c447289ad005a19aa53dc57f0af60e9c1a6835103f61c8c38f89c114f62a0653885ab135929ee1a6835103f629664e0871f144b169c4fdc5a9131d270639287230e3e2ae44d485ad14d926462ee85e3138d260624b8a2492931d9c08f490b854a1a3a46fc7a506b922a61b087a5a03a068a025c7a50006006c3d2804b207a1c9438f8a810e422a141a38351047a27042ef88df1152000c5838b81069a2bac0578b35004207ec5cd81e51321237e1a887a50afe0d4c3d3c0d71eaa034a3d2c04b207a1c7c3908a850e4a2a041a883470f4a003411e89c10bbe001c57547a5801a00941a6835100961c7c3d2899103f6000481e8721150a1c94540857f0aea0d4c1a3823d01ae270445485df160e016c057890b166a05bc125820d0292028a3d2c025009640f438f8721150a1c94540857f06a60d441a3800d047a035c4e088a90bbe2e04583819f00b627ec076890a8edf00743aac0050005020e025871f0e462a0c3928a8106a20d342d385a914b226447c08047808e0812025c71f0e462a0c3928a810096406a037cf4f0b09012e025800f0e3e1c8c5418721150a01bc322864313f629ec0d380f1010101be025800f00b20674391871f15061c845428083115201bc48580810a3e0bbc0d389fb05660a0e0c78fe480df012c007903d0e3e1c845428725150201bc4e085df180e16744c04083a07a1c7c3908a850e4a2a0404181a71382177c1468c0681071c9438f8a81086e097c0c9804b00b206743918a830e422a1438a89fb05d20acc04188df05061e943d3872f0e621d543d9876f01760cd44a490171215252604287230e421c7c1a9816701ca3ff4332894902e62daa041c7230e3e2a0c26282b30e422a141748193033a0a0c3d2872f2055)) (q (ReplayFast.packedGroup 6 0x1c9438f8351068e020c141823d138e26440308b068507020c01d872f10b61db4390871f0e4a2aec177851f031e02dc3918ab90e2a15fc1a983510ba210cc3788a010c862a8c07984e900ba069e3d388b48097012c0bdc0091f3d039e2cf8374809700ec397876d0e421c7c3928abb0a3e063c05b8723157215fc1a9835101ae22d40bd8645140213a402d89c7034e270405b871f0e4a15fc1a8835301ae22d43908abb0a3e063c01d872f0eda13a402e804b01ce2a8c2bd8fde82f71c9438f803b0e5e039c551885b0eda1c8455d82ef0a3e1c5437686f10ba21aac38f87250afe0d441a980b701ae22d43908abb05de147c0c785750ada13a40b1805d0266012c2008497090e141c60084e51561039e38f87250afe0d441a980b701ae22d442d87eb0eda1c8455d82ef0a3e063c3918ab90e2a15d432184bf0de21744274847700ba0d5c200804a81671c7c392872115760bbc28f80b1831e059201dc71f0e4a063c3918ab90ec600ec47184c5056e047a01dc0b70e3e1c942bf835306a200ec45a812501ad00ee38f87230e4a2ae401d8aab09721ff43bc87211576147c0c780b70e2a039c19782ad12ee040409289610a7e15940bd80b301622b1a073c8450e3e1c941418a010e462ae401d8aab09721c5407580e70d3a19cc4bb8103820a000a01dc71f0e4a0a0c50087b30e422aec177818f016e1c8c55c87150afe0d4c1a88103021225844bb82ad061e0cd409280d7116a097412c89a90076271a159c10700050a0e38f87230e4a2ae43b1840f11c60a0c38f87230e4a2ae413c815b016e15fc1a98351069a049406b88b500ba012c1598a5904060814287c0231f650ace2bf857b074e00541b180fc85071c7c391872515720acc3908abb0c8a0bbc28f80b706a20d341418125033a2b1c10281eb1351103e159818f098a047a12dc7230e42121431b866084ab21243b241c78f6a0cd205bc0b7136102e64238334816f02dc00f857f06a60d4400d80d4816f006c38f8725116a02dc47180b914da00a400f8acb15c61c9438f857f0ada10842088a9c8173007c2bd857f073e096c7ff80b90e3e1c9445a8723157202dc47184c5032201643908abb0e2a2a740e389ed0116095459380bb081e10243ac8b2b0e660f8c40080830a3615920e3c351067e071c12840b98e3e1c9445a80b711c6064402c89a9004e097400d850f0e621d5c05f80b9010a096a287c0270e3e1c8c3928ab9056e13140c8903889bb064481d44358322212c39a894886672a8c0788a0084b71c7c392857f06a20d4c06a88b50af615b4216843508622a74536808308360f8c1cf40b780b21c8438f872515761c8c55c87150afe0d4c1a889b101fe006c0828107003e01cc4b089770d1e2aac06a891b031a0ab418784b90a7e19cc45a851f05de3f3428780b715e103ae390871f0e4a2aec3918ab90c86191455180eb1401088643387a880e71c8438f872515761c8c55c80e514f62a8c321871f0e461c9455c8105020e25dc3478aab0ce63032038c8030ecd01261c58bd7093e2f2a016c333009215ec38f857f073e01c43918a710e4a1c841a8834d14b2081410180130b32137401685ff0c0201cc01d823b114227e43228b09015e29fc59d402d8e3e00b42bd857f06660e7c531872314e201242b685c70832298411089f90c8a3d1a110c19d0e3e1c9453687210afe15d407881a7120a18144dc818f0a3e0bbc1fc825b00b208843b884e889bb1664391871f14e22964392872115de191426e89f886671c94391871f0afe15ec1a8834d002a0e941998ab914e216ac4d6903704050cce2cb80150afe15ec1d2837307c215b420c80490afe15ec1d28597002a0dd41a8835306e60fd406b854307c21c9439187210e3e0d3428b820504061584536861513b207240e2866b08122f8c322869913f20ccc5f3466b8e4a1c8c390871f17de191434c89f917ea0cce0d383330d191586392871f0b4e22d42b087250e3e2f8c57186450052280407588e28ac30e4c2048ae68a871c9438f8a610b4e2a7228bc57f0af60e9452c44e985de0592219c645205101262bf857b0b2a012400a849705c70e941ba40498e461c7c2bf857b073e01c40248a7080e32e043358393178d01262ca8351069a012410290031f3501262bd857f073e2962016c7230e4215fc2bd8467009200b432182e309d20e7c28b866500e210ca28bc57b0afe0e7c392871f06a20d345778bd317c60e345368fb30b5208144c744e985c627ea26ec1a70b921802171c01b05c510ce39287230e42165433083338b221802171c57f06a201242bd839f005a0d34011820314b101c638f803b144a270201dc351069a1a4a016c04915b6145c23387250e461c7c55c82e3007623942608433000203dc19984dd00b20fa403b807102ce272445b825b005a1c8c38f87150afe15b41a98ffd0836258c54f85430112159405d803d1001137619987230e3e1c542bf857506a60d441a383f902de171c099802d0856034c1e18a9f116e052c0a68963149e150c04483090aca05e417687fa885715fc7ff402d80320084510802c86671c7c3918725157215fc1a98351085610dc1998a9f116e0fa404c80d2886727ec21944bd8eca21243ff44338e3e1c8c472857f0af60d4c1a8839f14e226c406b88b7005219aa198c46701ed00ee17187230e3e) (ReplayFast.packedGroup 6 0x246c052840312e526be8248b8692e716fc7a8491b801a0d4c2bf8351123525b64808918923b2d34480c7230e3e240448e89ae92c71c94391896c923b15fc2b6868912e605f420c891c92031634391871f068e0cfc16f8215047e12bc34782911202258c4dcc5bf0f69258e5c38963168925e60f381a092c70b443918a210ef225e43ca85ab0b5228a24b0c01f12c11fd679d8bbe8eff0cfc1a682a717d62f9c5c8896317591cce06c8b72897316342bf856d06a20d1c19f8b27163a25ac1288421042a0b7c4d181330b1a08543368ac10b1e1c94391871f089a26e4344897308ca2cac0a784090e66212c29f81750efe1ef43fa84a309722a7c4f089bb8c262a62425c7250e3e212c4ed49b98e461c7c4d7c4af0d1d25ae4b58b3e935b2c7406c8b1093531c8c38f802b155a169c53449a7942e19c45454929916a24a430989958e4a26524d1c0dd166126867c78bf4933f2cc406e8b1c8f2b22d439287230f2a1ac44bc8a4d0b5a289a3cac7250e461c843ca49978fa60e0a4cac99f1552299245ac7230e3e00ac52c88b50b5629c2494c7250e4624a24c8c5a90b56275a4b6c9eb12da16b44ea497f89fa40124b9c58f09fa11924b5c33f069a0a9c58c8b3d163a258e381904092c305f408c49498e461c7c0158aad0b52268a494c9e712d616a44f2480d901a161248ec3530afe0d4400f811300060294006891b8082035a478c7250e4623c47d78a0d0b52283a48ccbc301ba3012488c905052a2de40048ad6920b2e0c0048af092032dcc06c8bc291e31c94391897312ea169c4b848e58afe15ec1ce83a511c7002c7cf48e19f32070242dc88b10b6184c4ca8a990b5a296a45bc995132e169c4c248b58e461c7c52c89ac9147038408843a38e461c7c1d1488b8e4a1c8c4f089df0b4e274a444c23f108d21d63588a3490b71c8c38f8a59153d212e547861315110e8e1d1884b0ce219bc4e6484b8e3e1c8c1d189770ce627a2423c01f02fa02aa422c851105120467df81c29003169c4d047f7852a2ed23f5caa50d622a9a3dacf9903851ece40885848f5321443d3c8090b091e5655b89a70b5a29aa3bcc57f0af60e747d683a48eef2e6c604829517711dce390897714121abc50540478d7a1adc023477182fa05623b6c75b152e1d9e3588a948ecb0a545d84763800a3e7a3b0c01106e51d6e390871f146628ec3578a388eb31844445808912591d0e2bf856d08311ce61c5835c8e6f1844525461d8c3a185401547359112228c046887481070f4404147338e4a1c7c4a8894d0c2624a2398c5851e9e0dfa041c0830e4a1c8453b86111376177c53c472f93a629843098a5a80af3fac44d405580ae000402a4123831e0ad409147278a961c4a1d1c9cf13de279a1d0c3a10af20e8a38ac3030df91bc621c8ff48dd7110429185828cd7111c069465d8cba14ac37d46458e420b1432a86a48bdf0bbc377456185da1d822a1c59706e5146e2cb83768a2f13242a7843b0b0512f600f80a2885b12ec08f41658326017428e8164881f18dc2448462874f0adc2628565097a047a023c047074e006600c89fa874f15fc2bd842d074e103a274c6390db111de3ca81c0886700fc1d2442d802a000c00f80468857092c10a42ad94460d7a12dc00d01f5011e20787210e3e1c8c55e802b0b5226bc12d82ad06a20d34023440f8e421c7c3918abd14e600aa199c5991f350ab600982ac85c70f8c03d42ad8006096e215871f0e42096c550428390061d6a12dc7210e3e00ac1a8833f0c2a27c401182508243064409041a7892e00541ba4145892e03da079c015000503b62cd825a81d7200c3b940b7977e0374601409d8c66164a039c17d04a100ee2cd8592805b00b448c8901028a23c2016c02d127e04e4525402d827e04dc4ae402b8056006c4fd802b81e602dc0158073161100ae01580b70e3e1c942ba872115761c8c2bf803b0cca125c016840080771c9438f80b70aea00ec48d80f1013a00ac3908abb0afe15ec01684010b360b8a04ec7230e4203b4077866480e71c7c392857f06a20d4c05b80d7116a03cc2bd8aef015e2cec03988e3005229b47ac8015073d01ce38f87250076246c0708073000500ae05b83530e3e1c9401580f3161215fc1a880d7116a2bbc0578b3b013a1c840758aba81e71c7c392803b12361c8455d87231572190c322833281d700b405b834706a208f4059c0131eb1027604180b70e4a1c8438f89c70c0a26447ce404ba00208f2016c5d1005900ee390871f0e4a2aec177851f031e1c8c55c87150af615d401d872f0eda216c141804b0ba210cc37886ef140219043218aa301d603cc0b188e3098a0adc08f87650e621ffc05989c70bde17ec00181a71f2a126404e83b908b22a74555853b0aca10b421488b514da00e4016409d85061c8438f872515760bbc01d872f10b6147c38a804b0ba21bbc3918ab90866280437886431546063c3b68163034e03cc09980b3138e000c2f7835315620f0c09c8961013a3ff20d3c1330d5602dc392871f0afe15d42b683f90a12121c8178ab081671c8438f87251576147c0c7803b0e5e1db438a87231572216c02585d10866280417786f109d2190c55180f3016e15fc1a9835100b6069a025c03b0e5e1db4059871f0e4a02dc1a38351009608f44e3857f05060d4c02d88b512fe035a141c04b016e))) (q (q (ReplayFast.packedGroup 6 0x25ac00d824104061aea457c1bb067e0d34153857b0ada12cc2bf89611ffd22b60dd857b0ada12cc3bf857f083224641d1c5750ada140c0dd833f069a0a9c48e8703074625dc30e84b910951fde1c5875388da0d7a3a1c7230e3e1f343c7838312f6070a1adc38b06b501261c1837f00920e4c4718af08973127c3fb43698ff21d4a1b2c0071f3d07362bf857b06d20e720e4c7431169012e2bf857b06ca0e72022c56d0afe12e4042897f084226440e481cd008a16342c3857506a20d341a38211042a22b44b4800303520814005800507f2012a456c56d0afe12e4042897f084226440e481cd0e4a1c8c1a98347067e3ff416f88f11252000c4dc89df111622b44574943800e0812456c943010e226c2d388ac928725342d38942929f09045d048b192a2021c45848af929e021c45749e3800e07ea4f0c7230e3e27847b9897693c319bc33a8a1a93bf0d4c2bf835101aa00140694991932215b42bf84b9010a10842d189df17ce10444dc885a93bf15b42bf84b9010a10844ef88b510b624a447884110e062faa4efc9b91321276e3148be0937315fc2bd839d074a269e00e8fb4932312e40428351067e09444c8496392c6204245bc6990cf5216e39288b710b616b42d48a5a90b71c943918a990b5629723a1c85b0e8526464c8858d042a011425c80850afe15b4807842112d224a435d497b89360a44347496f83d207024b4c4fd0785258e3378a1a925f15fc2ba833304561002478c0450b1e1634390871f11cb13ec36b488d870619ec3e88841905e210242ac82f10a921e600180e90225216e33a88f08eb307a423b46bb8e4a1c8c4b489e10b52277a0e9c7230e3e278c33789e0808b15ec2b6897f0b4612cc25c80850b1e1634390871f06a6011436c82dd1ffa008c0e981d10231074e2b6871f0b1e163439080450db20b742ba86d70a0a0d4c25c80851ffa15fc21083bf0e4a084435d81d30c3a1d644468089125d074e2c6856d097202144bf871f0b1e1c8402286d905ba168c2bd84b306a63ff401181d3039604620e9c56d0afe12e404284210e4a1c8c472885a808b15b42bf84b9010a25fc21085a30b1a011410a81c903a61de447287958f2a22d4308897a83a725fc2c68045042a07242bd856d0b4612cc47287428107269c54740458af615b44bf85a3096615fc25c8085084216342c387250e4215d41a3833f05be074c01188e5000601140e881c9040e046447888b50c02053c0068675139620c41fe8b0d1252020c5fa40458046000c2c687250e46084402281cb116a258c30e861313de26e445b4045804601120e9c347067e0b7c2bd856d12fe168c259857f09720214210858d0b0e1c94390887903a2074c10386010bbe24a41e1814f02310d9e2bf857b06ce0e722efc7230e3e2a3c5458a170bbe19c46044879868e0cfc16f857b0ada25fc2d184b30afe12e404284210b1a08444258929077e0f0c35d814f12de022c046887892ff12e4042833f06a20944472897f12c625fc4c8c8e5097209044c849638e46258a4c8c085067e0d44128856d0afe10843928723132227bc45a88b70c2626e245bc7250e4622da4ccc3a3016d25ee3ca87230e422664358897b0b5228da4e1c1df1f2d1de65f58779182126564ca8ba0935b411c5e145df8e4a1c845448a8d0bbe270a4c8c411172125be392871f13b6279430889e892c7258c4c8896f0b4e259a4cacb91093e2e624bfc351069a07f40bd82028e871c8c3a18a1c925310342088bda90030f347bc4779893e30123a1c723132a2aa440044b98b1e1634390871f12fe1b6416e89ad0e3e163c2c6872112fe1b5c25c83530afe0d4412580210422000c3bc84fb0e8627c405380090456035a3bcc4b90b4602dc4bf871f0b1e163439086d905ba12e412587790b4615ec2b684b3144a072c79d8bad176a127c4944a258ada163425c85a30af612cc010800304960844022c351069a07540d48205008a045a4bfc4b90b1e16342bf856d068e0cfc512824b0042085400182df145205f4423897f083128a61a3833f0b1a12e4512824b042a0b7c01080030b4615ec2b684b302fa289e089891b0145289625c85a30b1e16342c387250e461c8459f8b1d167a16fc381802b0c522cd43008333042e2c54812827904fa198c59d4a2380da08f250ec99514ce16a44c34a0f8b0a40443c04a0d941a40b45b04a0d89ca13845ac47738ee6011c39089770ee61ac450e4a0b8e4a1c840158aaf0d622912501c7250e4200ac3578a9a8973163c2c687210e3e411425c4a018b7220324ccc9990b56297a4fcc5bf0dca3e9c3628f3f101527c62c685870e4a1c841a9857f0aea15b41a883470832029c03680d7047a002c1fc85fe93df1c9438f872e93db1c8438f8a8d151e1abc54349eb9f92070a3f5c7210e3e1fac0238a430d5e29023b3c6b30e4218943ad80470ecd279e41f882a93bb138c543491d8e4a1c7c5fa8c030812138448e498983ce26224eccc0501b62dca4eac5bf0e0624024e9cf410f81273e38186c6939b404c1b049c18b86139c1db49b98b5a2a6248ecf4513b91fae390871f0fd628fa480c6c71e96214a25cc4b90b4a240448e896d975a03745ef491d9202007c391871f123a05f4001896d13821a3c0898291123612f411f89b913933ce45c349c78b7e16124e0c01f000605f424d86890222) (ReplayFast.packedGroup 6 0x10245ff8a9f066616a42d3899b14c200fc10240498b7e300c5fa840909c2012430bcf67076d14de2bf856d08321aac1a3833f13da1fac494840905be2cac274c24b108d0e8e2ba856d0d56140c2bd84b3132a2e5420489ec8413008c08c41c9849600840ee40738e421c7c03985890b1608240e4904517d507260e4804500e608242c484e90d09072610480730b1616240dd834d067e0a9c1d18fbd182226b44bb85370392126c30e88511012161430b86191021072603985890b1606ec1a8834d08ca118427e81cd201e072410981ab03f914de4bb87250e4615fc2b6841917ee3e84806896289cb0b7410a4209808a14dc039858b008a1c8c38f82090d1a1a2c148849b0b7e1d6a104c0730b1206ec1a8833f0412085411f82510b7e1392104c209201e1aec27e86b88eb7161440488510c3b1f343c783830c3a070a3a1d03306fd1ae610480730b1616240dd857f0ada20c41e0846308ca100c21083c50096119c1b5849b14420e0c3e5884d0f7e0d845eb870311691ace818835c8413011410485378a6e1ae44b645378d5601cc2c481bb0afe15ec1a8834d17ce22bc38183330b2e07f41ce88b4841301cc02282090d72011c2c587230e3e0114345868d0d72043408785750ada1aac28185bf0afe10641a98351201e054c00185371252267c052806b000e035a29bc0450b161c8c38f868b0973126c7a842098d5601cc2c485750ada0824284900f0972165435942098b7e161440488510f9a06ec19f834d054e15fc2b684190d560d44104838306fe126c1c2896104a225ac120888a841315fc2b68419037624a44b5888909c901ce10480730b9e14dc02285930c720114342c6b9123114de10480450d7214dc4b645df8dca179229bc209008a01cc2e785930c7206ec35c85750ada0d4419f8685042a09442ef83c30a0e05f429b45df8b9e085411f84030bbd1ca640489c68d0b082402280730b9e164c35c900f0b7e1a141e1814f0a6e1ca439bc411133d1ca602286b90b0a202442887430482267a342c209008a403c03985cf0b26100c3424537803e000c052891b0a6d1a162bf856d0842007c0be80030a6e246c051823f0bbf1d0c2df87a88a6f0444342811280e7082402287230e3e15fc2b684190a6e01cc2c885cd0d1a1a2c5fb8beb0522126c087810d201a204411f824101562cfa274c72905ba13a2039c5370afe15b420c8209008a06ec35c85750bbe13a4602850317ee17040398b7309c6403439b407386a20cfc03947378e4a1c8c38f8a9715262a442d486131f2d13a6390871f09d1177e29b8209008a1ae480782dd123114de10480450d7225b410480450d72177c023c5750ada1aac281857f0832011c494840917622cac3b885750ada1aac281871f141a2d6450582d10e6d011e3ad80470a6d177e2b680450d7215fc20c85df08122fb406e8bb08bbf1aac1a3833f05be16fc02286b90b0a20244288743047e0904423899e8a6f1c8438f876c841306ec39287230afe15b41a6833f0a6e17342e485cf115e1064153820917ee2f0c608900d0eca0a547d08962841314dc2e685c9115e173c2bf856d0832177c0dd87250e421d943818bf5181210243148a9b10ea17342db81bb041608247dd88471f2e253c4b54765805618a457545378746177c0dd857f0ada0d3419f82a70a6e25a427e8421003e05f400188a302a514de0dd833f069a0e8c0228593054e18dc7de87230afe15b420c853717ee2f0c6088c0f201a0a5434c8a1a8a6f15fc2b6841903760e8c7de80450b261dfc31b85bf0a6e2fd420485851012203c42887f90f9a1f7c1bf8fb7078a0eca29bc1bb067e0d3415387230e3e1c0c4bb8295177a2ec434c85368bbf06ec392857f0aea15b41a6833f0e520a9c80785df0b92173c20c85090d662fdc5e18c111816403414a862914311ace2bf856d083206ec19f834d054e1dcc3bb86290056282c38189a11405177e80781bb0e520cfc1a682a707460114392872306a2164c31b8215047e094427285bf1786304460782950d3225dc3058a1e89cb16147cb880903ce07a4428878f0386007c4888002897306ec394877f067e0d34153857f0ada106425c8bf717863044607900d052a1a644f0888c897315d4394856d0a1215fc20c81bb0efe403c19f834d054e0d4435987730b0a2024428878f105212e411f8251037e1d9c00f81e703d210240018765120912e68078214874715fc2bd85750ada12cc27285cd0b92173c2818419115e23c445683a309721de45fb900d109512e60dd833f069a0a9c3f5891d09721dca1d1c1bb067e0d34153857f0ada173c20c85c90b9a15ec259820907461de45fb900d0bbd23c627285cd0b9215d42b685cf0a0606ec1a6833f13b22834153900f0ee6282c3148776915f2f9c5f589db0e0600aa456c1bb067e0d34153857b0ada12cc1a888ac80e70564039821489cb15ec2b684b303760d441a6833f0d760a9c27288ad042913960dd857b0ada12cc394877f042a08fc4ec856d0aea1ca428381bb067e0d3415387250e461acc3f5877309722dbc6018bbf05a213945238a450b523e5a35dc57b0ada12cc0dd8351069a0cfc153900f0d7622b64b082508d7706ec80782dd0af615b4259833f069a0a9c45688af1062053c35d861d13311aee0dd857b0ada12cc457833f069a0a9c1a888470232)) (q (ReplayFast.packedGroup 6 0x33a06ac19b01a9034e0cd80d282df065c0b7462f8e4a18ba316c7250c5918ae392862a8d471c8437f46858e461aa2337c71f0e25187639186a68c331c8c35245a78e461a8a0c4c195031115fe38f87108af71c7c38745758e3e1c322b6c71f0e1512e639086fc88b71c8437d44338e421be2211c7210ded107617f8fe886cf006c5e64353866a15947ed87ba86a30374709434d8f620cd21a3c3350f7a1eea19fc17d01490cce0f381c0841716147a1882a839b108c2b5841c83530f341ae40ed8b820eca039c58b08c101261f1823c808b0dfc01fcf4d0f0500ae390871f007e012401585cd0c7a2eb436b84ff16a900ae024803f008a1c8c38f802b0b2217247ad88ae8057012402287230e3e06a401f8073164e15b42bf842117d616fc024857b17ce22bc381833316fa00ac49483bf07860f8426c839d116a16140ef880b100e20fc42688530f021b1c0d082cd0107085c109402b8e461c7c2bf857b153e00ac34c80ed073901ce0248073007e2e440e6863b01050736039803f17220114010824b03b2077c108821717d616fc457833316fa283c0d041ab900e1612076c0ed17c501264b6803f808a1c8c38f803f009206a631d8f5a816f092c01080aa810701142c98351069a092c010821103b206ac4fd8204809300fc03980450e461c7c02486390d1a0a944e440498092020c24d89190b7e02dc2c2880910a21f341c18411134502de58e84111ea1020e01f820b0e461c7c4854049807e01141058047854a072201fc7210e3e011c2e78049007e18f4472403f8092011c01f807317462f0c05b87328093011c2e781a90786012401f820b039a140404184111e762c72041c0470b9e06a41e18049007e082c0e685010ada15ec25987f50b9e0efc0418367206d012602385cf03520f0c2bd856d096600fc0398045067e082c024845b0daa164a19fc33f174506a602385cf0ada15fc210820b04960114108802103b20d441a680030352250a19fc24b042a0d1c19f861905bd082e03989ae839b2cfc20885a6808f00fc03980450e421c7c2bf856d083210cc0238353041612e42e6863d0b261b5c26c84ff0d0a073424d84d90aea3dfc5d845758b823da20e6c5750ada3fb40e6808381061c94391885b00560714425888b0cde26ea25ccc1117ee170439583b7076613641e2861d0972119230ec7250e46162c31b9001181e302c34c862915310d4e0228347067e13a402482df0b9a18f422d8592808f01cc01f84330afe15b420c87210e3e15ec25980470416169c2e6835305ba1b7410a84d90c3a020c342cbf50b823dc230ec57b0afe073c0e2800310b60e7400583a486a700fc0398433008e082c1a98c0317ea2dbc2e084e31ee10d4e01f857f0ada10640398433008e082c2bd84b301060d4c24f8fa886a71c9439183528b4f15ec2b684b30e4a1c8c608877901060d4e545884b151216a40e28992808f15fc2b68419008a0d4c1a8824b0042029c27481d90b4e173402382108b4f15fc2b6841917ee40342b685750a0a15ec2598bf7180a1de44ee8b7288b701141a8834d04960084053821103b206ac0018043040910ce2bf856d08321c8438f857b069a0cfc5d08b951746170420485cd054e020c259863d0dae074e26c8f7081072784391871f010500fe02283530afe15ec2b68351068e0cfc355803f03a6173c21980b705be0854109824b084206241e183bf08b60e744978023000601d411e85fb0b26117408c81c50f29116e022857f0af60d441a383e107c61afc11e80030b3e00742c983a508b6039a015c7230e3e00ac54f85a714c110ce2e780730afe15ec1a8834d17421c0c015862917360ccc0fe88b5073a165c7ca41d3807e01cc2bf856d0832074c30e804904161a142b6861d0afe106401f807303a60124219461d80e600fc2bf856d0832074c3558347067e0b7c274820b0c3a1a1624d89728c3b01cc01f857f0ada10640e986ab068e0cfc16f84e90867082c21945378d8e215c3ef44338b7e1c9439084330e062fd439583b70766136450183c508ca18a42c8858b1f6110ce391871f0afe15ec0158a9f0b52169c4cd843314c10e8e2e482330425082e49484091655074e391871f0afe15ec5d08b950e0610240158a9f0d32169c5cf8a6101da0e7205bc5cf008a15fc2b68351069a25a4210824b0042072430c821103b2000c08681a9009501b681883808097081402180a2809301141a9857f06a2092c01080a7041a0764023c00300da010c06b403f8d5601cc2bf857b0aea15b4259803f0b92173c20c8503074614dc4e580470c52082c0158703123900fe2bf856d007e0124025802303a608541258421077e000c1b380b70e06127c45a8b31038a10444f041d38092012c011803f0af615b425986ab0afe0d1c19f82df0c32108400183c3077e277c1b3814f023202dc38f8703093e22d459881c5082222c40e9404b809200fc2bd856d096615fc30e8215049610841df86850e3e15fc2bd802b151e10444d48629073a012c7ca8b348c3b15ec2b684b30d5615fc1a3833f05be1864210861d0d0b1c0c05b461d8e3e1cdc5474619849600840be8a27000501262bd856d096601cc1a8834d17422654381876512920ccc0fe403f8af615b425986ab00e61c8c38f857f0aea0d441a684190a060e8c29b80490e06127c0158bed0c52) (q (ReplayFast.packedGroup 6 0x9941084b0989961872583c4af0c761182505c2c90d091e5e3cb821e91ef0f845054885860217f425c406191ee0174030888491ef23dc02f886c903307a42da881903812c160b58b03801a03d242ec85d023d135e26b86848ec30fd43b04af184220c641094aef8a4614a423149a1810201ec13580d4805700ac4d046eb80561baa28bc02b0a2d2bae0158fee8b0700ac2c1435580560d52315c62f0c56099c573c22704212b8e015821103b2077411382bb06a92b6e00e8fb295af1e2c0d14acb878a2b1e20183be958729ac3264ac1922e256a47fc13911fd2af62e7859295771f1c41c4ab984f2194255bc651204220ea3d2c7a506bd2a2e507877c924b2a2c3d349238c723f82473c907128e04dc516413f91ce249409f89228a0b11642824ab58b9a0b741094ab389c23dda558c1e9037d292600b81b4841716e41058ff089cb17342724917949204dc48b4aaf801a01f2074c0e9022d2ab62de8f749557283c0d14a2984161b5233bca290ced2aa63e3835e954f059c0404aa5879a0d743e385bd0b09215e42b85ea954716ac0d04a9f82ce03f254ec7130bd127a62dc89e895373e647c84a9983ca11da549c3690f112a4627e83c0927f1abc49f4a8f87c60efa546c48908c12a2e38788329513102c3ab4a87803e1cfa540c22b001e06d253dc63d1fc129e6004800294ef021420f4a73803a00240f8805294e31dac536c2ed02ed19de381867694d71c2c0d54a6983ce06fa533c0170005299611983f894c7079c0d08fc3037d2066396881894c316542c94a5f85ba0e8a52ec38b0e61296e34c867694b316fc2c24a51a0460d72527c7d306fd293612081be94971724119821092f306ac7be897894871704520c3cf1ee928fe2cc85928df7409c37d4a3b88ce28e6809835e946f28a433e4a358cf228a6420880c944f17047ba4a25893619ea510c60b0b09287e80f81a0943b1e9c38785b4943710242e087579f820eca05ec0bd056e13143ab8255024128661e28f74942f171c1f483be8d670e2c3594a0da0620dfa359c6b306fd282e2e383be940705bc17d80fa93e3148428449ef802e0dca4f6c325031127a631488570bd1222631e88888b631a642d849e584ca035a4f0c49f0705277e06c8e9c93bb127c40549c3938606c24edc40907651f8639987e093b334b406d8d6693970a540e049c98936271e23384609377126c4dcc4ff109926be2018382935b036469749a99cba268e06c8dba911b0f3444649a185f209841aa48e58dc21b6429288e4933f2c14581835493372d845ae835493331a642da499588da19424c9c6990c9926467a485850fb61f4c3a5497f82221334259497b9ac20e34616497781ba358a4b6c12501f525ae1c9837e92c70a440e0495181b2359a4a7c40b076525363e3835c9293127c1c049438582080a497c15b00d124a606e8e66923b0a9c088491b87661784311491989b22134488c49b1015242e2338462920b036471043238dbe1b6419186ba91e31b8436b82f70d45239617e86a28e97102c3a5837e916b03646d748af879a22b67a485850fb61f1c446c3b509b22232451c49b07012236231888b88ce0d82444c4ff08c521d6241846290cf166c242837690b718f42314857903606aa429c48508c121461db84d908c9213631e846488a73d242c287db0f8e114a061c0c300f1212e2c2840b132d21262048f74907f037469f48378fa60e02419c6290b6520be11f81df1057008c0ec482981b6207e06e8dcc902b0d7403386dd8e661f2236dc6dd0b221b6a409c1e50341203e037880b88120e0a404c40906f51eb626c83b68e6f1cdc3d64807852a070a402c01506e5200e03783808fff119c1bb47fd879a3dd20d4d01303511fee13e81a48ff304943fac00700a51fce0f48f968fdb07947cb47eb87160e02229c36108a60ed23efc39307011f361cb8c468f7f1a6432747bd81ba3a623ddc17d09791ee61e684e31eed1d6e2cf875a8f6f111406a47b189ae03ea3d7c28b03711b26364859287e70fcc1bb47a987a21e5605780668f1f09e43334781871a0e023bfc0dd1c411df60f581a08ef3077c0ec477786021a8a3bac3cd0ee73dbc1d9403b8c6a00ea3b6c0dd1cc91d9e34c87a7107a19ea3b2c0db1b711d7e2cf83768ebb167c00b83768eb7005c0dc474b87660e141e283728e9318d4528474782ce055a3a0c3d107651cfe0078002874f102c1c1418f82ce003407e4161831e05820c8c191074d048e2608122885b064421645ef8e3217ba0b1c18f02c51c1638b87048d3b1c6c34e40bf832602fa05dc1930175047e0c8811e823b064408e46ed8e321bb2377c7190ddd1bc63de86f08e7b1ef43ba473790061df2399c7af0e951c9e3d787408e4b1fe43a447238ff21cfa390c8490fe51c7e42487ec81bf219c06f4715905e20da389c83f103d1c4641f87468e1f214440a470d90a21cf2385c84d10651bfe42688128b0b203c2c24565900a159237ec7ff0ac91bee3fe85648df31fec2b243358f720cd237bc7b70669037e3ae80de8de31d7c06f46d58e0616fc3124175831a05d20bbc18d02ed05e60c68178817b064c05e46bf8a921bc235dc71f0e4d1976390865c8d731c8438a466b833619aa171c01105c5039e00b80e68d53003c55a46a78e423f62352c0131fad035e0cd80d681a3066c06840cf8336) (ReplayFast.packedGroup 6 0x15dc1a286ab097224f447f81951272065c09a88fc927b06540cb86bd0d622b0247fc195032e1abc47f893c9fdb066c0cb8345069e08f4008807a9fd32d5c57a83d116c914de01181da85a3170416884e713821c0c29b4fe5864e09447f1c5a30cdd3f6e130823c9fb30e2c4014fd7849607627e6c14b1f87149c0b74fc18b9e0efa7dec2c50cb61a127ddc26b01ad124626984988917122c24885829f6f0f841e045d98bb219427d8c63314c13ebe31c85c50dc110e61e0843907853e8e1ed8a90978f171431a86f30dbd2cb629183fc963b0e5c0f5877d0b662c06387878295ff10f43174afb8b3e121c4f94af788ce03f2579c5590af52bbe29180e708822ffa562c96909fa29c62c8846492670934123835487e700441f94927859a084a47cc5c90b322f82478c5cb11e123ce21c863d15de18f44268b1d08c50eb61ae83ad06fd23ae2dc81aa91b311f4253845e91af23dc2a483c08d7718d42e686f30dbe1b6419386ba8e6f173c19b82db18162f8a0bcc30905a61cdc0bc48cd84360682464c23f0da9231e2df8f9691830154028800903f922ee2598114913b007c052488f832a066401182a502211e763ce8bdc90db0e4c574486b965a13f4587485d870a01423cec4fd16a51b4e0f28a30855f2d4c1c68acc84bb0e3404341fb8dca215a0e3ca7102c505860ca81970006054c00d8acc810f003404340b1823e09540e3408783360654058887311d623e4499808704ba247c0e289270002028c579808b002a2bfc1578f4d000206540cc879c81631b4c00081950332001c56281fb15f602c40b0879d8226126c1be8b008163001c56281fb11f2004c0438001033621ac4478fa3113a14642608afd067a0d3c1a5834515ee09dc3cf879d0e1a3df401881a5056a0bac42e80b090d7001c562801515fe004c0cb819904f203e4233886b178e0d7a435c33d069e0d2c1a281eb15ed1b4e043801515fe066c0cb81990f961f447b087a10da6097443688f915f60d7c23380f904f209dc57e46d39e9a005457f82af86960d141a7833d002623cc57b425d833606640ef802700aa2b12043c19911d623e446482a5010d0586000819b032a100c04480a515e5021e0cc8197117606544608afb119a066c43588eb11f2232404388c7038a231412e8afd11ae2afc000833d0226126c36988d9062a2c041c087d10f4209dc06c82e7055e058257dc195032e0b3409b815115e923ce0cb81990f061f047d748eb802a2bfc000834b033606541a2834f067a066457d88eb00aa2b140098af703ca21fc48f80871f6223cc0de4fb1832e06643c9878d0f8e3df47d7c35f0346278e233827901f1021e000819b032a021a46bc199032a23040cb815311ae04e457a48f9800206540cc88f385220442043c23f010e028c57948eb86960d3c00989e283f700941a5819b032e0d3c0cc886d1176009c47988eb11f2071400981fa91f306640ca8001022123ae0cb819511d6066c4368001014623e40438af295bf0e5c1c58ade9f530fa430286cf07813e9e15e81da981f10fc6074fa185820ae40ed4f8f872e1a641af8f8f0b69141629085470a0920561e788149f3f014c02784c9088e160a7cec4111f19276e2e089da9f3710c428a86fc9f2b0aec13181c50405046600d81188cbb0bf432e4f8f8f8e205a7bfc5a31fc53dce26585a69edf008c14f81dc9ed315242104f678b3e06da7adc22b04253cee79d8f4f881a10447534f4b8a4a12e27a3c43f01ad06b600081ad03b10ffe0f782c3057a06c40d9800107fd3d1625c86689e87084c10a8229044609241aa4f3b9ac610246b24c118456304279cc845103902762ce809c982308441098af117bd30162978c04981f099404d80d2981b08ac11684008da7152c369857a9817173c604c327063a08525b7c5cf063e2dba603c32717692f8e36d86e10c6a1a8a5edc0170b3e173c5ed81b9036a084c1788be2980b221425c8c0385ee084a600c5cf0ebf1d7c1df4bff8a8e160c26484c701cd2fde28b854f01ce131c2c1475f802e167c3af83c113de133c2a485210876160a375c5470dd52fd61e7835c97df08b42cc860697db154c4f64bdf801e08ac5408bcd17be06e237dc6fb0dd92fae11f821097c300041098211036a06e45ed82f117c12f7e1788bde97cf0b740ab4be38b9e2df41088be186322f7e131835497b706e416081b497af00240fc81b697a70e5c1ae4bcd8456003c54082c103712f2e0578030978f2ef40184bc38a52160a582c28b16090ffe2c381da87f70ffc2b983fa977f1a3434a84cb0d092ef639387c88e9b1cec3a6404987c201225dcc38d06b92ed62aa866e976300740fa81d4975b2cc42da4ba38a92153c2324ba189f621325cfc21505e608425cdc46113e21192375c4c90dd52e6620683b6972b17242c94b9184622e1e16b8212955f08cc5574b8384220c5c15d8b78970308545bc821096fb173c1094b7984d20bcc1aa4b7383b207542c68b6f862e08525acc02116b12d860cd8199003a00240f8804e96bb066c0ca8b598496028a5aac3c506c12d461c28054969b005407b4b45832e066407b4b3f8c02180c17e8b3d8a5e116a59dc43d04ce18ba59ac38b0b660dfc598c7d3102d2cae3008b27888618ba58ec4c71633153c2c14b1589f60f02511c26b14452c467a08f4d070219cc0e04b0d81ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2d845a0828f04fa0b9c5ab8b7d07823edc10b83c50bf62d3c0d285930f1218ec3e38fa513350b9e042856f0b020ea4206841f13fa1af44fa42d3810608762e48214838f18ec257846482f31c0c33e41618b8e0fa41e04123890a02f631b8462816302c435b86af112d02c644a86bd1171020e05e82ef032a065c0aa80b105d60b9c0cd83450aee085c03f8af50106016c48388fb02461aac35b84b91211048e0ca819702aa02c410b8b710b9a084a041c195032e05540588b6505de066c10b807f15ea087417582e7024615bc2c08891114a14e40b0817914ee020a0b0c19b068a15dc35586b70972229a041c123032a065c0aa80b105d60b9c177819b114a14e44488b65042e01fc57a821b16820874041856f068a15dc1a78b7102f217345f18721010a1cd40e386a2817b020c0ca819702aa02c45b282eb16ae16f4173812303360c3c5a086a915ea05841698b710e421b8c2f5881d10463d043928f6d0766019c2018195011202f458780b7037e2d0a169c195032e055405882ef05d60b9c2b783450aee0cf435584b905a615fc2618a7d0d7a2a12169c6ab0ade0cf4517857f0985071e7f2874882c302c40ca819702aa0bac0cd82ef05ce048c00982d302c221bc44888a50a260b841848539038d0b4e1778195032e055405882eb05ce048c0cc88cf11b622f4184851306260b840b182d30f561daa189c3450aee066435586b7097223720b0c02702c10c3e0ce82ef010606540cb815501620bac173830f0e422dc41898b4f1fda26f44df86b713650c4e0588195032e0554041830f0e422dc41778b6505d62d5c2de82e706260eac2f584c38c121abc3588a2c8757020c18787211fe90c4e0cd8199104620943e3878b06ba06841c281df00aa0aba187c19d05de06540cb815501622d941758b570b7a0b9c1a2857703321b8c25c85eb104620943e3878b061e2d3c7a989e303490c3e2e68fed04250bbe0418195032e05540588b6505d62d5c2de82e703360d142c0857707fa0fdc0088079042e0bbc5b885cd17c61c8410a87010dc608fc2f5881d0c52211431042ef8aee0bac2c083f705de065c1fe8011033601e410b819502aa02c45b286a91682020c5ab85bd068a1aac25c90250b3609e424b866885df065c2c0857705d60ff41fb8011033601e410b819502aa02c45b2808316ae16f4173834503321a8c5b4872116e21b942f588210e2a2d142338ab901e9020e0ca819702aa02c41a58345069e0cf404182b58c7a0ad2041c195032e0554058859116e20bbc5b48195032e05540588b6505d60b9c041813a85df0cf40588195032e05541a2834b069e18dc15a42eb832a065c0aa80b11062173c1e08b650b720f145be82170b9e085411f84030c523fc479c85e883f70abc369413b8b7607ea091c13b02450b9e5ab8b650336065c1e28fe9079a01fc3548fed169d0ad64cd80dd169105ce2bf815d82ba1adc358895c82bb24fc49c40bd847e066c0ca84030179048e0588195032e05541a285810aee0d3c09184b916e218c449d89570d6e257a091c12302ba05cc0588195032e05542b7833d0cde18e415a86e30e410ad65b285b9032a066c2c0834f0c6221f438081970c3e209c40d85e50bce0f1402e821700fe2bd2091c3450aee048a0aec173016206540cb8155068a15dc0ae81230b020d3c31884030336065443e895f0d960ad449680bd815202f215ac195033621f44ab870116ca08fc201819b032e16e43108827103617942f383c500ba0eac10b83bd00fe332a0aec56f067a1b8c0ae4173832a065c2c0834f027618c4477415d8db623b4337413b832a065c0aa80b10c522d92091c5cd17c502f60458b0e816302f40a380b0817b02c40ca8197017a04f447440bd828602c609d8581069e130c0cc813b11a2048c52384c5056e147c0cb88fd0336224c1a5818b069e097c21b80bd01620b9c175815d13ee26d426e8025004e1a4c4be40bd833223440cd8893032a24e40b98313061e02f44e88a09004a009c7ca897c8163097c05841238a3e04ec0cc88d1032e066c4498195127223fc2be82ef02460ad415582b112fa28244fb8fef0d02291401684370a8a282c0cc88d1032e23f40ca89390316190432d8655147a245c28c84c10df5147e09d8581069e1c74261c6311489048e09d86ed05de21a40cc88d1032e23f40cd8893032a24e447f857d0696062c19a8ff300e2409c261897d004e048c51e851f0d09130e09d86ed05de21a447f84c28ddb065449c8197062a0c3c016868114110bbe0cb813b11fa065449c83450aee0b9c17789f71ffe245a261c19911a2065c47e8195127215f40c583351fe601c48138a0b0a3e28f4260811e805301c426180288a3f190432989170a3e1bb2434c19b1126097c7f78a448c3315f40ca82b505622484498865b14150a5e2be834b032a21a443187050cda18643208653052d19fe2b7833d0cfe19ba800c195032e0c1418589370d0200b27ffc6550d451a062b7833d0d0219ba7fec56f067a19bc2bf88ed8c721c862e686de852f1bb44ad40298052048209dc13b032a065c0a0c14111d908861a68221052d128e37e872109453fd62b7833d0afd23fe355856f067a15fc47f49598ed2047a48ac915026e2562461c1370a3e256a45fc195032e06644618137117d3fbe2c0834f0c6123fe0ca8197005a) (ReplayFast.packedGroup 6 0x9f42ebc5f10bae17661b087c90f8a1e2c38a85d90349175e2ed85d7156d17c640687b3139a1c543c586510bc606922f7c27d1ac917b614882768bcf176c2eb81a5132a1c543c345e58b7a0f344e64563871628e22afc55f0b8616ec6c5455f9b2216f46cf455d81b234c229ecd870b76360229cc1e707161e92299cd990b76364a28fc467160d1476109851995e20b7a289c0db1a59143606e8d6a8a170e340f287a489bb03746a840bb845e02ea26bc3e70b05130e2838028886f13ec11d816107ce23c2218c3c50781107e2e48ae2882716f448d43af8b7e19da1d5c5b912490d1e2de87fc866b064c7cd432f8b8a3ea2189c31917bd064638d8190861718dc429430787c2235a182c58d0c550b3e1248b7285973eec586420f8b92083a15ac0211fad08062e38fb6834f166c0d341ff84020d240ff4297845a23e2141c5c71f45097e0068aa684b317345c8423b8b962c5210fc5cf078101c60118070805b1664016418b89a23ef20b9c32915e5059616584d682bf165c3b0415d8a5e22120a3c5cf042905062cf89ee827f14cc35c413d871604d658885b48243136424d846481d70e5c1af40bf860214ac25c40bb8b9a2e1a041c50d0ace142a03fc9e70f2101c62d182a503b90176292845a807b0bdc366845a805b003c11d81b480530ad4014814700520ad409e82b5005206540cb814311d100a60cb802911fa0ad40ca814080530ad404185d1032a04d445f8137007a0174014832f059e400418984c5005a0eac46185ef10be095409082b5026a04dc0ca819b10f622fc01e805d00520c1c495830500fe24da016c2b5026a22fc09b803d00ba00a40ca8197061600b4183892b060a24dc0cd887b05c2020c2e88071083e02ec09f85f90ade0cf42bf866f0d0e248a05dc43700b6087c3cd8283017e01fe01280271f2a2482038c581069e18ba02ec19b032a0ad409a813710f6020c0cb871d0e32107c4ad85f10be6251c03f805d157d00f60cd8195056a04d409b887b010615bc0cb833d04b2097c09f841f0bda17cc01e857f0cde18e436f403d8336065415a8135026e21ec12f841f0106065c12c813f0bea251c2f988c307560b842e8815d0bde218407581648053065415a8135026e0b8445f818b032e0d142bb80290abe158c25d84c1098a25544a983130cfe18640168347052e1aac49e865308b500a60ca82b5026a04dc45f80830ba2065c01482ab056e0ac449b831312621a04016803d0756230c49e85ef10b22194038853d12aa1a0c1d740718e0a19b41d7403d810615f41a285770c8a19547d7845a8053066c0ca82b5026a04dc43d82e1117e15f40c581970b023fcc19a807100522514218803d01760d4c28e851911ce04844a980251fbd02ee0428195056a04d409b856f0b02104c210894a807b062c09a82e11fe610c41a388630dee00f40cd8195056a04dc43d80830ba215bc0cb833d02be02ec2ae805b00ba04fc47385fd07561bbc35581728863066c0ca82b5026a04dc43d82e1010617440cb8431086e239c20f85f5027e016c3cb415f8dee0d4c01e815f017504d615a8195026a24e220fc195032e244c09b8956875f15f41a5861c86270ad41898a4687570ad40ca81971581083e116820e862706540cb8914856b020c0ca819702aa0ad41d18af4861f065c0cc846701f10bbe0d5870b0ca10b9e0ca81990002044a169c02302250ad60ca819702aa0b4c1a58345069e0cf415a82d301061714370856f067a19bc16980830b8a06540cb8155061e2d5c1738bc716d2168c2c985c10b2e2d3c1e782ef13990c3e04182d30b8a0f041738195032e0554169834b068a0d3c19e82b50106171436f86e10ade0cf47f185c50bee1b22184c6df0db618e45da42e781060b4c2e282e716fa0f042fe8ffd0db50bbe1a58345069e0cf4233846d10b6266a173c195032e05545ab808305a617142c0834f05ce0f141e78b4f0b2e0bbc317860285df06540cb81551686020c1a5819b069e085c1168b4103fa079c0d08f7d03560ebc47a805d11010b9e0ca819702aa2d5c2e082ef1ee90b4e0ca819702aa0b4c1738b4285a7020c2e482d3047e0852169c0830b9210ac0ca819702aa2c3c1848195032e05541698b6d05d62dc2184c403081a20c45ab42e7832a065c0aa819b05ce2c3c184840311390c260ca819702aa020c2e48b7105a62db42df8215047e28a2175c5bf14510b9e04281bb067a020c2e4834f04a20852169c083032a065c0aa85c90afa0d2c2c0834f05ce084c1168b4105a62d5c1e08fb70bf62d3c17585a316860e740fe8b5307162622175c195032e05545a78b41010617242be834b068a15dc1a7833d1f62164c5b4863b133612645a4828f08da09f44ff42d3832a065c0aa856f067a15fc17382eb08062dc42df82d3047e0edc3ec8f6d108a1894510862285d706540cb815501060e8c57a8b7110622d5c17582ef88122d4a175c0830336065c4558a9714662434358805b00ba2a544e285fd14e90b9e0ca819702aa0b4c11f819b05ce2c3c175889d0ade160420c42eb832a065c0aa80830b92084c1168b4108562d0c5b885bf1062100c5a9819b03321e9c7cb8f4d03be07941bf8b5115990b9e0ca819702aa2dc42b7833d0afe0b4c04183a315ea17241a5819b068a15dc1a7808504a2168c7d88b4908b62da405880af159a)) (q (ReplayFast.packedGroup 6 0x16f433b41e38be2078413c81ab1efa069410b858904222bc405d828f069209420f0c47108de162c233846309b2118424d82790b12157c0d5880d0f6616147be88550e5a1f4c0d281a30702085c0f081e3070e0c4233fc44507ed0c461c1855f04260844166823f03860c444058d908c331b9436245f18b16119c230849b0be2222434345f19a8a14f46a745eb86f6162c233846309b2355c2f3c5c10a8310247b8453d8b863f62299c58b08c6137626c880087df06942f587130f090dee2c5846708c2118c26c849b04f213ec1f7837b1aaa360c2eb8d871b0214f437281ab101a3df442a81a50d9a1b121bdc58b08ce118424d83ef04f2137450b840306f60e0c3e58f7d1f250dee50b840307160dec7a6881b0f4d13762c5846708c613ec43782790b16118c27e84fb03563df40d282170b122df457882f105bd0c4636386c50dca1c5c2a083110dd22ccc1a943ef9a861ff47ec43ad83463df42df81aa865f0c3c13c83ef065e233c26e85330806285c2ec846d1ab236240f3838b03461e0c3c48f7d1e9a1f1c1d681aa8bb335746c6861903ce2aaa299c5d908da14cc6ac45d99aba14ce0f3838b008a068a26ec00d065e119c26e8d591186176429980bb051e0b0c06c80f702ce34d22ecc8270d61137606e88c287df0c3c13c83ef09ba350c6aa85d783ce292c0d1823f0cfd137613c882309ba14e46ac44dd84f214e426e43ef861e09e441183ef1b26175c6ca43ef84f203746b58d690be2179c2ec40cb87de032c03e48d7839a112a468c00d02d608bc03c48cf9b0611b46bf48c39ace11b46b548bf80de1e0245ec57911730fdc4d048a78102111403c44d787ba135a3bcc78b047e1de40d148a58d9e0bdc22d410980460494093810903b607741318204835316f41c681a8912f16e41e68848912b139c7bb4893878610e458c487b81b221ea448c35505362202442c01d110307d40ed487d8b16118a43dcd33081234c2437c5b90b7e367a434c40905a121862dc8d8a90b716e42c248598332065c07a482184ca03523d5c3270afd108e29284228e9312bc34847358f8e1c762e08584861f0c3c37bc0231361138e27183b48d9b085c1668b7c886f207424c430f8bde0c3c21b84670d9a17040c786768d9b119c3d585850fa6162c230849b04b6202c1c0838d024a30ca21bc30f08ce0cbc366846708da356439a8d7e865f352c2368d46861f1bdc21b830f0b1216e42df832f1b3d0c3e233858b08c2126c233830f0b0a1f4c2c5858908c613ac27984fd094e160c1ee83bf08061c741c18d308e3b036424d84030706358a37bc71d0e92208437b48278f661e2c2c481e510261a4c7cb48218b1216e4410846d065e366a410c5891b260cbe1f48a17104e0cba37bc4670b0a1c8c366846708da1bdc6bf4749861e119c2c585891aba206c2368d59001a118412d80fd08c6126c266816d09e6160c1ee83bf08063d446aa471d88ce162c6a5846d1a8e1c744e346779a6617ce06c8d648bdf218442c882110b61d244308859104216144e687c7078a17bc2f9858901d608cc5258c3115e20944002826500f917be43485ef0ced2146405849b10a121a66be85e51b0117be2c287d30b1617bc6c5840910cb202c431c49b03a61192410cd5710423552430c74910c2218c21b85b90b7e20fc6cf44378b16162421b84fb078610e42aa842090c7162c2c48585139a1ecc3e987c7078a1e2c1af83c1077e0e142798403084210fc55788631b060e341c188651871218e2c489cd078a0efc20185850f8e0d7c1c287b30f161f4c2c588631b020e341c18c3710cb126c002807d00f6085c0d081df08c2039402a48638b1227341e283bf080616143e3835f070a1ecc3c587d30b1617c413e8d63071a0e0c24d8461001a01f403d821701ca06840ef8055185921863fe85850f8e350c3b18c2910bf0e341af47498ec21d2442c885b0f661e2c2b181e71ac6068c13e8d8290b717042dc8d7d0be6362a42ccd431a8a214e2e088258b0a1f4c2048f8c865f05841f483a30466292c3158af104a21814197834300b91d263a4882510a616e441f8d9290a716143e3835f071a1d8c61a4825904a16e432d883f87d2285c0b085490842209e21f8aae904b16143e380dd06be0e343b18c2c904720fc6a347fd8b7216fc6a487fd1a9d20862e08562903b148429483c0903716e42df8d5b1abe1ff61d1823314960b6c197826704a11b363668d948f57119c00680fd02ce34c43cdc0d91ac51e5e06e8d2c8ed70a5445b476189ba35623a4c9771afd1d1e253847d08c118662de8d9b149608fc0f3838b0c311cd66c4825b0236049461a838d03ca00cc386873b0f821e9c3e583ac8e3b0034159470589f6118a37dc7cb07011bde358800d071a079407d86ef823600ca376c4a708c10ace15980fa8d9b003406d8a9f1a711b2e69586c981b235422f9c5f3047e292a35ec35f2062252235ccd6901b234dc35bc2dd09fe1d1a2f7c5e50bde17c2358c36518691abe0f28813037e1a4e10b8bea8d0f34a406c8d3e847713ec11d88f307851a0626884608cff1e0c7a08a688cfb1f1c2e185848cef36342f28d9a8cb703746b44655924e09da329c0dd1ac9191606c8d288c333e5c0df87930fa61f1c1d64609834617de32385b48beb079c13e81a28be70e2c53489d306bd147e28f85e48bb7) (q (ReplayFast.packedGroup 6 0x35e13680d69ffb355c2048d549ff30bf422d4ff583123fce00f81169fe3006c0884fef8b3206d27f6c5870b1a17fa7f4c59f03693f96115820c83ef088c0fb81b48903120405e4fe383ce0e2c59a837f0faa3d3439681bf0c1e1e9a363c6d50e061b1a7efc7230f8e00cc1af811b1faf119c07d4fd3854a14da7e2c0f501f614b40b74fbd83ca3f127ddc5cd0dc13ede01181109ecf005c7b34faf9d0e39bc1ea8ce89f53173c7a14f8d903a3e325f7c5c917dd3e962e78210905b148c28446c78d8e215441641ad848a06b217fc2ff02a13e8e3818db483db30347e041ad83da06b210ec21d0479075601081d483af075c2c68210835b088c7d1858d0b1206b27d1c223048a08427cdc63708c200042cd8e58813301ec21f8099134114ae30185ff060214ac22d4f958b1e16341e0846308ca14a47c6c4c71125396672c83748a431ec433345078a4212242834f53879e3dda7a8c3cf07693ce615c82bf0cc51bae056806487871bac1ef8517078539661bb86eb08c52f0e1ba8373098e2f0a71ac5c1204938ce1f183729ab309846ac4a83851a2a0a6fec4390a621002577c1670d712a661c68a989123168c448495f87522a8a49dc95f127508ee2e5823a81970014065475d95de1d72440c01b11011ebe00987ae83f3004c0fc43078b8e0c1a446c5bd1119366e16681589ab3056419282509a73059c0a84d3785860a3a5f1c04311f11b5e37986d697bf274c0754b5d8b2a3fe214dc39703d62f2a02fc77d00be00c2127c5a30042092c5ae829b049d28260f38a1e91ff08b482541ad836606b40da47e380422d7447f437d8fca1f8c7a68f6106fa28241ae4bc78b9210aa127c2b50496093c5c04bb58b723bf23ccc6f30f3128362e68a0c97630e2c5b689178fa61f1c48b4b9185322ec24e2c5cb1389249e2e58926970f170471d49238b46248a5c1c38b03ce11da150c4c70d21093e150824f03b92dce2e08d9096e30e2c5548b6c8c3316ec30c4b6d8f121e4c3494b698e5a1a4a5b2c5bf1c552d462df8e6a968b16fc7274b338e061b02118c5c904620b541094b1984da0352337c1df14990ca6194866e962b18d47f04a858b7e2a12514c6f314522f1a588c6f30cd12c363d786a506a92bce14a8f9095c7077c0e04acb8b7e3a52563c5c91f612b062df8f30937f15f42bb8499137d2afe2e085bf1e492ae666585c319a92ade2df8d3c954717042df8dfc953f16fc629491584f2245433344c3867a15dc1a282df09852a761f284f1043d02e605c869c952f085c11f8a62952b1e4c0e047b98aa215fa235c5bd0f7111a60b780f886a711ac23483528f1f1a5c3c74a85901a05e6420817894fb172c1e147af84521eba53bc23f1f2d29d6115904a948f08ac0dc4a458b9a085251ec4e7076928ce33380bf817e198a517c35512660b641064a2d9f4200aa514c6d7063a19ba506cc110456175a505c6690cc20b145844a09880627fe1e28fc091030a6444048c387aa086c46149fd848202524fbc5bf1e5d27d62dc8ff093df17043d94833960220ca4f1c50102c127462e0840d1ee1271628083c091230914448469383ce1a4a4dfc199068a065c1a5828f01f117e62fc8720937b09f478649b59bda16546f74891849222424d9c6970e021a2a4c4c9890b36165c703499b857e1a1230bc40b0c2e0e9a477c8ef1c6126564ca859f0b2e39224cacedf0b3238ba4c4cde30b2a37824bec97d0b321674790497d9c921654725471f8e3e11d24aec7250f1124f64ae85991279257e2ce859b1b5125766d485971b61256e4ad85950b2e38d24adce330b3639624abcd050b3e33724aac9551ca6167c77449558b3a166c71849539a46167466e494b99a2166c6634947928e16542cb8ee8928f3b9c2cd8f2c928b13ec707493f99ae167c678493d8b3e378249dcdb30b3e378a49cccc70b3e3302495c92b03550bfe17f82128d4f16742cc858b0b12140455a82dd078208a4353466b809e19ac029493787aa1ce2498cfd306fd24b610181b0919f119c467492b9ec21ce2493c501078524961c688fc92430f14563837e92370e2c3ea87c9122f0dfc5658738922b1a5c2da491383ce16243c487930d2706843498a68921b13dc21041f983f2242614281b085370a6c0ee4907815a014247fc5890b0e092c0e482b5170610aa47eca0d177123ee125807091f307640ee82bb040923d60f48e1291e716e42df8e5a91df165c72848ed8496292a304c1eb0c1123a61c6837e91cf0e5c46ec1eb1461230e2c28f4903561f1c3898f7d11860d722f0c77d0bc20d7246dca9d0f85233e1c687428dbf079c0f58c6a8d4f1a9c36f48c3954617a2453c38506e1209e1c58f7d1ec21bfc0d087390bc317842d948238f1a29a240dc22504251ff623387a48f6f059c07b47178ae614a44d046e987860efc2a385230a0d1b3613286b980f21edc04041e18dee0782343c28f05f603da2f8c5c1101d17be1cb85d88bd7404c07545d983d61e922ebc197033601e21bdc2fb05f2229c1a182fb05f2035403c432f83d6068c01987230f110c461df85490a0d0c3e17c82f116f907861878279065e17bc233837b03c2350c6aa8d7d0a66175c6c041e186f609e40f085d91a9507862f5837b0be20c440f046778716068c01f8380862309e42eb41e3858603da0f0c5f108ce078444481e30d72) (ReplayFast.packedGroup 6 0x51402b82af0389015e0cd81950c622d640a281c50b0215f44b3839d089a015c27e8007113a004c043834b03360d3c10280d910d62b345a080af03d621fa02bc2e70936259c003856f0b02106c2be839d032a065c2bb889d010e01641fc805b01b2201c0a8820713f6015c2e08b28900f2d5c5a785c11fb1016e043819b032e0184481889900b626da054c0a9022907164b3857d033616040cc839d038a006c0038050838b0d14014833d1182051416f884d095e24742b78581038a108441840a3981a01d405141c5828a259c44e85810afa0e741a28029067a230416f884d095e247431e846308ce126c2b78195069e06644c5841b100e008c7db81c5131e23e44cf87c0838b066c0cb85810aee07141038003010e016403083f911a625045644807828a0cf41a2802911820b7c31e884d095e24742b785810836259c44e846308ce126c1c087cb0faa3d84396898f047e0d7c5ea8807171524761a5819b032a0cf40cc801f16b224724c5c14512ce22742c0857d073a0cf41a2802911820b7c42684af0ade106c4c585a4931f22742c0857d073a015c1af8b1e931706540cc8fb703a2015c7f549838afa16041ce496791760512460c195032e054a45dc1970332121c5a64689890e2c1a341c3e10a8518c60a2834b032a0cf40cc800105ce130e08884af054d0db61b68462828b0d2c1a28af5028a1a0c06e888f172e26fc00a885909860a3c318868890db10441bf485d837e02bc803472f8e4600c234ec0931f9e06fa344cae9172e0d2c1a7886d040607a40da83ab045a2fea318c19b032a066400d80091fe2044c027829109362172261c34b068a21644df859f051d10d65ce857d06960d3c0cc868509862bb4101839303d223144c684c5056e10d434e44c38696066c1a78199003623020a2c57d0ade06540cc8631098606540cb815105ba051400d801f111e2bd42be8581074a15bc19e90190afe184406e886c828b06540cc81110226126c148888f032e03745cb8acf028a2ba2261c19503321a2408884c30afa16043974689898615f42c086890e5f006c45d46118b020d3c317834b04060cf41288057162e2b2439781e9131618444c746898d06130c0ca819902261a2458748bb874a069a341c57d0ade06540cc8630898715f42b781950332130c318c2d31175130e2be856f069616041a7833d073a130c011801f00362274101862f0842094402b8b17159207a44c589670c2a26122d4c421077d130e2c0857d073a0d2c0cd8195069e06640888113054a1a0c261859d0b2a07f43188055113a000c0cd8197068a16042bb834f010e0164200823d00c2295c52a85a91305130e0ca819909860444089868916292d0e0f483aa85a715f42b7834b032a0cf40cc84b305a60a9a589c5c51f612c3e56f84c295eb03745ee49bf8afa15dc24c8197033203dc00989be95bf166c58a44c38ade130a567c01b032a06647f8811305220a9424d8b9717ba2996003819b0332013c02881df070a11da0a2ca65002a0512532cbdd17921d661c6875894a712bc5f249418336065444c89410112294a1dcc6390771234e0cd81991306234c0138898913b227456f8bc493f715f42c083a5113a015c7ec8b1e933f2d847a6899f0fbe2b224cfcb61074e0e041c98ae491bb102c58b48a98d32206244ecadf07262b6242ec34b03360d3c0cc81df0406217423b433188220cc45ec4745803601421dcc5c5147d0cc6204840d16450abe0ca81970332044c054c45901ed028e5d3834b032e0d140cc80dd1792216407b8489051d012601180a30046000c03a8049002a2d3c06c8ba68093008c0018195032e054c0a882dd009213f400a8a64809301d42b785771792012428140a380ea03740798ba680930d141a7804880eb01d44fd801b00eb40741ab85810aee303410b83c501460ee403a80a901b20abc5bb8adf11b90abe1ab85810aee303480e80a3077201d41e2901b015107ee0cd8195113902a62e780a9168225a45bf80dd16ed02a610b833101522bd40fd8b0f0f2a1c443e182af06b907ee0cd819516b207ea054c5cf042e066c0ca819712d2054410380a91152037457e8745163522a61a58345069e0cf44cf886b0e8b1e543a2870d05350cc62e78b1280eb407405183b906ae16042bb8c0d078a01d4001801f066107ee5a18acd03f62d02198c5cf159e0cc44548b13a04e2b32454c58106ae15f41cf82171152408c36948a9832a065c5bd8b1316820e340a8820700ad0cc680d833101b22dda198d021032e06640f2833111512b3e0018b75159d409e4b48ae901ba2b4a811c38d0f3a03745d54b758006085c0118b8f17721f243c58b75034a408613c8858a03b0d5c532c5810aee29941fb4acf80462b3a80dc0d915a5028e01482070146007c80d40a3832a066c051901b906240662b785810841221e00988869fd7036458740578336065402b4887851a2162439c7c7177102362be81970aee066442c80f7051a126202bcfeb00ae221c046887280af066c0ca80568eaf0e343ab50118252123c07b500f891a124c2c14abb81d62aec3df4131802604c407d500d8592401613482028f631c0c30f432589a21ec20eecf4b03ba0c941aa5003871640d2584c4d302291a0630e8b090d01400620886249e97076c13181dc890310cc7a5848109713ffe26684d308c1)))) (q (q (ReplayFast.packedGroup 6 0x56c26c900b1faa35d24cfc91f0b3a037406c899f078a0f341ea8df51c8e345c3b1825f1936085c545499f923e0374495898b2029263e006816700f1262e1cb86bf86ca324232fc0f70cbe03d2070c84d201603847ac446984b611a220dc54900021afc1b883770876162c20d846109d60d1209bc05d1ff20c0c07e40d5826e058a01cc447007203522b0c01d0ac1034e13280d2886710cc1808c0290fb11fc4f9847f10f9261617b82e69307152c281496785920b9a4aec2f312830b6c173493385be0c64525491f8c6e2a3248ec01f1361240e31d84ab08c90bc6178831905cd23d606e80db1b9d197618f865c91bb037406d8dd491ab00040d1835f04f23f5a341c8f70b2e080419e868291a7173c493850105ba0c22467c1ad05ce0b642c048c580de2522460c00108f213547ff858b06e916a624285a881af10fc06b48bb86860cdc128820c9163104434ec2410d39227644e8c62915705f4088489d98de09f462a489983d623d2449cc73071631d2448c393072e3a62447c63106e9221e5b581a490ff037477d487788da3b0a38fce9f079e3ad20f1c1e3051d1bf638f86fc90e30054243802690d7001c64e849b1dfa1f7c7a68abf0f4d216624d85850fa60e041b283931939213e01182a5095e3d7c583484d803e05f4089480788ce126c80142ff85aa0bfa3f3c5bf15351f9609281128f3f0a540e18f8304ed07d6790827d1c9107ce0f981f505cd1e7631b8799890a009a3afc34105823f123aec4e11ee11d161a38e508e83377c363c0dd1b951b067b8849b09b2117a013c02708c11a6e7df81be804f009c72c465d804e28b232bc027178518c6013900e8c23009c7c645d7804e224a2d4c0271f35160e0138f948b03009c7d443c3804e0f0a0eec02703b915f60138b0c8aef009c517456f804e30422b0c027112108ee013823a89af009c26b448b804e122a29fc0271e850a5e01382968a2f009c7cf44c3804e24ca21ac0270eb910b60138b80883f009c5bc43f9804e2ffa1ddc02717c10c4e0138312873f009c5fb437d804e2f6a1aac02718010d3e013875e8697009c20f402b804e00aa1a2c0270a2d0cf60138aea8663009c2c142e7804e0d52169c5870b761b94406871510aa192c4d986c0855f161c01182a503b61a44164865709a21a1211ac23504de3fa212ec4ad09ea11920fdc95d0f2907162e28f7e8337167c52441998b7616120cbc59706e9065620489c082eb0f842e385fe828b16543cc4139800e03da054c4671ec9028e1c280e6811b08b47f740898b7a1d0202bd007038101260f281a2805318dc2304027804e0d945698bab00920d1419e80570052230441882df1692100c06d8bb3117618f45d388cf08c501d6233874280af009c5d5836515a601242e7856f033606541a28581067a015c5d984fd09f622ec16f8ba7042a084c1c6823f00ea0efc2018089052227ac5c28b59084102260ca819703320454088845900b7000407b405789b2009c5d5836515a601240ca81970332113406d8b490a0205445e082cd00ae126c22882e7022a044c42c80f7004609e432e8b8500b62e9c046850b16ed016e01380491eb22c6c0cc819701ee21641a58345092e0a3c5dd805b109e18645db83e117dd016e148808880af06540cb8049004e036c5a48151059a2eac0cc8057174e005407b8467092e115c5dd87e50fce3d3479f83830c32100c47b8bb680af0124226802706ca2b4c5d5857d0ade06540cb819906ae0e344df888716ee0df422b846701ee0004173811109660a444478a9917090126013804906ca2b4a024c02700b62bf40cd81971756015c03d83c5175e02a458d840b0bae08cc5db85bd07661f5c7be86a916ee085c40980491709015e57e800500222b4c02b8ba680b7009c02d80a91635016e05184d9004e2ebc0ca81991756102c2e0805b076e045408987d90522008c7a08f911709028e0cc8195004e05145c2819b16b22c6c7db82a511822d245d7856f0b022eac169841b081604e40578ad3000e22ec4c180a2828b009c4608b49175e15bc0ca858103322eac0548b1b0836102c09c80af15a6006c7f881130522126c5324139833606540cb887110ee04e445540a98ade160420c81fa810f1f4442088b680b7126c01386171755015e2be8581073e0972013c027028a06540cc80571f6e0a940ca819700b603645a98087059a0542043c0d916a602145f2844d0ade066c0ca8581067a230426c879d09fe2f6420d8be90af6170c198870311621b1a02dc19b032a2d645914057804e2e3c02b805b003e2c8c043879f01133d047c84087804e2e3c02b8631032a065c06c8b5310b2054413c82cd04ed016e0a2834b032a0cf40cc84c30225015e0138145032a0664148829514a60452013c145032a065c0cc81c500ae02a42c0857d12ce05141ce805701462274043805b0046007c2b7841b01b20d2c1a78203067a0a44153866d160e119c2448435004e2b645728ac908161d0a013c19b032a066401382af03d2206443f88c5123e11dc34d842d011214fc2b08174855f23745c940278336066444d88d5004e2612051c19b03321d12043c14500ae0cf41a281c509f613f416f858112ce15dc5be80a3028a071402b8f5900b6008c27d85810afa259c1ce889d010e15bc19e83bb0afe1842043c0571eb216042b785a880b7) (ReplayFast.packedGroup 6 0x11824c5c19d130f17442d048a7834a068c10b821b114d25c612282e6914f06742e880610b1603742d0801510ea25c44538fca92e3079c4a548a7833a17442d081df03ce07ac26c858b002a21d47ac894b09ea13b4453494ba06e33aa453c015090e118445381250036145a453cc1b1f56304a43ac0151eb21d8c0b3825f0d720dac1a18349051e03f2382c3ed04bd17e627688748a7b29ac3274533916e09d430c44dd956a0b7427f85f887a716147bb87d3078a229c1c040e184364092030c53d0e0a16f429984dd07a601842cd894b081e038426c8f891a01252e1e980610e0a14cc26e853d0936166c20780e109b216f47bb858507a21f4c1c0839306ca3062382c06107a614cc41184dd0a7a126c2ce859b1c5e103c07084af09fe340c7688ee31dca086c2dd9025035616143d382711efa1f4c41e867b1f8e0682299c4dd0a7a0f4c030849b0b36190406c840f1bb613642998ddd09f6379c2dd85850fa60e041c98365188914ce2de8f771f560f44697891d1295137629e83d30a66137420745338a6614f41e980610936167406c89870e0a1da46d5840f09f6230c2dd8df28e0b0f4c03084af0a6616742cd80d90e0a36ac6f88cc9001a000c1b29037021e0e8462381ff1b7a07ac1cb829512e11c1603083d30a6614f424d859d0b1603641c5898d07021f2c7b0835f08ce1c146db86d306ca314a4c3c0610a6614f424d859d01b237a46d687690da6332c3b18c488a6714f41e980610936208c299898707161da41c087cb1ec20d7c2338889131626362dd8fd89317038468f49878a6601841e988230a7a167471d840f01c213fc6858f030b76230a4bcc4af1e0101b61c5806d0e71256e244888892ab16f42c588ae91cf3db4446486b940603da299c3d3091214f429983d28a7b0f4c030859d0b2a190406c848910d6256c6d88e3f1046222429e897c90d701841e9858b0b2a126c24486410b1203644358ded13120e2c1c087cb0fa63f647b0873911ce37dc1e78ccf16da003481b8dc291cf1c142df8e0a90d70f4c2cd859500c2126c2448889104621ac7798edf1daa0d942e18c890b0a20de1c9883690d70f4c2ca806109122224411858b08c613644358f111dfa170c0708f531a1d21ae1e9888900c2208c24d859507160e043e5873b0a7a21ac07083651eb2346464e829b1b1514f61c5806109360e043e58f610e720f3c29e859501c2349a411c58b0b1213f4308846287a7018424d859d0b2a190406e80d907a6251c7288dff01c23484782838b07021f2c39d8f7d1ec21ce41b28ca503d6017a3b4c38b00da24da32fc4cd01ed0f4e06c80dd00c20f4c32f849b0b3a1da46d7882318961b4c6f5482381b203741e987690ec633323b4c0d901ba01841e9865f0c8203844a989b70df70d9460f46d3872e07ac41386fa8cbf166c6ef80e11a090f4e2ce859b01ba0f4c718865f0d9b0d94643465f84361b4a1e9c59d01ba0f541b283210436317c1cb8a2c86430f544f442b79ef61e52070c00d1362059c083865e80c31b34190882301b2037448f80610b3a190415b895506ca0f4c62f876906ba1f0c38888e7000200344a9879500ce351c056817d109a038405281290a9213c420a833091cf0d743e08f410e1a0d9462f8f59206e351c71e8e1b0d6607a4419c1bf0117022c01847698b120f141ea83bf077a337215bc6cd1046036406e891f00c2166c1b282b7190e1b4e3be86599efa23aa15bc91f0d9a036406e806110460d9415b800d07a619640f588330ef9196606e8a2f183d0f4e1c5898a856f037448f86cd01b20184411832106ca16742cd9037074207fc15b8c9118d60e2c0f38979146216ec1e289c519510ade32081eb072e1df447382ad130e1e0c3c483d3096a1c347ef8475006619643f7898d0ed20adc08f43bd801a26c404cc16701310c8641180d901ba247c36680610b3a16542cd85891bbe36bc3698ccd07aa239c625801b000e1f941b38f55064206242ab854d0ace15ac20083bc8da7036406e800d0ec640dc6258dc1072e25e436985d51639208e06c80dd123e1b34030859d0b36162410b899f1bbe36bc10d8ccd001a1d8c1089037189637ac11f8dc103d6209c411499f8d9a085c06c80dd123e01842ce8641137e25541b2899f18be254c1cb8a2f87aa28b61ae89fb9ec223aa4dfc21701b2037448f86cd00c2166c10d89bf133e34124dfc6cd01b2037448f806106ca267c60f89b783d626ce1cb83aa933f00340b3825f2022135c27c818102a501862ce85950c82251c7288dff06ca267c10b8061001a097c7ac83c51e0a364c20886b280c3085c32089470b2a32941cb859d1ca2166c2c48d2116fa0844030835d0f821f1c386891305363a3c3f18d9280c3085c1e283bf0782303c0a683a100c1267e1b28ca5072e07ac2c4877d14621e0c1e28f4d077e100c1bf8f048d9b247c2ca80dd0d9a3c642e0891f0b2a03743668f190b3a39443208947133e25e47478023136226ca4cfc91f0b2a03743668f1901b237fc3208947042e267c4d9cd21079e24ac782499f8c82251c2ca800d0ec6097c7ac8ca5078a3c146c9840b12491b3648f859d0b36162406e80d90b72267c7188ddf1dba26cc10b821b1a0a00343b1816704223d6403cc6cd00f126ce06c80dd1bbe25e47388023136234141e885850e4a3db403483b3076a)) (q (ReplayFast.packedGroup 6 0xf544a9409980020262062c0c5019a037406a859f06ca004c64390371eb23b4c7388d7503d20acc2c585890b0e28fc2cf8ee70b761a9c77640d5819a037406a894711de09f41b28473190e07ac0d18f7d03560e3c769447386ca165c65281eb1e0a113e0d1838f141d035606680dd01aa38c400a8365206e317c71e8e1b07af07a4170c39307550ace3d3808b1f2d0356066806101ba0acc774827d06ca321c06a8e7103ca068c3c18f7d1e8206ac0df85bb047e139477640d5819a03740628365190e0184774827d0ba2008c4d88d05043606943c4872505c23bb42dd80d485c334141b28c870b1214044e28439078a10043ca8169201635d206ac0dd00c23ba413e821b034a1e1c38a87851e7e1e2439287830e9e162437283ef0ca219341e283d7097e1f8c1e083bf08e635d426c84030fde02bc30c873d00c6024417080d48567033403080dd002a0d9481b8f59056609c413e8d951e0e329c74886df0726015c50480af042e21d469142b3802a0d9406680610b1203740fa8217043621d44a58c1f17d63ef20fac6590349022e3868f4d0726022c1bf40c5819a031403080dd1e363b742cf85971c8e3c6413e85b9204a165c78c859f1c8e085c10d88751a2d033606280610b16034c06682b30b3e07d42dd8365002a3f2c24384ff08c2328c79484a7095e169c7958003206e043c74681ff1c9e0a5434c81eb12e907d615985970b3e033406980c500c226540fa8efd071e0d9464e42b3819a034c06280610b163b8476882b30ba2265413e838f07a70d94642438f83d60e4c0d187831e9a1c3c1bf836b8c1a16ca159cedf0b761c8477240cd81a603140668ed10b2e167c06980610b163bf477f8e3b04fa3f2c24384ff08c23c0c5168978819b034c0628061056626541b585971dc209f40d587a71efa1c2c41e80cc8567034c06280610b160acc7e5846308ca3b84233849b095e06ac3d38ee30e1620f452b42b381a60314030858b09b213fc159846108ce121c7708ee503563d24372870b1e7e26fc36242b389fe136406980c500c2126c1598ee11dca12bc3d38f490dca3b8c41e8f3f14a61b12159c0c5002a167c22c849b09fe13b427a80d300c20acc25384af04f20cc41c78f4903561614389870b0fa60e041c28371078a0fb41e98e4b1316393a1e9c1ab1efa40940d1821b0b56346c2ef8d1e871f167c0308e4d204a085c10d88751a390dae06980c50b163b7c243885908c1034e2c584fd10461192062c0c501a60dac1c7844f0b1600547e5848709b2118424d83d2889f165c2cf83a90b16170c00a8fcb1eb213fc2af840b1cb6165c2c58589002a3f2c24384ff08c2126c1c190370fa62db474a438f86d6165c2cf80d3018a018406e8f2d17fa2fe4477801504fa3d646c9838f0b863cbc2728ab5206e08fc10b8a631d1d0e3e20581ab0b0a3dc47be870b0fa6068c1bf83a7071e16b4227864e86d7031403080dd130e17041b5472185ba222427f8ab509061ddc39048658b0a1f4c2c5886486d7034c2c287d3122216147b6858b08ca136479e40cd8346077c0f381eb133e0dac64580cd1ce9267e0068763206e31921b5c36b0cd70d94632436b8b16161c01182af03b60a440668c8d0f7e272445b40cd8b0e20ac0118007024a0332069c0c500c2161c1b5899f1daa3b5c2cc8e2d04fa26ec0d58f7d0346077c0f381eb1cda320c011882b000e04943b180cd9eb2013c33580cd01a526ee2c585c309ba3b6a4cfc36b018a018406e89879dd23b9c2cc8e3104fa17040d58f7d034607ac366436b818a03742cb8f050b2e167c030858b1e1a38fc13e80151f96121c26c84f509da13fc2308f11094e170c19881ab1eee3df41e281a306e207ac1cc8c92818b03141b58f7d0b7a06aa4abc01f0a6705f443c42af8b1612bc1578b06818b03744cf8987018a004c7ac8d751da616f420588a70b0a0f443e9895706fe1d8c1c98c86818b261c4cf85bd00c2162c29989bb095e2c1c4dc846508ce136427a84ed1f563ddc1e283d114aa2924062847d066129560598d78937716f44cf89870a6601842c589bb00263d642c28d790fa63eac09083a6937716f44cf89870a66162c0d585850f4e1c2c3e9883d1376119c5248a55093626e423284d900263eac7ac8d7a94ab0e041c98a5514af22dc13887be94ab0d946464a498b7a3d2479f85850fa606ac385858b0dca1944139861909b2244423249bb8b7a267c2c287d30a66162c4888460818b34246bd801302ce031403d453380c2162c76b81ab0f4e3d24385883d1e7e292476c89bb08ce118c444846109b23b6c24d853294a709d445b49bb8d321efc32582710dca22dc4dd8eda9493162c2578b07137211942338edb09b20b4a4c3c99f00c2261a518cf5901de402a517c6e50c3226fe1398650933f16f4030858b0b3e267c4df8fcb090e0acc27f8b0704f239047228e43145b1b945358992937f267c2cf89b781ba38f24cfc0151eb2167c2de80dd133e351c453840b0b0a0f443e9895706fe1d8c1c98c5e933f00547ac859f00c2162c7e584870566136427f8b0704f23eac6a585bd1f5606ac6a68d4f0e16262e3728992914f102c556436b80c2229c13c827d1316018406e80150566267c07e80f506d60494653877d042e086c12f8d22933f018406e81671a46086c1e889e8856700542c584870566) (q (ReplayFast.packedGroup 6 0x13642e18f65078a097c10b8a08837b26c40068167206e007c07a8e171a86041c4dc87e71c89067e66c827d1a2106362c585890b0e28fc0c689551a1d06362c585890b0e28fc3b1800f0006008c4aa8f0d1cfe10c4649417781520334062838b05d21c7206ac58b12aa0ba466f85850b86137467040a980ae09c406680d3018a018405480d502ee09f466d876313623174011838d031905de0698d1b1c961d8c4d88c9f00460e3474482e903ca2a5206ac0d3033a0e2c17480d50b0a346c35b82ec81ab004c81b82e90f26162c2c48587147e034c1b28fb302ee070c06a823f09ca06f20bbc971033d02d60ef822b036102a602b8271019a034c06280611dfe02d468580130ec605da02bc271019a034c062806100ae02a477f80b500260d940bbd037191e10c473d40a980ae09c406680d3018a01842c480a904fa0d9464f838d05d21e243c985850d5e3a2481b89110b7e3ca2054c0d302ee0e2c05482e90b0a0bb4287821885db25f42dd8f2885d3162c3e987c7021f043c1c042198b1616242c38a3f033e03540bd81bd993a0664651419f9d0e0664746417781a6392c1b28c5d071a05dc0c6c0d51c3105de06987e3206e35144888e4f023b11cc7ce410f8936271c1af40b59dfe09f471d40a99372201c4444057818a0f3c138827304f2033406980610b16162406c87350002007c00d802312e202a402b827d016a126c08380fb01ea119c0ad83610f821f0c7a0871100d2085c0cf8211047e06f40368e80816b119423084d908ce0d847b287c10f92170c7a0878b1d2e1abc65740a992e20f3c02c83570ba216f41fd8433016a119423084d9015102d61e784ad095e041c087810b140e24d450988cb05b2063438c82e9056215ec50a8545062a05dc3bd82ed04aa0d3408e811f016a08641ca881480af0f3c02b894a92e326e427f82dd0216056202bc9710b860f3c4958c5b1c2e350c1cb80af03d2015a4b8c5c30b1616242c38a3f12e239fc64981e9072e3f7c2c249718b86254e1e7892a9297162c2c48587129628fc6cf89471e21252e7228d4f128f102c3594735818a0f3c066858b00061cd449085c312223ecc72289470d66126c205846112ae353a4a3c06d1c8924862c588ac8e6b0314030827d0e69244e26c8f769223222427f82dd01de055a39ac5c1079e1cd449588df86ca325239ac3cf072e1cd41ae488783b60a64415c21304220b6416a8970855b0d0c1a4828e819b20ac066806101ba0ab478d8efb04fa113c36fc36519350ab6415819d018a018406e82ad0dbe0d941598c910e520f141e788871a190ab606282ad0df7102435942ad818a0e2c415806101ba0f141e786fb04f209f4691818f04be119c326821703d60ab237dc0c500c220ac06e838b089e0f3c1e288870df5113e0f5844e910f06743b189b104be007c10b81e308ce221a43ac4670a1520ae06680c501ba20ac00f801b00460acc46f887491df0f3454448df8b1616242c388191c8e36247428a3f082209041058f1890eb162c2c4858701ba3bec71e8a3f154a3c12415c0dd10563ecc71e4859881a35fa415c0c5019a03741c5858b0b12161c40c8e47136228fc68b8f19104727ec49b48198812293c38e410387aa040a390c3651951183e2dc89f683c7059c00681e3031d17ee006818f02ce007c0f1c37b03c5040e10d8a50819b03141ab806101ba033408185a10c1e1c842fd836519220eb60f583ac8bf70d942fd89c51e1517ee1e285fb0e522ad46544729872e07ac46f47218c1e040c4db460f818a0e2c2ef80dd018a0334081835700c216841c587210f120d9440b87930e52244c62f81e9037e183c2d9472984620d943948e1b0fc6351c20885bf0d66395c3c2c3c513891ca62c3838f034631ac0ef80231056076c167824505320b9a390c589122d1a762808be685670e2c15945df8b1217563d3892b1e9a248225fc3c50baa0efc2018b348207031406e8365002640dc7ac8fb30b1616242c38a3f020612fc3e38f610b0a23ac35389f682070f141df84030132040c6c98ca51d1e348405781e90d39040e1ea820b19d6090465e40cd80c2037406681030bbe1f1c2c28fb30e422b0413e85bf1cad1c860628061019a3ecc06e8927138a100c1e286b30dbf38f413e8f068207018406e83651f66040a326c365194d177e06680c500c2162406e839706ba0f144e283bf080626c47d985df1ca6348c02f8ac10355017e0f5873b1efa017a2efc0dd04fa395c71e85ab91d211ce7a6872888630e5c06ac96f10321e4c3238aa8819b008c00d827104e609e4062806101ba03342cc810301aa1f047a0896f1d2209f470d40d58036162425f80d50861040e62f827d194d03561ab801b074200041cb80eb08ce03f407d814d02062812066c357074209e42c485a1033a03542ef83c5078227141df84230132033423985ab072e03ac23386491f0e053451545ab9922329449b8c1e88e71f047a085ab08e616ec65245df897e1f042ef8f410b55177e6488ca50d6616ec2018927195116ae3e08f4d0f8e25bc73e8e8f033223a47498403124d12fe39c84be81ab06ac3d98f491ec21cb479f80d5078a24ac25fc35d05670e5c64840d58b120f044e283bf09b20264159847301aa1b12239ce9312de32a2159c3570b4206747968953126e3c1a06ac6190c9203ac65240cd9e5a) (ReplayFast.packedGroup 6 0xbee1ea89cc818b079406241bd8046042407d80f71f420c520c8c02f00c2037406c8191127a24ec2e881bd05f616846ed839d0b0a1e9c3e9883d084a126c25783811bca0e141c988b7188a0a540928a731b75109606c80dd00c200bc0c8893b127a06f417d839d101a1c547a48f3f1bb617442d0858b08ca118426c8467145e379c5d08ddd1f563de41e88d2f150e24e21cec5bd0b76377411d8de685f70364030802f0b16167c00a84871b562c1c1768db5187e0e4c0cf90371b4906f66ef859f1b5d064606c80dd00c200bc0c8898904fa06f46ef85971bfd06f64c481bd1bb60bec2278c4485f706742c5801b000e0494176846708fa014c0ef81a30f061e1c7a087150f7e193c6f28697055e08644b18dba80a7014c027844707390bb609280070036118c23080fb01ee12b417d8527051e0b0428b41bd8b16165c17681a3090e1e0c7be8461160e1c3c41e81ab093638242d8860b14b506460ce80d901ba0184017858b0ba216840c88e011f96121c2308def093606f42c287d307020e4c1b28c4e837b16f42dd89451bf10646030819d0ba2168406c80dd005e162c13e819105da068c0de8f7d035616f42dd86891bf6384427d8fca85db06742c5858703be07ac0f382ed0046076c14c8015090e1184084838f8d0e03ea18ac2fb051d0bb61b28c40832306742e885a10322380c0de81e303ce37020f1c015206d06f60d187830f0e3df43878715035616c42e989928323161c0de8dc100460a940ed81df032106f60f381918cb2068a06acdbd055e37c2066c1e7018b0a540bb406787aa086c1f74057872e067a017c36500ce015c06680d3018a00bc24d80d5037a078c62e838b05d21e240d281a3042e077c0f3819118d1078e2c585890b0e28fc64e8769131a307435b8ca2837b0354066802f095e126c033805701a60314030838d03c60e0417487cb1072210c7b0835f06ba119c1e288890b0a0bb40de819907aa393c68f801304562a9a0dec1bd1326296c3568f250b32393a0c8c5890b0e06420f1c0c501aa0e3402b80cd05d21e240f0c1eb03450646011888681ab033401784af094e019c02b80d3018a018477f8c8f12f20354781888908ce2aea06ac0d3191e3bfc1ab858b0b12161c3558abb08ce118c0548e3b147e3bf421183a10b4e1b941cb869914dd02a634c8394805f019c02b80cd01a60314030858b13721184233802f1dfe323c78180a90dca194438a87c501d502a677e8599072e176471d402f819a034c03389b9018a02a401785bf194500be03080cd01a6019c4dc858b08c2119c02b80c5071a0d7c17487430f821e4c3d188391e9a0e0401780d503c206447948e8d0c9e1a5c10c829112dd064606680d300ce162c230846700ae16ec0c8864f0ca21a5c35a85ed043107867958e8b0b76142c0decf230b32393206ac061019a034c03389b90b161184233805701aa1efc794402f8a7603342c5846108ce03141c6835f0f821c3403080d300ce26e423284f509da11f4198842512ae015c01182af136200bc06a84111b2103562dd80d503230e3c4be40d58c9e194433986b504ed00be7938f2b1b1e347432786510dce02bc0c8802e815316141c582e880f3102c4324067837a019c02b80cd018a0184054876313621adc00f80790b0a2194174840b071a30dc2cc81e080f326c4011801f0ec616242e18167001a035403c821081ab08ac11981e31956396c43a8e948153102443285c307161d0c1bf80a908ce1f2c2cc88891ec20d741e780d5089e0d9461240a98e860dfc23387cb11123d845fa8d2680cf015c06680c50152019c18a843119b2079c0d187831efa3d040d58a690b8608fc2728d1488630f3c49085c306ca10c4156c911055910c6722872919310c562c585890b0e28fc4aa8d0f079e004c49085c31e220ab64b8800280cf02a403080cd00ae03142c585890b0e06f40338a3f0a1e39fa033c5890b0e019c10b82ad055e0c546888d1319b21a641ca8c1b110220aa1cac39703d6068c1a6cb010b690c561e785c112410ab66738e17079e1ca41b28c6680cf0ab46738e17079e06943948a510f12319c1c2872500360494003890700cd0ab61568e3519b10ab615783570b42162c2c383cf055a1e2441c81a51c82390c3df892108ce170c4448e44855b0f3c01187250f8e01a41b0815b08ce118408480f91f4208c414741bd819a2554062418d8b161f1c47340a9819a03142c585890b0e02a451f800f0006008c0c689551cfd063603080c5019a02a42c585890b0e28fc0c6876312aa324c1cb819f1e1e12bc58389b908ce3c4433e835e833f0a54454418d92aa3c32054c061018a015c054818d037a015c0628061033e0a443b18057019a0314030829503ce068c3c487870f8e1c5415684670bf626c2156c64f0d2e08640758c968433162c2c38748837b063413a8291019a162c2c389b10046385c14a8e43095e1a544dc84650e02391426c85c3120106363b180cd018a01840c681bd136200340b382ad003e1ae44aa82331c7d063602b80c500c206340cfc6f70ec6319c4d8801f03c60e5c0f587fc831b079c0bbd01f034502a63b18e4111be26c40069037003e3a040f181e508ce0e5c3d24057819a0314030858b04f209c402b80a902ee06340cf81bd04fa26c40068167031e40dc07a84671d02041c4dc84651e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d20c8c0d701b203740368ddf002a096c06e80d900da377c06b8015005e0dd44f98441032214c419680f68323037406c806d1bbe035c00a802f06ea27cc220832d10d50426220801507be0f8c43581290659035e06c80dd005e01b46ef801506ca312c6f580d7021237d47198ccd0006007c0118d351b8202bc0f488b08213037406c8365189637ac070c3931031035e1b280d901ba01b46ef8363189637ac1c9808f10320d546fa408f8212036406e802f00da377c00a8daf1bd6035c07081a706ea380413e844f1896049400a801b03221f943fa80511a6a05c40ef80ad03462a4c04740e181ae037406c8deb02120e14070856b0ad20e9400d87e502e2061c69a84111261038606c80dd00da377c6d7832f06d6035c6f58109005e0384701839d08ce125c3188e0107321efc625883b03d62b5a1cec01513e603dc1e2853114060fd41f18dff1bea1024556436b81b2037400a839c865f0e1406c80dd005e01b46ef8015023604a409283a518961104197837704fa0daa070c0d901ba36bc0368ddf002a03841528dc103ce29a43c68f7d03460e7613c827d01f60dae24b8e0081c3036406e8daf06ce045c08a8c4b003e008c7fa81eb13da37040ff831b1f7a09cc4b240d781ba03646d78deb021201b46ef8015093603841c283810faa1cb453480d681c3126c06e80d91bd604240368ddf002a00bc1b981a706ea3804233827d01c2195c25885531c061efc41a8f4d1e8220f41c08a69116e0e4c6e08291189604947db40e187b20fb41f58df5199a37fc2de80e0862b03ec15c838e8213036406e806d1bbe00540848f591a69096e2b8812910d5064600f8015024a1f940288187019218c20c6c5b90f4e3d34436410981ba03640368ddf002a090406bd0371b8101b606c80dd00da37ac06b801f0036008c69a8c4b1b8207a42e78109037e022c3d387830f821a4c39c8daf097e0a5c6ff41098f261f4c7ce40d780da173c06e80d91bd60e2c0c6840306fe1f2c3ea8f7d0e5a035c6e0819104b5035e06e80d91bd6063420186b3078a0e2c1bf87cb021200bc7bf8e0301ae096e7d98dae81af37ac06b81eb202e312a06bc6ff1efa0e2c2da81a1104e1a6410b80d71bfd063606e80d91bd60e2c0c687390d661f043e48f611e821c3c3c58fb31b5e06446e09017189607ac1b581aa83230ccc0f384ec831b27fc036410981ba03646f5806d1c0a042420185bf12560f141df410987160dfc35987cb000626c40038013199a312c02f8dae81af0514700406d81ba03646fa88531bd5014e204837e805f036401780dd00a606440368deb0b72225c6fa80618716177a029c053002600bc0c880d901ae11c4036806110b60ba40c68de880c30364030802f0322035c23881090f8e0ba41af8def188e119c5838df1206e067c6de410980da16142dd88170f260364030802f0322035c2388003004608ec6298dc91c1e067c0848e1081af05ec029406d80a6162c2c48587147e06441ab802f01ba03646ff80131bda0e2c1748793102e01b470484af160e0abc23e8dc3021231341b380d704330a44571410983d225bc18a85b481af006c218406d81b20374030802f0b1616242c38053147e381c0c88dff1bda0e2c17485851086205c34c85b50b5e077c0368291052a14dc6e1405380c206441ab80530b41035625e80d70155014e0c8802f01b2145c06a827104320e741578191005e018406c80531b6636ac6da869905d2161440b88430b5e01b6305867880a7035413c85d104320e74011819106ae00bc030858b0b0e036413e89b505d2161440b806d189e001c09282ed08ce11f43a1805303be0daa036c1eb0b6601b423084670c1a1d0a036c49b02120e0403687cb1ec2017c1af8cd108ce096a06ac5d104320e740118191005e01842c580d901aa36cc4da838b0a16113c62740d584320e741578023032200bc2c5858701b203546d58db507161a6417488171072210c2da864f03be119c0ed84610522289206ac191005e036406a851786ca11c61c587cc81ab0e7410c80230376064401780610b160364285847101aa02a4623450b86ae001c09282ed08ce11f43d281df00a511c610c839d004606442c4858705d21e243d181a3034a077c10b81db05221952212c1bd08c10e76017806101ba03647008daf04fa37ac22784fa843300bc06e80d9043237ac0c880dd005e018406c82191c0236bc6e0839d08e211bc13e8b5f16b60e2c0f3842489f70d946254425832203740d187830f123d347a087c703820a5421244dd80361fe2212c38106fe0d7429d842709450e7606e802f00c20364700827d0322079c3d2838b1bd508660c88357005e03641ce8da51b560e2c174879310721094233847d043207044b781df086630fa10cc0d9005e01846d9829104e20a5432782191b6910960c880d9005e36ac030838b05d2210c6d9858b08c22c1c24d876b1b690e76030819101b200bc2c5839d07160ba43c48817084a1184176849b07021f2c7b0835f09ba079c5c184ed84e2068a26ecdc50c123102212c191073a0364030802f07160ba43c9878906ae119c23e84251b8a09f422781a3188211ce0ef84338036001c218c12500a5109629c827106650e7606c8061005e37bc6de827d03ce03340d18df10f061e1c5838f410e2a119c0e0864f062b0a4410cc6970431) (ReplayFast.packedGroup 6 0x1b9475a4657802a121c32b461d802e0a5a162c58f05fa18741a082c51e890bf62c786dd05fa198219fc01f067d12e6222882085fb0bf425c4a0d890e117a504c59108c51ca62638728940f18a47884a05842e1e52501c59b0c6e282c292812287e711fc1f949ff87320cc24fdcfdb14891da61ef876893ef171c1f283db0fde175a4f6c7031d4926fe1b7843b077d0d3634c834c93770fac1cc800b0a8526de1e2882a936b167c355499f8b3e21c24cbc22d0eb51dae3b589da932b18ec438498d89fa160a4c5cc810b7631ea4c3c16b0a31236e1ea88db06b921b6279886c930b0f941ed8330930700bc73145b383d216ca4bece9d1dd2321c775819f1ce125e670f80d91b5125d606d897381ba369a3b6c76d1d1d0c5e01080f2843b0c7c18b833b066e0874106497183be0ad24b3c38b122d22c605788b092b3131c58442c184d2259a07cc2c1058e03e2178c49f074d09362dc8abe848f162c5d1402b848e093401582f1042502962a780a492af00bc67c802f0d22161c2c58589147e335a043c0870fd524e637f8f7d072e07ac3048f8e8273049409c47f78b861eca348c69112ad00fe0f0803f0fbd1a46017893919f625cc4b8896312b200bc67b838b0b16161c3fb87c11e9a1c3c67e8fd3054a077c2da869711461a424b9c02f19e525c60178cf312ae258c0178939071633ec67b86bd88da1af24b1c02f127233ec4b18971005e33f24b8c95706ae00bc2c5869919e60e2c17488170b6a077c0f58719182d25960f58393175a1f7a4b1c2af12b300bc671802f12ae24e40f38cfb19e60e2c4ac87830f82068c3fb835f19ee191c5d686b492b33d040df870f1e9a0e2c1bf86150b65255e4ab802f19e1255e017859719f1252e2b8886a9293119c81a494586ae129c219493d800e25b249dc49b123d24e62ca802f19f124d624d84d90c2d1c663a3843288df0e343a9438988de0e241af464b8e321c6c325467382e219ca490c7890f261aba488c00d15dd133626687ee920f0c644c240ab803e02aa2fec2c105e1128618085fd1fb50de629d8379096e1282068c44501a119a62ca86690c0e23be2338b5491cf0e5c5e548d58d3228d2467c49701f5232e2938982914b10e41e083e50661225620b833091270b1c7d3420b8482082a443c78b16d12206605857e90eb07a4526486d89d60cc241dc27d03c120e60cc81e9072e3f7a09ac39303d21c3c09a483583ca05da104c2a5041104de292813681ab007c06a4521891e1482260c5c11ed50ac626082b08aa708a42a9482b8b862aca413c891112520062e288008afb16fc5994131850a04c225dc0130af90d8e27e8362823f12ec08f4297852e000a0bac59702e908d600b823483ef00240fb4807801e28322acc52511490ca62ac8328900318d4514457d835a15f2122c2450af51ff62e78a8e8ff3086c40947f584ca2bc412843238d460c8a32fc4c70cbd1fc614a8b828ebb11b480146638de6198a2a6c49901f903960728150864f3e641994323864e0c6436c41898a9a0c6c0a7818885f30c8c18b82a6828b18d4379875d0b2a1984162814505f2171411382e705b61b64522832700551fbe29185470661110e2e28b5c828b165437985c50c02051422185c50c551f96208897287f313d4198439f86aa0f641ef83f9073e20c23e6c59707c223dc18387c28f8b18ec23247c393e6201421d86308eef0e2c2ea43138b320e8c1898a4a8e630e4c39846db8e763df47b0803302362352297c2130db614bc3bb47bf8b361e723d4cf7b1ec201a41b0815b15ed11d610d87a885630ac423a89590fdd1ee606e8c5e8f4b35040f28c2e8f47052408a478784fa2b0a3bdce1f01ba38c23b9c63d08c11dae3ec8f4d10151da61ec83308ebb18d42ca8b1081d3000415280e88daf18d42e286d686c700541b14749851a412c218900d0ccd1a362369034863b1a44346831d0f711cd60b38b0288b311640a680f88e5311fc198470194d61efa373c59b0c6e21c236ec5870b1e199a35bc85b0822265a35ac58b021f0e2c08746ad882a0efa355c63d10e10db62cd84850c6e0dbc1b683748d0f126c1b3467d8bae119233cc17d0ce704947f8465d8dba0d8232cc5bd0c2d195e03983748cab0f64318409981320efa327c5c30eb9182e00f8f8a8bf7170c205875c813710fc04d45ed8a5a12620e7c58f0b16076c0db81d9039e06d21dcc5a30771177e27388008bb3151c28445d381ba30b22d8c5bd11dd169e1c58948855717045cc411f8556047a2bdc5c915cd128637c87f1094115462b6854b0aa2117a2a9c22318120b9a268c26306920cec2e6842c883f0c5c0dc81b70576107a150c4d1054115161c5853988160dfa29bc63b08c6118427584a50661145e0008363890e3f2c2c8858b07820d8c1ba43c38aa6155c562436386c6118c22f85910785142e1ea8bb88137026c41044ed8d3228721d9c40d0b820f3c1d944bf8b862252258c2c71f89074600987af036e06e413482e6839f073c0e8865c8863004c541439d84da033a1b5c29512dd0cbe1638202865b11041d2425b8d4a1ebc4674045872601143be4191956a2a5c272410983ce035e3d381ab1e823df427681c0811f0f3c3b9406d81b20374017806d1bbe005404780d706ea27cc0848df503220fd46ff85bd13e60f1400a8375070a37ac5448fb3003e)) (q (ReplayFast.packedGroup 6 0x18f42e287730b25015e0138057116e233c2d08a7b1151233e0138057116e20d62e68b15106a233c44b8dfe919f0e2c1748b6c906b37b441a8dcc916f110c442c885115337ac7008dd103ce0e2c13e8504910b29ec2fa81e707160ba43c98817139626646ea45f5805e3732043cdef0bea373202bcdab0716015c6d883cd1435015e2218db31b4e0a5402b80870d0e30fa433c7291b95210e2de88e0906b0a542de8326900336bc3ffca5114f51f7e6968c431eae33123cec02f1ba91e6606e8dd68f1f03746dc4773805e372a3aecdc10eb336e4394c02f14f51bbe06e8dd28da70794368c29511c11af60f288e08d37119c0a2469782222fb408b467b822e077c377467782f21f42081c5a30205186e3d981ab14721e2c37f8467122a068a2f7c5a31fa5013614681a7009a0d3223bc13b0dca0f143ff865088e7167c31984970e910d7e24f83930fbe2cc44cc434d802e233a196c41104821a6a157ca0f0ff1073e24f89648147127c3ae402791ea009a014c38d0d79009e1b28029014637d401380a98b4618ec58382a5055e1f1434a81cf0b25028e01480a91892028c2cf89951be9073e2a581ce814736fc0518ddc839f1b444f840a39bea00a458384671bd20e343a1835f0f8e161430d89d2805302a40bd80290152009c6fa848715f6283432b834d065900a66fd8c491bba00a46fa8de9071a373c05480270026247c6fc80a308ce3e3c55d81df04f200bc0db40a3804e37d448f8df90152004c01184610ee6073c0ef8aa309d900a66ee8c491bf6373c0138df51b7e0a54051896f1bf2119c014434d8ae215a47fd40a39bd231241c980a3115102a61b28df5015218ec013846108ce31246e78dad004e37d448f84871bf2377413e85ee8207077c7e940a9815237742398103004e11dc6fa41039b5a373c6fd80a91bba11cc6fc827d1bd231240f581e107260d32075c4110ef102a6054901701d502a66e78dfb1b5a31240818df904fa02a223bc12506ce121c04e40eb9b5a37ec6df836501d5040e6fa8027123d03ae62480a31b9e009c6fa891f1bf209f441a40a3852a373a013cdf5095e040c01380a3093637a46fa8dfb01d637e423b8ddd0b3e005c45b88430fa61f7c62481f1003a073c438447781d637e46fd80270936021c6f440eb820637d431b859d01d6377400b879881d7040c05180eb03e210c2075c1030b3a37d431b8de91bf6009c24d8c490f021f2c3e88f61108219ec34b80eb08ce0a3433341039bea12bc6d680a3093637a46fa8dfb0206377423b8df90d322594624800b1b9e00bc43884870b1e06f223bc1031bba36b4051849b1bd237d431b84850b360c544d38c48862b25943c7803e820737ec013849b1bd2040c0438df88207040c0ef8476820737ec24d8dad020631246f48df50912001c18a867688ef37ec24d8dad020631244a28df4862b09e44b641039bd237d44b286991bf218dc23b409d802a0c52013c0a3004e2b6c01380a3093637a46fa8c49013a37e43ef83930f961f447a687d30dfe21043d385b7020637ec31d85a3147e1e72081c69914b628842d7409d9892009c0518df50206168c252809d0b6e1b4c6ee8017090a219c19680e68da737a41c7c49b1fb1040e01380a31bea12b4011810314ce3772081c49b1bd21f7c3e58f610b3a37d47ec80eb08ce1b4c3ce40279bea12bc0818ddd1bd2126c6d682911b9e1d646fc827d007e31240058df51bf61a64256838f0b0e163c01384670e5214f44dd879d8b7237da1c7cde9093636b46e78df904fa00fc6248df50146002c4428487024a0e3a176c48705d91d660818ddd08e71b9c6fa41039b5a373c24d8de91bea0d5c1c58a6f1bf6040c6fc827d094e00fc62484730a0b266458081a2820737d431b849b1bd212b423b8c49020609e4244893c8207373c0178de9093637d431b847718920e2c0818df70da6119c282856310022a8a369c6371416118c0a28a62820737a408186b714c9076e0ed859303be16dc555447787162594369803f206a1a5c6fb827908ce165433340a3893637d46df8a711b9e29cc6ee84771b5a1d646fc8a6b1bd237d445b88430fa6121c05183808eb329cc6ee849b1b7e29c46e784771b5a167c6f487590f3a37d223bcde91bea079c23b8385002a121c017837494e729c46f48dbf093637d41c58b8308ee36b40ef84311bf2021c53547598012005c62487591bb929c66fa8dbf1b9e0a545354a6f895e37d2535c4af1bf529966998f57199525be5ef896e93a703ac4e98ab08ef316fc17587790f65298e292850894af0a145eb4a55893e1d9a529c9731b5d29460178da68fd7126c3f54a4f871616c2524c40d068d231e12088c6946b16f440649ff873627fa517c3c5070a286a38dcc2119120f3c64e40b98e3609f413d80b8945b3efc0e04a2b894e0cc23b2c7651cc528a627084e71ba1289631d84630c221f1236bc3931f922ac22aac6d70aaa20024cdc54b13e11a2e345899b0d291d363a68092943b31ac0f38c5e942b026c7e04a1396761812504ca09152114de31d853709e6118a44aca7115210d1621e88f682eb166c242830b068a0dba039c01500e6121c1a2837080bb165c2e38175040201743014415882a2252180c6030bfe0176180805c80e70054243807306ed21f6275887c867b3f0419e821e9043167c54046dd9d76) (q (ReplayFast.packedGroup 6 0x102404489b1198d078613e8778817337346f7827d0fee1de43c5840d034625c469840879c1e09f42c281ab1eda3df40d181df00460ad469e83b313623352041c40b11d1015e041878f03c2020c05c80571b82094c02b80b903c20aa404341e1810602e46dd8dc91b7a009c2e18824819b102432740b98172020c3c740b9810637043ac80838172015c33680270502020c4b980cd03c2037401281ab1efa1e9c7a081e71bb2373427082211ba623347d587de8443172434941e183563df43d38f4103ce07040df80dd061a2d2c5a38dd518860784110877c819b170c44240838172020c02b802712e618e40668332850302e4041802715be03741408dd885cb18a46e942938916198212bc3f51f0102e604180570cda009c1728daf16b637ac6e881e706da38142e187a703563e5c470870d0e1e3df4186829309f6079c1c981e1006616cc2da84c504ae02e21b6c639019a2b7c6ff8e010b7a09f40d58f7d03c213ea129c63b160e12bc23f847908ca094c2844353941e20ea172c0830d12015a154c5a91f69021e2cd836d0246021c18542538a961a2a043c4ab094a0e942b985088107021c36380870106009c4b988850b8606ac7be8f9303ce068417287a71e82037453488e11056193c5a58b471b9a0c3412982a9078e101c1a985628503037432784091b99021e0418057004e021c6d48ddf1bce18ec2e181e711c20a4458384af08ca266c34a4087804e021c1408dff112e37aa140c0270106021c02b851f004e04f43368b6716c60dbc6f640878106015c3368027010e2d6c5af8e050b860dbc6f540878ba2020c02b80270c762b1c5ca8a510502170c04342819c1e37641408df2810f021c2c288ad05d2258c3b1847086df24ac2b18fd914ba0f1c1e584b5080e128a176c489160d020e04186c705da020c4b980270667173437785bd05f31e9c0d58f411efa1a4a176c08312e6009c17682f908da214c6f742f98b82158c04342ed828a119c2e28b71103d020e4678a7b01061dca13fc27d1555020e0138057010629ec13f851f0a0909fe589827f004d0a061c5839484ff170404381cf88123f8a043ca0f010d020e6d480831b620f3437d8daa810718e42e28a510b25015e04188a90106371c6d28057004e1d646e485c31b7a073c620800b07e6371434c8db904fa1e1c38086e508ce370c0cb851b078a0fc47bb89ff09b212b422f41cf84fe37142cd81ce84ff009c6e487f70f1620ec6dc41cf804e37242e1836d05f20c2a041c027039e020c70888671b690886140827f04a60882041c1cf00ae009c2ee82ed089a020c338895f110a0dbc3d38f4109c220f41b283328ce3009c442859b092e26dc4f9433383fe311c6278333093e079c3388a5a85db17740e78675004e257c1b787a71e820ccc14a82ec86df0dbc36885c3052a1e9c09a8dcc8da30dbc2e186bc8ceb073c2ee80270cea38146e885c303ce1b4233ac1cf07e6015a1b7c1e51bb2383c14a827d02ed0db6242836d06160dbc2a3882c8bbb25cc0e78db7004e170c02b8da7052a17746d98fa311a917761f98dae8bb3165c5ca43f3890a0c2c0918a030bb10ec62e483f507e608cc1d1803d0c0d073e02b80270762073c56f8e0d0bba38242de867510851776066863d116d0bb61b28c42839f015c1d882ed15be0d9446e869901ba37340e78c4285db0ec402b80270da6245406685dd1fc200bc1768dd08bbb17747f0875d0b7a1e9c7a087e918860a5419947e9826a17d23aecc4d0982374a369cadf00ad19d63d9878b03ca1d740d145dd9c0e313c6ea85bd0da5130613e80c488af136424d84c087631ffc52940cd8b2e3f7202bc0cd00ae009c6dd8de51bce170c6d48dcb052a1af462287f70e5a2bcc00c8d2e86b3170c38184090afa187c2ee83b0819b03343cc8057019a009c442881f0b8620343f484e1093e231422b8359105519c63388675134a3dcc4ce488581ba3762066c057004e03347088db51b8e219e2e181091bad210e1b28c50819b015c01380cd1b92170c3d38f4d1b7a0e2c4958539079e34ac48e8cc28fe322346f640cd80ae233c06687f0906b0f344a7413d8b8616f470540cd804e04f42e18df31bb20a540668b8304fa126c48f8e0e900316545ca413d8f4e042409e47f1804e1e364298daa8ecf26c466747418c6e2e52158c2b100651ce624d8766827b1c3c6e681e702791bce1e787388d6b36ac6d88d29079a3d5c5dc8c3e85f3126c1c2880280af015c3a0886700af1ad43cc86b500ae009c3c7897305f20a440f381c10f261e343e98f7d0b4e021a17cc29105f220d40f388431bda127c3f846b580ae0a443798db51b8e380c0f38a7b03821e4c3e987c70d6a37c23aec27d1bad1bce3ae805710021bcc44248ad879e22b248ac63d119f01b46e846f3804e0be437988359b86225c6de46f3906a0be62e686350de6165479c82f88a0b00bc6e94057804e015c6f88db51b8e379428288b78f32380a282cdd70a0a225c70445058c7a0e2c2e284430b2638341cac2e904fa1e247c94057804e015c6d288a91b7a36ec1c5863d1b72225c6e184431b8a1a6413e8505072a077c38c8c4091531e3c6e047f18fe2374a02bc8a900ad179623685e4901f203c2de86ee901f127c40748a9804e207c2d0c49f0be1015e01380571b52377c0f385a11bc216f43688dca8b43) (ReplayFast.packedGroup 6 0x12842d485930a961b1c2e5801901ba11e22d4c54b103d164e250859301ba152c66245938942164c06e85a90a96172c69688e31886079405789210e460e4c01845dd9b960d9423cc4791885176620085b38ace10822d4c0dd0942152c6e6459381ba152c1b285930942372a2c9c54b0b26128628089c505ba139455a8159094205fc46945939a5a310c66281e5149a1e4c2bdc7230a3d152e226836e84b3096417384c30af515161f088f704021b3c57f85fe86df03641b74543882209044f58931052219ca28fc1e911cd0dbe045836e8a0b0e3448b44c583d221721b7c0db1c49022e06c80db01160dbc2e5823b17623a74547840316da0d943e9896b18f112ae3e98920894b0d9461d408b81160f2c06d808b06de172c11d80d9094a006423c8c7888ff259c3c4408b86de11fc26280d901b608ec1b28d670956079c63c8783015e0e4c0459008898b036406d823b19ed12ae3e683651d7a1fe463c447f88fe129606c80db04763a72245c411041511fe1b7836501b6172c23c823b01b231e223cc38d122e2482221c1e511d20e34419436f81b60dba216c7f5042105860b083e9142e0e8c52582330d9e284a212c5b911850fce1b28c7886df08ec174430581b23aaa174c0d91d51072e3e9896a8197009c38e87d301960044002806d1ba236e46e685a313ba375a065c0cb004e00144f7858d110d032e6d3806d0023004401380050196257c2d1858f0b0e0dbc6de842d07e5032e00880050b1e161c013895f019637c4216848a8197009c002801101961414174895f0b1e161c2d28871101a21042c78de71bb610240708703188a008c38c81250396045c7b8849b09b2296c2078de285d3257c0d5858f0b0e10b46de82e9072e07ac49c847885d3163c456854a819700446db80270b8600142c785871b5620942124011804e0014262836f0196163c2c384ab004e0014262836f01960c142d2858f0b0e129438e8f6d081217042c785870d56379401189b1198e02247b8801109b209f417443058b0e150a065c58708fe168c6de838b0b82102437d808f078a0f346618dc304662be41828db90196110c620447f8b4a151428f858f0b8222b423f854b99921dbc62345459b9a147e2e0842c86df009c00284c50a0a147c336844d09f62d2c5a38dcd0b820dba282c505000900463558de10022378a2a1c6ab1bb5147e2c7858709f61292282c1bb0b4913ee2e08108898b163c2c3878d084912ae2d183f2894b21c46e5448b90e2379223fc1ab1efa163c2c3883b072e07ac23cc61b1bdd110e0d58f7d0b1e161c41d839703d6186c6e2442d8716163c2c285630fa6119c230849b101110964388da887e721c46dd436d8fa63db442841db84821b52066c30b08ae048a02bc40f08ae247a023c5c1081216147b887d3123100ee1c6813c802312240a2400580ae001402380110076009c0368d2d06da3762008c1db000b00140368010800b001401d83f3004e015c4af80cc879700547ac43c7821a061c5cd40118076001402b80271bb2375c6e685c30f4e3d247a688450fb60f1c696840b0a72253c3988385078a310c005854300210f1e2e1833305ca10243d8439590ca1d2a1b6ca2913a101e644982048077015c01d8005124618e42ec85cd049e009c01780119b9a34b46e985bd114e0f443d38cc51e9a004429c8fe70726310a01dc00500ae009c01d807900d90d2e15a81c904960a6414f842c85e3161400a87d31eda1d2a03cc02700ae0014394803b8b9a00ec03c8dcd1bae37546e885c10f4e29547a6829105e20724696430d9e9a17043d3407994f60c343f185bd1a5a01e46e6430d8c7a17646e942e992161c020dec48708c2115c7e540cd802a0334243858b13e606f41e2891314190a0634c81eb0b69033600a8487084900160138281000a0ba406e80cd1bb10a0602b830d0b9a093c7e98023054a0a04038430d800a0c3417443338b92008412581c914962e7c10e834a861b015c013830d101e1e62186c0270f3217042c287d305520bc43cb42e9903e0012140cf4b0d2e224c0928204844310343274005919e00140edc08700ad04f63a1837f08ce1f3c23187db0f5902e620587e51ee2126c26c87c481533d344744087895e02a2002c8cf00ae00140438de5004e37c41c58e110b86161449587d3079e14e46698d3b004226c2043c00500ae009c04380b91bce37841108dda8173009c0028087027a015c0ed8281004616147b687c705d2225c3f8863701710ba66f6892b079e1d9a140cdf3112e382a129cb5904960ad41368be30005076e09e8db10b0a1f1c6d58a4f126e1ad46604087800a015c0138253010e379c2e185850fa6376c6e581db055209f4697870108160e9c23386c083b717446f189890e81021e0138057000a094c4af80270b0a1f4c140802303b618dc04382a901720e2c4958539079e26c465942a9804617241258f6f173e0d2a0edc5850fa60a045ca81db0b2a1e72140cdcd071624ac29c83cf1a5a23b466241db84fa00bc38081db08ce0a4439c846084a71e346d44005804e001453d87730a0a225c2fa40058c7a015c01385c50b261dcc2e084430c7a17142c987e30ba216143e982a9050222b43488003000a094a154cdab0a8a34a2140c01d04a711c43d387b30b0a0ba451c870f0f1637bc3048c468443170c01185851eda)))) (q (q (ReplayFast.packedGroup 6 0x175a052c4d90bcd010600d8ff1023204b402080a5096525362dc8a388f0b1e141ae467b80460a9433d85ee928b007c0be897f12c124f61c6818c927313640e341bd837a0054243858b06ee28bc1ba474b8ea21d3c3e787d90e9524c620a8a7c9247125c7c04447890e3e020edc41103b50ef620889e085c700541f18167077a0b8c4d08a8f088e162440247ab8d0a2efc2b487aa82eb0f843c381748017002c711435f83d20d7a005c923001524be1b28c569247384c0458b648ab315645094833872607a4419837e92333f0443588c10ed11a0e23e853682eb05d447b400b9c46384c71085cf00161ddc70f400b9232315c0058fad1a7e1a0c2458e2692330e4c0f483ab0f9a389a48ac3c50275244e4f2833e9217353c4738c6091db171c20a8985077d239e20882410dad238e056833e91bb0f3c05048d5875212aa469c2d50419233e2068a40919b2bcc7e885f291870a5454246f587a220aa32cc3cf10550ca616e84e5156a173432c8fdb05fe1bd419448b981ba370245bc15b027122a63aa8cdc843b21344b082bd043a0a9a452c7270f6522560078a4691171704743487d8b822d12433c5c10b7e3a3242ec5b91595187e3818e8c8a5714ac30f4851879e12fa421ceb519ea10947114841845610b4354483d8b720bea41bc2ad105920d62dc8d18905b0364013482581b23982033c27d0dca019a40fc98d0f35206e14a87e6901f03646db480981b2309a400c4fd081d1b6e0f583970db51ffe06c80108ff3036471147f78c6e12243a4452b8c4e14aa3f8c1b7200a06e23f4c40d13f91f7e1d487de846f08dc01c47df8b862dca3d8c5bd0b863cda3d6c5bd0b863b2230dc1eb072e186a3cec013052d1e6e31b88008ee724e40d5467183be13b2214c3cf0ee50de621483788763067433843738b160ec219ec33d06e50bf62c382fc8f33004c07d405d87c201723afc2c70ebd11ce02684728f2f0f644df478f8b8e2292026c04d08611e3627e88948f0f0f7c43e47738b8628f22fec2630bf902560ce80948a5f173429742d38b160b4a3a4c59d0e911b6606c8e6a8cdb15ac45c436d89ca01b20c8c40d0415025604a836d0db2022c0c8866d0195025604a808b09f70ab4255c0d901950db627d80958ee602543c341cf826a31da04ac095039e007c31e891d0b9a03cc00c8cf10956305a0fecf5718ed073e04a801f01e6022c04a81cf0f1a016431e81bb0b9a07f41b6478d803e03cc74d41cf80b2073c1ab863d012a022c0dd85cd095607f463b47878ee61b640458eb3012a1e1c67b860b039e3a723c3c0950b9a007c36c808b1d66221c3e486f301e63a723b9c773012a1e1c48e8cf28f0f007c2e6801901e631d474c882712420f3c4a6477381163a9a0fec007024a1dcc26881fc8ee70494003843309ba15c426484cf0cf3213443541fd83fa1d7c15d86788db3022c0c8870086530ca436c476b8b8210243a0412b82fa213417f812b098513fe27f8a3111111d9e0f280d68ebb037464d4759879e33e2229c3cf08a51d063d38f711e9a11541c1473989b21c9449781568d5f3d047be86ae86db31cc2e0840906da2482363c5c1115912ae49084ab0f8e1b1a395c9db14361dac3ec838509363d0410c47298b0a1f4c47447238b723272380c0db01951bbe24d8385043112ae25587808dab1aac64846d3855a3242368c6ab1e111aee06e8d888d6b05fc69c421989ba08641b341fb879e07ec0d04095811602540c880ca8d170b742728d591569196616e86bb09c917ce20680ec812b022c345863d012a196435a85f30da203646b0848710e21184583859b093635b46b5869912c91b4631e813d871a04f2363c49b138e217a09ec4090b8204f235ac09501b20d9461646598f3602561b2868b0116025432c86b50c7a079436346b581161a2c1b280950cb2036431e85cd0d6a121c2308b6d093620da35ac1e50d691b3e2cb88708d6b3a6c7a78a4d1f7223a232cc0d90c7a31dc35a8c73090e3f2c438859708c2136432c8c7a812b03641b2808b0d9e079404a8ea68d9f1b3c0f380948d9f036463b409584821034526879306d23db404a814305551b1e526832d0f26126c7b6846509b20aaa360cf611115196624d86588d6b102c7f1469d848217047cb46938db21494351468b81b6254404580db0d1619b406c869303ce14e434ac7d50e5a2932349c39307e51a462de88348d17036c1744675848217043f646718376079450e466d81b23aca330c0dd18ed17d606d89de8bdb03d42f680fa87af0ecc7e88a4c83970ecc2e0872a82ab0d847b183b281430a6c5de8bd2811708ec04581cb02aa058472880a11c7a3d5c1eb8c5e88f30e3448b885a86df0e5c5a140a18396022c0aa81bb08f202820aac08b03961284050c36f1b5d022e04581550a02271449380a10941022e11d81cb011617d40dd847900da06ec23c8dd08beb12840aa45dd84fa3ef20aac5dd0116072c0aa45dd847601b20aac23b1ba1028616e84e5156a028403b81548b27127c35b4479938a0f9c28089e30b960b742728737103609420e5c4790396152e4e2869d00ee2ad20e5c54b12e603742e584790b260d942a585dd151e100c62181cb124117762e583e3078213dc54785f50f85164e2a5881f0b9603742ee44798942152c4b984790796164a2ffc5b91c1116a60f28a1e88f3) (ReplayFast.packedGroup 6 0x26c400c806a882f17042df8f1e8017002c71e42e185920afc0ea404b849600842c6804b08550b3e12580210b9e29fc0a3804b973e0b7c19c833b059e0c6c02540c99d3a3af449b8cf6816f3b9c1708c8680f304044c682a880d705f405b40438086390a02ec913108d010e2df89ce807729fc035817d16b202dc02180c90b1e0ad2008c00b00ba01e400885c10c7a105c01d84191c26006c3958755079e335a20cc5c10c7a105c01d876f03b2335a20bc2ad11a90046005801100f1076620483cf0d6501e620c807882eb263c499407982ea01e469f841116ca297402e407982ea076403c805d107e21f42d0407983b205d402e800b09d20d9403c4345878a10842a781ab0d82117a03cc345082e01e21a2c365068913a60ec817500ba002c27485bf0aa216864a28a5c8aa301740059017082f16fc2e485510b4206ac2c287e51ec2105c24d84fd152223bc22f45a18e5230a22a8c403082225a432244e99c9e353c670841109d2405c63044e9871a23a405787cb0f9e036439d87511b6e00c4049898d105d07661b288f302ea0174274855103b113a62748d4483b3002c2e7823d0f4e3d3447481d88aa3100c20889451f82352461483c510e6216a274ce49127a3172255c5cf0479121604b898e82eb05d420cc40900ba170452e4333871a0f3c50d417989ce179a064c4e902fa12cc2a48b59019210620bac05d02ea2d940bc4307871a0a7e48b8a5882f3388c2e7830682eb1214005801900ba247414f887d1c9e31740ba8e1902f2076c31d821d095505e624d84af0f0239343e8829502f105d6199858f02e90a7e2e4805d0016046420b829f0b091216005805d11e6006448e84851c92317466d854190b61f1c28544858032173c08c8585082f245c1c681d981b230fa0bac8fb178e3934166870307161844480405d80160174156897900ba002c0de800b00230ab411d87f90021048e2e7812281ab173c2a0405d801601741d481751c3e1ffc02e80d502ea38e400585c103b202e46a041d981aa14cc00540d580ba05d470f8e391c6e03546a0807f1c2a405c0708c5881ab102470f8e3705a236a40be8019123a02dc70a821d052a126c20b40b7803e092c05b8b5901aa10fc0ec858d059501ae0be8f59016e2d6421f806b083213d48054175837a002a02ec05d02ea38bc344800a82eb017400585cf0a8205d4242454189fa289202ec54100ba38bc7118e4f1c9a0f2c0798d450046252202ec00b02ea017471c8d410b7e10441b2873118b1150600585411c5e388c7278e4d1c9200bc38180f3090e1b9c438801f0aa227cc7258591039a251460286e51541150600585cf02ea08f4242c9790837005424380f30f0e145c20d84f30ffa24620bac3cb1c3e036408c8da880bb05d402e430b8c6e1e6c2c184eb09e61bb4476423d89fa25a454884390842159c1e18363040b054c0b384008247166c242812306161e1c3cb84f3145504062e780210856092c1a58fa5173e263416f833906760b3c18d8205047a03045ac4041980e14ba005c00b008215046a381011c8e170420885a0820338940808d470822395c2df85a186ca1ca462f4541808216842a0894501ba388c2eac5c10e811686020800b01ba2d942d045a3871a17522d0cd3f0413104452e41dd8b46008c104811711260772095c5cf02550af623682fa853f16fc407412b84660fa452587f5155d031e10f883108721762020c0410016031c00f8e250202391c2e08585071603843e38bf51152317a080c54b1169031e020800b0202391c71280c70956002c72b85bf081205f414f82ff0b0a1f4c40588e90936317c4b0812b053a0a8c25e821104d60b9a14fc5c9112e3942063c0410016040472384091cae389472a8869019605f40638e1b052a0a7c17f8745082e126c4b0884d043a0af42618a4a882f19dc405429f8b921d12063c17d1c8e002c2748b59087e10642a7854912c21dc414f829905aa0b9c12280c71ca2317c1e689248203173c72b85bf0b0a245c1c6801918bd0106005804101ba214c7114055830e040420c843b00a901062e7800b01ba0104709808b16ca0c1e2c28917071a006462b40418a82173c1258b9f1f4a10ac0208b6f05320b7c173817d04d62d62020c5cf04962e7c7d2842b049e29fc20b81d505be09a419c831b00820812005c3071c3e0c1c712830700160f2c69f85a11c26239c49745a18a82388c2d0869f1c5115062a5897480173894005887d1c56388c270854080170ea40f1800a91ef1734215824b05b62e4412c452f8a5e18d47dd407998ba01e470c469f934e008c2d182a51e9617347bf85970bde01c41028ab505ba3e2c1a089fa868b242c70e407991ce3512038c5a3054a01c42f780231e9601e434b430781ba38c41b28c5f0796351c0f188e71c35017647b830700ba0d1421043378b9e0cdc1a18251173d0a4e2cd86330d3e0a4a4a2c409082235122a5c54b0941105e2748417128921a672b8e5510d2391a4a4c07f1c311e361c581c68a67007c2578533160d076e1c681c78f4e3d341c089c91471029605281c680ff2bcc03f81da8ddb11ec376461189b2184201dc4090076315a308ca3b08c512ce518846282d31844232412d89362522085c4fd1362059c46c81530786042c26b878c81d312bc0748b06823313f4518900b11b2117c23181690b22)) (q (ReplayFast.packedGroup 6 0x405c63a85cf1ac633cc05780e909fa25a45488439078a05a4392842100ca0f0c0ad815281d3405c63a8d6319e63ac420d80e91d3107263db8d37031d05a652c8eb0814304340038ea91052358c75880a11d4e02b67a7864e8143008c0798e991ac626c480b8cf318ea02bc05083c507aa3f0410f8eab080613e412284211102033c57f843b1122227c056861311410436003810d1b0e036469880dd1afe008c4d88cbb109e36145908b2501e635c42df8a590e061f1c7b68f491e7e05a46be83cf1ea222b45208bf506c2136c31b83791b062a141d782750c861b0a0b4c4fd0b9e20c405e8a250b06100c6c181e11b0904361b2810d02d2001c0e481d50dee170c0f985c3081a078c12981fd03a6103a129c5c306a507f66888a411dad07ee04487e108e907ce60d802301e6233c64141d5991e008c07989b11da203a468541c99e06008c07989b11db6072c68a416986ca03740868efb000e3c2c2e1802301e63b4c42c8a411a1a055c1a38f0482af00342e4824504660e8c48889870d7102f631b81690179043637b810c82ab1c0c2df8620821b055406e81571a1a405c0f18c1b1a0207ac2df89b306a6255c0868d1082af055406e901703c603640ab8023039209f40ea85bf084a06ac39d829b188e324c40f8c9483ab173c6ed8ed7103e08f20e4c5cf039216fc0d5873b0536311c06a8969131a325c201877883930eb4641415799223b4c074c5bf01d1055606e80071e1634542e781551db6055c80b8c9882af028406c83c5152237ca0aac0d906c637ca081c4d5074903a6452829a815b0a6c057874c814f16ec0f583970b0a1ecc0d587c70f161bfc2f040518b7e1704651404b8a52126200ec5cb0a0227146fe8156800f01440f1804b1d52358c7108e99014e31d43b78cf3003a08ec0038ea6814f08ec75388dd0dee33ca025ce991ac6029c753804b015a31d406d8dcd1e9e03a452f83471d5503a6272823f0c6a33cc19483b30ac21f64118884513ea3aaa056c6351c42036c6e68ab5042e1bdc6798329020607ea025cea71d5a11b40568c7500961dbc67940ad88da3a9c06d8dcd156a085c37b8cf3079e19743ca40a78a9620a203cc0d91b5501460f1807900a2037437b8d0c80a301e406c80dd1bd63b4c6bf854b156a008c77d8217079e17cc00387d7056e1b4a003c125000e0f3c2e0840d0766023c3eb83851ef63d840288361015a119c45b806480f3036402ac2ad0476032a025c3cf02a900ee035802101d229fa010c03b00f20ea42e6824b0422085c02a81fd0042388463a85c11515011614c81d4804300440fe8079075200ec02a824b0b9a084410b806b14fe2e7c31e802103e6012c525871d1eda01144ed8c17079e31ca025c5c10096288c2c280a70fa61f1c7b68403111a07220f9c03b00d61f8c35540558496291416d85cd04222e7c53f802103e6075447b8a2316b2015405341c998e6061e448837e808b1024022404b98f604f474f403b80d601e41d4803b0095043631b861a809701ac53f8079075200840258253069607240c3810d0b222e6a0fec06b00f20ea41624101871a2fd203cc10100f207f4154806b1c463a9c2e2863d0fc6092c108821710e2006474d8c7703b601143068b1c855301ac03c87ff00d613fc0fec10100f201ac1548a7f0076012a03cc06b047601e4167410180d60ad431e81fd02020f1c75a8eb911d61bfc3f186990c5216bc1b28871104d0ad60fe8101062e09347a487b31e7e1e2c15a8ebb1d721b7438186c3059a092c215820d0b1a085c4b881a0856b09343d9878b04fa092c0d281a3042e077c108858d056907f60fe81011d6e01ac162c03b0ffd0406035823b020107f60fe836c825b0e344dc812d111107f603582c505fa125475a863705c23a6c3f188430b72186c0fe4495858a0bf4035895b0ffd0f1e27d806a86db0b1417e8317802238ea17ec23b00d50b86373806a858b01ac17084890b0e18dc2318461058a149450542c58b0e18dc16242e180d618dc170806b00420724129803b078d0b86080806a858b0bf416286a10d0109668098bd2800b036400240a38b823c6a035c0a3001601ac2e6824b0422085c21582db049e008453f854504b2125417080f306da3b047548e9d1d7e0e2c34c800707420c5c63c89d70c2a2c722a2c24b00d629fc051800b0b9a084410b8b9f0042288c05384030a8a0db47548ebd062e3a741c586290b721d5446d8cf686db092c1b645a18b8216e478c45458042092c03585cd04222e7c53f8a23014e100c051800b042e13947d6806d062f31e40228ea88147028c12585a100d6139418b88290e02092c2e68211042e093c00880dd1d4611fc47b8c7e8147092c03584e5014620a224ac24b0b9a10ac16d825905c20d2c2c787e30929028e125806b09ca028c38044958512198a051c06b0b42125406e824b09ca17343f1842b048a151406d8dcb01463752308c5c1176917662e087228b43092c03584e510520084125806b0b9a08445cf8a7f1446029c2728403042e004400c804501ba154606d8c4289d30d4c6434495828a123c24a88ed09ee24c223fc47f0ef90ba64f68ea280d71544035802109d2032c4d8841701e617641748f490fb616822ecc4171e163c7c69289531dd9168606c81951d651546274806b0e0113a603582ce8833036c442406b8042) (q (ReplayFast.packedGroup 6 0x1c4008c330dce35cc1c6812d038e07162df8d9082c7017c01f800703c603746c485cf0a9630d40e48d7480bf023c003805f00ae058a0b9c40b10c6212a090c5f10242179a0b1c08f00be00fc003802f055a20040b1893b0fc9058e31b8ca3123e12240ea40eb8b2a140449381c50aa9017e01f808f000e017c06e81e301d604762c287d3082225aa075c209190d017e08e80dd082e183c41f816301d605cc1c684110b7e094c69287cb00be1aca0b9c5bf1951058e06e860f082e0f84491411d805e037431a854b0dee16840e2832881df0e0424d867a81d716fc776408f81d6023c08e803f000e058c0b9827d02c600bc07787df03563df40d282171e92279c3ed81ab0e1610242f885e713b6126c26c83c50f8a119422f859108ce0844328823f0dc6178c31286071b3e1c0c6ce4173855a368c2e1802301e626c46bc8953197d058e6198d8d056a074c6c840eb800e078404780eb04fa17042f385f103561e9c26c849b1efa3d3422f81a30a72119c2d6853c81df26e424d85f081d7001c0f0803f011e04740998055039a170420581330bce16147ba84d90a221f4c7b6880b0a72126c29a84b7085e117c3e284650b1e06f40f982b104a62f3c5e88ef50aca008c43c80eb0e061cf4001817304f603bc0b1890e8563322c01183b31362308a14fc3f914190786003803f023a023c0f0829f05610ad6099805485630ab401180f3190a10440288a5c83c3327c01182ad01e63ca477084110b55023e003811d011e1aec051c0dd186a008c0798d75071a2062047c03f000e078c06e82b1011e09f4051840b0b82254c7ba81ab0b0a0f147be87d3034a094c10b825f183d028e2e084e8811f001c15881e301ba04740f08ee90816028c04786f71a450ac606e811d000e3c6c64d829f84fa113a037c06f04a50a6e69080af194909162e08990823b00fc122811c8153100c0544281871a13f442f835d08ce0f14504424589fa08ec255821f04622cf412284fd0b9e10e4418898d01a6008c31588f9084218041e1820702b107ee1e2840311f904760f1803f000e047406e8d75186a173c0b881c9860e366208ec1fb04fa07240f1800701ba0a0406e844f023a32a2140ceed0b7e13a20fdc1c903c6001c06e864d1dd23cc42e78306815302a43e041c9807e05c60b889e3094105c625089c507ce249c28085cb01760b7439b86a30611055e31d81da8287247c49a840e8247102c1c68774821b3adc759846f1d3501c61f08446807f0434003803f1a5a310c06585cf028601c46e881231b9607ac48d872708220a6c59a8cc5107e0b92038c10d007e001c69680cb0b9e050c0f18dcb18860e3401180711362375c24f8411031a0a7c81a8dd30d3607220a1c007021a00fc62180cb028637440ab8dcb0b9e08ec1838dd882af106c06541439baa34b40f18dcb071a1d4c09ec7c11e9a094a01fc10d000e00fc61681570286359406d8d670c6e033409e8d6082af001c0868c2d1ad6050c6b280db1ace055c4bd8d610046021c4d88d6d196e2fd43e0870f0501055e08680070286359406d81bd1acd050e0868007185a173c06d8d670836358411d83071add00fe0868007007e050c0f1815700ae31dc74d891f0046126c4d88cf502e21e020abc0db1d663a7463c838d081617042d88743011e3af42338cf7028a055a0a1c03f000e04340fd81e308220ac42e082b5028618f42f3858509ce1f4c1298ea48287104415885c1056a04f401189b1028633c215acc73004626c45208c168563104463b8eb71d360ac41c687cb0e863df437f8608856331dc1298e9a8287161405785e706d2050c048428187260a020fdc10d03f6036c74e8eb3000e31e4154c30d04a507ee086800701b631e4759840b002a008c7c58cf7015e07ec75e8597081617043a580910286179a13ac5b70b22076a01fc007021a09d432081e3056a18dc15482cf1122113420882530e861f2c233873b1ec211841ae849b0a2a07ac158803e8553173c0868007055231ca15ac1e30b9e001c08682b501b63a741c6802313620a7c20882531d861d0c3e584671ec2051406442b581b631e213ac10d000e09d415b841b058a0b3c1c685cf05690b3e11d8ea514b210440c3c7d3030d0b1611d85cf1d420c1c76642b7800e043413a85cf03c6036c75f8e9d071a0ad620885050e861e2440b860884eb173c13a8c7301b631e4154c23b1902209c14f427581b6106c63c4253882223a2086c023021907f62c4859110e107ce77b88e9195d0786653838d1dd1043600380d90196173c036823b083604346138ab70b4634ba086c06d083626c411d85cf0822043401781c90b7e168c0e98de3123e122431b81d589360c520e9c5bf06a5072666a8de711d205c63e5873b0535043654f877718890286651838d1dc9010e20589c0800f405c05080071a86043471d81c90046316c7228e21081a03cc71680dd1c7a26c466c80af079e0ecc3ec87d70fba1d3c7bd88550122024c3ca806502e208fc10b815b041a054c42782cd09b2010a086c0a1021a38f40e480230b9e13f421c8969000610841e1854f02a603bc22f41c9814205a64828daa821b02843bf40e9801a0722050c0a1021a358c00380e90dee33cc80b8c751d4e3ac47a781fb1d56074c74c83b31eda05a20e9c5c3002a121c50c851a81d3028408680070dee) (ReplayFast.packedGroup 6 0xd941ca80e1021e17ec2e940e181c200547ac82aa872b079c00a8f59075a00547ac80e107290eb634e8c3c855713842e18f490fb60aac4bb43959b0e19d464c439181ba32021b9c12701f50db677e85bb1e050d4e4168ea6865f0374764432982a2056407880e3086a045218bc0dd1d690b962cf801505c90c5606e82b781b6374a158cf5902d102b600a80ad05523d640dd82fd056e0df410b8355078a0ac409d830d8a1a3652172c2e51ecd0ac61588d9885fb013413d42b787960ada172c75f0fe10ade15b8d891afe038435842b7879617442af82b10ca60d9406e84e11ad630b437a89f90fe632dc166823f1fc90ad67c28cba856303746b742a9879605a2056c1bb010a05a42cf82b50552013431f80ad04e3169455e40ad8552013400a82b7015a0bf42dd859f0652264406e8270815b0bf42dd859f132202b2154c5d1037609ec17283a906aa0df41e28217056216ec18482a9061a0a9406e819f19510c3606e8f3286133ac464081631d9a0d7c76142b1856204ec3d38f4d0e1a3d0409a830906d603746534309995a20cc78941359d5a3b2c09a8c7c85630ac43d38f4d0e1a3d04184836b01ba32a2184ccb110663c5a172c2b70b7606ec13d87a71e9a1c347a08309039e21fc17281350eb90b964198ca0839f3a9c0e78eb8856f0c5c186427ba09610c413d8269065d0ad60428169056a0adc0dd84730b3e00543d7831503ee295c17382e506aa0e7c5b78c0b067a1a3c2b4868485cb005424582e51dfd0d362458ea6862b0c541aa837d06970f141a2c21713d10c562dd87a71e820b9418a4141867a05044f9849313fd0cf600a83df07b227fc44742b5856e0cf41a2835506fa0f1410b85d1056a17447a487130bd2122c503434589163c0a19ec48b1d610ade15b8316865316f42cf8991015a037478342b78b3e00540dd84730b7a0ada18bc5bd0b3e00544c882a51d610c5643a8c9e85fb0c3417e82e501ba3ada186cf1f01ba3aea184c59f002a0ada17ec2e51e350ba627c82d902b10b962cf8a01118e1c540ef82e1836e06d413c821708ed0b3e11182c585b20b9a15bc991002a02b406e8f0704e316ec3d38845146a1c540cc8f6d0b3e021442c82410fce104c1388476815b0ea40568ea8856b037430742b18b3e3aec64085cf06aa0df42b78f49078a085c67f87110f290aa606e8f30854b037478542938ad20a4a140c63706e509ee146834c84bb00343db423780d6386a01dc03b000d0086010800680d701ac003416982d200446a1416982d2004411b8e3c84a7159c33642218b2e088211bc0110efd057e4d8815f07ea059c03d823704bd08861f8849313e508262dd82fa83f70cf432a837483e7102c7b841e3922a3f020eec3630835067e1c9819e82d3001c00881dd03c6390c06a816883c7385c0458e45103638820eec01103ba3884156807883bb004471d80071c2e39142e18f490f4e1d447a087e710ea1fa4148867318b5075624f80a30fca328a087cc31191e088464c403f8f921f540874007800e00fc00841d38b7216fc69341c98c6e29820e2c7df0389061e2e0886082e318dc0e3413d9e9a0ef2096c40b011104761ea813a807f405c01f410d84ba0cc2077ceb70b863b32075c40b1e921e9c3ed8f4d0729037e2e081d28173170410440a987a2229a03ac8f51d65017e2dc8ec4807f00fc1d4800700be01d46168f3b0b82078c3948d60807f017c03a8d65007e001c02f8075185a02e427e836312f635840548281047a1f042c88f4d1146119205cc00700be01d401f8c2d1ace078c4bd8d61021a35bc2df81ab0f4e231439d8f4d01de35b203ac00700ea102c06f81e300be00fc075811d0246011c2e081431d4a170420581731eea21947b8884b0f4e02e42c883c509b2126c42282e90a56117a08ec007007e017c0f180df00ea03ac154811c82471704394411d881607ca075c76b18f2213c639876b18f217042058c7f055a32041758953047e292c60b4075807e01d406f81e3000e017c075811d071a02a47a782530e861f4c233888903a61612054c5c7050202a44b4411d800e061c08e40eb807e31cc63b82830b8e13f40758969068a2a42086c92703f6271203ac0df03c6017c01f800702e201d40378075000e3a7420885850fa60e0c4f0849b02463a8a03ac0070b6e061c1c6810d0b2a01d40e9812d078a04f41ae412d877e0f0427c8421087a180c10b847e80eb05140968074821b0e3408684110b7e1d0c43b8ecc821b0e3409688e90f963d843c2810c830f3a6c2df883f09423a920b8c03f000e31dc63c80eb082216143e989e1070631fc24d8123854a08c40ee40eb839203ac0b840df83c6001c02f803f030e07542e0840b04f6037c3948e9e81bf1134205813302462e945d482ad1d4a1f947b8818d09b6137c25b839101be1be213dcc73112e31ea0eac5c10816075413d85d51d7909ee205812303e7175474e41e181a6263455e418783c6017c00381f3082209ec0f0818704f731ec413818c83e7078c02f803f03e6001c096854b1d363ad449283d50dee33d2104c5b91d6907ce2a58c76830f061c2c241e18b6e09342df8ea508f23b220eac5d518f1074e2df8eba839316fc64041639d9e16ec763412d8806249c7a740a38b82023e205874080bf04b402f808f000e015c051412d811e058c31b803f00be))))) (q (q (q (ReplayFast.packedGroup 6 0xd942688203003a1d7a05bc0dd0026039c14b804f809a3b9c2de80b703be07a4643801b024a060c26e8433009e35d426785710992030433c40b7809a3b9c2de88e1052217c434380b681cf013406e801303763b7414b8f5906ca321c1c9897d005e039a00ec2dd003906463af820281f307e417340e78f5e03e40bb85cd0ade18e400980e700a606dc25887f083071e9c7a085850fa6212c377853882ef1ebc0fb8a5705cd03e631c85cd05b61c2407c414b8d2a3e720a0c17d003e044209fceff1dfa0af46854139879e276a098c2a3177d03e634986e0815335c47688ed51db234041e888cc81130364625407581b2376a029c5cb0a02271449384390842155c2b38204809b014c04a804d0d56167c154404d80a6025402680751c7a014c04a877e809b02240268075002a0a5c1aa837d06963aaa044c0151eb2013403a80151ac63cec10582971d5501b626c8f84809b00547ac861d00a601340dd813100d9013603a8053009a0d9404480dd1df616f478240898b3e1e9c7a080dd0da20dac36a404d802a3d6404480530376013407c806c8113014c2cf8807002a0a5c029859f0f5e06ec0268075002a18447a487db01520f2c09c80db1a1a3c1442c8088827306ec09c84e5156a098409f41399a6206446f640a990fe01d61e58053012a05a42cf88070376014c04a8169009a01d400a80a905ba2ad414b8131042e04e465b8d691aca16f47c283d10e72161209cc1bb002a014c04a81690b3e01d402682970f5e2ad4111813f026202a41228eb91d66164c75a40f98f9a03e2026c635009902a603a8053012a05a42cf801503761ebc55a8297044604fc09880a906ca04e2098c5010d1502a60dd801500a602540b4859f00ea1ebc14b8ab5044604fc272823f06ca04c420580dd0dae32940548c1e827f13942e686390d1609447fb83228273037409c413181ba3c7478d819f193503e64e283d902621084493404d892e01343a4407580a602540b4859f002a01d42e58355052e0df411180f914ae05044ae855309ee14ba07cc07500a602540b48015052e01b40dd827b01f2052c6b38d6b027e30b20a5c8e7091631ea09ccc350272365a0a0c59f028104c631c856709ee1c1c47840f988e618e42cf801506aa0a5c1be839f07b210740738f670fe20b2415d80f90d1e1c1c31840e7850a039a03ac13100da01d209fc35f1ad901d62e080748273067c6ca413180da014c04a816900ea27642cf82f081cf039c0da84d10405039e2e682230aa6257447240ad838206fc148823f0655027606e80b880a7014c04e80ad01c3167c0fe856e815b027400a8053090e039c0568afb08820e942b880e1052e0ff2081c36d0b7a170c78840e1890e00543c3836301c221aa056c053013a121c0738afb088200540568297090e040a056c053013a167c57d833d095a02b2081c3fd0a6204e2070c487002a040c32b837506e2162c2668fca815b005424380ad0cae28341cd886c815b0e641ec8370813b005415880151eb202b41d480530dce121c00a80e10d9e0a04110844707d6065c1b283a50ad2236409484c9013a1422070c0ad0752014c09f86e7090e00540dd836503fe052c070858b0f4e11847e5849b1ee6108c017813502623abc63a8eab1d621a640f286e5135504c63d38f4d01d60e041c98c2c815b00547ac80530dce121c00a81dd015a1b3c1408221088e0fac0cb8365074a15a446c812909923fec04ec09d022a03dc1188fcc815b014c37381dd027e0d9409880ad0b761e9c0e7802f0297121c00a837706ea11041d285710ad2236409484c907fa09747fd413f8d12014a070c5bd01c104c67958ca31d76130479440e18b861eb43d88cab09823cd2056ceb51e4232742608f2280a706ec02982fd002a3d64029819d015a167c00a80e10c3a04c478c8f2f1b26170c4c88f04826304fc029819d015a04c209fc05301c20674056865b062e17ec197413181ba3aaa070c05306aa0df411183d9073e167c3d78015027e03840fd84210ed218c426a883102621e6407b82e7029a052c5b7832881c31ebc07084f903020b9c0ac8285024e107c08a413f80a600541aa83e303760df40bb822307be0e7c2e7859f0f5e05bc17282850aa60b9c5b7813f091a04a407b417786aa0df4111839f0b9e167c3d78a57067a154c173856916de04fa070c18305d1014e07080530f9a0aa42e7860f05f1038600a8f5901c105762df8ec8827f1a14347863f04e103861b2805305521f3406e80e110de262c2dc81e5118e3b22070c5cf05f1014e02980e1055204fc20b81091d6504fe1b281a71302110424b859b002a3d6413f8633074a15c426484d505264044290815d027e0c0c13c85c904ae05bc0f3817704260a443d1427f81ba09fa155cc3300fe328213fcc771d4e359475c81e5093e0cb2087c02b0421014e070810f082e26041e281a7070a00547ac8f490f4e1f6c7a685f300a635fa087c981078a20ac00a8f5913020f140d383850b823d243d387db1e9a17cc0298d8681c30aa400a8f5901c2043c20b8d8904821fb436f410f81c20aa41b280151eb2043c33080151eb2079415581c51aca09fc6c642ab83ca231a087cf291d76364465182410bb9038600a8f590552038420b8365021e30d41d8869c821f07943d98f970f1609046ca883b1acd038600a8f590552) (ReplayFast.packedGroup 6 0x75419c82c70aea09441d0862d01f603d410a844b091e14b40a6814906620e3c2ad41d5803a004c14b824d036e077c10541d38376004c0dc81b704d2013413081d306720b1c12880f5029a08520e9c013036e077c3d7819703a629da0cfc013027a225402f801d0c7e0a5c0dd85a5157a09340ea413f802604f40db81df03720a5c3d7801d0b6e16442e7813f14660814160413f8b9e16dc009813d112a0a5c02f801d03a904f60098297003a0a3409e813f0ade03747568cf31d563ac42368208827f004c14b828d027a1ebc14285b70b9e067c17382d902fe34e409f80dd03ed075606e81d4827b09c42b78013051a0a5c02f801d01ba04f40ff81d4827b07ec2d187a718fe04f461642718b6e173c06e8f3b14b9075603e81f71d7201bc0ea425784ae2cfa130c831043e10e42d98c0c84af18bc59385731ff22fba02fc36500bd08e616f831b015702ac25e843f0595017e0098f5900bd065e10a82cf042104c611182e6817f3e94167814680bf01340dd805f017e161c2c4858b0b3a004c0cb8131044606c41318210832f0a7409380fb054217b2098c203036208a42a9813105cd02fe02f801d002606e41168197039e06ec00e8013037208b405f81ff0f5e004c0dc81b7112a01340e982c7057603ec07a85ed0a5a15e44ac8c0d1f9a087a0e9c013037208b410b81b703be225400e81d105b205fc43781d3028e054411f815b037e1e4c392806301ba02bc4c5419780be065c00981b7112a06e40dd82690321065e0dd801d0026017c0dc822d017e06dc026819706720b2416382bb01f617b42b484c70afe1a3a0cbc197002606dc0ef801d04170744102c2d91f2e238411f829102fe05640a888cb0655065e00981b703be01340cb82c7057603ec07a85ed1f2e256411f8149028d065e00981b703be074416c8a77028d017e00e828d050a017c0cb85870b12162c2cc81af049a1e9c7a08211042608fc7ae8204832f017c0cb801d01ba037a0ffc2970499065e02f828d03fe20a40cb808f811e23d20ffc05f05160a1400e819f05ce0a8c0b2419f80260a5c11181b503be09b44c780dd03fd05960bf82d902b2054429380e30a06151c08a405f850a0a3400e8013009a0a5c0b285870b1606bc5be8fa5047e081414881c30f263d043e387a701ba017c0cf898a840b1eac18e41658026000c14b85cf0ade0eec10b8165017600740fdc5cf00260a5c06e85b918f60c1c76441cf839e10620fcc5b91955073e2dd831482cb0a1414585cf0026000c1dd822305ce154c10b856f052e0a3400e81650177037405d41658f4e3d345b785cf039e07e434781650d0a062c4a541f9893626bc37441cf82fe0b640a880e3071e04520cbc5850f8e03740cb40bf851a10c4825859d002618cc05f419f91221d4a0cbcc2d1ad611bc6b140c980260d0c1a0828b047224b205fc7f10e920b2405f40a3809a3a6a01fc0c91d51007600e823b007d011e65d82fb1b0100fe051803f0b32007402680471d323a9c4aa8eaa8147065c01f80470716166400e863d0172071a023c02f007f0134403803f008e3a647538cf30166072c6b14047807e007415680b30aba00741568a7b105a06ec2d2893913a100fe00e80a3032e011c403863d19ea02cc6b2838b007e1c9c28f854318ed065e051801d0c7a01340908e9a8147007431e8121106e0072027cf591af90076027801d01463aa2073ca050775028e026804f003a3a740518013052e3af42e585b90b460fca051c04d009e007474e8eb30146166475e83cd0b7a3d242c287db0f8e2f4c63c8ea90d2203247ab8d668147013c00e804d1d3a3acc4038cf7079e3acc75485c1109101f60cf8d68809f004c7ac804e80a73aac1b78c74809f013c0e7801d00a61a9c41486a70b3a004c14b85cd0376028c115842d01ce01f47628d69078a11b41ad90311f39039e2458d6b071611b44a640a3856e208c0514053803a073c009804f052e201c2e680030776085c02980bb99e60c847554053809a014c18a83210147122c65b404f839e173400e8013009a013c14b80a30b3a039c05d822b042208fc26182850172270a051c013052e013440380a301ce412c1468217032e33cc75583cf0b7a1ea40d54197809a225c67c871f0d660e2c18a840311c62052073c0a301ce3aac2f28eac81cf225c67c871f0df5028e7538eb519ea0f5405c892a809f073c00e81fb0b32039c02781971ac5013e2cc804f04562ad40518eab08d63732027c04f03f2251c75540e78b32039a0fdc1cf003a004c14b81fa83ff3cec0ff83471ad20f5c67c41ff9d4e359467a88b118ed07ee403804d01ce07e47558d6919f21c7c4a341f98b7a07e444b8d6283f3023c2298cf283ef02e479d8f75068e1d620eecea713c23ae20e7c01d002601340e7801d009a3a640098297009a122c74f41cf9eb235820cfcd6b0bca35920cbc8971ad1060e1c5818319f6131463e4183871611b434689d3093e31fa0a5cfd90b4e126c1b38c7e81cf3ad41a68d64816f3a646b0883318e5013e1e683cf12ad007606e801d00260a5c782804d1da60d941b78c90803b007405b88ff01ba004c429804e803b02dc21881df11fe29d406e8013009a06ec00e80e71db902de0098297016e0374009814b03d23d641b28ca5091630d20a5c01301cf039c7ac814b1b25039e1c583aa803b)) (q (ReplayFast.packedGroup 6 0x6c00982970f5e12ac00e811d05b202fc0bf80a902b2054426c84f50ada013c2058617076e126c3ec8f41015a077c0db80f101c6118408a8591063e065a027cee500fe3b8a023c069008e023c034801d0376006c3fb804700261fc4027806f0b6e03942af406f808e15740238162809f004c034801d008e0a5c437858502961572023c04d00360e8400e8013052e03e4027802908ce12ac2af8563008d013e00d801301f20a5c3d7804d009e12ac0e682e707f60432034c06f00d2023e5e6807c80d301bc0dd801b0fee007400987f1019216dc2b7808f01ca036409e8069020503962b78013045a03bc046408f819216dc0dd80130fe201bc00d87af003a1474111855305ce2dbc080812d011d032603781bb00361fdc3d7801d0026039408780fb0406023406440fb8676088c16f81b504c6083c06440e580de03943d38f4d01b211c407d40e58376004c3f8806f00361ebc00e85cf0a3a154c11182e716de04043d980e50b0904062578b0703161a3a037c01b003a004c08e801b0026013414b80f90742060c037801b002603e414b804d07421ebc25581cd07f6043417380bf020101be00d8013009a0a5c07c83a100de060e1a48285024e00a40678165836e11f424182bb09560fec0b283310c5a235a0b2c4ad03020452037c01b002603e414b804d07421ebc25583fb039a043417380bf00dd0436009800301f2088c0da83bb073a09bc2c8844b0bf21d1c08641638b0a3db400e8163184e30cc0ca8c3c82c721ec394414b8b9e1414404404f8036004c14b80f905b205fc0ac84d909fa052c02782b51b01052e00987af003a006c05f82d902fe056427a856d09fa13640a8811d1e923cfc2c28f6d0f4e21143d9872d052e02b40ef81b701c6052c6198c3d094a0d6461b414b85b205fc0ac827503b6065c22e831f022905266f985bb1bd9023e00e85bf011d04f601385c318a501a60138ab9081601a2096c01d00260a5c096813181b22a7a096c5b70a0a1e4c06c8af30bfd04762db8297047a07fa087c2970b9e15bc28e821701b237bc6f68df3023a3322080c01b01f20b643d9817f0e5a056427e8af31e02072c68940fb8a72009a072c72d0b9e141457980d918a101be00d801d05b205fc0ac84d909fa07cc03782ab1945032606c8027149237b205fc2d9095e2c1c151817f01ca0452047c0d91be5022613a850480d30f3c492401b86ca006a031c22b1eb626c406482110a32121407c402980260a141b9401b8166013400d80291aea3b4c026801b190e0074026801b1dda004c14b8ee70b761ecc2c287270e5a1f4c419402980260a5c00e804d003600a406e803f9d4a16ec74f4029803616143e987b30e5a1c9c02680dd016d006e00e8013005200fc11580630036162428e8003160a00d44684063807e08ac014801d0376023c00dc01b007e007401480131eb20c4c30787b30e5a2a040ef806301b23b0c4638d6680c7293469a404b84ae06e201fc3650166004c14b80290036007401f804b01b23b0c2dd8ebc809738142dd8dfe807f006c014803f00c6161406c8f6d009634d2031cea91d7a31e40d48eb2809733346ff8deb025a009a01fc5cf0b0a00fc75485a318f100fe04480d90a0a37aa014c3650026013401f822b14ea03e40b3825f0052018c7c380f509a6012a031c589035e0a14087403f8026007414b80630036013430785850f8e00bc01f40638166004c00e806303fe018c0348013036e077c00d801d040a074409380fb08ce0acc51c406980c61ebc009801b003a0a143d985850e5a1f1c0348a4d1f22077c14881b502ca04c2034ccbd186a35fc0808d8880c7004c14b801b003a183c00980030b9e0eec10b8297003601a4142812700c603d2034c0130006173c1dd8223042e1ebc14b801b017e0b9c103817f02a2018e0ad87b30e6604f40a4806300d20f5414d4149983e168c686413d986a168c6bf408f8b12023a07cc22b0026097c4c7891104da12e40da85890421023e064851c80fb004c142875f036d017e26182e7030a02aa014c22b0026059c06187af179a15da00dc0131eb20d9400d807d0b3a16642c4805f003a00a409e828b035e147200dc07d0b1206ec029801b0456263c12f821115e2099407c84b88037006c0478365027b01f42cc801d0026037463a8eab10723ac209acf170b763c3a047c07d0b3a166402f801d06ca00a606e808f1316058c18480290b763b12047c7a70ac611b409a405384520b5445d401b80fa16642c4805f003a06ec142828b035e065c109823f06320a9c00d824d011d006e03e85890026000c2ce859900be007400d813d01ba014a09ec13d10de03740c1413d8f4e16147a6850501ba052a05dc7ad1d6a16ec75d408f8f4e3d3406e8f3b03ee077203ec3650f5e0074009804d017601f444a81b9045a04f4414808f01ba1eb447a408f81ba023c289413d80263f142e7812902923f0c09e84371f0d05262e78260827b173c7e18f87103a141c2b5854903d901f605d805f003a06ec09e814900fa20a20a4c28d027f004c2e4822d011a0c4c077cb3f04de064203ec28d003a037403e808f02c6262c01480ee827b02ec4148013052e173c00e80dd039e168c2a840bb80260a5c09e88950372085c05d813d00be04fc0cf81d3009a2254009829707f606dc1ce81b904d200740dd824d039a) (q (ReplayFast.packedGroup 6 0x16dc01f81af01f20ce40228fc1106213bc200859f097501162db803f035e02742cf804500fe022c042409d810a00fc2db81af00fe1a9407c408b921a031a022c5b7007e06bc03f808501f207bc1258044807f022c06e803f0b723992045c07f007e0404042407f80fe00fc04285b710ba02e40d780a9005e096a03fc0d9015100fe026807f003a02142db809d124204c4282801b0116036401f407f816e16ec00e80850b6e027449081310a0a033c00d808b009a01fc06a84fd1df23a9405e80c504fa3bda05bc0bb003a02142db809d124204c4282801b011602da05dc0bb0036021404580d9017102ee00e80850b6e027449081310a0a033c3e9801b011603544b484fd080602f41c1849b017600fc77884c11ddd04c6067809d00360214045801d0b6e04c40c1814901aa13f409a8eab017a26f40624183860a04c600d8085011616ec0988df301b23ac2098c0cf013a006c042808b003a16dc06a84fd026a3ac405e80c504fa3c52067c01b010a022c30780dd015102e62df85b91c1502de026803e813b006c042808b11e502162e080b7049a062c0428187049613940c140858c2200741c98085039a184409880b7031606b42e0824d003a009404e85a1030a02e41d08587100e20d406780af0822226a0c2c24d0c7a267c09840b9849a02e406e802f14f616820c1c02701b202e2098c0b70b6e06bc0988185026216dc0d780b7030504c62db81af016e04c473081310b6e06bc05b85bd1cc904c627d824c816f093400d80950b8216e47244051835a08b42cc8fa516fa014448381ef03660a1c12b40518b3208b45958bee803b014405b813103a2217456d80b700390746028879d0261073e7d28b3b0c01014600d85bf016e01441b280d9190104c62db81af016e16fc08740518b7e01442db81af016e043a028c131016e074c098805103a2075405b81cf02d216dc1208365153e03544b4881f09fa0a0c6408cb1195e108413e81811b361e7a0eac0b70e41074e1b28c3c83a30d9405b8390839f0d9405b81f880a30d940284131826200640284131803204c20b0c0111c8904c605b85bf190204c405b80dd023232a2028c051016f16dc05b8161035f06bc003400f81f207bc115800f1211058628780b681f306b40ca8580816f02dc0cf816106ca03e20dcce650436338a0dbc23b029506d61b28c1483630d94635419f8036022a0b0c0b7033e08ec0b084a10295067e05b822d04762ad40a540b7833e02dc0cf85b7035a06c40ca853e8363067c56d85d9045a0c4c2cc8ab500f9065616b8940816f006c0c580b70329067e2db819f0b8206c40d780548363170400380559cc2209406e80551d0906be1278020833f02540c841999cbe037473e41958b8231a20c8c011170d062e2dc888a830b16f43b6418382a23a120bfc0d91cc905d606c8e5e8017025400d80dd01b201540054165809a35ea0b1cdc51b8604ec6e4415d81ba39aa0acc207033617f43ad415181ba39820a5c76501b222e209fc4090ead04b629b8683090604b4198413d87823da41df412d90da240a095c311078104762e483a3046610b44688174821f0d94638410d84fa1b9c7444103837a3972060c5cf00ba05f420188c90155026e52583e9142e2abc09580c10135040611d85b91d1d03ee2df8e9281f316e463640f18b7e3722077c5bf19dd03961b28c7481c7006c71040d38bee3e4a064c01b002102fe47684eb0f1d013e7e0821f09d6105201bc22b16fa003c01b8341061e013a01bc5cf0e7e3d6c115800f061e0bd40d880370d5102ee27e8a0c816f002414b40ad960e3b8a047c5910b1615ba044c5990b9208b44cb819b167e08d44a140758dca16ec177406f8b8e0f841a74069802e1efa031c0890b0901762e383bf07b60172027c34305e624b2023c1671081006e1b280b3003500762dc85bf1955006e02385990b16006c00e804d00d202a403781bb009a007402385890b3201a40548063033a013c6398ea51d3e24fc41381e9015e1cbc0cc404f80ea01a40dd801d008e16240318599009a013c63a8eb11d5633cc2bd8198809f018c3bb804e80eb01a40dd801d008e162400d80630b32162c02680d3017601d4037c06f1ac101d603a8e9911ce31ca03ac0bb00e901be61681db1ac501a6017804780d2023c037801d008e004c14b80a98b720572037c01b008e004c026806f185a35846b182750b0a15bc3e38cb70a160a5c6b4406f8376007400d80690fee011c009804d00de1fc409f80a91d3231cc74d840b0e6102a6026801d00d2011c02787b315021cb4337404f809e0d4c6e68eb10bbe3aaa027c5850f8e013c2058c771d6a142c67a404f809e3dd439483470e3501d679d81f7009d01be023804d0b9e15bc3d987a70e4e1cb47a680b70eee31d428f8cf280db1b942be4069808e006c00e8013009a0a5c07c806d00260a5c3d7811d095601a479d82e705b205fc0ac84d91ee2013e74d8ea70e5231da023c06f009e011c02689ac80df0074027804d008e004c14b807500de036403fcde70b763782037c7b30f4e1c9c3968f4d01b220cc622404f8036004c026829701f2013c036c349050a049c01480cf07420592027c04d008e006c00980f9052e1ebc255806905ce0b640bf804f02b235dc65c806d1ae501a6009829701f212ac1fd81cd07420432027c04d01f2) (ReplayFast.packedGroup 6 0x117c09b8bee80bf00040ab8c6880bb000431e81db18d1007600e86cf1d0d016e000801d1cde17442c287c700be016c02e84671c320d740538c691f5e000400e8e6f0b0a1f1c1ae83c5001a209401389b102ce097401a807a80bf0074737838b1cf50176000801d1cde203438a85850f8e1e9c7a686e51cf60e2c49b8ce900b6119c02e89931d1618ec3f5846080bb000400987a70e1e09e432380b50b69016e000801d1cde158c73d401d80020174746805b132a3a2c02f801700d23a244068715003a077c2438375070a13b202fc0011c32209401387b30f16398408681a5090e07f437382170436084c67482d501d10176355805b805e398202ac411081a39ea028c0111c2d012e0008802808b00043da401d8b3e007201fc0010b0900b60009014804700043d3400f801e1d8200ec01705c1001e00e80070036005c81b8d5c803b360c1868d79000e006c6ae8023109e29e40008da10b0a1f4c2268b39166e30e41c687290f0228e480a853b084e127428a86fc800f35ac00080071aba05a41b287671871003e365800f03c2003c00e859104790076000800f1aaa171c6a880d91a5613f44b482010806354c394801c801f35546ab800f037a354a007c0011aae35542c287c7001e1bcc65a401d86ca30aa007c001007e162c2c88d55001e00b42c287d30d9234ac6ab8763185606a41c687811ab6405451c849b001a059c1e2846708be007403d8449060100fe0008d5503b630ac3b180011aae22b465a402d8002355c6aa8637007e247c24d88bf115a30ac3b18cb4801f003c00389b5008a003c0038d71005a00240f8804b011a3602016c001001e0114618823b1afa001c0258d81077236141cb82590bd60f3c2338cbb028a00b43388d828097000411d80451afa18f445740458c7a0484000823b001e001c31e89b51ae6076c61981f10e3100fe6ab8d55019a354a007c00f1aaa18f4090823b1aad0096000878c801f006c04a81688003003c01f80950002170406f8001004a20b201fc02500021704013800f00361fe2007c00f00020152007c0010b6e003c0128045007e15bc0d7403f801e009400080450b6e06bc03e801311fe06b4116803f009501162cc806b010e008201fc1ad09760654124820e803b00344d04001801e1f3401f8051004a016c06c8b510002009401f801d001e014404d82971eb2016c06c809d0b6e01140f2805d0a0a022c4588cf080bb00fc012805b01b20172022c01d0b6e011202dc051003a16dc078805b008b006c490809c8003003c01f8051004a00742db80010f9a011404e892100b6036402e85050b7e3a9202ec5bf1d61016e2df801d0b6e379c2828df2800300047d94051801e16dc02881ae808b03c406c8b50807f067c01281b7004a003c2db81af004603e4116829907fe08441258696804b00fc042854b008a021405b802500be01fc02e800f044e08c410b81a10f063d040df823f028e0b6417380b905221e243e385b7024e02ac2bc8569027a10841e2883106c2053c0a6846700b60442055c00f008a089c118808500be01fc10b80b703421e0c7a081bf047e051c16c82e7024e01741ab80b905222a7401285b70156000405d8115030206243c740bb801e16dc4fb85d71522053407b80f505121262055c117022206242eb405d8b7e01fc0128165008a017c03f8217016e01740d0407f808a085c05b805f03421e240078233004a021401f803b00fd02a66a980af19c901fe07785bf003a1c942db8d5f0f2a0f145488e9301ba2d4202fc0b703d6007202ec7831e822932012c085023205f405b801d004a00fc01d8045042e003c2db82310466089c54e805f0156017420a823f025e01fc0a08291017216fc05440b98b52007205bc085007e152c04ec5bf02c10106020826b0f7502160078045044e021400e809d03ca085c40987831e8206fc11f80250466010404a8a4d0389027601f8190810b00fc01d805590ce00fc01d85c100a901162db8ab50422084c16c8045069208fc2db803f035e003c00e802504a2007c0be807f0b7e17040428a9d0136046402e8415080604bc089814109360a4404e80a981ba3a4a04ec811054902160be801f0b6e00fc0d7801d10fa219c49087d3009a049c772811309361e04781407f82fa007c2db803f035e003c00e802501be2d445b28a9d013601740f28415080606fc0978791022605044f3849b09520a445168eaf01823ac2022c5b704260b64108823f156a00fc0d7800f0462007426182e702d2098c1338265008a026c0428b51124207941b4808b0b7e01fc67f408b8b7e35ba042c00f0b6e00fc0d7823104222ad411f84c302d2084c16c82e704c6099c13280450136007404e8fbd1242022c13e87c7010a16fc0b28da30b2a180c1e28bd2813b16dc55a800f046200bc06e86010c062cf440f80fa810b00742db80851241022e00785d10b6e255c3008603167a207c2df80dd1a490116007801d0b6e219c0e289210b82021408e8044810b00740f2836900ff02bc049860d110501162df8d1e8083211c7a387ba807f1e74007c5b7010a01fc01f81af01f207bc00784e505ba140449389c50bde0102007c0450b6e00fc0d7807f001e0212022c5b7007e06bc03f808501f207bc1a0823b008a15cc2bc816f0116004c14284310a99022e2bc856b0ed20d3a022c07f010a)))) (q (q (ReplayFast.packedGroup 6 0x39c201ec06f007a01f411d80631cbe247c185849b0fca003a01ec06f00e200f406b881f134500f611d85cf007e1f1c0348217007a084c31b881f0a3a0bdc187866880d302fc037823b00c6023442a85cf00d2021c13c805b017a07242ca84d909e603844c2886d1f8210f4139807f1fd9038631b847b0cce132c23040bf8f3a01bc028408784fa01a203ec0d700de0382030c9d51cd100f606b8217017e0f141ed80a708ce00f42308463094e1fba01ec217017e0f6c037823b00c6035c1e280a708ce14dc1f285cf0422084c11f80610046211401e86010c4e03fc06c808700fa100c38189691b8d03fe0aa8e68817f03fc10f40618b1602fc3a3806081ff3f042e782110ab2084a05fc4f3048e20c2030c06f0476035c3ce878f017e2614275886d02d20cdc7e0843d08b6181410b806900de016c13e80611cbd03a644c889c81af01bc02d80710f3a385411d85cf01361e2c72e827d01b206946dd8217005e2a444b48231167a035a037c5cf0a1e06ba035c06f089a143c035406f80de0374070c5cf06ca318c0808e5e80df037472e80e100b603743e68e6500de0d442268e5f01d239a424f803f0fa6052c1c1854b0006100c03181b903c503a600a80e100b603743e68e6500de0d44226814b0a96000c7ac80630372003c372818d0d6e02ac1c2849b08a211541e282d31009038606e87cd1cca00547ac81a7001e0e140c68e5e80df03740378e5d1cbe173c080817b18c501be06e85cf069e0df403783c5042e27a47324099800633aa031c09900c600747418853037a39e2031c09900c639e436c83631b91018e7418063021d01ce00a80f30f0e145c0fe848706c613cc43588c10ed201cc1df40d78b9e073a01bc003006d019e03381968187006c3d2405580aa3ff2010c0210439027600a80ea8133057474940859c7a006c73e407b8036032a033c22911a500de2e780370456147202fc00301d1011e67d8eb718fa0ccc75040398242007200bc01701d500d60f280d68057052c001c00302ce011c015805f006a124c01c8d3902a60b7416c85030ad602640158035092e000c01c8d3905ba059c0a984d9059a119c006805f02be0134023806b02d2007402d8067078a02143eb87dd0e16215403d827d01ba194474786e51d2501ee73286191cd5019e0b3803902a6011c01580350926000c69c82dd0a0615ac02f800d06ca268201cc02b006a3e2c07f8735030218c4382822b07da00340b3807b00be089401c8805009a40dc0b4821702be00bc0338e6481331aa42cf882102ee2c62033c27903e900d60158f8b04ba03fc12e818f05860034015805f02be3e2c02680471a720b5416c82e7022608941e283ed131e00d458c84b9020a066c0eb828f003a003c0d3840d070a02745568e7e80bf182c015c00d005640dc04c402b80be1d8c023800302ce003412e873500560894117823305ce0ae414481410e2e22f424c402b8e6a09743b18047131e097c033852907ee292c2e484b90056007c15c88aa8133017c0238167001a049c04c82dd05aa0b9c089822500ce030c08e83f70a46045c4d840999a7203fc4d8405f85b21ad2023c1670b9e24740238153106210e42ab8420808f24744d885cf008e053c5be8f5b0261011e27c84f1123a173c4d8800302ce003417f903706ca026417184d72022197c0948125022a0ae4023828e8007042c48e836500be11f42418487001a059c07082530662019c115805f001a121c0b380e104a611f4241833100ce0034001813182621cd413c8169042e01a2098c12701fe34e4179822505890386119898f04be12e45254067931e111412f405f801a000c070891d00be019a070c16704561aa4047831304be03842fc867e825f01343e6801c824b063c2488734822f03fc0a940b58dca02d2089c167001a01ec135825e80ff1b8c03f4035931e00d43aa40e982ea36f2033c00d01d2063c12e812506f500060008066821b00040f940638002018a084c001028503ae00080ea820300042d140fb800205ca07cc0010bd503d60008a3681e300040e340ef80020c9a06fc0011471035e00080d681ab000435e40cf80020aba066c001129d031e0008a5c818b00047a8406180020182060c001021102ee00084ec817300042b140b78002138a05ac00107dd02ae0008856814f00044e6409d80022a2204dc0010f650236000880c811700040d5408980023d22043c0010c45021600083b480ff0004362407d8002188202dce8100b60074733807d1cea03740de8e9080fb016c00e807d001e10341b2805d18dd01f6000807d19da016c00e83cb1cea0f3c740813f003231ba03ec60b000239d4740805b003a3d5c63784090e51016e4948e9100b60d94637405b80023a042e7805b0b4639d202ec0010e51016e1b18dc501b2399a00ec365000205447428e7b003a18ec745805d1cde18f4730859100b6386408687b31e921e2c4f381a5042e084400a8f59047e187c800800e80b705447428e7b003a017473786371d1218f4746805b01123a1a00ec1511d0a01f400e8e6e80fb39ec1b2805c80d30004812405d82a20174742405f923e041c12e405d800231a41c6805f1d1601a402e81711d1101a663480690c6e00040ed4069800231a43b98e8880bb0174000864118d20e3470c8e8d0026200c51c901500b6126c23383c51d0e) (ReplayFast.packedGroup 6 0x14440c98b0b094500b6004804d005a0024005808b1efa00d413e8049005e00b4004800b012a00fc7b687c700020ea400d844d06ca2b745708c9901b2032c0018c1b0d8e290c5fa80c50c76136c64b8379118500d601b88df005a002401a800a806f00b4004800b006a12240168009006e0a5401c4037891200dc01ccb0706ca325a01bc91f093603d4004800b012a0d943818c98805b00240058001009a3a64016863701161b1c679876313621b6c63a402d8012013400581e71d5a00b475780bb06ca209a016c009009a3a64583836508ce03e463a401784ea0052009c0090b12004c10a400b8012006c0088009003605a448e8009003633647108001001639141d4804d1c5a00fc7b680170852032a00bc001079e002400d81690e4a3db406280ed09b2100c805833f02b61baa000c0090036005c00880090002003e2e788870135000601d80510012014c0118f41001e013c00b802d070a0e340008055160e12bc2338219193a176c64f400180463d0400480950036272c0ef800101b200e2000c38d070a0d5c26e8037193e02840008c1c80ab002404a8f271e463cac65080010ec63472016c0510012008c7a6800f002e1134078804b01be00b41bf863b0a7612d4213851500aa0a545f88bf309450156004803b01aa0144004803b012a014c06f8467002e012c24d845f09b203c431d808d10aa013c1b28c9d193e328c0368ca080a7005c02886370049014600780090076014437380ef052a0bb4771405180a200ec0078009012a023438a802b1dc23b9413e86e500ea264c23380ac80a3013c004804d1dbd003e00480a3001e1644028400f8012028c01d804f1d6a014431b8eb7001e33d43b1801518ed01460128016809f013c02880171276012a028c04f0dce005c1c9838b07a5013e01d803d001200ec027809b0f16008c38780171d6e079c1c580d30171013e004803b0b92013400a83d2807b0304004403b802e0324004403789ba3272015c04d0011005e00b802b06ca323a015c0171d4e002400d80351c75005e2e7802b002e00761b28c75002b005400440178012013400b802b0b9e00a400e8a9109fa0f1401f87c7005e0d84233845f11b227da00ec02b00520d9400e402f86ca320a015c009003600aa00bc0090036005c015c1691c42046403c4017802e0d942e7802b047a00a400e402b8032247400480291926306c0268425190500a601a8008802f00a400c891d002d00a6004819f1d62358c46381e501c9007606c8c46802f00247558c75019e33ca00ac08b0d5e008a009c23f0089003e0458f7d04360f5441e81a50c9202aa004c00f002640dc004400f80760026004814b001200a400780170056007404c801503b239c2007c029001200bc7388017005600747ac800f13060912017c0290012005c015801d0296076404c4029802e00ac00e85d500560074204801783320026004801700b200dc373805b0012397c01780d91b7a0ab41b28487002a03cc7ac806318ce27cc1ba800f015e0f1422080291c2e09f401e8e7f0442013c4608107053d013e00a848701ee056c03e8064807b086c05a4029806e121c4f9801506ea11047ac836501a20ab403180f303fa1b9c02d80090056014c30e80290776120473f8b2d00ce154c37288b302b202c201bc0091cda00ac00e803d19ce00dc0e5800e807b002402f4037801239b4004802b003a1c743e3801918ce0e5c5fa801780be339a004c02b003a002402b805a801300ac0048017006e00e600180ca806f0d94015801d0812036463181230205005e004802b003a02342f885e702421c5424d84d90c7a18ec22f806308ce139c32580cb0042003c04e803f0fa63db400780170bce139c3358b8919ca02a401e8e76802f0ecc04181b4801302cc00480390c7a018c047863b006e00ac00e800f002e00ac00e800f08122e345c48c651cba39dc67280a905a200f620485f1007e0bac0868a270a6a12741b4824309b60f2437c8a6d0121002601c808f006e00ac00e80091422015401e8ce5144e0f4414b8e72807b28440078009005603ac00e4039805600e201bc02b003a0484015801d011e00fc7b6813900560074204805d036900ae015803d006e04642554037805600dc039806f135200fc1b28037007a01bc2e7804f01b236f42828c40809f338c7328e5f0a82318a01bc36500de00ac11d8037009e05a44d8806b043e13cc2758069045e085c001809b0f1606940d0827900a2016c13e80e880a3141c48f810708d1013e015806b043e13647e0823b007a01bc034822f0902085c01b89b100c6173c02786ad013e01440968147059a026c23e800d0f16069413c83250cca016c3fd806080d700ac037806907ce0f741e282170476000c01e85cf00d618dc02d8063027605fc0b1406b8e8e21b433e4069800626c411d85cf042201a4468851c80d3025c25c8a14805701ac0378069005633aa034c06b00de00f47478069078a0f547e0821f1ce215244c187c280d301ac037803d1d1e01a411b821b13d101a6035806f007a3a3c0ce80711ce201a45088c6b0a820212034c06b00de003c73185cf00d601bc7d9806900fa00bc07381b080fb1c44044407180d601bc034803d1d1e0d141be406980d601bc01e8e8f078a0f541aa8e70807b01ac037803d1cfa01ac01e806f0b9e0ea40d8812f0202)) (q (ReplayFast.packedGroup 5 0xc3c0d282170a39007600080030b9e05ac0b6851d00ee04aa00bc763000f03741b280010012307c003800f1935001e0ec8006802b036400a4011800e002400d801100ba008c1c68009002e007400f835d03ca3d343868f410702110c01980310382126c25a853b02360a44010833504aa047a010c0011fe62cba00fc7c7007d00761c680de802f0e3406f838d08a2012a00ac003004d001e004804d0002008400a80db01ba001a00ac015003e0094679801f002e173c00e80e30011005e00f80090036388400f8009012a02243ed8ea7002e3ac2012c00100433aa400fc0dd000200240dd808500521afa00bc4e10189005600087bd1da5004e00d8c57012a3202005c2f50a39001e0018dcc8003000401e800a8003002402680130002001c00a802d02123a82009c001005a001c20580c6800f004c00a80070c6e00d2009c02d0026005c2c88024802f005c017891d0012006c01d817d00420bfc00f877108ba00d200fc0090016025448e80190072081c11f801f0a3a130c0be812702220a44022402f802600b431d8024802700540058009002617240268019123a00bc58384891dde322c0678d06805f005c0098591123a002401680010752006c06c80cb0042115c2594013803e005c004800b012a00bc31b80190912247c207891d007200ec0be82ff09860a24093845911560a4415f80130ccd00ee00480010752006c3ff4039842208545cf8041047100be015800b002e005400c80291915005e00c8009009a005401680010752247402b8046802b0054005803f1eda008c7a68009003600041d48017019600bc0168095009a0d9401c81791ade020c64040398012006c00083a9002e032c017802d0016025475280431ac10056000800900360ea400b80cb005e002c0168095009a0d9448e8039002a1644090403998e632044288c16802f0d94001800b007204cc017802d00120254000844d007e1f1c7b68389002e2b446408ad5182e290c06286f1080e101426d8564807300bc0058009009a00de001836519e231cc06780150b923a7a017c00b005a00041d48009003609f40458f7d005e00dc31d80fb01b2032c1b2800b034600240268533018500de005827d006e00bc004804d01163df41b28049191900de0458f7d011a1e840048295034a011413b8217047e0b34106402f805e164401ac001024200b2017c00b010e085c004808b1efa09f4024802d00020ea401f87c70712006c108821301b208fc16680cb0f3e0b540528009005a008c7a0823f03860a440018001089a00bc25284c3024e0502017c03f1eda008c3a78f4d081604341d38539019a024c5218535070e) (q (ReplayFast.packedGroup 3 0xc0038e9d000a00a4366400781ba00ac0018dcb001200dc002c009009a0004001800900361dea001c001002200240028365002631e40038c770cb2305c0018550800f00240078009003624ba002c0110012006c002816900320004004801b00221ee4002c007001a00240038095002e007401f8f6d0036000c002800b002a02dc03d400b8002032c65484bf1935001600380030012025400b801d078a0014005823301ba007a005c00b01010016001800900361634002400b8016084a00fc001194a0f3464d401d8002022c7be8009012a173c001800d003a007c07e8467103a029c1e2812a803f173c004809504f2) (ReplayFast.packedGroup 0 0x4804d0002000c2fa80010056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35050 : (runProg 6 (evenMask 217) (s35050,get4 s35050 0) p35050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h55 h57 h69 h74 h75 h85 h89 h97 h99 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35050 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u116 116),Z5649,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1976,Z6644,Z1976,Z1976⟩,⟨Z2782,Z7471,Z2782,Z2782⟩⟩,⟨⟨(R Z298 u69 69),Z4794,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1325,Z5813,Z1325,Z1325⟩,⟨Z2168,(R Z6838 u89 89),Z2168,Z2168⟩,⟨Z3032,(R Z7602 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R u75 Z544 75),Z5147,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),(R Z6066 u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R Z6992 u99 99),Z2341,Z2341⟩,⟨Z3211,(R Z7774 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u75 Z763 75),Z5370,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6384,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z7140 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,Z5704,Z1121,Z1121⟩,⟨(R (R Z2028 u99 99) u119 119),Z6726,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R Z7513 u89 89) u99 99),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z346,Z4867,Z346,Z346⟩,⟨Z1404,Z5837,Z1404,Z1404⟩,⟨(R Z2211 u11 11),Z6861,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3094,(R Z7694 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R Z590 u11 11),Z5203,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1604 96),(R Z6133 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z7017,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7809,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5405,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6444,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2574 u116 116),Z7170,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3559⟩⟩,⟨⟨⟨Z178,Z3855,Z178,Z178⟩,⟨(R u55 Z1167 55),Z5741,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2067 112),Z6780,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R Z7536 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4927,Z380,Z380⟩,⟨(R u96 Z1450 96),Z5882,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6932,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3126 u57 57),(R Z7716 u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u9 Z630 9),Z5268,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1648 96),Z6294,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z7085,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3359⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5480,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6530 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7416,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3633⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,⟨(R u96 Z1229 96),Z5767,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6805,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2993,(R Z7580 u89 89),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z496 74),Z5046,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1522 32),(R Z5995 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6958,Z2312,Z2312⟩,⟨Z3157,Z7745,Z3157,Z3157⟩⟩,⟨⟨(R Z692 u10 10),Z5309,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6324,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7118 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3432⟩,⟨⟨Z990,Z5563,Z990,Z990⟩,⟨Z1956,(R Z6584 u99 99),Z1956,Z1956⟩,⟨Z2750,Z7448,Z2750,Z2750⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1077 85),Z5658,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u55 Z1989 55),Z6684,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2786,Z7481,Z2786,Z2786⟩⟩,⟨⟨Z309,Z4817,Z309,Z309⟩,⟨(R u74 Z1349 74),Z5824,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2172 74),Z6843,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3045,Z7609,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z548 75),Z5163,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z6092,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,Z7000,Z2345,Z2345⟩,⟨Z3250,(R Z7780 u99 99),Z3250,Z3250⟩⟩,⟨⟨Z774,Z5377,Z774,Z774⟩,⟨Z1820,Z6409,Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z7145,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩⟩,⟨⟨⟨Z159,Z3820,Z159,Z159⟩,⟨(R u85 Z1126 85),Z5714,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2035 48),Z6734,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R u52 Z2841 52) 55),(R Z7520 u89 89),(R u55 (R u52 Z2841 52) 55),(R u55 (R u52 Z2841 52) 55)⟩⟩,⟨⟨(R Z350 u69 69),Z4875,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1414 32),Z5857,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2225 75),Z6868,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3104 u116 116),(R (R Z7698 u89 89) u99 99),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5227,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1608 96),Z6138,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z7068,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7816,Z3322,Z3322⟩⟩,⟨⟨Z921,Z5414,Z921,Z921⟩,⟨Z1871,(R Z6495 u89 89),Z1871,Z1871⟩,⟨(R u52 Z2646 52),Z7401,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u85 Z1185 85),Z5745,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),Z6785,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z7541,Z2965,Z2965⟩⟩,⟨⟨Z386,Z4992,Z386,Z386⟩,⟨(R u96 Z1457 96),Z5958,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6937 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3132,(R Z7726 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z647,Z5284,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z6306 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z7090,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3378⟩,⟨⟨Z969,Z5507,Z969,Z969⟩,⟨Z1928,Z6542,Z1928,Z1928⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7422,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3886,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5778,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,Z6810,Z2138,Z2138⟩,⟨Z2997,(R Z7586 u89 89),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z500 74),Z5062,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1532 32),Z6002,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2317,Z6963,Z2317,Z2317⟩,⟨Z3165,Z7751,Z3165,Z3165⟩⟩,⟨⟨(R u74 Z704 74),Z5332,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1752,Z6338,Z1752,Z1752⟩,⟨(R u112 Z2473 112),(R Z7123 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3439⟩,⟨⟨(R u52 Z999 52),Z5576,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1960,(R Z6598 u99 99),Z1960,Z1960⟩,⟨(R Z2757 u50 50),(R Z7453 u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5671,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u55 Z1996 55),Z6712,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2795 55),Z7488,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4850,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5828,Z1360,Z1360⟩,⟨Z2179,(R Z6849 u99 99),Z2179,Z2179⟩,⟨Z3049,Z7615,Z3049,Z3049⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5182,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1579 32),Z6112,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z7006 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3261 u119 119),(R Z7790 u99 99),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5389,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,(R Z6416 u99 99),Z1825,Z1825⟩,⟨(R u113 Z2515 113),Z7151,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3830,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1130 85),Z5724,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2045 48),(R Z6739 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u116 116),Z7524,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z357,Z4882,Z357,Z357⟩,⟨(R u32 Z1425 32),Z5865,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2234 75),Z6883,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3109,(R (R Z7704 u89 89) u99 99),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z607 74),Z5242,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1632 32),Z6144,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R Z7073 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z7831,Z3333,Z3333⟩⟩,⟨⟨(R Z930 u81 81),Z5453,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1892 u33 33),(R Z6504 u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7406,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3614⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R Z1199 u119 119),Z5752,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u9 Z2087 9),Z6791,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7547,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z5007,Z401,Z401⟩,⟨Z1485,(R Z5985 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z6943,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,(R Z7733 u99 99),Z3145,Z3145⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5291,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z6312,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z7096 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3385⟩,⟨⟨Z980,Z5537,Z980,Z980⟩,⟨Z1934,Z6559,Z1934,Z1934⟩,⟨Z2734,(R Z7437 u89 89),Z2734,Z2734⟩,Z3647⟩⟩,⟨⟨⟨Z288,Z4760,Z288,Z288⟩,⟨(R u9 Z1257 9),Z5787,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2153,Z6817,Z2153,Z2153⟩,⟨Z3006,Z7590,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z504 74),Z5072,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),Z6024,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,(R Z6982 u89 89),Z2330,Z2330⟩,⟨Z3184,Z7761,Z3184,Z3184⟩⟩,⟨⟨Z724,Z5353,Z724,Z724⟩,⟨(R Z1760 u97 97),Z6346,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2477 112),(R Z7128 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3455⟩,⟨⟨Z1018,Z5586,Z1018,Z1018⟩,⟨Z1967,Z6621,Z1967,Z1967⟩,⟨Z2774,(R Z7459 u99 99),Z2774,Z2774⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5683,Z1111,Z1111⟩,⟨(R (R Z2024 u99 99) u119 119),Z6721,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u55 Z2802 55),Z7493,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z333,Z4859,Z333,Z333⟩,⟨(R u75 Z1394 75),Z5832,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2183,(R Z6855 u99 99),Z2183,Z2183⟩,⟨(R u52 Z3054 52),(R (R Z7688 u89 89) u99 99),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5186,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6120,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z7011,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7798,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5395,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z6424,Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z7157,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩⟩,⟨⟨⟨Z174,Z3848,Z174,Z174⟩,⟨Z1138,Z5730,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),Z7530,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z4903,Z374,Z374⟩,⟨(R u96 Z1440 96),Z5870,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6891,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3119,(R Z7710 u89 89),Z3119,Z3119⟩⟩,⟨⟨Z622,Z5263,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6159,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z7079,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3341⟩,⟨⟨(R Z934 u81 81),Z5472,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1899,(R Z6516 u89 89),Z1899,Z1899⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7412 u89 89),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3618⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u32 Z1215 32),Z5760,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z6796,Z2110,Z2110⟩,⟨Z2987,Z7558,Z2987,Z2987⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5020,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u85 Z1506 85),Z5990,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2295,(R Z6950 u99 99),Z2295,Z2295⟩,⟨Z3153,(R Z7739 u99 99),Z3153,Z3153⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5304,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1723,Z6320,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z7100,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3395⟩,⟨⟨(R Z985 u81 81),Z5550,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1951,(R Z6570 u99 99),Z1951,Z1951⟩,⟨Z2743,(R Z7443 u89 89),Z2743,Z2743⟩,Z3663⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4778,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,Z5794,Z1307,Z1307⟩,⟨Z2164,(R Z6832 u89 89),Z2164,Z2164⟩,⟨(R (R Z3021 u51 51) u57 57),Z7596,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5105,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1556 96),Z6048,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z6987 u89 89),Z2336,Z2336⟩,⟨Z3206,Z7768,Z3206,Z3206⟩⟩,⟨⟨Z748,Z5363,Z748,Z748⟩,⟨Z1770,(R Z6360 u89 89),Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z7134,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3462⟩,⟨⟨Z1029,Z5616,Z1029,Z1029⟩,⟨Z1972,Z6633,Z1972,Z1972⟩,⟨Z2778,Z7465,Z2778,Z2778⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3763,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z1040 u116 116),Z5651,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1977,Z6648,Z1977,Z1977⟩,⟨Z2783,Z7472,Z2783,Z2783⟩⟩,⟨⟨Z299,Z4795,Z299,Z299⟩,⟨(R Z1333 u10 10),Z5815,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R Z6839 u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,(R Z7604 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z545 75),Z5148,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z6074,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z6993,Z2342,Z2342⟩,⟨(R u55 Z3222 55),(R Z7775 u99 99),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z766,Z5373,Z766,Z766⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6396,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7142 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3816,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1122 85),Z5706,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6728,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7514 u89 89),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R Z347 u69 69),Z4868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u75 Z1405 75),Z5849,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2212 u11 11),Z6862,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3099 u116 116),(R Z7695 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z591 u10 10),Z5211,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),(R Z6134 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z7019,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7810,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5407,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6448,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u113 Z2616 113),Z7171,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3560⟩⟩,⟨⟨⟨Z179,Z3856,Z179,Z179⟩,⟨(R u55 Z1168 55),Z5742,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u112 Z2070 112),(R Z6782 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z7537 u99 99),Z2958,Z2958⟩⟩,⟨⟨Z382,Z4932,Z382,Z382⟩,⟨(R u96 Z1451 96),Z5942,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6933,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3127 u57 57),(R Z7717 u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u9 Z631 9),Z5269,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1649 96),Z6298,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z7086 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5482,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6532 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u49 Z2698 49),Z7418,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3879,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5773,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6807 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2994,(R Z7581 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z497 74),Z5053,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1523 32),(R Z5996 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R Z6960 u89 89),Z2313,Z2313⟩,⟨Z3158,Z7746,Z3158,Z3158⟩⟩,⟨⟨(R Z694 u10 10),Z5311,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1749,Z6329,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z7119 u89 89) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3433⟩,⟨⟨Z991,Z5565,Z991,Z991⟩,⟨Z1957,(R Z6592 u99 99),Z1957,Z1957⟩,⟨Z2754,Z7450,Z2754,Z2754⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1083 85),Z5661,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1990,Z6688,Z1990,Z1990⟩,⟨(R u55 Z2789 55),Z7482,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z310,Z4822,Z310,Z310⟩,⟨(R u74 Z1350 74),Z5825,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2176,Z6845,Z2176,Z2176⟩,⟨Z3046,Z7610,Z3046,Z3046⟩⟩,⟨⟨(R u75 Z556 75),Z5164,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1576 32),Z6095,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,(R Z7001 u99 99),Z2346,Z2346⟩,⟨(R Z3258 u119 119),(R Z7781 u99 99),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z777,Z5378,Z777,Z777⟩,⟨(R u52 Z1821 52),Z6410,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2508 113),Z7147,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,⟨(R u85 Z1127 85),Z5715,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2038 48),Z6735,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7521 u89 89),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4878,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5859,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z6877,Z2227,Z2227⟩,⟨Z3105,(R (R Z7700 u89 89) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z599 75),Z5230,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1624,Z6140,Z1624,Z1624⟩,⟨(R u112 Z2386 112),Z7069,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,Z7817,Z3326,Z3326⟩⟩,⟨⟨Z922,Z5415,Z922,Z922⟩,⟨Z1873,(R (R Z6498 u89 89) u99 99),Z1873,Z1873⟩,⟨(R u52 Z2647 52),(R Z7402 u99 99),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3589⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨(R u85 Z1186 85),Z5746,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2079,Z6786,Z2079,Z2079⟩,⟨(R (R Z2967 u50 50) u57 57),Z7543,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4993,Z392,Z392⟩,⟨(R u96 Z1458 96),Z5960,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6938,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,(R Z7730 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z648,Z5287,Z648,Z648⟩,⟨(R u96 Z1653 96),(R Z6307 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z7092,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3380⟩,⟨⟨Z971,Z5508,Z971,Z971⟩,⟨Z1929,Z6544,Z1929,Z1929⟩,⟨(R u113 Z2724 113),(R Z7434 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3642⟩⟩,⟨⟨⟨Z284,Z4741,Z284,Z284⟩,⟨(R u96 Z1241 96),Z5784,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,Z6811,Z2141,Z2141⟩,⟨Z2998,(R Z7587 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z501 74),Z5063,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z6012,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6964,Z2326,Z2326⟩,⟨Z3179,Z7752,Z3179,Z3179⟩⟩,⟨⟨(R u74 Z714 74),Z5334,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1755,Z6340,Z1755,Z1755⟩,⟨(R u112 Z2474 112),(R Z7125 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3451⟩,⟨⟨(R u52 Z1005 52),Z5581,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1962,(R Z6600 u99 99),Z1962,Z1962⟩,⟨(R Z2759 u50 50),(R Z7454 u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3793,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5678,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u55 Z1997 55),Z6713,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2796 55),(R Z7490 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1362,Z5829,Z1362,Z1362⟩,⟨(R u74 Z2180 74),(R Z6851 u99 99),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3050,Z7617,Z3050,Z3050⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5183,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6114,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z7007 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3262 u119 119),(R Z7794 u99 99),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5391,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u52 Z1828 52),Z6418,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7153,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3842,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1131 85),Z5727,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2047 48),Z6740,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z7526,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,Z4896,Z360,Z360⟩,⟨(R u32 Z1426 32),Z5867,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u99 99),Z6886,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3113,(R Z7705 u89 89),Z3113,Z3113⟩⟩,⟨⟨Z618,Z5248,Z618,Z618⟩,⟨(R u32 Z1634 32),Z6149,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2390 112),Z7074,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z7832,Z3335,Z3335⟩⟩,⟨⟨(R Z931 u81 81),Z5455,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6506 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7408,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3615⟩⟩,⟨⟨⟨Z191,Z3869,Z191,Z191⟩,⟨(R u32 Z1203 32),Z5753,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u9 Z2090 9),Z6792,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2984,Z7549,Z2984,Z2984⟩⟩,⟨⟨Z403,Z5012,Z403,Z403⟩,⟨(R Z1490 u21 21),(R Z5986 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2281 112),Z6944,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,(R Z7734 u99 99),Z3147,Z3147⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5293,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),(R Z6314 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z7097,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3388⟩,⟨⟨Z981,Z5543,Z981,Z981⟩,⟨Z1941,Z6560,Z1941,Z1941⟩,⟨Z2736,(R Z7439 u89 89),Z2736,Z2736⟩,Z3649⟩⟩,⟨⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R u9 Z1260 9),Z5788,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R Z2158 u10 10),(R Z6829 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3009,Z7592,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z505 74),Z5078,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R (R Z6983 u89 89) u99 99),Z2332,Z2332⟩,⟨Z3189,Z7762,Z3189,Z3189⟩⟩,⟨⟨Z738,Z5359,Z738,Z738⟩,⟨(R Z1761 u97 97),Z6348,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2478 112),Z7129,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3456⟩,⟨⟨Z1021,Z5597,Z1021,Z1021⟩,⟨Z1968,Z6623,Z1968,Z1968⟩,⟨Z2775,(R Z7460 u99 99),Z2775,Z2775⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3810,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1114,Z5684,Z1114,Z1114⟩,⟨(R Z2025 u99 99),(R Z6722 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u55 Z2803 55),Z7494,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z336,Z4860,Z336,Z336⟩,⟨Z1395,Z5833,Z1395,Z1395⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,⟨(R u52 Z3067 52),(R Z7689 u89 89),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z565,Z5189,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6126 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z7013,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7800,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5396,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z7164,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3533⟩⟩,⟨⟨⟨Z175,Z3849,Z175,Z175⟩,⟨Z1140,Z5731,Z1140,Z1140⟩,⟨(R u112 Z2061 112),Z6746,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),(R Z7531 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨(R u96 Z1444 96),Z5871,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6892 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,(R Z7711 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u9 Z624 9),Z5264,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1645 96),Z6160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z7080,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3351⟩,⟨⟨Z936,Z5473,Z936,Z936⟩,⟨Z1911,(R Z6522 u89 89),Z1911,Z1911⟩,⟨(R u49 Z2686 49),Z7413,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3619⟩⟩,⟨⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u32 Z1216 32),Z5764,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,(R Z6797 u99 99),Z2115,Z2115⟩,⟨Z2988,Z7560,Z2988,Z2988⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5024,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u85 Z1507 85),Z5992,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2303,Z6951,Z2303,Z2303⟩,⟨Z3154,(R Z7740 u99 99),Z3154,Z3154⟩⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨(R (R Z1733 u33 33) u50 50),Z6321,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2453,Z7102,Z2453,Z2453⟩,Z3397⟩,⟨⟨(R Z986 u81 81),Z5560,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1953,(R Z6572 u99 99),Z1953,Z1953⟩,⟨Z2744,(R Z7444 u99 99),Z2744,Z2744⟩,Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4779,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1312,Z5801,Z1312,Z1312⟩,⟨Z2165,(R Z6834 u89 89),Z2165,Z2165⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7597 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5139,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1557 96),Z6050,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R Z6989 u89 89),Z2338,Z2338⟩,⟨Z3207,(R Z7769 u99 99),Z3207,Z3207⟩⟩,⟨⟨(R Z749 u11 11),Z5365,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6366 u99 99),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7136,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3463⟩,⟨⟨Z1036,Z5624,Z1036,Z1036⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨Z2779,Z7466,Z2779,Z2779⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u116 116),Z5653,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1978,Z6652,Z1978,Z1978⟩,⟨Z2784,Z7473,Z2784,Z2784⟩⟩,⟨⟨Z300,Z4803,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5816,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2170,Z6840,Z2170,Z2170⟩,⟨Z3041,Z7605,Z3041,Z3041⟩⟩,⟨⟨(R u75 Z546 75),Z5156,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1573 32),Z6076,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,Z6994,Z2343,Z2343⟩,⟨Z3234,(R Z7777 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z767 75),Z5374,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1818,(R Z6406 u89 89),Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7143 u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u85 Z1124 85),Z5707,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2030,Z6730,Z2030,Z2030⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7515 u89 89),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R Z348 u69 69),Z4871,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u75 Z1406 75),Z5855,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2218,Z6864,Z2218,Z2218⟩,⟨Z3101,(R Z7696 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5217,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1606 96),(R Z6135 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z7021,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7811,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5409,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6493 u89 89),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R (R (R Z2626 u99 99) u116 116) u119 119),Z7398,(R (R (R Z2626 u99 99) u116 116) u119 119),(R (R (R Z2626 u99 99) u116 116) u119 119)⟩,Z3564⟩⟩,⟨⟨⟨Z181,Z3859,Z181,Z181⟩,⟨(R u85 Z1175 85),Z5743,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z6783,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z7538 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z383,Z4942,Z383,Z383⟩,⟨(R u96 Z1452 96),Z5954,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R Z6935 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u57 57),(R Z7724 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z634,Z5272,Z634,Z634⟩,⟨(R u96 Z1650 96),Z6300,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z7087,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3373⟩,⟨⟨Z967,Z5483,Z967,Z967⟩,⟨Z1924,(R Z6534 u99 99),Z1924,Z1924⟩,⟨(R u113 Z2712 113),Z7420,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3880,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5775,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6808,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2995,(R Z7583 u89 89),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z498 74),Z5055,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),Z5998,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z6961,Z2314,Z2314⟩,⟨Z3163,Z7747,Z3163,Z3163⟩⟩,⟨⟨(R Z697 u10 10),Z5329,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1750,Z6330,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R Z7120 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨Z992,Z5573,Z992,Z992⟩,⟨Z1958,(R Z6594 u99 99),Z1958,Z1958⟩,⟨(R Z2755 u50 50),Z7451,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3771,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5668,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u55 Z1993 55),Z6704,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2790 55),Z7486,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z320,Z4825,Z320,Z320⟩,⟨(R u74 Z1353 74),Z5826,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2177 74),Z6846,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3047,Z7611,Z3047,Z3047⟩⟩,⟨⟨(R u75 Z557 75),Z5167,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),Z6096,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,(R Z7002 u99 99),Z2347,Z2347⟩,⟨(R Z3259 u119 119),(R Z7788 u99 99),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5379,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z6411,Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z7149,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩⟩,⟨⟨⟨Z161,Z3822,Z161,Z161⟩,⟨(R u85 Z1128 85),Z5720,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2039 48),(R Z6737 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7522 u99 99),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z353,Z4879,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5861,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2228 75),Z6881,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3107,(R (R Z7702 u89 89) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u75 Z600 75),Z5231,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1627 32),Z6142,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R Z7071 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7824,Z3328,Z3328⟩⟩,⟨⟨Z923,Z5416,Z923,Z923⟩,⟨Z1874,(R (R Z6500 u89 89) u99 99),Z1874,Z1874⟩,⟨(R u52 Z2648 52),Z7403,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3595⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,⟨(R u85 Z1188 85),Z5747,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),Z7544,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z398,Z5002,Z398,Z398⟩,⟨Z1466,Z5970,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6939,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3138,(R Z7731 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z654,Z5288,Z654,Z654⟩,⟨(R u96 Z1654 96),(R Z6308 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z7093,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3382⟩,⟨⟨Z972,Z5526,Z972,Z972⟩,⟨Z1930,Z6552,Z1930,Z1930⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7435 u89 89) u99 99),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3644⟩⟩,⟨⟨⟨Z285,Z4758,Z285,Z285⟩,⟨(R u96 Z1244 96),Z5785,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z6813,Z2144,Z2144⟩,⟨Z2999,(R Z7588 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z502 74),Z5068,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1534 32),Z6018,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2328,Z6968,Z2328,Z2328⟩,⟨Z3181,Z7753,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z715 74),Z5336,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1756,Z6342,Z1756,Z1756⟩,⟨(R u112 Z2475 112),(R Z7126 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3452⟩,⟨⟨Z1016,Z5583,Z1016,Z1016⟩,⟨Z1963,Z6604,Z1963,Z1963⟩,⟨Z2764,(R Z7456 u99 99),Z2764,Z2764⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3794,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5679,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2007,Z6718,Z2007,Z2007⟩,⟨(R u55 Z2797 55),Z7491,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4857,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1375,Z5830,Z1375,Z1375⟩,⟨(R u74 Z2181 74),(R Z6853 u99 99),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3051,Z7626,Z3051,Z3051⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5184,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1582 32),Z6116,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z7008 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7795 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5393,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1833,Z6420,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7155,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩⟩,⟨⟨⟨Z172,Z3843,Z172,Z172⟩,⟨Z1134,Z5728,Z1134,Z1134⟩,⟨(R u48 Z2048 48),Z6741,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7528,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z365,Z4900,Z365,Z365⟩,⟨(R u32 Z1430 32),Z5868,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6888,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3114,(R Z7707 u89 89),Z3114,Z3114⟩⟩,⟨⟨(R u9 Z619 9),Z5249,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1642 32),Z6152,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z7075,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7847,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u81 81),Z5459,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6508 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7409,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3616⟩⟩,⟨⟨⟨Z192,Z3870,Z192,Z192⟩,⟨(R u32 Z1209 32),Z5757,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u9 Z2096 9),Z6793,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2985,Z7550,Z2985,Z2985⟩⟩,⟨⟨Z404,Z5013,Z404,Z404⟩,⟨(R u85 Z1500 85),(R Z5987 u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2286 112),Z6945,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3150,(R Z7736 u99 99),Z3150,Z3150⟩⟩,⟨⟨(R Z667 u73 73),Z5298,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1658 96),(R Z6316 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R Z7098 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3393⟩,⟨⟨(R Z983 u81 81),Z5547,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1943,Z6562,Z1943,Z1943⟩,⟨Z2737,(R Z7441 u89 89),Z2737,Z2737⟩,Z3651⟩⟩,⟨⟨⟨Z292,Z4775,Z292,Z292⟩,⟨(R u9 Z1266 9),Z5791,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2159 u10 10),(R (R Z6830 u89 89) u99 99),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5083,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z6042,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z6984 u89 89),Z2334,Z2334⟩,⟨Z3191,Z7766,Z3191,Z3191⟩⟩,⟨⟨(R Z746 u11 11),Z5360,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1762 u97 97),Z6350,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2479 112),Z7130,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3458⟩,⟨⟨Z1023,Z5600,Z1023,Z1023⟩,⟨Z1969,Z6624,Z1969,Z1969⟩,⟨Z2776,Z7461,Z2776,Z2776⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5700,Z1115,Z1115⟩,⟨(R (R Z2026 u99 99) u119 119),Z6723,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u55 Z2807 55),Z7500,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z344,Z4861,Z344,Z344⟩,⟨(R u75 Z1396 75),Z5834,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2197,Z6858,Z2197,Z2197⟩,⟨Z3075,(R Z7690 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5191,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1602 96),(R Z6128 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z7014,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7801,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z883,Z5403,Z883,Z883⟩,⟨(R (R Z1865 u99 99) u116 116),Z6438,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩⟩,⟨⟨⟨Z176,Z3852,Z176,Z176⟩,⟨Z1147,Z5733,Z1147,Z1147⟩,⟨(R u112 Z2064 112),Z6747,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),(R Z7532 u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z378,Z4912,Z378,Z378⟩,⟨(R u96 Z1445 96),Z5872,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z6894,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R Z7713 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u9 Z625 9),Z5266,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1646 96),Z6164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z7081,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3352⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5476,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1918 u97 97),(R Z6524 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2687 49),(R Z7414 u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3620⟩⟩,⟨⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u32 Z1218 32),Z5765,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,Z6798,Z2121,Z2121⟩,⟨Z2991,(R Z7578 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5027,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u85 Z1512 85),(R Z5993 u99 99),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2307,Z6952,Z2307,Z2307⟩,⟨Z3155,Z7741,Z3155,Z3155⟩⟩,⟨⟨Z679,Z5306,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6322,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z7104,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3401⟩,⟨⟨(R Z988 u81 81),Z5561,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1954,(R Z6574 u99 99),Z1954,Z1954⟩,⟨Z2748,Z7445,Z2748,Z2748⟩,Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4780,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1316,Z5809,Z1316,Z1316⟩,⟨(R u74 Z2166 74),(R Z6836 u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7598 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5143,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6058 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z6990 u89 89),Z2339,Z2339⟩,⟨Z3208,(R Z7771 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u75 Z761 75),Z5368,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6368 u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R Z7137 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3465⟩,⟨⟨(R Z1037 u116 116),Z5631,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1974,Z6635,Z1974,Z1974⟩,⟨Z2780,Z7467,Z2780,Z2780⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3765,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1070 85),Z5654,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1988,Z6680,Z1988,Z1988⟩,⟨Z2785,Z7480,Z2785,Z2785⟩⟩,⟨⟨Z308,Z4816,Z308,Z308⟩,⟨Z1348,Z5823,Z1348,Z1348⟩,⟨(R u74 Z2171 74),Z6841,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3043,Z7607,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z547 75),Z5160,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1574 32),Z6084,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z6998,Z2344,Z2344⟩,⟨Z3249,(R Z7779 u99 99),Z3249,Z3249⟩⟩,⟨⟨(R u75 Z768 75),Z5376,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1819,(R Z6408 u89 89),Z1819,Z1819⟩,⟨(R u113 Z2506 113),(R Z7144 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩⟩,⟨⟨⟨Z158,Z3818,Z158,Z158⟩,⟨(R u85 Z1125 85),Z5713,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2032 48),Z6733,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R Z7517 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u69 69),Z4874,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1408 u89 89),Z5856,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2219 75),Z6866,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3103 u116 116),(R (R Z7697 u89 89) u99 99),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5225,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1607 96),(R Z6136 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z7030,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,Z7815,Z3318,Z3318⟩⟩,⟨⟨Z920,Z5413,Z920,Z920⟩,⟨(R Z1870 u116 116),(R Z6494 u89 89),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2645 52),(R Z7400 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3566⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R u85 Z1177 85),Z5744,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),(R Z6784 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z7539,Z2962,Z2962⟩⟩,⟨⟨Z385,Z4969,Z385,Z385⟩,⟨(R u96 Z1456 96),Z5956,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6936,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u57 57),(R Z7725 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u9 Z637 9),Z5280,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1651 96),(R Z6305 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z7088,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3375⟩,⟨⟨Z968,Z5505,Z968,Z968⟩,⟨Z1925,(R Z6536 u99 99),Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z7421,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3881,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5776,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R Z6809 u99 99),Z2136,Z2136⟩,⟨Z2996,(R Z7585 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z499 74),Z5058,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1531 32),Z6000,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R Z6962 u99 99),Z2315,Z2315⟩,⟨Z3164,Z7749,Z3164,Z3164⟩⟩,⟨⟨(R u74 Z702 74),Z5330,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1751,Z6331,Z1751,Z1751⟩,⟨(R u112 Z2472 112),(R Z7121 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩,⟨⟨(R u52 Z993 52),Z5574,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1959,(R Z6596 u99 99),Z1959,Z1959⟩,⟨(R Z2756 u50 50),Z7452,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5669,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u55 Z1994 55),Z6708,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2791 55),Z7487,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4828,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1355 u89 89),Z5827,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2178 74),(R Z6848 u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3048,Z7613,Z3048,Z3048⟩⟩,⟨⟨(R u75 Z558 75),Z5171,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1578 32),Z6110,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z7004 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R Z7789 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5381,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u52 Z1824 52),(R Z6414 u99 99),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2512 113),Z7150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3823,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5723,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2041 48),Z6738,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7523,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z354,Z4880,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5864,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2231 75),Z6882,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3108,(R (R Z7703 u89 89) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R u75 Z601 75),Z5234,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1628 32),Z6143,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z7072,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,Z7826,Z3331,Z3331⟩⟩,⟨⟨Z927,Z5417,Z927,Z927⟩,⟨Z1879,(R Z6502 u89 89),Z1879,Z1879⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7404,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3613⟩⟩,⟨⟨⟨Z188,Z3867,Z188,Z188⟩,⟨Z1191,Z5751,Z1191,Z1191⟩,⟨Z2084,Z6790,Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),Z7545,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z5003,Z400,Z400⟩,⟨Z1482,Z5978,Z1482,Z1482⟩,⟨(R u112 Z2279 112),Z6941,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z7732 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z660,Z5289,Z660,Z660⟩,⟨(R u96 Z1655 96),Z6310,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z7094,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩,⟨⟨Z979,Z5529,Z979,Z979⟩,⟨Z1931,Z6557,Z1931,Z1931⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7436 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3645⟩⟩,⟨⟨⟨Z287,Z4759,Z287,Z287⟩,⟨(R u96 Z1245 96),Z5786,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2150,Z6815,Z2150,Z2150⟩,⟨Z3005,Z7589,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z503 74),Z5069,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1535 32),Z6020,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,Z6970,Z2329,Z2329⟩,⟨Z3182,Z7760,Z3182,Z3182⟩⟩,⟨⟨Z721,Z5337,Z721,Z721⟩,⟨(R Z1759 u97 97),Z6344,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2476 112),(R Z7127 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3454⟩,⟨⟨Z1017,Z5585,Z1017,Z1017⟩,⟨Z1966,Z6620,Z1966,Z1966⟩,⟨Z2770,(R Z7458 u99 99),Z2770,Z2770⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5681,Z1095,Z1095⟩,⟨Z2018,(R Z6720 u89 89),Z2018,Z2018⟩,⟨(R u55 Z2801 55),(R Z7492 u99 99),(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z332,Z4858,Z332,Z332⟩,⟨(R Z1383 u11 11),Z5831,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u74 Z2182 74),(R Z6854 u99 99),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3052,Z7631,Z3052,Z3052⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5185,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6118,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z7009,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7796 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5394,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u52 Z1834 52),Z6422,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2554 113),Z7156,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3528⟩⟩,⟨⟨⟨Z173,Z3847,Z173,Z173⟩,⟨Z1137,Z5729,Z1137,Z1137⟩,⟨(R u48 Z2050 48),Z6743,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7529,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,Z4902,Z372,Z372⟩,⟨(R u32 Z1432 32),Z5869,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R Z6890 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R Z7709 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z621,Z5253,Z621,Z621⟩,⟨(R u96 Z1643 96),Z6157,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7077,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7848,Z3339,Z3339⟩⟩,⟨⟨(R Z933 u81 81),Z5464,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6514 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2681,Z7410,Z2681,Z2681⟩,Z3617⟩⟩,⟨⟨⟨Z193,Z3871,Z193,Z193⟩,⟨(R u32 Z1210 32),Z5758,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6795 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2986,Z7551,Z2986,Z2986⟩⟩,⟨⟨Z405,Z5016,Z405,Z405⟩,⟨(R u85 Z1501 85),(R Z5988 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2287 112),(R Z6948 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3152,(R Z7738 u99 99),Z3152,Z3152⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5303,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z7099,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3394⟩,⟨⟨(R Z984 u81 81),Z5548,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1944,Z6564,Z1944,Z1944⟩,⟨Z2742,(R Z7442 u89 89),Z2742,Z2742⟩,Z3661⟩⟩,⟨⟨⟨Z293,Z4776,Z293,Z293⟩,⟨(R (R Z1276 u17 17) u57 57),Z5792,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2162 u10 10),(R Z6831 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7595,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5092,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z6046,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z6985 u89 89),Z2335,Z2335⟩,⟨Z3205,Z7767,Z3205,Z3205⟩⟩,⟨⟨(R Z747 u11 11),Z5362,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1763 u97 97),(R Z6358 u89 89),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2480 112),Z7132,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3460⟩,⟨⟨Z1027,Z5603,Z1027,Z1027⟩,⟨Z1971,Z6628,Z1971,Z1971⟩,⟨Z2777,Z7463,Z2777,Z2777⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3813,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1119 u21 21),Z5702,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2027 u119 119),Z6724,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7512 u89 89),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z345,Z4864,Z345,Z345⟩,⟨(R u75 Z1403 75),Z5836,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2203,Z6860,Z2203,Z2203⟩,⟨Z3081,(R Z7692 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5198,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1603 96),Z6130,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z7015,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7802,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z894,Z5404,Z894,Z894⟩,⟨(R Z1866 u99 99),Z6440,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2558 113),Z7166,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,⟨Z1148,Z5738,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6779,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2942 u89 89),(R Z7534 u99 99),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z379,Z4916,Z379,Z379⟩,⟨(R u96 Z1446 96),Z5879,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6898,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3125,(R Z7715 u89 89),Z3125,Z3125⟩⟩,⟨⟨Z628,Z5267,Z628,Z628⟩,⟨(R u96 Z1647 96),Z6168,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z7084 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3357⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5479,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6528 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7415,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3632⟩⟩,⟨⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R u32 Z1221 32),Z5766,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6799,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2992,(R (R Z7579 u89 89) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z5028,(R (R (R u9 Z429 9) u10 10) u11 11),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨(R Z1515 u89 89),(R Z5994 u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2309,Z6954,Z2309,Z2309⟩,⟨Z3156,Z7743,Z3156,Z3156⟩⟩,⟨⟨Z680,Z5308,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6323,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z7106,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3410⟩,⟨⟨Z989,Z5562,Z989,Z989⟩,⟨Z1955,(R Z6576 u99 99),Z1955,Z1955⟩,⟨Z2749,Z7446,Z2749,Z2749⟩,Z3668⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4789,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1322,Z5810,Z1322,Z1322⟩,⟨Z2167,(R Z6837 u89 89),Z2167,Z2167⟩,⟨Z3031,(R Z7600 u99 99),Z3031,Z3031⟩⟩,⟨⟨(R u75 Z543 75),Z5146,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1559 96),Z6062,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z6991 u89 89),Z2340,Z2340⟩,⟨Z3210,(R Z7773 u99 99),Z3210,Z3210⟩⟩,⟨⟨(R u75 Z762 75),Z5369,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6374,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z7138 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3467⟩,⟨⟨(R Z1038 u116 116),Z5633,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1975,Z6636,Z1975,Z1975⟩,⟨Z2781,Z7469,Z2781,Z2781⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35050 ok35050)
