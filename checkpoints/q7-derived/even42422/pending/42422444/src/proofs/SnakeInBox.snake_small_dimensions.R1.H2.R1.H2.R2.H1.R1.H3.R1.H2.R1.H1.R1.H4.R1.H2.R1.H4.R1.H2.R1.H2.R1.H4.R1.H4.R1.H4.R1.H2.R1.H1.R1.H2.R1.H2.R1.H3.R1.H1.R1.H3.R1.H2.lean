import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s41911 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3326221) (lf 882798990016725012) (lf 2113542)) (node (lf 122608365592731) (lf 8043564121643404345360) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 9371765743541136310324) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1157562554597195818) (lf 8389369941) (lf 8389369941))) (node (node (lf 1207006484530167821) (lf 3359035) (lf 1108000967121059862) (lf 1207006484530167821)) (node (lf 163831125213227) (lf 9371765728147973521432) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436416069) (lf 9372081032898448162936) (lf 5436416069) (lf 5436416069)) (node (lf 133056612303042) (lf 747687707224080392) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 114908697059469) (lf 3408241) (lf 7748542328248197529636) (lf 114908697059469)) (node (lf 7583703085) (lf 7600896313666168111132) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 725164211931660302) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 9224110704167666089996) (lf 2023667) (lf 2023667))) (node (node (lf 972865490711134344) (lf 954870335600754742) (lf 135253084438596) (lf 972865490711134344)) (node (lf 8120639541) (lf 7822338308443889827870) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 91269800140826) (lf 135804653068499) (lf 135804653068499)) (node (lf 138005018534075) (lf 909818393724010510) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 134148204101652) (lf 1543577607)) (node (lf 1319065) (lf 9150485859658302554128) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 115459526328402) (lf 6376087631) (lf 6376087631))) (node (node (lf 6346382602072256233604) (lf 3342661) (lf 945847191548346394) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 7896134288639582126104) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813212455051) (lf 725162012505718792) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549839560) (lf 9002776794681489833992) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 29139004497941) (lf 3473785) (lf 93469629317162) (lf 29139004497941)) (node (lf 16308986037) (lf 7896134290838605381660) (lf 16308986037) (lf 16308986037)) (node (lf 50033618231379) (lf 1157559254183215118) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 1107993269868462092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558611) (lf 1144046259834699888) (lf 135256305729644) (lf 102814874558611)) (node (lf 67624193450027) (lf 7379508369780556333096) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 1125988427864424474) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 9224254820455253835790) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205152083657170950) (lf 3522845) (lf 7231862349700968775702) (lf 9740205152083657170950)) (node (lf 1026919682631049348) (lf 9298113855443775946768) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 8855419042361449857082) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 630578721870413832) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593097067841052678) (lf 3162451) (lf 9224254827052323602458) (lf 9961593097067841052678)) (node (lf 846773498580123812) (lf 7822131141761518780444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551661581) (lf 135250735857672) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868428) (lf 1108019657879486472) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 47830836371463) (lf 3359103) (lf 1098993768940339282) (lf 47830836371463)) (node (lf 93091568025198314593222676) (lf 6862963501421172195358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 141298653020180) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 945833992576466958) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 7527172396562072010796) (lf 12550758555) (lf 12550758555)) (node (lf 52232909905995) (lf 1125990077601628196) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310257855) (lf 765694402843820052) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 11476770955) (lf 3522857) (lf 765694407273168918) (lf 11476770955)) (node (lf 11879653543) (lf 7526983234382605828120) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 9298276018015710412876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 6051207670890045292552) (lf 1810649) (lf 1810649))) (node (node (lf 1187857) (lf 3539291) (lf 91270471843876) (lf 1187857)) (node (lf 96218744414351) (lf 9371720694350722990108) (lf 96218744414351) (lf 96218744414351)) (node (lf 990906280989720716) (lf 882794047046451212) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131957100495022) (lf 7231799293808627335180) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 963870386017198226) (lf 878304192388087836) (lf 1107996570416660522) (lf 963870386017198226)) (node (lf 12819292327) (lf 9371765731446508404766) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 1157515274254319638) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130777) (lf 747682210068512782) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044242358287) (lf 9297870661063897497616) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 9371909854331165917228) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 16510140577) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 91270471254036) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 909834881834975252) (lf 1204363)) (node (lf 7010483411371519295630) (lf 7379517363785671557136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 7822347327737772490804) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 141300398391364) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479093899) (lf 3375425) (lf 1108019658819010582) (lf 112710479093899)) (node (lf 129204361732267) (lf 7600959361861928157208) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399365) (lf 10805583892) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 1107975677413720072) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3506545) (lf 945846088949710884) (lf 97316510998665)) (node (lf 11879702701) (lf 8855274910680699322396) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 91270270795790) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 945847190608822284) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 963880284506996808) (lf 9002956974950468698186) (lf 1269787)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 765700457674129434) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372081034554964132026) (lf 135251071451150) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 188423) (lf 3522841) (lf 1126034055449444372) (lf 188423)) (node (lf 160531650773029) (lf 7822338300747308433424) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 1126015366369067090) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 1125991176643493914) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 9298113859841822457880) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226456770) (lf 141298385354760) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549610152) (lf 9002893888271801679880) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1243022086335823893) (lf 3219847) (lf 909834888009039940) (lf 1243022086335823893)) (node (lf 16308986003) (lf 9298113862040845713436) (lf 16308986003) (lf 16308986003)) (node (lf 185823505596499) (lf 1125988427059118094) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461525) (lf 9224281840953506480140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194820755) (lf 7379382255796850196496) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751533025091610) (lf 8855355982071061905448) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 765702107411333156) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 9224281842053018107918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110511187370117) (lf 3473695) (lf 9002749780780306956310) (lf 110511187370117)) (node (lf 12215189671) (lf 9372080975723843518480) (lf 12215189671) (lf 12215189671)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 9002650693891923230728) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3293523) (lf 945840591391571994) (lf 113809185431691)) (node (lf 846773498580074636) (lf 9150296715071022415900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 88520081440780) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734827) (lf 6272532573176966791180) (lf 17114734827) (lf 17114734827))) (node (node (lf 10256777044238889312262) (lf 3506559) (lf 16510140524) (lf 10256777044238889312262)) (node (lf 16443220149) (lf 6862972508620426952734) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 115459526115348) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310192311) (lf 5682272792713718054926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 7896125292435443646508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 107763280150561) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 82470620020756) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13624270987) (lf 3260715) (lf 7748515298953851863062) (lf 13624270987)) (node (lf 97318121808009) (lf 8855148807692109463576) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 9372081009808703979598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 7748308125674411048968) (lf 1777873) (lf 1777873))) (node (node (lf 26939175854089) (lf 3408225) (lf 7231889378995314442276) (lf 26939175854089)) (node (lf 11745452175) (lf 7527055294175667142684) (lf 11745452175) (lf 11745452175)) (node (lf 14027448523) (lf 945844441829752844) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200706608) (lf 1107967981100646412) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 13745439023113) (lf 878297595452440606) (lf 135251339608106) (lf 13745439023113)) (node (lf 16577388711) (lf 7822257243650597011486) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716114) (lf 1157518572789252118) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979483) (lf 1107970180258152462) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 6862963493724590800912) (lf 52228882915343) (lf 52228882915343)) (node (lf 12684992669) (lf 9298276000423524368428) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 882798996258062378) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 90167201529876) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9463472261) (lf 3522833) (lf 945866977925742612) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 7527109330774125920272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9298113875234985246772) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1126007669787672644) (lf 14832853149) (lf 14832853149))) (node (node (lf 112709673787525) (lf 3506497) (lf 7453223280784909303834) (lf 112709673787525)) (node (lf 837765199746654346) (lf 9298059816646293913624) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972891882211803272) (lf 17247862817) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175112393) (lf 909818393321357320) (lf 16175112393) (lf 16175112393))) (node (node (lf 7674638256168252850312) (lf 3277173) (lf 1098968476817391652) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 7527172387765978988572) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 882794047180668942) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1125991175703969804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 1144026468625399884) (lf 135253487091786) (lf 50031738740763)) (node (lf 12416622761) (lf 8855419026968287068190) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101206) (lf 1157536165243994138) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727732084845) (lf 765690009226657806) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133315338247) (lf 3277083) (lf 6272586621870053474326) (lf 40133315338247)) (node (lf 125905692598437) (lf 9150503874056812068880) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 8855355991966666555450) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 137449758998636) (lf 8523603999) (lf 8523603999))) (node (node (lf 25839664226311) (lf 3244363) (lf 9002776804577094483994) (lf 25839664226311)) (node (lf 97318390292645) (lf 6198817663272125448220) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 1157532865501102088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925291) (lf 9002920909869565952008) (lf 1925291) (lf 1925291))) (node (node (lf 1237015) (lf 3342715) (lf 135253084913732) (lf 1237015)) (node (lf 133053390684306) (lf 9298140883638609985564) (lf 133053390684306) (lf 133053390684306)) (node (lf 8929206034056162730178) (lf 141297579147284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 1098955282677858316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120409073868939) (lf 7895891089861657165840) (lf 120409073868939) (lf 120409073868939)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 909817295487451172) (lf 16711885013) (lf 16711885013)) (node (lf 1720445434923532350) (lf 9224317870850037137422) (lf 1720445434923532350) (lf 1720445434923532350)))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 909818394260881430) (lf 110512261243017)) (node (lf 10920724719606218129416) (lf 6862891440528599253016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 178126521466949) (lf 9372026963314640552008) (lf 178126521466949) (lf 178126521466949)) (node (lf 729169) (lf 738665108095533064) (lf 729169) (lf 729169))) (node (node (lf 113810124955787) (lf 3473749) (lf 135250265866266) (lf 113810124955787)) (node (lf 1360121175547961358) (lf 7379454319987958022172) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 121509793849485) (lf 725164211797442572) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 91268860510220) (lf 17114734767) (lf 17114734767))) (node (node (lf 118207768879251) (lf 954870333050617872) (lf 137455463612538) (lf 118207768879251)) (node (lf 1499191) (lf 7379508364282998194206) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 134151224066068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371592886) (lf 7231799294908138962958) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127663781805736230924) (lf 9371648630159615164432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 111061815795786) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105597) (lf 91269800083476) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3391789) (lf 9224254824853300346902) (lf 1155085)) (node (lf 11342749833) (lf 7527046284777389129752) (lf 11342749833) (lf 11342749833)) (node (lf 712777) (lf 9371927891819419615318) (lf 712777) (lf 712777)) (node (lf 1712289) (lf 6051225685288554807304) (lf 1712289) (lf 1712289))) (node (node (lf 44533509398537) (lf 3514795) (lf 1107978977827700772) (lf 44533509398537)) (node (lf 12819226767) (lf 9150395794262824747036) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 1098966829160628236) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974449) (lf 1107970180123934732) (lf 1974449) (lf 1974449))) (node (node (lf 48929945329673) (lf 981891931754414110) (lf 9002920942854914785348) (lf 48929945329673)) (node (lf 135802505322647) (lf 9150422816960100646942) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 88520753250326) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104218) (lf 7453223274187839537166) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86441664234464075638292494) (lf 7822194185559232315408) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228341791) (lf 9297996778346138517550) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 945849391041364010) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 93469628776468) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13221601413) (lf 3293461) (lf 1126010965704917012) (lf 13221601413)) (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 499769) (lf 9372080995515052818484) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 141300801044554) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3195205) (lf 9224110711864247484442) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 8855355973274968883224) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459003467) (lf 1157502079175065608) (lf 181425459003467) (lf 181425459003467)) (node (lf 16712081609) (lf 135251071401992) (lf 16712081609) (lf 16712081609))) (node (node (lf 14161207443) (lf 3375481) (lf 1126035157779693604) (lf 14161207443)) (node (lf 16174686377) (lf 8043699236229295472668) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 945844441963970574) (lf 16174948553) (lf 16174948553)) (node (lf 136905641320661) (lf 1107978976217088012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1270064576834289691) (lf 981901280086278228) (lf 135254023962706) (lf 1270064576834289691)) (node (lf 16711622809) (lf 9298239963929923944478) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 141297579819034) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 7453367389375915655182) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 693636813235109910) (lf 40133852274697)) (node (lf 125906229436549) (lf 7896134284241535614992) (lf 125906229436549) (lf 125906229436549)) (node (lf 1450145) (lf 8043735281518988918842) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 137455463571578) (lf 17114587355) (lf 17114587355))) (node (node (lf 25840603750407) (lf 3391821) (lf 7748515301152875118618) (lf 25840603750407)) (node (lf 103915460059277) (lf 6862900449926877265948) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 1157540562082611208) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1108000966181535752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238247673863) (lf 3441021) (lf 1098989370893828170) (lf 30238247673863)) (node (lf 64325524299813) (lf 9372080982320913285148) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 11141390356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298262528114529304756) (lf 738668406630416398) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8043618172539944263818) (lf 6346382602065745772560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325083) (lf 9297969755648862617644) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 141298250907684) (lf 16711884953) (lf 16711884953)) (node (lf 17114816759) (lf 1126035156303298574) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 900812294652502148) (lf 3326245) (lf 135251071516694) (lf 900812294652502148)) (node (lf 101716168335525) (lf 8043483061248158040088) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 9298140910026889052236) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 945830694041583624) (lf 1827033) (lf 1827033))) (node (node (lf 927828394321764490) (lf 3539287) (lf 765703207124287524) (lf 927828394321764490)) (node (lf 97318524477583) (lf 7600833263271384809500) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 91270270779404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772278959) (lf 1098955282677137420) (lf 15772278959) (lf 15772278959))) (node (node (lf 100615985488019) (lf 954870333587488792) (lf 1107993271881728042) (lf 100615985488019)) (node (lf 12416639127) (lf 6863008537417445982238) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771155) (lf 141304022384660) (lf 134704738771155) (lf 134704738771155)) (node (lf 1693423836756377656) (lf 9002686725987477143566) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 990895282853224602) (lf 7526983229984559317008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 9371873825534146887724) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 115459862044754) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 84669643309076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 3522863) (lf 1107996569074483222) (lf 42334217805837)) (node (lf 32438747504683) (lf 7822230218754297856024) (lf 32438747504683) (lf 32438747504683)) (node (lf 647175) (lf 9372026973210245202010) (lf 647175) (lf 647175)) (node (lf 1876163) (lf 7453178234893030866952) (lf 1876163) (lf 1876163))) (node (node (lf 82209907429036952849072136) (lf 3309933) (lf 882795694166409252) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 7822239228152575868956) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 1157562552583929868) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 7748371178268217606156) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107194376) (lf 918841537910636588) (lf 9002956971651933814852) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 7896107270340352737310) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897046) (lf 141303754178582) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204713140459) (lf 1107975677816373262) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 87421577519247) (lf 9297933711458680799248) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 8043708253324154880046) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1157559256062263338) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 11140956180) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1138821) (lf 3211535) (lf 945849385739436052) (lf 1138821)) (node (lf 105014031999119) (lf 7379508356586416799760) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 8043618184630142189620) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 909834887673495620) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743115) (lf 3506491) (lf 9224317875248083648534) (lf 95117487743115)) (node (lf 163831125229611) (lf 7379535382582227583000) (lf 163831125229611) (lf 163831125229611)) (node (lf 5973286981) (lf 141296371245064) (lf 5973286981) (lf 5973286981)) (node (lf 2007269) (lf 7453223270889304653832) (lf 2007269) (lf 2007269))) (node (node (lf 97316511015049) (lf 3441009) (lf 9002920925262728740900) (lf 97316511015049)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1157509776159227918) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 765703205513674764) (lf 16846315731) (lf 16846315731))) (node (node (lf 972878685320454294) (lf 963877534855512118) (lf 1108019661906018372) (lf 972878685320454294)) (node (lf 3825541145) (lf 8043699237328807100446) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 91270270894106) (lf 122609976631447) (lf 122609976631447)) (node (lf 138004481663163) (lf 945847190743040014) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 73735) (lf 3424537) (lf 16509665300) (lf 73735)) (node (lf 1319057) (lf 9298059812248247402512) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 8043744286519220420662) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1098993768604794962) (lf 8523604059) (lf 8523604059))) (node (node (lf 7526974222789667537028) (lf 3162439) (lf 91269800755226) (lf 7526974222789667537028)) (node (lf 33538124898317) (lf 9298086838244058185752) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314784459) (lf 725164211529007112) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839528) (lf 1107978975948652552) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 46731190542357) (lf 3506553) (lf 1098971778707783722) (lf 46731190542357)) (node (lf 12550856851) (lf 8043708243428550230044) (lf 12550856851) (lf 12550856851)) (node (lf 1522266157846528083) (lf 135249459945486) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 909804097791148044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603027) (lf 1144052856904466556) (lf 137455463252076) (lf 120407060603027)) (node (lf 67624193450011) (lf 9371765736944066543656) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 1157562553523453978) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 7748542316153569624078) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 92918464454789) (lf 3359007) (lf 7453223278585886048278) (lf 92918464454789)) (node (lf 100617059377319) (lf 9298140877041540218896) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 639585915219591176) (lf 17114587343) (lf 17114587343))) (node (node (lf 9961593105863934074886) (lf 3195219) (lf 7748542322750639390746) (lf 9961593105863934074886)) (node (lf 792728653582860428) (lf 7895918118056491204636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344237589254090412032012) (lf 1125988426656464904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441600868396) (lf 1126035155900645384) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47832447049751) (lf 3383707) (lf 135254024437842) (lf 47832447049751)) (node (lf 12416622757) (lf 7527046288075924013086) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158293) (lf 107762944606228) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 78072573493262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025429) (lf 7379400270195359711248) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845856939) (lf 9298059827641410191404) (lf 16845856939) (lf 16845856939)) (node (lf 52232909840411) (lf 1157562554194542628) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099733975230) (lf 882787994900283412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13624254603) (lf 3162411) (lf 9002776802378071228438) (lf 13624254603)) (node (lf 101716168335497) (lf 7600770210677578252312) (lf 101716168335497) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 9372062994310682837068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 747680010642571272) (lf 1810641) (lf 1810641))) (node (node (lf 9346855575561) (lf 3318163) (lf 1098969579550310436) (lf 9346855575561)) (node (lf 11745452199) (lf 6715398554930970476572) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 1157532865769537548) (lf 1695823) (lf 1695823)) (node (lf 139654084542638) (lf 7453160222693544607756) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 963870386419859607) (lf 918841536836894748) (lf 9002956957358282653738) (lf 963870386419859607)) (node (lf 12819292311) (lf 7379535385880762466334) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206597) (lf 91270270861334) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130745) (lf 6272586617472006963214) (lf 16712130745) (lf 16712130745))) (node (node (lf 34636696870935) (lf 7527028265980833103888) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 17248993446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 882795691481792532) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3440913) (lf 945863679390810132) (lf 1597579)) (node (lf 8191075032088930599054) (lf 7527091316375616405520) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 7896161325630509187124) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 1098986072023400516) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552835723) (lf 3408193) (lf 1126035156840169494) (lf 112711552835723)) (node (lf 102815948431499) (lf 7822320290746845429784) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564270277) (lf 88521021857818) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 9224110701968642834440) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3539313) (lf 9002956954059747770404) (lf 114908697043081)) (node (lf 11879702697) (lf 9150422815860589019164) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 141298385403918) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 91268861231116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 954875284275494988) (lf 1108000970610720842) (lf 32437673631771)) (node (lf 12416639145) (lf 9298086841542593069086) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 1157518573057687578) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9298289549712696230074) (lf 1125991175838187534) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122313) (lf 3162395) (lf 137455463251988) (lf 1122313)) (node (lf 160532187643941) (lf 7896125277042280857616) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548473) (lf 9372080996614564446262) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 134151224066156) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3457353) (lf 7231889373497756303386) (lf 7527046286980976582788)) (node (lf 59927477723149) (lf 8043744270026546003992) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043708269824413548682) (lf 765700456466169864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664285675688) (lf 1107993269600026632) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1243039678521868309) (lf 3244411) (lf 945863685028069444) (lf 1243039678521868309)) (node (lf 102266796671122) (lf 8043744272225569259548) (lf 102266796671122) (lf 102266796671122)) (node (lf 120410953392339) (lf 88520752545812) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 945832894810177548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102815008776331) (lf 7526956208386795044880) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 9298077839840896450600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 1157518573728776228) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 945833994321805326) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 92919001391241) (lf 3490079) (lf 1107975678353244182) (lf 92919001391241)) (node (lf 12215238823) (lf 5829873772398985314328) (lf 12215238823) (lf 12215238823)) (node (lf 1459212463857270853) (lf 8855355999663247949896) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 1107963582785634312) (lf 778329) (lf 778329))) (node (node (lf 113810124972175) (lf 3342675) (lf 9002956948562189631514) (lf 113810124972175)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 141296639574028) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161551) (lf 7748272099076415275020) (lf 16175161551) (lf 16175161551))) (node (node (lf 10256777044239291965446) (lf 3539327) (lf 137450094542956) (lf 10256777044239291965446)) (node (lf 16443154597) (lf 8043564129339985739806) (lf 16443154597) (lf 16443154597)) (node (lf 51132995510293) (lf 141301337702420) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050661371822294) (lf 6051207674188580175886) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127537679366701088780) (lf 7895909104260166680592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 8043699245025388494892) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 107763280912452) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 1098960780235292692) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11476885643) (lf 3309867) (lf 882787997585014806) (lf 11476885643)) (node (lf 11879653541) (lf 9297870665461944008728) (lf 11879653541) (lf 11879653541)) (node (lf 5839118409) (lf 9372026969911710318676) (lf 5839118409) (lf 5839118409)) (node (lf 2105561) (lf 675614718144200712) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898505) (lf 3440993) (lf 7453250307880231714852) (lf 44531361898505)) (node (lf 105015105872015) (lf 7600842270470639566876) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1157540562351046668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200477232) (lf 6051225687487578062860) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 31337759301653) (lf 878304192522305566) (lf 1108019660161187882) (lf 31337759301653)) (node (lf 16577388695) (lf 7896044219945569435678) (lf 16577388695) (lf 16577388695)) (node (lf 1098997070630109380) (lf 882794047717539862) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979451) (lf 747687707626733582) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 7379472327789397770256) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1157532867782803498) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 1098968476816801812) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 11074084997) (lf 3178773) (lf 111057922768916) (lf 11074084997)) (node (lf 1318945) (lf 8043618164838932889616) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 9371900851529957670964) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1157562556342026308) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293082253) (lf 3522881) (lf 7748371185964799000602) (lf 95118293082253)) (node (lf 1053944579064430763) (lf 9371846792941266337816) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1663051) (lf 17248993313) (lf 1663051) (lf 1663051)) (node (lf 16175112361) (lf 945847190340386824) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674638256168252833928) (lf 3309941) (lf 135250936954916) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 8043681221830785957916) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1157532865903755278) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 7231889365801174908940) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270046982769180699) (lf 963883583041880142) (lf 1108019662308671562) (lf 1270046982769180699)) (node (lf 12416622745) (lf 9150566932148176764958) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 945844442769276954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084829) (lf 9002776797980024717326) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 22541666164743) (lf 3293467) (lf 7231817313704694988822) (lf 22541666164743)) (node (lf 99517145063557) (lf 9298077826646756917264) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 9298077849736501100602) (lf 1515697) (lf 1515697)) (node (lf 105785658223678075989245982) (lf 141304022384748) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 25840603766799) (lf 3260747) (lf 1107978977156612122) (lf 25840603766799)) (node (lf 97318390292621) (lf 6346391615862070296604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 909815644542287880) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1107996568134959112) (lf 16846250187) (lf 16846250187))) (node (node (lf 17044108140551) (lf 3375485) (lf 1126007670123216964) (lf 17044108140551)) (node (lf 133053390700690) (lf 9371927859933582409756) (lf 133053390700690) (lf 133053390700690)) (node (lf 8043744303020015894674) (lf 90170758299668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513076) (lf 135249326342156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6862900449933387776138) (lf 8043465042451602014224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 7527055302971760164908) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 1157536165915082788) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 1098956382189486094) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 756688309946753156) (lf 3227941) (lf 945847191279910934) (lf 756688309946753156)) (node (lf 1333096279248805896) (lf 7379400274593406222360) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 117111747322053) (lf 9372081006510169096264) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 91268592074760) (lf 1056857) (lf 1056857))) (node (node (lf 113811198697611) (lf 3539285) (lf 1125984577426128922) (lf 113811198697611)) (node (lf 97318524510375) (lf 8043537106642709839900) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 1157509776025010188) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174932143) (lf 765688905285664780) (lf 16174932143) (lf 16174932143))) (node (node (lf 100615985504407) (lf 963877532305375248) (lf 7453367404769078444074) (lf 100615985504407)) (node (lf 1396149973103861782) (lf 7822230222052832739358) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 102762974726248130400632852) (lf 141303619682324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280234678) (lf 7453160223793056235534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 103914386186381) (lf 6346391609265000529936) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 7896134299634698403884) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 141300801519690) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 882790193923571732) (lf 2105593) (lf 2105593)))) (node (node (node (lf 24740957921293) (lf 3457325) (lf 7748542320551616135190) (lf 24740957921293)) (node (lf 11879653513) (lf 9297933715856727310360) (lf 11879653513) (lf 11879653513)) (node (lf 598023) (lf 9372026971011221946454) (lf 598023) (lf 598023)) (node (lf 9445732885817342951584) (lf 747682209665859592) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82208726765350394861289480) (lf 3539297) (lf 9224137738959569895460) (lf 82208726765350394861289480)) (node (lf 7010555477762724118670) (lf 9297969746852769595420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 1157559254048997388) (lf 13893197967) (lf 13893197967)) (node (lf 16174948529) (lf 747687707492515852) (lf 16174948529) (lf 16174948529))) (node (node (lf 48932092846101) (lf 1080971123556745246) (lf 1107996572161491012) (lf 48932092846101)) (node (lf 135801968320663) (lf 9297996769550045495326) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401683) (lf 141297311383574) (lf 5973401683) (lf 5973401683)) (node (lf 1702429936701104186) (lf 7748371179367729233934) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 86441664369572614550798358) (lf 7895981161854204739600) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 9371783754641110941742) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1157540564364312618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 107763280150548) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221798021) (lf 3326229) (lf 115455969345556) (lf 13221798021)) (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 499761) (lf 8043618185729653817398) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 1098989370558283850) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3227973) (lf 765703206453198874) (lf 112710479093893)) (node (lf 1417261) (lf 9298077831044803428376) (lf 1417261) (lf 1417261)) (node (lf 181425459019851) (lf 725157614459142152) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712081577) (lf 1125991175435534344) (lf 16712081577) (lf 16712081577))) (node (node (lf 1269907) (lf 3408249) (lf 882798996593606698) (lf 1269907)) (node (lf 16174686353) (lf 9298077833243826683932) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 88520216379406) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 7748515293456293724172) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87421711769747) (lf 1080980471888609364) (lf 1126015363751706706) (lf 87421711769747)) (node (lf 1531963) (lf 9372026940224896368670) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1098966830100152346) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366077) (lf 7748515294555805351950) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 9002704744784033169430) (lf 40134926016521)) (node (lf 1026919682631073957) (lf 8043708236831480463376) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 8043744288718243676218) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 141304023400570) (lf 14967070879) (lf 14967070879))) (node (node (lf 43432789794823) (lf 3457357) (lf 882790196608270362) (lf 43432789794823)) (node (lf 97318390243469) (lf 7379409283991684235292) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 141296371859464) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 9224317867551502254088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830433718279) (lf 3473789) (lf 135253487566922) (lf 47830433718279)) (node (lf 64324987297813) (lf 6862945487022662680606) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 11141128212) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 91268994727950) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845889723) (lf 9371765739143089799212) (lf 16845889723) (lf 16845889723)) (node (lf 9150562459341049888920) (lf 1157559255659610148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114816703) (lf 693636807732150292) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 900812294652559497) (lf 3424553) (lf 1125991176375058454) (lf 900812294652559497)) (node (lf 92919941079177) (lf 6346391613663047041048) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 9371927886321861476428) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827025) (lf 1098953083653881864) (lf 1827025) (lf 1827025))) (node (node (lf 927837190414786698) (lf 3359067) (lf 882796797436133412) (lf 927837190414786698)) (node (lf 11879702695) (lf 7822194192156302082076) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 141298385387532) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114456239) (lf 135249325621260) (lf 17114456239) (lf 17114456239))) (node (node (lf 118209782210711) (lf 963877532842246168) (lf 7748542331546732412970) (lf 118209782210711)) (node (lf 16577405111) (lf 7379517371482252951582) (lf 16577405111) (lf 16577405111)) (node (lf 121510330785989) (lf 725164212468531222) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710125068344) (lf 1107967981234864142) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8117414157133615939724) (lf 7600770206279531741200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 8043744281021662281772) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 11141390444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 1098962979258581012) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1206988891270283277) (lf 3391797) (lf 9224281846451064619030) (lf 1206988891270283277)) (node (lf 1342104577880981547) (lf 9150395792063801491480) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 712711) (lf 9372081016405773746266) (lf 712711) (lf 712711)) (node (lf 1990891) (lf 7748326140072920563720) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849055752) (lf 3342701) (lf 9002893903664964468772) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 8043600157037493141532) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 88520215658510) (lf 5436465225) (lf 5436465225)) (node (lf 2007283) (lf 738667311950757900) (lf 2007283) (lf 2007283))) (node (node (lf 119307280507017) (lf 954870335063883822) (lf 1108000970208067652) (lf 119307280507017)) (node (lf 8120639543) (lf 8043681222930297585694) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1125988427595989014) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 9224110705267177717774) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031895) (lf 9371720687753653223440) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 8043744282121173909550) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 135251340042282) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 134151559610388) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 1204357) (lf 3244303) (lf 1098971775351734292) (lf 1204357)) (node (lf 122606218043535) (lf 7527082309176361648144) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 7822338320538517733428) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 945863684692525124) (lf 8389369933) (lf 8389369933))) (node (node (lf 112709673787531) (lf 3522875) (lf 1098960780235997206) (lf 112709673787531)) (node (lf 102816082665643) (lf 7527109335172172431384) (lf 102816082665643) (lf 102816082665643)) (node (lf 4899512329) (lf 88520082333708) (lf 4899512329) (lf 4899512329)) (node (lf 1876165) (lf 7748371176069194350600) (lf 1876165) (lf 1876165))) (node (node (lf 114908697059465) (lf 3457393) (lf 1107996570014007332) (lf 114908697059465)) (node (lf 7583703081) (lf 7896044218846057807900) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 738678859104550926) (lf 7583965257) (lf 7583965257)) (node (lf 2056435) (lf 882796795825520652) (lf 2056435) (lf 2056435))) (node (node (lf 7969822190145161576584) (lf 1144021519950659638) (lf 1126035159927177284) (lf 7969822190145161576584)) (node (lf 8120639529) (lf 9371864810638310735902) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 91269800927258) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 91268995448846) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1543626759) (lf 3473689) (lf 137447141638164) (lf 1543626759)) (node (lf 1351717) (lf 9371846788543219826704) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9371909859828724056118) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 135254024396882) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 1098969578879221786) (lf 7527046280383705464964)) (node (lf 59927477723179) (lf 8043735262827291246616) (lf 59927477723179) (lf 59927477723179)) (node (lf 129207314800843) (lf 738678858701897736) (lf 129207314800843) (lf 129207314800843)) (node (lf 131956697792680) (lf 7453367386077380771848) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 46732801155093) (lf 3539321) (lf 135251340083242) (lf 46732801155093)) (node (lf 16308986039) (lf 7896161312436369653788) (lf 16308986039) (lf 16308986039)) (node (lf 185823237144659) (lf 135250735906830) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641205941) (lf 9002920912068589207564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102814874558603) (lf 5756068777307456864272) (lf 102814874558603) (lf 102814874558603)) (node (lf 67623924883483) (lf 7379535391378320605224) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 91270472278052) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975708) (lf 9002920913168100835342) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 110510650499205) (lf 3408159) (lf 7748371183765775745046) (lf 110510650499205)) (node (lf 100067236446375) (lf 9371927853336512643088) (lf 100067236446375) (lf 100067236446375)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 747675612595994632) (lf 14966972575) (lf 14966972575))) (node (node (lf 9961593105864873598982) (lf 3227987) (lf 909811794372542490) (lf 9961593105864873598982)) (node (lf 846773498580123788) (lf 8043492070646436053020) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939109294114947084) (lf 1157562552315494408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639371844329504812) (lf 6051171644292049518604) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10256632915856673923078) (lf 3441023) (lf 1126015366704611410) (lf 10256632915856673923078)) (node (lf 16443187381) (lf 7600833264370896437278) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610181) (lf 141300398063636) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 1098956382188765198) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 51129237069845) (lf 7526974222785304559632) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845856923) (lf 7600977387255553949740) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 93469629751338) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 909809593067159572) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10403045515) (lf 3195179) (lf 1107978976888176662) (lf 10403045515)) (node (lf 12416524455) (lf 7895918115857467949080) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 7231799291609604079624) (lf 2105565) (lf 2105565))) (node (node (lf 26939175854093) (lf 3342687) (lf 135251071631396) (lf 26939175854093)) (node (lf 105015105904783) (lf 6862972507520915324956) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302214671) (lf 909815644810723340) (lf 5302214671) (lf 5302214671)) (node (lf 139653681889454) (lf 7748308127873434304524) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 963870386419851410) (lf 954870333855924252) (lf 1108000968463237162) (lf 963870386419851410)) (node (lf 16577454263) (lf 7527109338470707314718) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406084) (lf 141298385469462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 7231817309306648477710) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915351) (lf 6420241635954756255760) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058205) (lf 9298239971626505338924) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 137450094862458) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 909817289648668692) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597587) (lf 3457297) (lf 135253084110868) (lf 1597587)) (node (lf 8191210140627843104918) (lf 9371765723749927010320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 8855392017465150701620) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1157559257807093828) (lf 14832853197) (lf 14832853197))) (node (node (lf 86321394720901) (lf 3440961) (lf 747687708432039962) (lf 86321394720901)) (node (lf 129205167038635) (lf 7896107267041817853976) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 93469293944874) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 765703205245239304) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 3178869) (lf 1108000968060583972) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 9297996768450533867548) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 765700456868823054) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 1098969577939697676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 963882483530252364) (lf 9224317903835385970762) (lf 50029859676187)) (node (lf 12416639129) (lf 8043735266125826129950) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 882794047985975322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372076526007534436538) (lf 7453250295785603809294) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 13745036271623) (lf 3195163) (lf 6051225692985136201750) (lf 13745036271623)) (node (lf 160532187676709) (lf 8043699229632225706000) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548465) (lf 8043681238323460374586) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 141303619682412) (lf 8523604047) (lf 8523604047))) (node (node (lf 1171471) (lf 3539273) (lf 7453250302382673575962) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 9372026936926361485336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 1157518571849728008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 7748542312855034740744) (lf 2056427) (lf 2056427))) (node (node (lf 1243039680132481045) (lf 3277179) (lf 107763280478276) (lf 1243039680132481045)) (node (lf 133053390700724) (lf 8855419025868775440412) (lf 133053390700724) (lf 133053390700724)) (node (lf 118211795902611) (lf 141297310679060) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664330421) (lf 9002956940865608237068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194820747) (lf 7600743184681767469072) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107371) (lf 9371864816135868874792) (lf 12685107371) (lf 12685107371)) (node (lf 14564384921) (lf 882795697723179044) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204125884) (lf 9002956941965119864846) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 765703206184763414) (lf 110511187435657)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 9298077857433082495048) (lf 178125984563269) (lf 178125984563269)) (node (lf 778321) (lf 675614712372822024) (lf 778321) (lf 778321))) (node (node (lf 113811198713999) (lf 3391829) (lf 1108000967389495322) (lf 113811198713999)) (node (lf 26941189349391) (lf 9371657643955939688476) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849541) (lf 725162012774154252) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175161519) (lf 639588120148426764) (lf 16175161519) (lf 16175161519))) (node (node (lf 87421443301523) (lf 878288798419763216) (lf 135256306139252) (lf 87421443301523)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 10805411860) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050661371822262) (lf 747680011045224462) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 85837127663781805736280084) (lf 8043483056850111528976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 9150503889449974857772) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 107763280650308) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 135249996726292) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13624369291) (lf 3326251) (lf 9002893895968383074326) (lf 13624369291)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 647241) (lf 9372081013107238862932) (lf 647241) (lf 647241)) (node (lf 1777825) (lf 9002686722688942260232) (lf 1777825) (lf 1777825))) (node (node (lf 26939175837705) (lf 3473761) (lf 7748398213060121411620) (lf 26939175837705)) (node (lf 12819226791) (lf 7822203199355556839452) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 88520082161676) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132188794928) (lf 747682209934295052) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 48929945346069) (lf 927848736225869854) (lf 1126035158182346794) (lf 48929945346069)) (node (lf 105015642742935) (lf 8043618172535514284062) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 909815645481811990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727731871803) (lf 6272631653468280750094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 7527046280379342618640) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341815) (lf 7379508373079091216430) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 909820594022334506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 135250936365076) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13221568645) (lf 3227925) (lf 1098989367538040852) (lf 13221568645)) (node (lf 270367) (lf 9297996761853464100880) (lf 270367) (lf 270367)) (node (lf 516153) (lf 8043744285419708792884) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 945866983227408458) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479126669) (lf 3547567) (lf 9002749782979330211866) (lf 112710479126669)) (node (lf 1053937981860438154) (lf 7822338305145354944536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033081294923) (lf 137449759055994) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711983273) (lf 91268592795656) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403111059) (lf 3342709) (lf 1125990074984267812) (lf 10403111059)) (node (lf 16174686381) (lf 7600977378459460927516) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 909815644944941070) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 7748398199865981878284) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064574955225115) (lf 981897981551394894) (lf 1126035160329830474) (lf 1270064574955225115)) (node (lf 16711622837) (lf 9298140884738121613342) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1157540563290570778) (lf 1777753) (lf 1777753)) (node (lf 68727732019293) (lf 1107978976351305742) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 40133852209159) (lf 3326235) (lf 7453178242589612261398) (lf 40133852209159)) (node (lf 99517413499013) (lf 9371864802941729341456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 9371864826031473524794) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 141303754948724) (lf 14967070935) (lf 14967070935))) (node (node (lf 43432789811215) (lf 3293515) (lf 9224137733462011756570) (lf 43432789811215)) (node (lf 103915460059301) (lf 6420178592157042720796) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 1157536164036034568) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 945830695786921992) (lf 16846250155) (lf 16846250155))) (node (node (lf 30238650343447) (lf 3391869) (lf 945866983562952778) (lf 30238650343447)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 141298250317844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 1126035156169080844) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8043492070650799079562) (lf 9297843639466133225488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001394393259) (lf 7822230229749414133804) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885001) (lf 945846092506480676) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577273406) (lf 135249460559886) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 900803498022609028) (lf 3260709) (lf 91269532319766) (lf 900803498022609028)) (node (lf 10920724719606218129416) (lf 7526974227183351070744) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125907840344261) (lf 9371900864724097204300) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 882780298318872584) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198828687) (lf 3359063) (lf 1108019659087446042) (lf 113811198828687)) (node (lf 97318524510351) (lf 7379472334386467536924) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 738678858970333196) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114685647) (lf 882782497342128140) (lf 17114685647) (lf 17114685647))) (node (node (lf 118208171548823) (lf 981891930814890000) (lf 7748515309948968140842) (lf 118208171548823)) (node (lf 1396149973103861782) (lf 8043591150937750011934) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 102762974726248130400518164) (lf 16510099476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 7748308128972945932302) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 6862900443329807499280) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 8855364991469339918380) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 115459861659681) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 909811792090447892) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143965709) (lf 3506477) (lf 909809595349286934) (lf 42333143965709)) (node (lf 6789194545579406164104) (lf 7379481339386699038744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 712783) (lf 9372081014206750490710) (lf 712783) (lf 712783)) (node (lf 1925349) (lf 6272586614173472079880) (lf 1925349) (lf 1925349))) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 7453367401470543560740) (lf 82209907356971112272592904)) (node (lf 3288719405) (lf 6863008536317934354460) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 135250735890444) (lf 14966972559) (lf 14966972559)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210772) (lf 1135014319085289502) (lf 9224281871739832057924) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 9371783745845017919518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054867) (lf 1098966829831716886) (lf 6376054867) (lf 6376054867)) (node (lf 1702428837122097210) (lf 738668411462385678) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798350) (lf 8043555114444149587984) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 9298077843139431333934) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 93469293772842) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 111061815083028) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 882795696314450053) (lf 3211543) (lf 1098993765584617492) (lf 882795696314450053)) (node (lf 1319071) (lf 7896107262643771342864) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9371846809433940754486) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 1126010968322555978) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3260741) (lf 882796796765044762) (lf 112711552835717)) (node (lf 26941055131661) (lf 9371864807339775852568) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 88519813005320) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174882985) (lf 7748398197666958622728) (lf 16174882985) (lf 16174882985))) (node (node (lf 14161240211) (lf 3424633) (lf 909820594357878826) (lf 14161240211)) (node (lf 12550856885) (lf 9371864809538799108124) (lf 12550856885) (lf 12550856885)) (node (lf 16174948497) (lf 141296774512654) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 882782500026875916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 1108019662845542482) (lf 102815008792731)) (node (lf 67624059232299) (lf 9298275992726942973982) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901717) (lf 1157559254988521498) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 9002893891570336563214) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740205143287027277830) (lf 3473693) (lf 1107970180795023382) (lf 9740205143287027277830)) (node (lf 1026915284316102788) (lf 9298086833846011674640) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 9298122885732774887482) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 747674513084350472) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3490125) (lf 9002893898167406329882) (lf 43433863667727)) (node (lf 103915460010125) (lf 7526983236581629083676) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 1098966828892192776) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1098953083654602760) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 3506557) (lf 1126010968658100298) (lf 47832447000599)) (node (lf 11363716799950966136868) (lf 7379454321087469649950) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 17248337940) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672243) (lf 882783596853755918) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8043618172539877081226) (lf 6641530507245635469328) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 7527109346167288709164) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 135250937389092) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 738672804676943892) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 9597722763) (lf 3457321) (lf 7231889371298733047830) (lf 9597722763)) (node (lf 11342766245) (lf 6862900447727854010392) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 9298239989218691383372) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 135249057185800) (lf 2105567) (lf 2105567))) (node (node (lf 927837191354318991) (lf 3391835) (lf 909818395200405540) (lf 927837191354318991)) (node (lf 11879702671) (lf 7895981168451274506268) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 765700456734605324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084772046) (lf 6051207673089068548108) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 819742003801809042) (lf 981891931351760920) (lf 909820590465564714) (lf 819742003801809042)) (node (lf 101717107859607) (lf 8043600158137004769310) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 1157509776696098838) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130805) (lf 9224047654872394416142) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282853224588) (lf 7822131135164449013776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107373) (lf 8855401020266358947884) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 17248338028) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 135250265194516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1207006483456327693) (lf 3424565) (lf 945838392368316438) (lf 1207006483456327693)) (node (lf 1342104577880981547) (lf 9297969744653746339864) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1468220762757857286) (lf 9372063014101892137072) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1925315) (lf 693629116653715464) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3285391) (lf 1107993271479074852) (lf 79724190736521)) (node (lf 3288703017) (lf 9371765730346996776988) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 141296773791758) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9002749775282748817420) (lf 16846348531) (lf 16846348531))) (node (node (lf 119309428007049) (lf 963877534318641198) (lf 9224317900536851087428) (lf 119309428007049)) (node (lf 3825639465) (lf 9298059819944828796958) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 738678859909857306) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791611) (lf 765703205647892494) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 105014032031887) (lf 7527055287578597376016) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 141303754342442) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 16510140436) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1597573) (lf 3375377) (lf 135251339067412) (lf 1597573)) (node (lf 122608365592727) (lf 7822230214356251344912) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 107762944933956) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293049483) (lf 3350935) (lf 135249997430806) (lf 95118293049483)) (node (lf 96218878664843) (lf 8043618169236979400728) (lf 96218878664843) (lf 96218878664843)) (node (lf 12101460473106039078920) (lf 88520216551438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876133) (lf 9002749773083725561864) (lf 1876133) (lf 1876133))) (node (node (lf 114910844559503) (lf 3482023) (lf 9224281854147646013476) (lf 114910844559503)) (node (lf 7583703057) (lf 8043618171436002656284) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1157515273717448718) (lf 5436416017) (lf 5436416017)) (node (lf 1990867) (lf 909818393589792780) (lf 1990867) (lf 1990867))) (node (node (lf 972878685320454280) (lf 981891933633462330) (lf 945866979670638666) (lf 972878685320454280)) (node (lf 8120639513) (lf 7896134291938117009438) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 141298385502234) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034555501134010) (lf 1098969578073915406) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 122887) (lf 3490073) (lf 135256305729556) (lf 122887)) (node (lf 29140078370853) (lf 7600977371862391160848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 141303754670162) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 135251071549466) (lf 7527046286980976582794)) (node (lf 59926403964941) (lf 9150539907251877609496) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 91270270746632) (lf 120410416439435) (lf 120410416439435)) (node (lf 136354744303784) (lf 7748515291257270468616) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 46732801187861) (lf 3187075) (lf 1125993376472055850) (lf 46732801187861)) (node (lf 16308953235) (lf 9150539909450900865052) (lf 16308953235) (lf 16308953235)) (node (lf 185823505580115) (lf 141303754113038) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 1107996568403394572) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 6346364587667236257808) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091626) (lf 8043618178033072422952) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384981) (lf 141298385584164) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975676) (lf 1107996568537612302) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 92919001325701) (lf 3440927) (lf 738672809508896790) (lf 92919001325701)) (node (lf 11678318759) (lf 9372026932528314974224) (lf 11678318759) (lf 11678318759)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 639585921125171208) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3277139) (lf 1107996569342918682) (lf 96216999387275)) (node (lf 846771849111306380) (lf 8855148809891132719132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 725157614727577612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441399271468) (lf 747675612864430092) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10256777031044749778950) (lf 3473791) (lf 134151559610476) (lf 10256777031044749778950)) (node (lf 12685058213) (lf 8043555122140730982430) (lf 12685058213) (lf 12685058213)) (node (lf 48933972254741) (lf 111061479538708) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805995245751) (lf 135249459838990) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260044443) (lf 7822338316140471222316) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072694859) (lf 141298654036010) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 945838390622994452) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11476787339) (lf 3244331) (lf 7453367393773962166294) (lf 11476787339)) (node (lf 11342766217) (lf 8043492068447412797464) (lf 11342766217) (lf 11342766217)) (node (lf 8412670170696942895236) (lf 9372026966613175435342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 7453160220494521352200) (lf 1810593) (lf 1810593))) (node (node (lf 44531361898509) (lf 3375457) (lf 1125991177314582564) (lf 44531361898509)) (node (lf 12819226795) (lf 7379481341585722294300) (lf 12819226795) (lf 12819226795)) (node (lf 12322848423588720623630) (lf 1157536164304470028) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974385) (lf 675616917167456268) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 981891931620196380) (lf 1098971775352274986) (lf 1253401)) (node (lf 12282290327) (lf 7600896314765679738910) (lf 12282290327) (lf 12282290327)) (node (lf 990910679573217476) (lf 765700457405693974) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 7748326143371455447054) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 6715389541134645952528) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 9372026947921477763116) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 141304022745210) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 945846087204503572) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 106662426919044) (lf 3490065) (lf 1126007667169984532) (lf 106662426919044)) (node (lf 8191210140627843104910) (lf 7379535378184181071888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9150539922645040398388) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 135253084872772) (lf 16980353243) (lf 16980353243))) (node (node (lf 95117487743109) (lf 3473729) (lf 7231862351899992031258) (lf 95117487743109)) (node (lf 129205167055019) (lf 8043681219631762702360) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 111061479989322) (lf 13490495625) (lf 13490495625)) (node (lf 16712081637) (lf 882796795557085192) (lf 16712081637) (lf 16712081637))) (node (node (lf 7674638256168252850316) (lf 3228021) (lf 9224317882944665042980) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 9371783744745506291740) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 1157518572252381198) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 135251071434764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 981896882039767116) (lf 1098989367538319434) (lf 50031738724379)) (node (lf 16711622839) (lf 8043744273325080887326) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068054) (lf 909815645750247450) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 7748398200965493506062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541129293831) (lf 3244315) (lf 747682210605383702) (lf 22541129293831)) (node (lf 99517413531813) (lf 8855355968876922372112) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 17248993388) (lf 6375989279) (lf 6375989279))) (node (node (lf 17043571204103) (lf 3162443) (lf 7748398207562563272730) (lf 17043571204103)) (node (lf 90673421238059478307602444) (lf 9372080980121890029592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058123378647646346) (lf 882794046778015752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 909801898767892488) (lf 1925323) (lf 1925323))) (node (node (lf 1243039680132513813) (lf 3309947) (lf 1098986072358944836) (lf 1243039680132513813)) (node (lf 133053122248850) (lf 9150566931048665137180) (lf 133053122248850) (lf 133053122248850)) (node (lf 133605361361107) (lf 88521021014036) (lf 133605361361107) (lf 133605361361107)) (node (lf 134705544077493) (lf 1108000966449971212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120409073901723) (lf 7822104113566684741648) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 9372026945722454507560) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 1157532867380150308) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1108000966584188942) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 882796796496609302) (lf 110512261177481)) (node (lf 26940786647049) (lf 6641530511643681980440) (lf 26940786647049) (lf 26940786647049)) (node (lf 178126521434181) (lf 9371864833728054919240) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 693629111150739464) (lf 761937) (lf 761937))) (node (node (lf 96217938911371) (lf 3424597) (lf 1098962979259252762) (lf 96217938911371)) (node (lf 34637770743823) (lf 6862945485923151052828) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 1157507577001721868) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 1107963583054069772) (lf 17114734799) (lf 17114734799))) (node (node (lf 100615582834835) (lf 918841536031588368) (lf 1126034058402283636) (lf 100615582834835)) (node (lf 1098981675520925860) (lf 6862999530218191224862) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 17247862804) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028513516011702) (lf 6272568603073497448462) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 9298077842039919706156) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 141300398866500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 738675003700232212) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13624500363) (lf 3375405) (lf 1107993270539550742) (lf 13624500363)) (node (lf 12416524453) (lf 7379472332187444281368) (lf 12416524453) (lf 12416524453)) (node (lf 5302198279) (lf 9298140915524447191126) (lf 5302198279) (lf 5302198279)) (node (lf 2105553) (lf 1107967980832210952) (lf 2105553) (lf 2105553))) (node (node (lf 44531361882121) (lf 3490145) (lf 9002776810074652622884) (lf 44531361882121)) (node (lf 11745419407) (lf 8043564128240474112028) (lf 11745419407) (lf 11745419407)) (node (lf 14966972619) (lf 141296640294924) (lf 14966972619) (lf 14966972619)) (node (lf 1974481) (lf 7748326142271943819276) (lf 1974481) (lf 1974481))) (node (node (lf 31337759301641) (lf 963877533244899358) (lf 7748542345840383574084) (lf 31337759301641)) (node (lf 135802505322663) (lf 8855274911780210950174) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716100) (lf 945844442500841494) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243499579) (lf 7231862345302922264590) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 7600833256674315042832) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 8043618181331607306286) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 1157536166317735978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 1125990074983677972) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074117765) (lf 3277077) (lf 135253486813204) (lf 11074117765)) (node (lf 270365) (lf 9371783738148436525072) (lf 270365) (lf 270365)) (node (lf 516145) (lf 9372026952319524274228) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 111061479817290) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3178821) (lf 1107975678621679642) (lf 112711552868493)) (node (lf 1053944578930204810) (lf 8043699234030272217112) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181424653697099) (lf 725156514947497992) (lf 181424653697099) (lf 181424653697099)) (node (lf 15369576617) (lf 1098969577671262216) (lf 15369576617) (lf 15369576617))) (node (node (lf 1237139) (lf 3252619) (lf 1108019659758534692) (lf 1237139)) (node (lf 11879653521) (lf 7822338307344378200092) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 1157536164438687758) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 9002776796880513089548) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834273307) (lf 963886881576763476) (lf 1098993765584830546) (lf 1270064576834273307)) (node (lf 12416524441) (lf 9371927861033094037534) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 88521021685786) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019261) (lf 9224137726864941989902) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 7748326147769501958166) (lf 22541666230281)) (node (lf 125906229502117) (lf 7822347307946563190800) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1157562559563251828) (lf 14967070927) (lf 14967070927))) (node (node (lf 43433863553039) (lf 3342667) (lf 7453367395972985421850) (lf 43433863553039)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 945844441561317384) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836387863) (lf 3416479) (lf 111061815361610) (lf 47830836387863)) (node (lf 64325255864357) (lf 9298275991627431346204) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206032956583854226) (lf 11140341780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150688575524852891828) (lf 675618010907705358) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8043618172539944263826) (lf 5829873768000938803216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325099) (lf 7896017206044386557996) (lf 12819325099) (lf 12819325099)) (node (lf 14564270233) (lf 90170758889508) (lf 14564270233) (lf 14564270233)) (node (lf 1720445434923302974) (lf 1108019658282139662) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 900812294115631236) (lf 3309861) (lf 1098969578610786326) (lf 900812294115631236)) (node (lf 97318121824421) (lf 7822122132363240767512) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 8855419052257054507084) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 909801896485748744) (lf 1827037) (lf 1827037))) (node (node (lf 783713206245908618) (lf 3424599) (lf 1126035157108604954) (lf 783713206245908618)) (node (lf 11879702699) (lf 7527046286976412385308) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769924) (lf 1157515273583230988) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114685615) (lf 945832893064839180) (lf 17114685615) (lf 17114685615))) (node (node (lf 118209782161559) (lf 918841536568459288) (lf 9002893906963499352106) (lf 118209782161559)) (node (lf 12416639143) (lf 8855247890182446678046) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 137449758998548) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710125068344) (lf 675618016679084046) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990879889489084556) (lf 7379409277394614468624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389107757) (lf 9298086849239174463532) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439131) (lf 115459862306898) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 945840589646282772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42334217707533) (lf 3359023) (lf 9002920917566147346454) (lf 42334217707533)) (node (lf 1400875) (lf 7379508360984463310872) (lf 1400875) (lf 1400875)) (node (lf 5839118343) (lf 9298239996915272777818) (lf 5839118343) (lf 5839118343)) (node (lf 1990885) (lf 7231817306008113594376) (lf 1990885) (lf 1990885))) (node (node (lf 82209907429036952849072140) (lf 3244397) (lf 7748515306650433257508) (lf 82209907429036952849072140)) (node (lf 3288719401) (lf 7379517370382741323804) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 1125988426924900364) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846332147) (lf 7231862344203410636812) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210760) (lf 954870334661230632) (lf 945863681135755332) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 7822320294045380313118) (lf 1515577) (lf 1515577)) (node (lf 5839151127) (lf 135250735972374) (lf 5839151127) (lf 5839151127)) (node (lf 1702429936633724986) (lf 9002749776382260445198) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550765582) (lf 9150359758868735950864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 9371864819434403758126) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 141298653560874) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 115459861659668) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1006706695) (lf 3277079) (lf 135254023749652) (lf 1006706695)) (node (lf 1319069) (lf 8043681215233716191248) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9371864823832450269238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552966797) (lf 3293509) (lf 909818394529316890) (lf 112711552966797)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 141296371138568) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711753897) (lf 765686710691774472) (lf 16711753897) (lf 16711753897))) (node (node (lf 1728659) (lf 3449251) (lf 945849391376908330) (lf 1728659)) (node (lf 12282405011) (lf 7822347314543632957468) (lf 12282405011) (lf 12282405011)) (node (lf 1728595) (lf 1098966829294845966) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 9002893890470824935436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120407194837147) (lf 981902379597906006) (lf 1126035160866701394) (lf 120407194837147)) (node (lf 67624059232283) (lf 9372080983420424912926) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 135250736005146) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 1107993270002679822) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152083120300038) (lf 3490077) (lf 747687708163604502) (lf 9740205152083120300038)) (node (lf 1026919682362613892) (lf 8043735258429244735504) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 9371909862027747311674) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 7748263089678137262088) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448981879765196806) (lf 3457359) (lf 1107993270807986202) (lf 9961448981879765196806)) (node (lf 6936768500368374268044) (lf 7600770212876601507868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 1157559253780561928) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 135249057906696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650327047) (lf 3539325) (lf 115459861872722) (lf 30238650327047)) (node (lf 11363716799950966136852) (lf 8043537107742221467678) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 93469293232148) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 909805195020632078) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 138001528610987) (lf 8043618180232095678508) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978075) (lf 141303754293284) (lf 67626206978075) (lf 67626206978075)) (node (lf 17114783935) (lf 91269531615252) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 10403029131) (lf 3506473) (lf 7748398205363540017174) (lf 10403029131)) (node (lf 97318121824393) (lf 7379409281792660979736) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377182341) (lf 9372026965513663807564) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826977) (lf 5682272789415183171592) (lf 1826977) (lf 1826977))) (node (node (lf 927837191354310794) (lf 3440987) (lf 945847192219435044) (lf 927837191354310794)) (node (lf 105015105904807) (lf 8043555121041219354652) (lf 105015105904807) (lf 105015105904807)) (node (lf 990904631520952460) (lf 1157518572118163468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654084772014) (lf 747680010911006732) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 963857191877664914) (lf 878288799225069596) (lf 9002920928561263624234) (lf 963857191877664914)) (node (lf 135802102669479) (lf 9297978755151535980574) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 738678859641421846) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 6051225688587089690638) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 9298122878036193493036) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 141303620092020) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 1125984577425457172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1207006484530069517) (lf 3359031) (lf 9002956946363166375958) (lf 1207006484530069517)) (node (lf 163830319906859) (lf 7379517368183718068248) (lf 163830319906859) (lf 163830319906859)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1107970179855499272) (lf 1990851) (lf 1990851))) (node (node (lf 97316511015053) (lf 3375473) (lf 9224254832549881741348) (lf 97316511015053)) (node (lf 3288702993) (lf 7527109337371195686940) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 725162012908371982) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1107975677682155532) (lf 16577880275) (lf 16577880275))) (node (node (lf 828750302635278472) (lf 981891932828155950) (lf 1098986069003436100) (lf 828750302635278472)) (node (lf 3825639449) (lf 7600977379558972555294) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 1157515274522755098) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578660539) (lf 882796795959738382) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 7600842263873569800208) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 9372080992216517935150) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1125993376136511530) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 137450094542868) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p41911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec218875b123a1fb440592f925c232fc5068683060e1cec97782c9045e1a8a97cc7cf0fa630a4610859d0fa230ac38587c50eb624743f6880b0faa309c37486b9183e1aec5dd866f0cca4be4977848f09c14bbe0388097141a086c97746e98f9e1f4c61487d5184e1f4461587c519764be437489030fda247498092ff18421c2c2ce875aa5ff1f3c3e98c2919764c043ea8c2725f21ba448187ed10b64bfc2d28a8100a2094c5d15301870a0e1c5d1805115014bfe65d848f0f9e1f5461392f90dd2240c3f6891d0fa630a43e2866b0cca4bf63ad92fb8e1215ba374c7cf0faa309c3e286e8a5f30c141838ba3009e283297bc66b087a10dc0c352f58f9e1f5461387d11856114c60f86b9091e32ea979c1890f9e1f4c61487d5184e1f4461587c50cde19ac332843d086215bc0ec870915fa1d6c97381c1123a1aec35c87ed1776307c40584e1012e2834978c30725df142407d52ed87a61e82975cafd013e0772974c7cf0fa630a43e88c2b0cd61994384870b0ad23082973c3d90c121d6c3d092e592364b8e49b8934a5c319bc21e843b012e044a96fd2db08a14b763e987d50d454b6e45092d990b208b296bc85725ab238c44f52d38fe620a2968c11b07914b3e0ec92c98236003a963cdf719de0a7c6dc4ddf8cca10f421881dc9b3b377c6ce8cf30f9e1994218843d03b62bf40e08d529bbf1f3c4c28665087a10dc2188d5303ba2bf46ef800f25920d3c96392cd87820caa964c7cf0cd610f421b91d1002630840c3812315014b1e6fc8cf30f9e10ec21892c91b75377e67987cf0cde10f421d84311bbe01ac032810f258e0924506825b00e60afc5dd52cb8d5a1e22964c2bf053e2eea963cd210f9e19bc21e843b197e04440718a0ca58b1c141e2811b06654b0e33b91baa5831a2c8e4c6fb23914afe03281bca57b14a4463c001118e23f43f052bb878a06ca95cc1f903694ade8d588c4a56b000402087d70fef249c3fb52b3823a4ac6032800ea55f0cec11652ad8b8e149a955c7cf0c8619ca0d5c4030356083a954c311045e498a953c7cb0b32187c32a52a5883e1d64938888ca523144c948527b8cba1f3c93d52a38a1a003c2208490834b10a432e820e834306940d0800ea5431a1c11e529f80be029294ec21f03b11ece32a87b324ca239a4a0c7f51282484294dd2670f6d4a6610f83df07fe10fa94bd2810bdd4a56343823ea5270c24162529188a612420dcc05f001d06de0dc8009036d4a36220850d0c6e4a349418673093a16bc2344ce399c2338c21f528f8cba197c21f528d8c161834234528b8dfa486269acd351a6610fa944c49d09ed4a1e445841ea50b0cc438386fb0ad14a0e28684f6a50314cc29a87030be549fe2208466a4cf499c20f527d8dea1d3293dc4f70d5e1b7a93cc26106e949de3808330a4eb017c05052738fe623ca938c7ed123949be32a8839126e23a2936c93710e149ae49b88cc91df1fc44778654a4d315dc88648bd8cb213da43ac6050d7e0abc263887511e222f2933c88924cb250c4a0482d905a2076494881ca4c7092c13a5107a21e172488352618332497e462882f922e20ba92ec061001d496e3428466a4b30eec1b092578e0a0cca92accd719aa10fa929c31107c608bc15f4dc19b82370c21f5251844248f4335843e90fb07441a0883b123e21f2927c6fd0d014936045800ea4970f8c188843ea4931a3426b417f844205fa104c21d041134e669c8d3d087d371e6e28dc7087d491e29488b1916220726a0cd3f1a8210fa922c497238b471414052438d0a1a02920c7050d0148fe11085b7030948f61108184a47711040075239843a100c10452378a4e48d624c923390ce2312918c1990eea20cc917c8e3125d48b635a8680a4571adc34052298d621a02913c9171009489622186b70961488e3438680a443110490fc705243122064a18880a43b047c7f3521b8d620f0c14c52198d5a1a0290bc7b90ea548563dc86ad0db9484e25984988f6f1f1c31687b6a4231f1c3db520f926e20e2906c7cd0dd6107c4828907111d482e49b8900a4132314495c9171255481e03082b7014148163458680a4071c0434048d592862352464c52711921c5c3f2891291eb249c47a4ed7823e3b5a40fc8fd103d4806332865d023e046c2f851ff8cde1994007801523fb004427051fb887610c400d8019059147e68fa8282a3ef472c41751d780ba475a3f4c7e910d947d643587e380021f943f151f3893647c68e28282900724a440151ef8cde19742f284f6a3db17248f5d1cd09351f763ee8000a3d3005400748b19252230a433c91711611f7e43382290fbe214a42cc7e910b1479e2218019099e11a28f2c43b0862018c00c84cf058202a28f1c84f10c547868df88c0a36700048d9822ca3bf07040cb812f1056204e4938812a3bb07040cb51db91c623228ecc8fd118d475e00c800ea3ab070409751d3824a354a8e8c66b0cca006c2b7484f924e213a3fdc9270ff5473e24c91cd800222c48e5c9170fb947263e987d106961cca8e3d1c10899471643591c391c622d28e0c8af237f249c44b51bd80ba03f406d51bb823e0cca8dcc117001d46de11591b5800246ce42789270fad46c615484b9235f070404051ad80ba003a452c929114946ae48b8866a3530a9c25c8bcaa34f1d2c1b5858aa34b1f543e782e30dbd) (q (ReplayFast.packedGroup 6 0x1f4463287d518be1f143358665086e10c40498bd106021aec1eb8c9119760abc43788730fea1fbc421893b030e353c0ec87a1153a05a40c486491ae607c40fc8b84867b348400b8665087a10c4070833d045e02ac052834180be076219ec7cf0cd610f421b8c0725d6066e3e987cf18c60e043e88c6507a6348400b82250cca10f4218834102422c740ec805f03361fac43d833c83371f4c3e78c6307021f4463283d30faa317c183821b13221f14445841f0342003c61a819b07e22e121a0c7d30f9e318c2d283810fa231941e987d518be1424183821b1a4201c411287c50cba10f4214834110f61fac4048821111603dc0ba841f015a04c40f682111709469635891a4a5eb19bc21e843b009e044a690c7cf0d0e1f4c3ea8665087a10c40ee8b1d1a421a8a975c18715394ba6490875a9a431f3c6908c070fa231943ea8c5f0cde10f421d822f046609c45e88113177628d2970c6870faa1f4c12e86a29a431f4c3e78c630fa231943868d21258238b2690d2c1086210ec3e787d518be1f4463286bb17a20b143e98c630e1a33cc34387d50fa61f3c337843d08761a8c1388113197e28d40718d210d620ba436f4237846e1a8a8fdc44d25ae08a26cec7d30f9e318c3e88c65086e10c4384870d18b70d3c6034c29907224dc4104c278fde2412612cc350eda316a610c017069d307621d8431183a08d460fc01105913076337843d087610c40078c01045e015c041810f00ce0b12600c43b08620b2403082c0977706fc14d86bb00e602ac6774a818faa1f4c35180510d4128363ea87d31b7609c435449858faa1f4c350473b8eb6121c490890711551cd639d86770e691aae380874c8c03005c007452d8022003a20dc7d50fa61f443e787c50cd619946158c271852106c60e85050b4214b430086ab17760c0435d86ed12061fb44548985183e121a4c2cc0100e21f3c4c28a8108363074337843d087600ac01c8113141930063e787d5184e106c60e85050fa630a43e88c2b0d562eec35d87c506021bb448087eb10e21804716870d18020f5c21b8431055e2bf6112834e8d571f3c30087d31852106c3e88c2b086e10c457e870d18020d3c3ea87d3046e08bc3554c1f888e15ba57ec7cf0fa630a44c28a81070e18043ea8c27083630742d085050fa230ac3e2866f0cca38b43ad86b91242307c3f788ab1842121c57e844709c130863e789851502106c60e802b00724b8450649858f9e1f5461387d1185618046128e2d0d72307c610852d130a19ac332843d086e15bc2b4818323f60464007808b1b39309661086010a5a106c3e787d318521f4461589850cd6199421d843708621c34600856f25d20d3c8fd811f0e0e1a345d1833308ca022c14582c49843180429687cf0faa309c3e98c290fa230ac3358665087a10dc2188bbb0d7638b43868c010ade0d3c0c38685002a2d86138823c8c031f543e9841b0c012bf603887cf0faa309c3e98c29083630742d085050f8a0e1c3ad891d0fda2d8410c880b15fa024c506830701f52d8603887cf0faa309c3e98c29083630742d087d118561f149738b610d72283404b8c1e974719ac21e84372372060a296c7cf0fa630a420d87d118562614610870b0a5a496c00280190c0a3672296c7d10f9e30ac3e98c2918421c2c3ea8c27083630743378665086e10c42968c1f09c201c43028e2d0d762eec04b809f141a2bf49758385070230945d146058faa1f4c300c6830d4114b635c84491c11131e3e987d10d124be220dd2f5088e1f3c3ea8c270c02307c28087d118561ae430287d318521f1421b84310a5a01c426388b911761fac3f7890112761bb420d8301060a1e845dd8ba30e121c34612cc01045e0d3a296c7cf0c02307c296802b0cde10f421d8113184a283297ac52d005619ac33784908c031f543e9866b0cca180497a84530d464bfe341856ea5eb1f3c3ea8c270c022e8c296802b0fa230ac335843d086e4bd435d8bbb25c2283401b92fea5f7027400752f58fa21f3c61587d3185230843858e2d0d064bea979c115001d180630092f31c5a1a5c97a92fb8fa61f4497cc6fb0e614bd6296802b0cd64a42979c7cf0fa630a43e88c2b0cd61994384870b1842114c2b752ef80c6003a300c52d00561f3c3ea8c270fa230ac337866b0cca1aec9808bbb25c2283430084e100e2027c57e92eb18424bbc97d8b60a5df14b401587cf0fa630a4335843d086e169497f4b618fa21f3c61583d90c121f546138509060e086c3e98c290f8a10f45b052eb8fa21f3c61583d90c121f546138509060e086c3e98c290f8a10f4385859d16c31d6c48d891d0fd61fb441c880b11d6073c07b8655031207a405681a516c118063e787d5184e1f4461586bb17764c04296802b0fa630a43e2866b0cca10f421b8431088e114c610870b0b3a18043ad891b0fd623342aa81871502048c9754c258f9e1f5461387d118561ae467780751bbe2bf2374c06d001d14b63e787d318521f5461387d118562614337866b0cca1ba435d86b91776307c98092f925ea135c270806300e2025c04f8a0d15fa086c183860907b24bbc40487eb1072073c0e892f30ace16642d28c25150214b48ff92f6a6031f3c3e98c290cd610f421b838726024bfe0c38a80a5f31f3c3e98c29184216743e88c2b0e161f5461386e90d72307c35d8bbb0f8a) (ReplayFast.packedGroup 6 0x19ac332843b086e10c400b8011003209d43518683170b15bc1a78c6b170a305a975c05d1a154b766b287cf0faa0d0455689a10cde19ac32e843d087610dc21480ad04222e6c09a81e108364b74975800f002e004400c827509222642975c05f1b0d4b763ea87cf0cca10f4218831f0236305c0ec8d3102422cd293dc7d50f9e19bc93d86e2a55308640bc80fb2543208c48f880aa52b31cc09e841a9a071a1c3504341a3a6045c90591d3026201c43ea87cf1342199432e843d087610a4007806100ba017c0318341034a2cd45cd8d03252a106c0ab8c730c564a840c6818b18f231242f9878306ce0bcc36f52a18fa21f3c3ea8c7f07b2182410b87c5086210a40e78837107e1fd43f88843127a07cc3ce83f10ece0f2462452958fa21f3c3ea8c7f07b2182410b87c50cca19741fb9295039e20dc41f87f50fe2210c49e81f30f3a18943b385f318f14a561fb87cf0fa61f5463e837b0fa231fc1ec86090f8a199432e818d18f217cc3b3879d06a624cc937c94310fd340e3e787d5087a06945cd87d118fe1f4c63e866b0cca1c24385870d18d6305c2b48d0302ca0d9c18e8c490316361a681c7cf0faa10f40d28b9b0cde19742958c7909ee06346338d0309ca3642905c66b087a10dc00881868683199421e84310681474e21e84370cd6060a6cec217031a18946b9d26f039d348647888268ddb0bec3764cbf997e12147064cbb80d2003a648c7d50f9e0bbc36f4c8387b20742631c70d25d9317e3ea87d318b70934354480d9046247c47547ef8fde203262ac943108506b60d6800e989f05e461481d097ef017c0d24b1d97ee0cf63ea87d10f9e0cf458e8c7e986b01bc1624c078226291a600c7d50fa21f3c63f833d17ef30040074bd18d1608fa5d6c58b0e952c7635e8bea953b1f443e787d518fe19bc21e843b0862044c1648a4917d601dc35e8cee867b1f543e7833c93231f543e986a8867b1ae435f8be683e31f543e9866f0cd61244350419b953a1a0c3ea87d30d4607c40cd87cf0faa317c3e88c65067a1aec5e88c011322003c54e8683086210ec16082890fa619bc3358665087a10dc37d811b023e1ccc39881d9063e159c0518465091e044413a82e125512a7658e819b0f9e1f5462f87d118ca0cf435d8bd1180207c44c887d318c619ac332843708620d3c5d18569180e2a7462a8b858e1a474a58ec19b0f9e1f5462f87d118ca0cf435d8bd1180207c44c8864890e30dcc3a8433d833636e40f887cf13221f4c3e8833d1b3a38b434186fb0e661cc419a853b10e2093443e8e09113f123c232487d88a221ce96b822a90e3066c6ce8e2d0fcb1a0c96e43d78faa1f4c13386a2867b0a240f8819b0f9e2644332843d08620f5c08b800f1802017c0ec833c87af32ec3e7843b086e10c42148d7324a22a740b48d4e851307c40cd87cf0fa231943ea8c5f087610c41648bd1051228d45dd8ddf16390a260cd87d50f9e317c3e88c65086210ec1648bd10d764b1c0f889910cde10f408780670512003a146c2e1048d0a263e78ddf163a1f5462f87d118ca10c421d819b05922f4435d8cef1a9e070408d8d9883e3066c3e787d118ca1f5462f87d30cca10f421d843103e20a241648bd10d7633bc65d81dd163a01cc51a8043008a1aa2144c1f103361f4c3e78c630fa231943ea8c5f0f8a19ac21e843700e200446ce8cbb1906061c35d8a9d17a216941c3808f0eb628d449283070a1203ec11bc7f3102107c60cd87d30f9e318c3e88c650faa317c3e2866b087a10dc218802b07ae061c54e85a5070e07c451a808f011a2f4458e86bb1a9e4b9c090870918b507c63e987cf18c610f421b802b0cd60f5c0c38a9d070e169410c801900e208dc5d687d118ca1f5462f83070a1200e4627869703e22f4404c8b1d07b20a2460382af0e1a04846a94289886210ec0cd82c10f9e26443e98c630f8a10dc1a787090df61d6c340891d05120a343f68bf7186a22341f7841e83e31f1435d81f10dda3824481844d0fda227c48e87e50eb6215c386822a87af00ac21b843b03361f3c11b8bad04ea000c3e88c650faa317c3378665087a10c4164811317a228d435d92c719de01cc0718b1d1a3a076c1708291033a035a11bc02b0f9e19bc335843d087610dc11b8113146a00dc97542378fa61f3c6318385049a00ac0cd87d118ca1f5462f87c50cd610f421b8431030e2a7435185a5006e1a0c51a834f011e02346038bd1163a1c3435d92e68337348400b819b25420f5c0cd87d30faa08da1ebc19b1a42005c94a419b9a4201c411287cf0fa61f4463287d518be1f140cd8c4f0a0a07c45e882310d410abe3e987d10cd6199439987350df2159a0f8c3010d760f5c15786ed241621c20cdcd2100e208943e787d118ca1f5462f81f10056013c51a821b060e142407d88090fd621c40cd8c07045e2f4435d83d7055d066e3e781f100a22a740278a350fa6318c3e88c650e1a066a0f8cd21002e1f3c4c887d318c61f44632866b0cca10f421881f10e121c343858c0718aa08bc19e81d90ad221be02f8649823e003a19ec66f087a10ec05580a900ba04420f8cd21002e01c411287d30f9e318c3e88c650cde19ac21e843b086e0cf451a811100ba07c458e80a90c120f641178c070702192409092ea8c93085c43e41f18cde10ec21e8111015a348403882250f9e))) (q (ReplayFast.packedGroup 6 0x24d43e887cf0faa31fc1ec8609010626843e98c7d0f8a10ec2188c6b0e1616743d0833d058a119c1e9868d08d1119e46688390c12085c64184c10aa90f4e04187d50f9e268421d8437086210a40918aad068201340078a4700de01d467384b519c50dee3468466868310f421b866b022e060a0d6c06525e506960748271132103a63ea87cf019e1fac0aa8c6b1072069407487cf0faa10f421b866b030e2ab40908c170cde10ec0418113148e31444c88151045e01cc5f341a58f9e1f54337843b087a020c0898a470fa231fc30482170cca320c03a828909c2114c62881578f9e1f54337843b087a020c0898a470cd610dc0c38c9f00722ab20aac7cf0faa19bc21d843d0106044c52388cd10721f4463f8609042e1f4c63e86650e1616740a68c830aaa01d422384e1051105363ea87cf0cd610f421b8123029905463e787d50cde10ec21e80830226291c3358437193200e40a6c187155903a697087cf0faa19bc21d843d0106044c52380e908a6066c03a8cda81d319ac33292c10add033e3e887cf0faa31fc1ec821701061f4c63e87c50cde19ac332843d0876208448d80e9182e033c55685a5070e05dc0ba802b0246044c6358a47006e00e45d78c51029a08941178be700e64bf417f844708a6066c2818874829b1f1421b843102ad033e335843d086e060c04187cf0fa61f54337843d0876033c52381130096013435440cf8f9e1f4c3ea8c7d02a231cc0748c1702aa033c1c2814d175d033e3e787d501d2305c0a88c731116085c3e887cf0faa31fc1ec87c512361f4c63e859902aa107c474866b087a10dc2188187019e004c0abc34f0e121d6a067c7cf0faa26845d187cf0fa61f5463e85990fa231fc304821701061f14337865d019e2e6c31583f90caa2ff428184fd0512319c06984a109ed033e3ea87cf0cba10f40a9841b07da0fd46248bfd019e06aa0a6c43d086e19ac0c3802b0f9e1f4c3ea8c7d0b3223a440487d118fe182410b89a10f8a01440238c510a0e195495380f90c5631e40568b9b029a06b40d2415581061f543e789a10cd610f421b830305fe0be45d78be717fa494c1438187008e2e8a0a8c7cf0faa222c3e88c7f07b2085c3e98c7d0f8a05540a881571736106c1bd83f7083e1f3c3ea80e9182e1f4c335843d086e061c1a083d3148e012c35443d381061f543e789a106060bfc17c8baf17ce2ff40239253050e003a1a0c7d50f9e01340288a4706062eba074c88b108a20843e887cf0faa31fc1ec821701061f4c63e87c50cde10f421d8381011e2ab41a0864b0b3216846398c5123a605540ab8b9b08360fdc20f81f7015a043c52380e90faa1f3c3358437082e0c0c0728baf03ee01445cd8155247903a63e787d50fa631f41a085a118a21664639864b1042023c5568381111621143e88c7f07b2085c04187c5199e05540ab8b9b08360fdc20f81f7060603a45d7805119310d063e787d50fa631f41c087d118fe1c3448d81a18f8a1d6a047c381042e1694090817481071f443e787d518fe1f4c63e807106822ab410c85a5070e300460b808325d6020c04787cf0faa2fdc5cd8341155a08644d08665087a10c40ec818900be06841e9800f189224cc0d183f10fea31e4421862503e50f4e3e887cf0faa31fc3e98c7d1802305c38683d3011e26843e2805f0342003c62481a318f217f43b6879ca4fb086430481211905020e3ea87cf06822ab45fb8b9b026e31cc0988c01182e023c04189a10cd6199432e843d08621aac2c6811f001e017402f9303024234c40f08cfc8d571f4c3e783690d553006041843708624b841a7808325c21f3c3e987d506822ab43e887090df61a0c39883d70d42300422992e7022e0c7c980927d1af14b9e3e787d5011e26843378665087a10ec218800f23ae018402f811103b20b040554c0181064b8404787cf0fa61f5463e8341155a0e1c2d287d118fe26843e2866f0cd6199421e84310ace047c007805f00c6076459a92e71802135c0cd485d920e2172627c219189d49f63e987cf24f94bb63e987d10abe1be4398487f822a06e23f2c91f10450d4e337843d08760334088408f8f9e1f4c3ea8c7d06822ab400b8019170a1c241c385a50f8a1f943ad891d0fda223448c87f510fe1a0c1578bf71736023c20d813507ee0d4a5c2c7d10f9e1f5463f87d318fa19ac332843708622e125fbcbf70f9e1f544d09305001e006400b8341155a1f4463f87d318fa19ac332843708624bb45c253058cba10f4214811702360832976c01100321a0c0f8408f81061f3c3e987d518fa0d04556838704321f4463f87c5063a090c6248bfd079e0fbc20f82f905ea291c0478be6a5d72cd43048121190630a40ba5295911a107a5fbc43d00ba2fda041c7d50f9e26849769295010646e296ec7eb12361d6a041c7d50f9e10f421d842900c2017402f92eb05e606945fe8b9b0166291c042808303360cf46ee52958f9e1f541a08aad1aca4b7497589a125da003c3e88c7f0fa631f4332843d08624c0460b870d252a354c090811b2607076459a5295868235943e787d5155a4b7497589a125da003c98087d30fa24a543418732a52b1f543e7866b0cba10dc21486f50df20dd42c69294a6031f543e7865d087a10a418f811b0836083409a8b9aa5f310dc218834ea5db1f3c3ea8341155a1f4463f87d318fa) (q (ReplayFast.packedGroup 6 0x1f5463f860907b200ac0778c6b02a206840e7866b0cca15a42b78015023e0c842cc819a8643199407480830cde13720d0c0e9010619bc33281a10513137414441a18f9e1f5401580ef18d619ac33281a10e1215a408f856f002a020c190859919dd0c863e787d50fa231fc01580ef18d6054433586650e1215bc21880150ad2047c074808308761e4419e81a50b320b1467c86b5078217a43c441a190721fac48d87cf0faa1cd455687d318fa16941c381a0834b364425c8cd282a3033c09887d50f9e19ac32e843d086e10a40c4820d1736062c0c68c4908ae31e2077c0e9019e04c43e887cf0faa31fc1ec86090fa631f43e2866b0cca197421e843708521c2c2ce80ef031208345cd818d18f217cc2f787670a3e1e7449c87ed119e154c09183d281df1f3c3e987d518fa1f4463f80cf02620f64304866b087a10dc0d240e9819e04c43e887cf0faa31fc1ec86090fa631f4335843d086e03a40c48151005603bc63581a587a6167410b8387024605e461481cc81df054407487d50f9e03bc63c85e700da19ac33281a50ace1f543e789a123d106962f5920082a303a43ea87cf01de31e42f5920102a1055605a8d1c82a31f543e7815502a231aa0aac7cf0fa61f5463e843b085210c421b80cf0262494455683870b4a1f4463f87c50e164b740aa41518f9e1f54074806d1342003c29d87cf0faa10ec2148431086e033c0989251155a19bc21e80830226291c07480ef18f2179c0d28c510072326465c80750a4e0a2446081510fb232c444b8450834b19ac33284590acd03be074806d019e04c43e887cf0faa31fc1ec81bf13421f4c63e87c50cd6197421e843b086e10c421485bd01de192c32686210c4a187c6338b9b18e6084405680cb01aa291c5fe858b0b220be408e86ff0376003c29b81a524a22ab41c387590e9a246c18e87eb182e21ec3868121067d06960678131042e1f3c3e987d518fa1f143358665087a10dc015801501f2060c2b7880b155a1c243f68387123a1d5a077c5bd01d201b40df80ef029b046c0dd40ef81d2062406781310faa1f3c335843d086e060c0778aad0242305c18e8321083604f463987d30f9e19ac32e874d0b2103be067813101061f543e7866b087a10dc0c18ccb01de2ab2074c0cf0262020c3ea87d10f9e197421e8429041a2e6c0748c79031a18946698735155a04d420d80ef0242305c0a68da30d660c743c4414d8fa21f3c3ea8c7f0eda0c7462440ef8f9e1f4c3ea8c7d070e16943e88c7f07b2182410b80830f8a19bc21e843b039a20e43f5882111d205e432a802b01de301a074c0cf02621f3c3ea866b087a10dc1e980e90f9e1f54214865d019e04c421e820d17361f443358665026e04d4639841b034a0534635852b0be2163435987470f0d06963e787d501d20d04635814d824634c2074c7cf0faa10a432e80cf026210f41068b9b134210c40f2818b189203a427d8c6b0e6a2ab409181a50ece0f24037814d001d1cd6067813123a513ee3e787d5085219740678131087a08345cd818b189219ac21b845786820f4e0c18aac86831f3c3ea84290cba033c098843d041a2e6c3e88c7f0fa631f43e286650b4a0e1c09b813518e6106c29585f10ece0d04386831d182d0d061ec86090f3a4b943ab40e98f9e1f54214865d019e04c421e820d1736062c0748c48834b1f443e787d518fe0f64304821701061f4c63e87c50cde10f421d870b0b3a1e7449a8939127a1fac3f687f1104223a4467883f0caa155464184bb0512127463384fd09f6291c628811325ea01340158baf155a0e140bc414d8f9e1f54214865d019e04c421e820d1736062c62481e30fa21f4c3358437034a0d046358183029a2ab400a8135170a106c18e873486831f3c3ea84290cba04c421e820d173619ac332843703062ab409b8c730a560f0c2f841a5819e04c43ea87cf0cd6199421e84370026006c0c18aad026e31cc0a68c6b02af14ac2b3414d8f9e1f4c3ea8c7d087a10dc06781310cd6060c55683870cde10ec0418113148e1f4463f83d9042e1f140aa814d0fd6332c64f888b01da107a0a8c7d50f9e005422b845d18a231ac0a6815681d304c43ea87cf0cd610f421b83230836060c09a8aac819f069407480cf0fd6020c3ea87cf134219bc332843b086e10c421482c909c213745f3834107a649541508cdf00de1e848ff815502a231ac2298c508f43020c08b8cce87a70d043e787d5010610c421d80e905922f9c332866f034a13744d0843d00e60a9c1548a471b563584089806f022e47fa1a0c7cf0faa03a406787eb126a1f4463f83d90c121f4c63e87c518c61e8460b870925f1069607480830faa1f3c21d843103360b245f3833d00f233ba074c1a501d2004c06787eb119a1f443e787d518fe182404189a10fa631f43378665087610c41e984e109ba111c229868d18d61c2c2ce855502462ab41a0805123fe30d411e43d3834a03a400980cf0fd619ac332819b07a61fd443a85990ace046408e8d2d0382357243ac7f5019e1fac07481a507a6066c00987cf0faa020c4d0866b0cca10ec21b84310852333c6718cef096a0cf42b38ce7058a0464421c06f001d166604187d50f9e2684337843d087610c403a80790b311fd6074848f034916665238be7021e0b14250c067001d119e41387f112461d6a1e9c19b0026) (ReplayFast.packedGroup 6 0x7645cf808702aa003a0ecc7d10f9e268c21e865d08520844107887f02ab006404d809907022faa044c7d10f9e1414629866f087610f402881111492001402287d10f9e268c21e866b0cca197421b8431030e0764557887f023a068c01c85690b1631ec65c8c6d0a4231d2043c7cf0fa219bc21d843d00a2044452480830cba018c043808909ee2fac6328c690d7a0552282c0510cd619bc2488019060b1f443e789a3087a199421881d900be4b22157c0450fa21f3c21b84311672048c0908c6d1832114c1a7822f015503be02287d10f9e10f43328437086207741a78b3902423062028c7d10f9e1f4c64082af0fe20abc182848f0a0a1f3c3e880ef1492086c01585a111e2203c07d8605121622544308905120e24843e98c810f8a170c5d8805104e22abc2d285990eb5181604187c50dd5170e03887d10f9e19bc332843b0862095411284e10592319403b8bea8b430abc2478505060a020c3e287d881df0abc2478305005601143e887cf0fa6320421e866f0876043c027804d00e22ec455783850432169407785c318da0e045f580931672048c2d0817907a2209c60c88f125f2217c112825487031f3c3e88c65008a020c35e8e2d1c120e046a745c3808a170633586650add03be3e887cf0fa632042d28071008a19ac3328097012a2fac59c83d501de16860918603189d141601580450fa21f3c3e98c81010610f4337866b0cca10ec328864f0a1214045248c65021e013c0268097012a01c45d88aaf17d62ce41c283d5189e048c077430581061f443e78305060e2ec40278a48870301143e887cf0cd61994223854f01dd0abe3e787d1055e2abc3e98c8118a616840418505008a1f543e2843708621aa4138804b069e292460c830707021bac35089050d0a241c2cc92e8855f0abc09887d10f9e1f4c6408c530b42020c282802b0faa1f1410c838702ee209c41488f1112a248c456875b090e111c35482710b3301143e887cf0fa632043358665086e10c41a7856f0a9b30643878c6c855f1f3c3e891d3155e314c01587d50fa61aa413882af0fa21f3c3e98c81070e011404187c50cd6199421b8431069e30642a6873b1aa6111c09280ee855f1f3c3e891d3155e1974214843d04222e7c629802b008a28346b082af1a0d15363e887cf0cba10a421e8211173e0cec6968cfd055f07bc15744c39c5a36e419d8d4e88cf1c043a542af842a1f443e787d3190216840418505008a1f143358665070e1d6448e89211246247c48388f111d622ac4138655090e05e42a6844701df15bc636408f92120126478880e808f0c1c28480f6808b1a0c38487d10f9e1f4c64087d50f8a10f43328431011e0114302804703ba2ce40248aaf070e16943ad891d123e202c07792f50d4503be10b802b01061f443e7843b0862292402983070a1209c40774049811e1a0c5404047811e1a0c3e887cf008e2a04557404780e2023c01587090fa21f3c3e98c8101061f1410c83870b4a1d6c48e891f1016011c9788a48808f1f4c04786050d061f5402786a2808b023c01586830e121f443e787d31902268c04187d50f8a10f43328431000a005400882af03ba2ce410b804518a61aa428285a1008e010c5578a49070e0c1c3ad891d123e202c07d8073183a2faa022c7d10f9e10c4332843d0022077459c8217002600ac38487d31902020c3e2843b009201145578a49070e169418385090eb6247448f880b01df03ec03982c917d5023e337866b0c0a12443e887cf0fa6320421e84370cd6061c55785a5070e1c243e2875b124623c441382190b3204c40bb8605123a247c475891b126e22e43378665087610c42238747098e119c2298c65098607740898b391492023c01b807518322ec407781508987020c28087d10f9e268c3e2843d0cca1974218807110fe076459c86070caa130c24985ef18f617042e18d9488cf1f443e789a30c0a131c3e28709087a10dc3358187155e1f4c64085990262119c3418665086231b42348123167207640ee80890f111666302866f0cd6166424884c788b2131a2ccc6050fa21f3c3e98c810e1210f421b866b030e2abc1c387c50b4a1d6c48e891f12061a0c4d180830faa19bc32e842909221d1c2c591c90df61ccc398845318ca14043f9859918560dd418f86a304862ffc58e86ec8fe71f4c3e7874a8fe30e141c38bb100a22aba39dc5050b421cea3f6c6f50fd71a0c34047d992121baa3d0c2e101bd05460a8819a8f131a243e987d10df6046c398845d001d1d5e33284e08e8f1a2497645998fa21f3c2cc8c7488cf08641c385a508ce05d239ac8f1107d167637a86808b3304f46bc44fb8df61a0222bc6890d010c861908b33161e0644566432186422dd40c68c4688371a2c16443d388a613821a0c7d50f9e0cfe16586e2867b1fcc42640e983360cf40744321831e062c5cb4289874a0a020d0c7d50f9e1b72074c7cf087610c467782c5019f033c4e8807913f5033e03a807715c1020e3ea87cf0cca10f42188083019e077459a40cf81061f3c3ea866f087a10ec21b84310852033c09880e9022649445238aad0642066c03a8c9902d2332a0a8c33d19dd03be21d8431045e0b22074c0e9010619bc3328289067e085c3e887cf0faa31fc30483d9005603bc63581510342073c041843b086201e45f392c105910cfe10b87d10f9e)))) (q (q (ReplayFast.packedGroup 6 0x1c1c482874d06d6342c6b287f11b0d242e3e987cf0cd619744828701234e1d32482d1a51bc522b60f088ac91571f443e787051155240e3e887cf0bca1e12466c8fd125922e64988776915b172c5c748ab87861e1a44fc6650cba17cc44bc11d0bd920e63e887cf107220a461f87691879222e2e6849a90731f443e7883918750cfe271833e90f7389c2bb8d7890eb1ddc904852890db04540fc816490c321b43bb8887126121363b5876923e520fe0fc80de907331bc3b58c7090531dbc3b6804490471f440cd8c330ed230ba410ccdb054e37722e1c4930cca10c421e81db0b8619bc26e87d50fa2197421483c90be620e44118821034a284457f8c31177630ca0d2c493034a173440748218faa1f444104823907219bc249866509ba1f4413c882917ea1dac41148398926199432e85f30fa220e40d2880f0b9a204241cc4930cca19742f9866f09ba209c4114829892606941d2880e904f2ef43b78bca9047124c332865d0be619bc26e8cf91b4638cc8d482a7177a06445a1482198822c1c6228bbb142506960d28d9890232efc3b58be2901f33e425c8e32901b27f451380bd13b120163fa89df017a28023fac0b5016e2d2a3f9cc5918ae1aec5e547f183c20094062800123962012394c21702460e0c0bc471d8e3a1ca434047d98626043a3cfc63f0b111e2622281bd0a721904108475786c60ccc201815c8e8f147418d81108e77142c94446ed8a26183433946eb8f9a1baa327c72d0c2a1ea2302c7d1072a1c8c3b241dd843e07722d0c2852525166618982c48a9b10fc1a182be8a0b1c0408f8538860b0f643cf42af802a1a1444f42878cae196c26e41858b5218f4286867282ab086c03a860703a1054600091f7032503be1c385a50caa20340ba40518b5a060a022c431086e1994335843d0f9e1f444d1804500a20c140a8806701de0554557856f050e061463681dd1672049c60c834f00262e8a0aac155030b0144077815100ce0c1402287d10f9e268c2d08d53001e004c2cc4155860a01143e887cf087a19ac33284310ade0a1c0c240ef860a01143e887cf0fa6320421e866f0cd6199421d8431050e044c524821b01de04c497b8aaf070e16940aa891f104605d42b7818583ba0aba077c7cf0fa210f421b866b030a2abc0aa891f104619bc21d8287022629243e98c810b4a0e1c10d87d50a0a2ec435180370d0e03bc0bc45058f9e1f4421e8287086e19ac0c28aaf00a21f4c64087c50b4a0e1c0aa891f123a1d6c0a8806713461534282864e8a9b19bc21d843d0226019c32e8437086210a413a82e101ae08341e082c90521141602287d10f9e1f4c640823323a215320aac7cf0fa219bc21d843d050e044c52483050106086c02880ad10160554023415182a20a1e3e887cf050e014402e89a30a0a2ce4302800e8a0b10c43e787d10cca10f4143805100ba268c9674287860a004400b828682a30c1402287d10f9e10ec218850502a2004c15f859917d636ec679829f1bf10546332866f060a054426c805100d21f443e789a30c9f003c6ef8b390c0b0c1402287d10f9e268c33586650ade31b42d0812317462aba2d0c7d10f9e011433583050cca15bc6368d531a8a14fc08f8d4a82a31f443e7843b086231941628beb02a201e46ef8b388a0b1f443e7843d0cde10ec21881131492141416287cf0fa231945f5807702a114163378757060b01443ea87d3087a19bc332843b08621414182805d00ca019c03481db0b42044c2e1c66f0cca10ec21882c509ba03a22d0c685091e1a82282c0450fa21f3c3e98c81087a19bc3358665087610dc21880150032006c0ee8113069e061c59c8a4918322abc0908d53193e1c3c01c8c6d08b2314a182c7d10f9e268c0078305008a1f443e787d3190210f433584370a0a354c2478187155e1684636870f18320c7c08b9305185634b409a8b9e860b1f443e7843d0cd6199421b84310a0a123c0c38aaf0b4231b40918b39060a07722d0c0450cd6199408f85688a0b1a144c2438185c20a62157cc6d02462ce2143c0450fa21f3c21e866b0cca10dc218834f030e16642b78c19155e354c0928c6c82ab01c43e887cf0cde19946ef84e1167201d46324089870a0952043c27100ad014602287d10f9e268c21e866f0cd6199421d8437086201440888a49010e05540c381dd155e2ce4044812301de31b415792910ad2319408f8075001e054493d828725250abe157868d13090abe043866f00a21f543e9866b0922340c33787d10f9e19942708a9d18c9055604387cf0fa219bc21d843d00a20444524866b0cca10dc218818703ba2abc59c8155003603bc044cccb193e038c67e408780a21f443e789a3087a19742148087173e0844107808910fd076626780630145021e3e887cf010e2ce4038866f087610f4028811114921f4c64080830cd6197421b8187155e02240aa844703b2314c1c0803717620abc67e80b518d213dc69e91a525c247921c0c0510f9e1f44337843b087a044452480871672055433580830fa632040388437030e2abc22381d918a61a1404487d5193e0abc35141d98b4a1424183821b007203ec2438811112a22b20aac7cf0fa210f421b866b030e2abc022866f0cca12442b78c5318da00e40918c9e811301143e887cf0cde19ac00c80170922166465f8c52810f1f443e789a30112) (q (ReplayFast.packedGroup 6 0x16cc0c1530fa4e21d6a933d2670f694c364338498a6170d2c197530998fe3072983c34d17a11f6628b87d8a60b005c8d653038a9e4ba2980c47f23ad4bf6153807ea5ef09741234d0b9a1622da67ec48f19f94bce34986e0a5e316f4976c49925d722bc8df8450a5d312d422840ab85960a0a053c0ab0006029a973d1b504514b963c6878507c21eb26c8c2a11b214b760088058a59f090c5cd52c1823e14d295fc3e70f590e3e1c78764a54f047c198529190a646ac140528981460c241f482c0a503064406252738b7a14dc29d925b98fe1142929c0250fcd4946344855f08d1492e3568c98a4871a1490cc703088a4862900d2010a6d48f62ea85dd0ce548be01287e2a44b047c29b52078abe14d4900c00508d147fe3818538a3ef099412351e5a46a14a28ebcc7f0899474e3568d60a3a300843ee51cb84ca0d7412451c980421f828d4c47f08c1469e24d92330a4d46963568a809bbf0b6c6dcc261048d36760128bfc9b230d9c5cd4d87836a087c0ea86729af31d943544d658a8614926b0c6f70fd530062e48c009abb48cc24d4d5386ce09226a5c01500ad34f646385249a6311a429d85269a5b20044504d1da38e125a685c7e904fd340e3f0853b23b2149267ec0151345247648e82d099cf008c7314cdb9096107a441c84b110522fe45f88e6999f1a1400c89a308ca169c3098672999716ac3b24cbf8b7a14a265cc6ad19631c1464c4c9f85422ff264cc4412485320e25a8c312382125a640cc3118ff46fc0004c7d866a0e6c1964c7b8b7a126263cc2a1045931d607e805698e7006c8ed91c30b92126429384b30a7627f2638c24d049131be0b4802118db052440f87e098d7007c3f14c698fce22dc24b4c6783f2035a632c3b10661318e61386ea8f471bdc356878d0f161eec3d1843e98af1a344934c538a2e0442628c5092419313e1cd82809893246c971879c988f0b6c61fc257048d30f626a8468986b10241084c31896a1132615c0e300fd307625a854108a130661268228982f0d441254c0786a24b12600c49b246623da5ffc4b5123f172448f4bfd8fba00048d5884f17ef0a045fac22d11fb0e6c47e4beb80421f8a5f3d1db10ad2f8e3ff886a97770bbc1234bb187d61eb25cdc24b04920b2c1268b9a975f46ac5d6c2cb04fd2e8e165824a97371f7c13f4b858a82245a59cc01f01c61f743fe807e95c3215c4358ae0966b1c1408b836706652cce1508b0f896a2c3c24b4b1d913623ac3634b0f915e22dc42787e915c308a4566c27f155f0934556c2cb048d2a7602f801924752a0622086f708ad291e14d8240941b23bc4a44a018f1e1b9c36049fd8d1a11a24fdc68d003611a24a1c2a709721b1a49bc705078a24a608d8330924f006c120491fa46a23da48bc52523c21142488c6f72409243625c8496920f0cd411648fd866a0cc247bc5c90a51170e13b85c28a9b0f8c2a640ef843203ba479c5ff1b3923c6222928091c710f46fe47298b3e1ca23abc1170ead0c163e48304912b085c64148878722492a3adc7cb0eb51d663e58758839f085c0e741cd842e07320e5c2170395074610b81d08f6b1f1c3da47b18f8e1ec2079c21b01e503d610d80f481f7086c07d40f7843603da0bcc21902f105d610c817482ef08640bb479d8f921e72442c895110921e644a887890832254420484b91e2212a3f3c8870fcd20d644388349037221c40d4801910e2002419c8e31065206647188188fff238c3ff48bf920e22fa45dc9071175235e48f88d6919f247c46748a9923e22a246ec93711b9236e4a188da91db23f4488483191fa20c240bc8fd102d23ae48b88f68ffb245c3fe47f992521fe2474c92712191956479865491cf23b432a48e591d61952448c8e90ca9223e47386548c672394319441f9122107a3ebc88f083d00063eb80008fcf1f9c00042158882475a0f9c21503e507d610a81f481f3086c07c41f7842a07da39dc6370e75193e3e8864e8fb3088c3ec41d980320762282c4450a090146110805086f7006c1bd45a187ba1682023c21b008d06ae10e81aa93a3005c90349a38882496a089c22302250436111810c8223088c088446588821192087c223021d075e10f81d683b7087c0ed44ad888612b2108c21d0421083610e820c88c711042314469888211a229ac4450a6914ce22285328a63111429844618882118229bc4450a6d14e622285388953110c25444b1888612c20c3c221030d06061108180830708840c144ab888612aa257c443095d1eb63e887ac8ecb1f4c3b2420b843a082a107c21d041d1f0e3e787c28f571f443d547a98fa21ea23d3c7d10f4d1e963e887a48e8f088c3a342af88820aba4d0c06f24492236129841f111a216e48f885a93231b9c27186e09127107c32a92731125222620f83a9110222224c2c889083d24e620f8895112524d60fc80d89267017407e80a4926304540fc92be907f019441f492d8f22153c19d8c1083e30f5c0f8491d91fe21de4a1887692171d341b98bac8f43019c3d0438180ce0e02455c6b5115522d63bb922f11691f863f08000920b0b84125487f80ce037a21ec7d50f9e19bc32e86b10dba1b7c17484f7123a241421e890a8fb7004443f47898fb6000221ec06f087a10a437f811d0bce0f04199836b0f1124763e787d50d621b7436f82e90596138c8d287d31216) (ReplayFast.packedGroup 6 0x19d43e887cf0f0a1e1c3f9805f034e02a2281c6750f9e1f5436e84e30cee1b7c165850327061f443c383c50fe71f3c3e886750cee1e143ea86dd008a199432e843b086e10c421485ef1156371c64891ee8a071a1c5e686650cba011428185f30862076c33784dd0cea1f543e786df087610dc21482c918be1fcc6698dc11b4633e471382a905d22b5c1078ce3831a2d0a669c43108760b240cd87d10b9a1da46bf8bcf0552334a3f9c7d50fa21fca62fc43108760b245e686650cba011428185f303b619bc26e86750faa1f3c36f8cef1b3238cc2e68bcb1632335c03982e9021e28b2281c503179b1a146714503886210ec34382c9008a19bc33284dd0f9e19d43ea86dd09c61f4c3e884370852317c6dd8e331b8233e41548497179e2f3428188ae9b770114337866509ba066c33a87d50f9e1b7c16586dd09c636ec3c8884d087a37da6ddc0450cde199426e843108760b2433a87d1179e335c679c06b07820a5a62fc6870f9e19d43ea86dd09c61a143418e2d1b76383467982a9092e22bc42791bf0452113423f8c5e9c4f19d43ea87cf0dbe0b2c36e84e31c66380467c82a71a15338e21d8437086210a471384b919c612d4713ce09096e33ba693c4b523f5324e1b3815c926700444994be5892e2f868e1885697b721347194bc98b92149a4a0d27111c9212e23f844e8f8b14fc227409ba38a1262022c43d1282026c33b86750faa1f3c02286df087a4dd44858dfc8ae712cc05345038e1a020e427822c808b19d43ea87cf0dbe19dc04d867504ee4dd44858e2f008a026c33b867504ee4dd448582a10d0e36fa022c65d0cd6026c33b867504ee4dd448585890596011471387d50f9e1b7427984e3179238bc2bb85750ae6349c013827f10ca21ac4318803106623d406180c51096020c36285030f89212e71786770cea1f443e786b90a121f140cd849d0f0a38ec3c886831c691f1664986770cea1f443e787c507fa48444a4884b11de07cc30485fd0f2a065c9b88e3a97931f3c33a87d50dba19dc3e88bdd17c238bc35c8bc9093a1e145ed87691c75011633a87d50f9e1b7c3e887d5270e2f9413b809b0cee19d43e782cb26ea242c36e84f31a4e138c02253878d0e19d43ea87cf0dbe026c13b86770cea4dd49c38e2f12171f4c3e7866b0cba242a9c3c67504ee4dd415086ab1b7d4e1671782a11b7d250621d84310d0e0b02022c045004e09fc4328803018a030c1fe8631060e14244a086ea9c4f026c9c48e26a6e701bc14b84af073616f43ba52ff91d61b12481c0830d720112416c06901bd08e60f08025033220b40a5409ba70a4e1c253867525fe4e2c04d89030cf219dc335865d086e10c4214843d07924dcc08f92a70b2214d4007872f04720d3a9c3c67525fe026c33b866b0cba12bc004806900de14e493d93870b214e2e03685e7095d4dce3ea87cf0d564dca97fd2ff271319d421e938509e649ec9c3c6ab26e94bfe04d865d270a127433b866b0cca1644298845b25fd2d665b58b59027a29729c2c67503414d7e0378296a5f309dc66f83a51b320a846bf52c380de0a6204dc675013606822e0c063099e12b204dc09b023219e433b85390a6a129c007845f0d06046433b85c10a69026e04d935f013610f408c8675120619dc3ea87cf086210a497c872f0a6e179c1e492c306ce4dce9ba86de813710f408c8675120619e433b843108524a9c19783c902b601b42f39373036a003c04d84aea5f3046433c86770cd6199497c82390ade003c2538536a703014c34b8054a6bf10dc218868d0d120d3a626c791179d312e3ea87d118961aec62652c7856e005c11e4cdf887610dc21884291c6637041508e0099af4b1c66f8dab054e335a66fc2a10552337a70fc0132701384e70f84b51c2535ce10b83d500f235ca19fc86726be1f543e7827f067e126a9c1c7d10f9e1e143c385bd073647ca9c0c25b04794dfe19d822aa6fb46fc431537ba3f636aa685cd0b092d4de6335865d023e045c2c652d1886210a49685377a37e113a9bac7d50f9e10ec21482f309e61b72481c70312054dce33284310bce04740ee81b4a5b74b6c226486190c20a0a434c8cd10d14dc61cd8786a6df018414a536d823e14e20acc15904194dae3ef8280a6d3001411a8330a6cf013c0885365a5c622429b1cc271079023603281b3011a035a9b0c5c70a514d7e4148280a6bb01ac1e38298a6b70f0414c4941928223fa9acc5c723c94d5e14f884f04514d5612d8246a6a715dc5c2441d8436239c47287ef0fca03e420e8178821b000c087810d062e016294bc6610cb216cc2d69296a6a3182c2f9534f803611929a6c3e905894d2e206820e9a2734446898672a6931c0c2f49347823a14da9a2c0df01b24d0e1868112982f0b2c60b534181024cfe40088b6a67b05742d68186a67746ac8e85339896a114424c853b0b7a14da99bd1f505014cd612e8248a667070404093318ffa1f72997c25906ae0922523ca4705014cb62a7845090df111443752b3888a4aca995c7e110620652994c06503754c9e1f18309087d4c9607192fca57f1e343c3860f257d33ae6758ce9087d36566ca8d93087d4c8e25a8b84a6431bdc396878aa63f47d413f531d8a7e1c5a98dc4b9096a3c1298cc40706654c5e29f8ffa98cb1c141a38c64a62b00048df92e8a627413c29f9056a623))) (q (ReplayFast.packedGroup 6 0x1d4415087df04f91d4602287d50fa61a8423f80d110f619ec21e87cf0dbe4dd4351824325c20b2c0d084f309c6341c01382831b7e21943a888a5121715c423e4903812e015a360c6c30d820a6c259937291c7069c5ca466f8cde10ec9b348ab982229f40918af2913f0634586487b81a2110c02288738d5e1a02437cbf117e61da45f7484da5aa244a41ccbe70a4d209e439844e904310f470080d1008a1f543e987cf1bce1a8c97086af1b86337c96786de9023133c157480f89ba1f4600c84d68f670a9c13f46ab8c620ff43d9466b903e0512332c6fd2459197693287b48b872c645c1818b185d131e08e85e9036911666718ad6886f0a9c922442995662d1c0c78b4087af14ac2f74353968627b41a0c0b50166342a19fc0fd00a90c0635a83c7052d076e0b5889283730e1c2d287590dd6309c49041a5803608f20cdc92b23560a0435f877481d3004443740d3874a0a0a068c43d109a1f543e7866f0cba10ec21b8431085206e427184f701a21ab464886df1b8e0b2c410938281a3034419f83410fa61f5402286a3049a19bc32e81b909ee138c4268de725c207c46e18215101e2f9411440d1867e0d0402287d50fa61a84351866f0cba06e427b84e3087a21343e8866b0cca10ec21b843108521d9c06883d725c207c464882ef06020b0422082150cf613740698065001e035c22c84c703f2061c0748d411bf235a46fb8cad0f2205a453940e9886210dc1a7843d08760b0402287d50fa219ac32e80e9073606bc92286ab2402164443d8bb717be066c5ee40e9886210dc1a7833081a719bc33284dd0ece21343e8865d086210a41e485f303b603a441381a51021034619f80450faa1f4c35086a30cde19740dc84f7087a2134335843b086e10c42148dc7120609c418084910882085400d800f058a034406980650b850cfe1a087d30faa0114351843d109a10ec21b8431085200341a98dc7120609c465480231072379c3f187dd10d60cfa41cc0450d5a1a04410c6fd1bc50d4e1a087d30faa0114351824d0cde19740dc84f7087610dc218842907ae4b8464886ad06a633146e0802325cd0d4e21e866f0cba06e427b8c910d5a4b4444f867b022e20e21a0c66f0cba06e427b843d06820d4c9708c9105de19ec356824b19be2084455837311c522ae21e92d1113e20e608f866b0cba162c4858838904310f4337865d09ee324435692d1113e337c177824b10421aac08f9379107321ec41c482186e64e121a9c353068301143ea87d30d421a8c337865d037213dc21e884d0cd610ec21b843108520d046e388211206005c02e827125450d0621e804525c207c410a8cd6837310f442680450faa1f4c337866b087610dc21884290d461a844558dc7120609c42488341104206e410a8353823e045c335865d0b160d4a1a0c8ab109a1f4c3ea80450d4610a421b8431087610f46e3890304e232a40118341263d240e6ee80450faa1f4c350847f0d46093421d84371b4e09d4150848f1a4e373a455c0450faa1f4c351843d0f9e4b8437181a10d5a0b2c17782430cf61d346fe9385087a10c421d82c1109a22ac3ea87d10f9e342c5ea8bd917ae1ae45ed48ab909a2e6c2728d0690e31f4c3e7887086a70d4c6f1484d808a374c1eb8cb500464b846d987d50fa61a8c1268e19087a37bc3f9c2a125cd140e1508b9a8987019449a439d8d6a4d721a9c7d30f9e119a180c66f0cd6013c97a8215092106e621e843b08520bcc93d41a7988a062c59840cd80d6046c0de4045808a033433a81a71a2e32446e941a7808a19d43ea87cf0cde1b7432e80ad09ed033621e80cc83371ae426140cd808a19bc3328bcd019a19d43e787d50dba138c33b86df05964e0c28187d30fa21a1c3f98d0b092e066c66f88b7109a1fa462e8c6105060c041ce83a10372069c008920b06a62a6c5198219070e31423f9c687019a19d43e787d50dba138c33b86df05964e0c022843b086e10c421488ab1b82337c3f9827f0d12218c71b884f255e3562455c6830f9e19d43ea86dd09c61b7c16580cd0d0e1f443358665086e10c434288ab1c1238b4261856f1a9e0d3c2a78c11109a304a455c7cf0cea1f5436e84e30dbe0b2c066843108760b043e88437096a240c6d78e0d109a0a846a2834f06762ee2411c5cd074a47ca3f9ce131c6506e61cd88291045069e02286790cca197444f81b90be5033634385030fe603346f5866f008a199426b88ab1bee19d43ea87cf0dbe1b7421d84310582069c008920b06a632b45da8c0d0d762a645178039006e312c34b8ba8981b1f3c33a87d50dba1b7c1a9866f008a199426b87d1153628cc01c803718961a5c5d54bb5995a10c421d82c113da29c401c803726f5069e33780450cca140c3f980cd09ae017c4558679001e21bc0d38df31c024b4444f85c71045033621b8431087610a46a08df70faa1f443468689003203346d582c11bf20d3c437845b067637cc2a18c0d18221aec5da47f39156011433786650cba10c421487f31b1638042f983c90b9a208c5e6c68509ad208e3e8819b18b21dac41148ab9bee140c02287d50fa2199432e843b086210a425984b5120637ac346868900320b046fc81a71c021e4406685f30792362c2e68c770d7a2042066c43108761a3416080190cea1f543e786df0dba0114337865d253e033427b41a78cee) (q (ReplayFast.packedGroup 6 0x22641108a7f06d233d244cccd9000a0874110835102ba333409c8c71113104e610e8221027e04e452f4899800a088410e835102ba33349cf8cd9126a33849ce825b0466325c6648169008229dc3fc812711314e760028221043a0d440ae8ccd126a338421a842f0872109c92a8cc92742297c9ce8143151a055c5458127236d4e860918121104d4e7e10e8221167a04d453641578cda199c0ab539d8442087452f80050006087c0da8a8f031a33429cdc74d0d921a829ccc223043e08844e18a53006e2b449ca9397048633629cbc221043e294c10e8abb000a057457b813519994e5610f821d1576088c4e1800301ae4e64573493580324e54126893519b14e5600a8019192e33249ca8169272d4e660598cc6a72f001400c8caca72b005400c8c970036001421a8439044229b413a8c93199a4ad601092b4a7271fe43c44935800e19b434286a50d4e091c1248369071e1bec49a5391800a05a4656538f8e0a0ec43c3538d87220e24124403590324b543f1812d006a113a1ebc60b0c6a0f5a9c4c5cb0a514e1e1d781f0a70b01940fc8931022a4e0e0d9871b8c220772163c6a30d4a16d41ca871b0e021d92161c2c3085a0b1a9bdc02726f31394634537580b2014c2d4851b04f94a8618385090dd5164e1c385a502ee4a8407c458f8b2619642c75371888a110c31e84f70cd21622941c4432505341e3238210841f047c3838d07066648e4201820f0b064dc2683c707023e1024683820f26e318ec29c53678b96149a9b2c67b057b092c124832f066610041858391069207c215dc2bb057a07c29afc52523c34784227464f87ce193a9a7c6b3249d4c9e35792f989e612b297ac6d104890db61b6824aa5cf15dc29252e18a9e113c09692d190362282967c25b00261a1c97b823f1c3e4a7e12484070712011294cc68d047d4a362088647041d49ee30787aaa47b1444089520b8466091a3efc2b70fbd37e634386648fbf0a5414b87df1bf147be15b84e0a38b18e43bf87c29c771adc20383ff258538de965878d0dee1eb271ac01b0d1a01bc35b8def048208f414b83db1bf938ce20587c29c5f10143e14e2d80de1adc26f89fd80361a344fe84af269e16bc31b860b0a1a09f26b4c6351ad1389e25b844c9c3319049a54df9802e0adc9638de31bf20902709c5c7234d38369b2879c9c130b2c14a4df987b637e2700c6b1052937f635b8ce3052a10046fcc30b03e137de30d81dc913322642274df38c2e07726f7c241072208f26f5c01304da08f26f3c01304da08fa6f1c2b7002e4b1c1c882409bbb169c2c84835906a22da6e9c01304b6370a6e7c2ef0495370e11e83e3047d137e03784ac89b7137c33184da9b8312142264dbf872e05726ddc169008136ce2e38d589b5f019c17086b11a8b35141c04dab8bca47fa6d3c29907ba0a526d1c2d30632091a6ccc6b1052d362e13382469b0f1ac43724d7f8efe2eda6b4c5a90cdd356624d92330a51353e1da82969a4f091c69382989a8b091c693c29507fe345e1c58cd69a1f0a6466b82949a0f10240ad8641042133be03082c883571ac41718cf919de100c0d58211052a092c123835d19ad33be35882e319f2316414c840919dd33e632286470dc933be035820e99c71adc9af4cdf89c6038406d4cd786220f740f84cd38a9e113a667c25d0d4d331640d88ca996b357c6508c91844608846484cad99b2324c6664c9180263242649c21d0442324a654c21d043e0f040d94c9184b6014a63bc223043a3182550caa108a1318617080d6954347842934a658446087406b49b1844608741108aa1136202d45324c5f8e0e14d262ec0231d213166171824a98a319041054c4b8b4e30a631e827c981b1ee43a54bf38bca12ba5f8c70506612f9625a849697c7100c31d81af04192f7e1a5832c97bb1c141974bdb80ba03f4008893301462f661f4929c97af01a435984ae97ab1d0c1c74bcd8232161437f85349773054c0c14bb78c7e102c3a487c2976b1adc14c829507ba0c4c1644ba9805a01f2579c3eb0f552b562dc8399030d27ae56a807500f227aa56acad500ee270a54cc31b022529f62dc8182945f1a5c34049358d9a1a02452c7ab0d5a221e6b087ac90f730a40ba4871854e4bf45f1827e90cb1a1c11d471f8e3e0f9c34086ad0f5520a624586a69043179438184af001214da3efc061052a100414b47d58c1a184c29b47d38152028c18981108f9f09941af8248808b011499347a3808a1e8a3a8c045199d1bb60228d868ce7011491e466f808a1bb20c2c04503091536022854c887f0114946443d808a221a218c045253109f6022867283e3011421f41a187ca046c94e40d198fe113a022c0d103421acc22180452481068606880450faa1f4c410887b0cf610f40d084e309e609f441481f11a1e009c6fe86ff1be610c429488c30d42229421dc47f08f910c621e81f110f637f437f8df30cf603443ea87cf0dbe4dd42b8857710e235a20f8c751087a10c421d80d110f619ec3ea87cf0dbe4dd497082c1034213cc02287d30d421a8c33781f104fa4be466b806d099e0064052475190f61c043ea80d10cf610f43e786df26ea4b846df887b0cf61f543e786df01a210f49ba87d3008a4b3c351427d90f609f43808e2e84fb21ec21e827d0e0237f213ec87b0cf61f543e786df059601143e986a3049a) (ReplayFast.packedGroup 6 0x55c09f8a1b1a56180c2cf815d02de0a3c07581f31a5e18c40d981cb144903ae111821d13ae08844d4821f1386084c213818b141e072c512863103ee007c0758af70706093c1e8817508271f9494a428f908a211c90787e503a210640ba41cb8e9247120b7c413082a21ec0e84141844608744eb821f138606d450f818d1a5d04fe21a8899085e109c21c80171a6a004464e8003005e24d46a1813f1a72093412382cb049e088c10e89d7044226a4099816f000a0104644821f1386084c0ab8a1b0c061f7457b91ab07a2089c0e88735083e07b41f88cfb04f6318469f413f844608744eb8221135204cc09f4041844608744eb82211352057c50e81371a5500be44c8011005e32740208037005a10bc21a80170872109c69a893501d6350a09fc42f086a10e42138d3501d7088c10f800123ae213c2598ad10451010644c8935005e004464e8005043a087c1108a5314be01040c68a8f027e180c075413f9a8608741108a8b089e055c450815f0fce008469540eb913200bc49a8d4300820624110821d14be087c529818d03162a0c0758a8f002e05040e5877b027e2a4449e87351129072e44c8017005e24d46a18221043e294c10e8a5f00820634547818903162a0c07581410006072c21784270cbe088c33385f10792147c3d58a91112a20ec41e88cf0fde154c3288285014e29bc25982ff23ae02bc07b41cb8442087452f822301ae29d40598cfa828310d4217866704421c2429f834f1a9229dc2f287110f522a42075c221151e087452f821f14a6197c33385f30ece1dfc3bd8a93152218c41fe88950cba20da020c221043e294c0178935000a000c10e8d2f036a03ac301804081d7088410e8a5f1a862a2c2278157237e057c5468d2b02820002020c21d043e00140018899005e34bc0da80410bd2005c21a842f0cce08840758709069e1ea453b8711152103ae0178221043e294c0e5883d0fde20ec467883718aa010428f8d2f043a297c00280030aa6192c32880eb03ea105c07b40eb843a087c0da85e71a8e16f41108a5f015e02d48f540418006001410f821d113200bc69781b3036a088452f8a53126a350c336865f0446199c6a485671516180c29f81cb0e6a24f409f85ed008203ac05980b51a7e29d45448285093a029a09fc7670ef62a4409cc3d90f3903ae0178221043e294c49a88990cda199c2b38a8b0c06072c9078d491a8614f40018005043a34bc0d9839b036a16f452f8c890022327410985eb1aae010405980eb10c218c44484041843a000c017822319f613cc06c402f913224d409c8221043a297c10f8a530022005c00280030446202402081b31506062c6518d7d027e00bc01080af14da360c6ad8d0114120572020c003000a005c00888090442087452f821f14a6001c02081b5151e06346518d7d027e00140108d831926356a09fcaf70002049c9bb40419012088410e8a5f043e294c336866715ce010419a81271516159c0ab852f151a04fc53680d1028200bc650413f8442087452f8435044610e41268275065e090c06b8a750166326c95a8cfe80830e6c21a842f0872088453b834f0df60c740208d5f027e0934931822b0d060b2c429868123560a3c1418d66827f09246b14041844229fc10e8a5f027e00043fb884f0082093457b82491b492bde000884f0446087c8eb822d09662b4614d80a6808301041158ca4901332bc4048ad115ce35ac01080010fee01041268dcb04920da47074ae78442087c529821d02be05740ab8a8b024e0c7453b4ad18442087452f821f14a606cc541818b1b192026110821d14be087c52981b5151e06346c641399132004449a8005027232bc0b48d6b1926372a09cc003000a226400b801115a204e40028037113200445d28ca0827322640018005002e004459e8af70242048c22788a110b208b41ea8ad1060600dc49a866d043a199c57381330272009409d8b7716a22d6c0798b790ade1cb418e880902ae1c245be8b6325c62dec304876d0f392fb6341875d0d4d2bde00180051132005c0088ad1006e2cf410e821f15762bdc5d2cc93194d2bde650813315cf088c10f87e70002475c450884f0966113c0538125053608b2568cb3d086a087410f843904424e849d28abb15a209d4573824302ba2bdc09a8ca1005a00025d0c6fb065d2b9e10f821d1576088c06b8ae70166326c0b48c9319fd2cf621a8223043a087c21c8221194a05a401b8d5f02ba2cf455d8ad104ea090c06b8ba515cd2cf6110821d194a05a46af815d006e10d4111843902422cf45d08b5104ea090c06b8bed174b02cc6824b3d844208740ae8435043e10e4649831d04ea06cc5d28b3d031635f244cc935086a088c10e821f085e10e42138ce1273a22644eb8abb27462cf4664812127422d4411992549413090c06b4899800a4e7444c8133195922669ce893519c210d4111821f085e10e42138cc911324e7c4e193992746325c009939500012266664939d0446087c9c889c3141e22640908a09063a280a9c8d39119b14e569d29254a7234e749d18cc9126a338421a8223085e10e421382212722325c648805b24aa4e849ca8243272d4e46664939127394e968df884f089e049411553a384460884126803700b6325a9cec21f04424e7452948a3a6ee228a9cfc0050006087410f839b031606cc668539d99b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d610e821f158a0fc447183cf01ea2cbc1c385a50f92087c11189cd01e20874109875912322494932893905f20c1c5778b2d0da21ec41904143823e0ccc3a4850481eb1e3c47180f5259603c4718821f0446273410e8143165a1ae435d85c315be0d546618039006e2c4c34f8ad286ab088c338866704420d5434f848f23fa014a1aac223085e10e4110805b00aa09c460f4143843e088c4e682210d361a64569813d80b600dc66140f58f1e19b432f8435084e03d43e187650d5a1bdc3c540f5843a087c56288e301e208843a0873f15f6058c09a87b91af503c632f821d043e10bc333842704421d9c3d580f50f860d5439e87410e7e058c0788579074a238c09e818b034e259c5958afb028618aa09ec21d0442058c333842f0ece1eac4b88b9516ba2e3c09e862b9ae2359c3c8832d0d6235d439286808af3087411081630cce10bc3b387ab16da311461d8c1b028635c43c8875d1ae903c63b38667085e1eac10e8213044216fc2e585c50c561e4c44f87c901e206343ca8b5916d6166c47288d70af103c63e4821d0442058c1118213043e2ae44e08af5160a04d41bc83f70b3615e46b888d911aa1e5c9698985111e03c40bb462b843a087c52e435581ea199c21787670f56087410f83550c5629760c8818f0eda2b2a315c223043e25043158795031a270428484fd16121b3c580462b8c561e4a528c223043a27541838b6e9283087410f8b71031a2c2a44fc21d043e227a3cac223043a275428484fd16de1b3c5b34793843a087c1108a51031a2972315c5c50b7e084c437441d808e07040ba43558ece197c21380f50f86199c21787ab043a087c20e839f07461e4c1aa8b2f03162e4a1aac8e30446084c10f87cb070e16943ac8919124224949378c2712721e544378941031618bc31581e5139a2c8c595835505f21b6c3a48ae29283088c10e89df25420be45c886d116951e56111821d0f2a062c4ef92a109fa2e443678b888f2b088c10f89cd254213f459686cf16451e4e1d28667085e1d9c3d5821d043e239c4b38b310f261e547158df50d621fb2473c18b0c122e52471c21d043e0884533818b14b121be3e583870b4a25043ac441d84460874109821f04422db45098c45160e2a1c62187c90c120e1c2d287591242248c61392a118821b3c61b862f09fa23ba07ac667085e1d9c3d58223043a084c10f822106421f1c471928f16da284c6228b07150e18c430492b9060e0c0c17c8c41174e21bc34d869d0da6310c6168c370b4a00e428380b511ce10743f781c101e94ae610f8b070cce10bc3b387ab188a18241ec821d16da18c41fe87c704264ae449c894b24214ae610e8b6d0c620884543822314261f1c1098383070e2e9c621869b1882142434f86eb185a24242d188eea56b03e43f787d691c7087410f876f0ed6238a947c21d043e1da444fc89f16e5498e111821f085e10e416082c900c2006405152619b1e334425c8d96a4130da438086ad0f721d349049261065d482638083690f721d341ca824906d21c043dc874d0d5a498c1dd92091b9e1a5434d82610d021b740f8928f088619c427b526386d21c043a6833324c3003412486950d0148261d8938f07ce0cb28f1c38906e946b609384509b8f371c7f5854121f5469e08b811b0c8a083421084230812100c1a7832c9d0f383c7f59111261243ea707c5c9234e371e29f85431fc534d608d83af0661345e7288e851aca3a1a689c3ad0662002414b4cad853e08a2654c6350b1532261c98c4b8b66061a61ec6b10dc1189e8e987c28b2f165c313865497a3043c96e811089bf1adc26f4ba98626044a2b1c5610ac609f25d2c2a105012df635882e905312de68f1822c9147228c23e4b77a712172c9304b5b895e142c2584b518f520f841a392a68fa3029c050860d0fa12cf615384b901352bde2168425035e0f22573c8b709352b46002800325712a4e5d4812a95230f046714a8f8c8e1f0a546c01309412a2e33d853895130b9416a81f09507006461e4a7f823629de1988389066512ae26784aa94eb1acc9724a6f894a127425389fc94db0ffc1208d1717a1297e28587030faa1c0c8ff8c4b0a6d294e2ab89a2944b15042934a238d5e12c21bdc44106f5288614f91d5045a287e40b8854943b00448d64a1b8a4e283e904877491070d6c1a2832c87570fc41d5888303e9282635a82e926b9280e08d92ba93af097435249c38446087c21786710cce10e426b80a7119e0b024d4c005014524d61548228919f088c10f8017014523262a08aa091331e44464487b8446087406c48618446087417484f301b920ee23f80549013046c654465d8f22153c328c33b0e2d14be34886dc88331214651428f893a0362127c485005d072e17480d682df1d743994157886a10bc21c84271b8d0506336865f0ce2199c68985411a3104fe21a842f0872109c675854119c103ae10e822100be057c6ad40418b0a367a017c66d0446087410f86670442001449a8899002e00bc4e189a913ae010409181211436280c2b787270e5a1cbc3848a2114460e1c2d283d90c1203ac0ab8a1f031a073c987883a81d7088c10e89d7044226a410f89c302be287409b8d5f1ad64e8412686a68083088c10e802f13ae08844d4821f138622640088017126a00140018435085e10e42138c9d1912350c69a80410282) (q (ReplayFast.packedGroup 6 0x69c19087c701ea088c023818d13822584312879301e2088407787b5113e4b2c4a28949129617f471892710386250434d8699027a2b3a0e1c223043e270410983870b4a1d6c477879b09fa24e458082f90da62b920d3c223043e011c0c689c101e208740d38b090da21b3c57280dd016634a43dc8d24834f087c023818d12c21e4c078866d0cbe10d410e84270442069c4a083a7082a2bd40b181351af61ee41c741a78446087c0c689c10a120c1c3e686250f26084c2d281a7043e10bc33385fd161a1eac3bc821f12c210bc33385fd0bf22c34581871d0f59069e477817992121baa07ac223043e011c0c689c112c21e4c078821d082e0ff40f381e307f20fdc1908ae515ea1b441d38b09128214242c98037159e1a5c1218de50dae1ee43964047843a087c07a8b6d008e31040bc83fd07f20c843688bee82f3087c07a8b07043a2db44c38047188203bc0d383d90c1208845438179188616941c381d10446284c078821303860c8431887b51292252c477893909fa0be461b86d317dd070e1118a13043a2db410986d10d9e2fbc61b82f90c5e13f4449417598921d6a077c42f0cce2292023c22101ea2a1c0bc8c430b4a0e1c0e88987043e2c1c1118a13043a2db4109842f0cce10e4183850901de069c3d587ad0dee05d402383d107aa070c0e38c03177e4aa43958037174e08bc91682c082eb261c10e8b6d043e0ff41aa8320808f07a428483071126107c0e281c90092348402381e102e907a618381e881df0c1c2d2838707b203bc0f4c1eb03d2079420f80491a421072077c3d90c12142418385a5070e224c32a81e703c608dc02381c101dd05e60e880f5130e0884543821f160e088c509821d16da03c4109842f0cce15540bc838306f20dfc5d38c1b18061a6c1d38c410642142431885510f5a1a7c0d38c2d0c12168c355455184422a1c10f8b07043a2db410987090e4e1c8c61c81a70c06167c70641d181ea261c10e8b6d01e2087c21786670f8e1f2464a8321034e1de4443417981ea18142aa817904422a1c10f8b070446284c10e8b6d01e2084c21786670872107c9439295009234842a892e310b630b42b28ba7006e1ca461c81d10f5a069c34c8609060a095462082250a121aec07d8bbf00e20b222b2c0f50c0a15540bc85648c0b261c10e8b6d043e0ff41fb8321074e306a2aac21f01ea2c1c10e8b6d085e199c1e883d9180615540d3456584422a1c10f8b070446284c109841f0aa21a7c61645519a4201242d1862a83a31c2439081a70c121e720bcc22314260c0c1838ba70d36310207ac0f104460874109821f11c603d40c583cd12e2277c0bc864b0ca6166c2d185a5171e2dec5c981d1082a0c842a8856512720c0c1838b3f0d3a2e422b2c21d07061a7c59f455192961ed220ac66d0cbe10d4213873f071f189c3b241d1843a25c410f83ed07e62d741d3832082f3087407a818b0446277c4b883cd11c603c421a8213043e10bc0e88b3f006e0c0c1c1838f064210545c887cd0a1215441f68b5d074e2e4c0bc92a901f604844058b5524e2216c3ad80890e122bf20bcc383060600dc10e821f085e10e40388073038210a40bc82c9104a089442e80888aa30e0c1818037083e104c0248564882b088c10e89df04261b3c3688b8901ba2d2c27e87f507de321c95a438f91c60e0c111821d0316277c1818037079a084c3e383f3082624e420f81c11296012407d864d0f69074610e80f50316088c4ef897111c603c4109821f085e199c2a881d1082a0de41c3837f16ba2e4c5aa869b172214241d38321071e1d0c5c786290f6a252447788e70aab1c8c3d6438f843a062c11189df079a19b4302838f11ce2e54384879d0aaa24ea1d3c66d0cbe109c3a08627071d074607a818b0aa208744b888e3043e074420b83ef07da0fcc5a58b5d0642090c3688b910d2e1b5c39688e7074e1b345bd472d8cbe109c3e187258e0a1e2a366c21d12e21d145174697885e199c3d5862d86aa1eb22cbc6b50f150e9e111821d13be1b6c5c483a7104a155661392a0874f088c10e89df0a0e00e421a8213084e18ac0bb82370262165c1ba8749171d074607a818b0aa2088c10e89df01e2084c10f842f0cce074417c830716962e44366869d0da61b445bd8b89064238dc283862d0f561ed44738a0c83a303d40c58551044608744ef83cd11c6084c94a841f0fca01243158b7b03a21a7c5c941d181ea062c10e81d116aa238c11189df042615441e692950fca107c024862b16f61a745c88735130a220449c88d3127e10bc33383a70f5a1c243968b8d0c0605520e8c21301ea062c2a883cd252a1f94471812103a205e20aac12302f205542aa802d23ad0e9e07a83cd031603c410e821f085e10e44738b95060a1e7438686bb16aa10a411782c104ee0e9a315c0390a0e170e0bc8565838203ea2a8c21d0f9a1f2c5c8869b1725074610e80f5031625c4217866703a21f244528b9483a303d410e818b11c6088c4ef802d0fce2284465803916f604844b883cd01e219b4109821f0ce2199c49c9295083e234c3f2873502ea05542e181d1171a112c2298e1109ae1a5c35986811ac21c0c2b241d18ce2199c30181d100e2138422385510af315dc2944413806e0c0c209817881eb087c07a8b31043e199c21787ab0f5a259c8e943558cbe109c3bc87ed0c4d) (ReplayFast.packedGroup 6 0x4961c385a5254903ee9b181cc81eb070c044c21d043e06dc0238da11b2e02243c88d9b01f61aec35c865f085e19c43338439084e03d40aa8b6d12d62d945a08b490ed204945ba41558cbe087421786710cce10e4213876d0ed625c45c18b4716962e5c092c7c30dae1b6c37a86810d121a2c26b89a1058103d610e821f036e011c6d08d9701121e446cd80fb0d761ae432f8223085e19c43338439084e0b2c092876d0ed625c44ef8b83168e2e5c07b87c301ea2e22092c2cb043a087c0db80471b42365c04487911b3603ec35d86b90cbe088c21786710cce10e42138b6d12d627545b28b410ed203dc5ba8b670f8603d636a86f50d021a2434584d725860b02044c21d043e06dc0238da10cce10bc3d580fb0112197c21a8439084e2e545b9876f079a2e7c3e1812501ea0fbc1f683a1169a2d7c6c486db0e9214144d08d950b8e363a07ac21d044603d44f0412584420874535897506f20e1c5af83a7173903de1658223043a138c07b40fb808e087410f81b7044610bc33380fb0f5636840928155172a2dcc4f0876f173e1b44367817901ee2d320aac21d0cce10bc07d87ab008e087c0db8da1024a365c32f84270f22366c0c88b6d12d61da40aa8b748323197c10e84270eda1dac4b88b9702ab1f0c36487ec824b2dbc5c8876d173103ee0e181550112011c10e821f036e10bc3338221024a05e45348973173203ec3d64179843a1b3c4b680ef171505560448047043a087c0db81250386138c111821d02aa1b4406e8d0102f2278405b8b4c82f3088c10e842f0cce1eb40bc80b7129a03ba0bcc96923a503de06e80f682ab199c217821d17321eb44b9822114d203ee07d8b57024234ba09ec05d10f504963c7804881e30b2c06b4089843e087402381b7011203c456540f7816e3402078c667085e1eac35687ad043e08744af8221149603ec38e8ab7158204946974089843a087c5628ab9036e011c3c7876d1b4201263568724808f088c10e821f01e2011c0248191031e26dc0448ac7060e142407b813d06420fcc0e2413d81ee087c02380490322088c10e818f136e022456385090f9a257c109842f0cce04f4950890911de17f42fc8acb15821eac3d687790e3904f610f821d12be0884525859b0b4a2b0c20a8ac881ef087c0238049031e064410e895f085e199c07b83cf07962b2c55b87ad01f71cac38f40f78092011c0c8818f043a087c31183210c422afc36d8ab507de0884525895f0c3e2b0c20a8ac9070e088c4db8089158e03d6284830704264832044c0470092063c0c8821d043e0224311862106421b3c55f4089808e01240c8818f01ee03d410e821f12be03bc56583cf0bfa1f2411189b70442292c078866d086a084c47788e5127a217c454879d0e12022455d8039090e111c07d8ac90d361d9402d8cc30f724b2a07dc709043a087c33686670e1615bc56040898e12087410f895f01de2b2c11189b70442292c21a842f0d321a745648ab10e1a00dc181808915fa2ada07bc21d0442087c52585a30b4a2aec34c8ac881eb012410e80470322063c10f895f01de2b2c1e787c9044626dc1108a4b01e2084c32684fd0a0e2afc55d86cf0da61a641908ab515920fcc17c838724cd012602380f104460874109821f085e199c3c980f512d62ae44ea817901f625041c380490c9a142427e8b6f16ce1b3c36988a506422d2444f83fb05f20f649334049808e1e4c07d89410b4a0e1c0bc821d043e03d455c85ff04462754078821301ee0c8431188ef0caa252411b92d300921ed420b862b02ea2d8c01b869d167503de0bc80470f2603ec4a085a5043a087c07a8ab90bfe084c0aa865525a608dc4778923070e088c4ea896b027a2d9c0d386d101de2d243ad889f05f202dc385862b01ee2da40e38b62834f087407a8179008e1e4c07d89410b4a087c55c85ff04260554477890916de29443754175a5a608dc2e1415581ea0874023862116ce04f6367804981ea294410e8b6f008e1e4c07d89410b4a0e1c10f8ab90bfe088c4ea896b01e203bc950889f121224041ec804925c605d418287090e161c3435c86bb16d22d3c5b281a7085103ee0bc821d01ea25ac023821f02aa03ec09e861f0c462dac20a832082f3087407a896b01e2087c21786670f8e1f2464a83210c5a2dca07dc21d01ea011c3c9859f0b462da45b181c70d32294410e8b6f02aa088c4ea869f167600dc07d804902f1071e10e822313aa087c55c86710cce01c403a83d316c9055610e822313aa14242838b6f0d322d8a09ec047043a087c07a8ab90bfe088c4ea8793042623bc4488655127a217c907926b046e4b4c09e8b6f0d361a6459d8b6306060e0c315413d808e087410f80f5157217fc11189d50f2603c421786710cce1b9c183813d0e121eb444f83050d721aec5b2842902aa2da40d38b4f06fe49f4315807107a62d8a0d3c21d0446275421a842f034e01c407d8037069e08bc59d41a7885e19c4333843905921384343822f08a61a920aac21d0446275410f8ab9085e10e40918711112a2d3c03882c9044a08bc59d80370706095209ec21d0446275410f8ab9085e199c09c8b730f5a1c843918b69169e0dfc1e8862b02a903d6111821f008e06344e0813d16121424183821d034e0c8407a862501e207163da8c63128d070e21786670d5a38da09ec21d043e))) (q (ReplayFast.packedGroup 6 0x1a3400580410cbe10d41118667084e12540e187670b8e1eac6ca81a70abe1f0c6cd87010f221a0436a8a3c8387011c10e821f036e03dc6d040898082011c10e821f036e088c0e18a11145a07244e280891b41070e019842f0872039c1608041008e087410f81b70446199c0a1c0f70f5636840aa8143034f069c3b68769142d069e50a876f1491050e0bc8155008e087410f81b71b42199c21787ab0cbe109c3e18701028505e633886670886110426b41438082011c10e821f036e365c33682230cce08840bc8d9b0f22273c4da81431a5e15a40918a4082f310d421786710cce10e4213868b0d021abc6c784d70b8e36542af8731082a14c20aac047043a087c0db8da10cce10bc3d580411b2e088c4aa8a1314861dac3c88a451b361bec345834b17be0e9c39940f7843a087c0db804702f2070a044c08907e21d9c0758071008e17fc1e681cf106e22041d440e781d601c40208047043a087c0db80890cda197c1118221134e27a44fa89b907e2189407385ff079a073c3b3883718aa236c0f985cf026204dc28f89f303861ee42c640eb8082011c10e821f036e00cc6c48d97044610bc33886670872334416282a701d6137493089ec81d7087410f81b7008e01040198439085e0b146cb8d8919a20a9c11189e913ea039c3b389b9079a17fc044862507e2124c2e888e1110a0ea2073c223085e199c3d58da10eda27e2020c047043a087c0db80330112365c07384b30082363c07b806301d6334465184c1055e363207bc4b30d5e12ba075c06300d233440718d00808312cc6cb8d890cda088c10f842f0cce10e424984b524c23634053801905360b0405189fb0012017468080b304fe21ac07b8ca3250a0d2c5f585691ab6010407540e7843a087c0db80471b2e00cc6c482230ce2199c073829b05420a9c6be8cd1002e029c0508063249208f412e8d8281ef32446c140e7808e087410f81b70066362404482230ce2199c07380f71b1e13741a081551a010646111822102e709c402940f7843a087c0db80470066022407b817180d213cc43d40f79b12340405980af263d00be6c6866d0ce21064248802e81eb01a4111821d01e1039e023821d043e06dc0198d890112365c6458213085e10e411080f519a20b1456b8a7117962ef42ff862507e20f3407b8d8f02e21d9c5eb85d11a02238446e80e501ce210449c889102e607320b8c42f0cce1eac6d0876d179d03de6458213068207d4422884918aa483c3f781cd032213f407b888f04fe05c443180f911ea0c1c3624191892e342c45788b705f223d43f386c5005a142407c40f59b12088c10f842f0872029c16088cf00ba018c68083411b1d00ce01981c5043a087c0db8047032203d4111842f0cce0a6c0538cd1034e01cc58c8aff03a21d9c3b687ab1635074604481c5043a087c0db8047032203d4111829b014e33440d380731632189457f8d97055609dc21786671b420eac35a8e37016a0a4c36d8b14834f087410f81b7008e0714111819101ea284451681a70393088c21786670ece1db43d58a32834f087410f81b7008e064407a81c50446253c6cb829b014e33441548d7d034e10bc33381e68067069c10e821f036e011c6cb81911b1e03d4044822303a235f44e88cd1006636842cb878f0d8e23e43ff91c3092e01fc2718223043a02d4680806701b100ce10e821f036e011c0e2819101ea363c21a842f0872109c3588033088a263c2e38d948067087410f81b7008e064407a81a7038a07446be80330cce10bc3b387ab03922f3c5d582310d0107260d3821d043e06dc0238d970f2248146cd4033808e087410f81b70322088c4e88cd1038a069c07a842f0cce0884182803303922a1454b895704aa079e6d086b50b2e24443d641c983ce00dc0098ca280670934111821f044227144d589ed00fe04843fe8a050fba08d401981c8860b011c10e821f036e34ba12ac42f0cce08843b3876d0f562a6a0f3c24d0446088401b81c883a307140d3821d043e06dc0238d97032203d40448c8b0446084c2178667044208940e887ad1b36165c6d087910d8e30cc58d8a3315362f3c47c88fb07e20f3493192d510b2363422692af0452168c1c1841283a308940e281a7043a087c0db8047032203d40e885971b42079c6c6926317962f3c3b68bbc83cf011c10e821f036e069c0e885971b4207146cb81911b1e03d40f382550d8e30943b4876b185d095610e821f036e011c6cb81911b1e03d40d381d103ce1b1437385970cbe109c3e1825510ae4b54226847f06071a0c3ae86a084ab08a412681e883d70b8c12341e98d061d7435141e791f223ec96a885925d208b429d83350d061ce20e8c1c5043a087c0db80471b2e064407a8223085e199c110878f0f561b1c47c88fb25aa21640e88d8d089a08a4116847f049a016c6518d2f007646b44e241d18d6a2a020e4c0531945071633381910ce2135c0e286890882069c91441c786d2092a0e2c21f0ce2199c0c884dd09ae0064111806101420a6c10e81b7008e365c4e88d7d034e03d421787ad1b36165c6d087910d8e23ec42c92af1a5d069e380821d043e06dc0238d9e83231adc961821d043e06dc02382e31b0503d66c78d970446087c2599261096a029c4e892631b19022610e821f036e011c04480f502f31ee46cf415580ba21ec27180f11a15) (q (ReplayFast.packedGroup 6 0x1bbc2898d788e8f19d408887470cb614443e186dc8ed31af426286770ed2239e4708fb68ed31af4262876911c52396171867507e60a54123824b04ca38ec66b47698cee047c1f6832f06ae23841b08d251e8e3ed448088e707621da425984511142227442c88ed11ca4aba480c67711c2349408f832f06c20d5c1f683ad11cf377c0f848e58cba0a847cb48e38cee3de4470c11f11c123560b48e46914b0dcc12486950e9d131635e88d5088e13147d78fad0cee3d042b5833b1f563eb490483691f620cb43c88c1107c21e9a369c5c909311a7644e91d925cd165696a91db1149131635e88d5088e15ac26286770b2a3cfc7a192e9113a476497383051e6d16562ca8fa511ba3eca2cac33b11522164957829b0b2a22a440d812f037e04b45c285250966181c46080a7237e23a4227871508da13fc34e8c090c3a144427b44c58d7a235433b830500c619d42628f370aee149446091bf08a2113c259847f090a12b43698e42898b018c223856b0cea13147ac8577170a149425988c1095a46fc227847f090a3924369c01104ce091c02c86d307321aa2262c59509891e8e8df87a308a122ee2bb8f5a8b2b22a423d87e6898b0cec2498675170a149460584b3118203ac40991bf11d21e8c654812f025a113c38a8f570b2a181c0b584810eb2131445d892091c30da419748dd896a4c2423d8b8491b7099c02c48d986d21d3a46bc7b904921a543a648d59ee63ddc7ba8f790cee0da490488d3065a3dec7af839b0b961e4450d48d386d2046c19748a991962284452c52508e2113a44fc2e31b15225608f832e9127121422748918c16184c257488f8fce232c47b48878b922892442c5c90935220e68f854f19f51af635e8f889103018c27484cb095921be2be853490b73edc2a78f469093138c65f84b0908b0f0c1f6484185363822414c5e50bee297c2584825893216f430f48218b92473a405c8b7093115b61e08928838719d403086cd038515ae2b686610ad51e8e19d884f11d24abc35f931c8d7b3e1c35e87a31ed51f3611686cf0e2d1e8e3e687a30f2920262de91ce8f2b3e147be82a11f0212d4974879511361ee44758f8b0feb1e4436347cd9f0a3e043d1867500c21b34974889d11da1f347c581c3871e070a3e6c65d1e751e5633a8f7d1f023e1415092e9113646ac433827f0f2a2f92367c8ed10a9070e3dc86770cea0f0c36781c30f0d1b3e90d83c305ce1b3c19647c78a7e3e047c58f850f6b171c97484b5261a226a3d8c2a116f22e923d1c54f1e751d6e3dc875a8f3b15c42c947978ec61d321c7c2b9071d1e5627182cb0dc91e4e268827c8ef317c4019476f9e82153c7d6475b80c61d6a3b4c42d07ba0f7c0e2c0630cf219d425681c5014d1d6e2f285f709a229d23a2c9150e291d063f182a110ae4aba39fc4ad096212cc2de8aa08e7b23ac44d472d8a7e15047a247298fce232c9b346bd8d7a079c7a68f7d1ed61ca47c1811f0cee00a45fe82a11f091ca67c381e70e4a3d3238fc5bd0e3d1c9629f872380521c862bb8d3c8d7b018c33a86cd0d791c7e25984ae8ddb04bc95786eb837e0a6c05446d589664c02368c5cb141e4d9a364c6770cea1b2235ec1e70cee3d347b58d090d7a3e0c08f83ed065e0edc1d686cf86b607c2366c2b305ae0a5235ecf870cee19d435e8f8b0d931ee41e1878719c61e343078bb08d83231c29346bd8a7e19d42bb8525118a23047c288eb1256213c8df88e90f22113c22887130d8211fc35e87550dce316c11443cf8d6e4dca10cc68b079d049610c81248d770ffc9c346b98c0e35ca355c05f0dd91a7610c886e8d2f1c1c5a846558d1629b2329c06f1bf919360378bb48c97349c125462d93fa12b2315c0330f450d56285835486431be4190462980c62992312c6851051188e1698c3e867f004419f46098d12481a0d3c5a5034d04e630481388c3f1c1c9b646058916294a2ffc6fb110512ae03184aa8bfb0e345dc45f99b5e373a2fbc6b317e517d60338c768b9f045c64941ab843a06aa2e1c06718c1167e3438cce8b371acc41045978dfa485a2c9c6fd181915961718d86819b0f04066455580d64d6a1d4c6b70751079e08b81e68aa3019c5be448788222a3a229c4111a0d10a664892ce883b01ac40444198b562f5220bc51d15310c060358300882b047c62f4399873229f2209c40523890fde30c8af287e71adc96143f18e0e46ea1f6c707254d0f4e221922a87a316f42b88538879f1bec1a58bdf065e0e6c0028a4687570e5c0c143a980de12ba1d3c3eb074318543d5438f8d6a353a1bfc2e31f250c161b3837f271a0c121bfc367022e0c1419983db069d0d5633186690a1a119423186890ad10c862af8535000a49fa182c117065d09562fb86570be908de16d824a83e70dcc12541e78e020dac19741d186120bca0e4c2fb0dd5071628881110a5a043a0e1c42f0cce1eb20d3c3870eb105d632a823701f100e601c850702ea19520aac7030d01050e8ea80f790260002075c063095d039e3dc878c8113088c10e8b89147602cc5fc404789e6288a020c4f3096100ce10e821f036e088c2178667008e365c0198d89008203ac044829b0542029c0a18d7c811300cc217843901ce0b0404480f702a9022604484b3006610bc21c80e70582011c10e821f036e365c07588cf00c6363c25a8d8d13f6) (ReplayFast.packedGroup 6 0x13cc3418117023619d400484b1148612b425985c1023e294c8058a4122f1294e5228a5312c23962529ca4514a2258475b4a518a9e496a521c0091485290608f8685148245dc3a0915494934bfc44d4a47874a4cda522c023005239a23d0c68520d11af6342917c8bc3283c08d811f001219dc33a84f3096212b42f084d10d7a17c431d86390f42036404b829706461d4c08f9142941f1a0c5074a4381fa285431d80d894770c340f845e1801212b42f084b0942b002450a4a2d849a2eea376c00500120cec3764a0f940a28ec3428a431fe6283c80645e18bc228b2521c675001213cc25885bd0d0a045c52285430a4e2304409884f148529168978a0f2305290e002800906764abc9bf812f025a0a6c12681bf1776028482780fd02d23a3a520c117000a008c0148e65209e03f4133805304920d5c4f04a2d8236045c0048a2c947b0da44a24a3b89e61cfc29f8541204e283c7fd4a2fa5ce1e8c4604a05940a285a516c3c324360b9414b820d012e036250bc11f21be283c8864a1581fa46f450980d8940b1a0c5024a13881a083239fc0090cea1cfa502c685140a436c50790fc940b1a146e3811714224b9c46091bf1409284681f904b141f0da46e74a05801219d422884b325f127f62e488c70a4527e61b48b9a93d31a0c4f4494d85c647dc4a649f586d231624f4c071038a1a1408b811f1f3a3cf47cd8f510c23150c391409fa53a027c3084095a53a0254308c61101d527860bf81830b6e015a4efc5a70acd275633b86750572344a4e7c6570cc2162a4e6c0a1014a186c94e49c1849a209a4dac63726a125ce2178435069d216e33b8675076e0ccc20382988f270eb41f182968d7b12c425686350c1a17c2265c0a118a602a2209c3e30581071620981c50d790e3e15091b2838b132c0e2879310b50dfe10f8223014107160e283350cea0e3c7bb8fb31f4a4ba44508859045a0a6c1508f9306fe4dba46bc3690a050e3e0e284cb023e0cd433b830512e60e3c030938d136a0d3c1b4869387b60fc21c7c335038a25cc33b83050996047c349838f136a0da446b49b58cee3e547da8f5b11ab0a843e6c02917f91a4e19a81c512e619dc18284cb130e1f347da8f431eae0da401483f10fc20f6c34983c9102e03a446a812c8f9b1f347ae802913691f363c887cd0e2e3e3448992d525d126d698a8fa8931f213432e49878cea14bc17191f7069d26161ab824492e73dc47ba8f79096a48242288f7b113a1e4447687168f9b0a843e646938cea0bb420282450d261b7a0e2c4cb038a3edc3c9c36907e20f6c4b941c58f26018c265811f0cea4e341a7842d085e0f941f183db105207141f884b306d211447a38fb9113a23b432e8fb491c7169c2b7479380c6132c08f83350cea3ddc6828f7510523dec3c88717121e24ac33a80631a0a20a47bd8f770cee3de41b483f1073625b42de84b1095e14dc29c84ef0b4e1e4a396c0290fc5132e39684ca91770994122475b8b9248da265c4cb0cee0c1445d8fad1f4a3ecc7a2875b1eb122ee2658677060a22ec4718fab1eaa3e8c014931492eb0da412248e38cee0c1419a88e31eae3d4c46e8f3691c719dc97385951182215c48991bf04561c5422788e3049a1d5423f83690e9a4bd435448998b8e226245dcf731ee23dd479c8f4b0eb712d49a9438f871e1d6a3e6c7910f99132e2658677060a25cc33b842d07ca0f8c1ed81c5066612cc1b48faf1e8e22ec5c24973a71a0d3a265d38d000a018c1a7831f085a0f941f182490152028413384cb02211f1e973848523c11d6e1a783c306ae0cca35ec6bd0f8e1d6a4b6c7910ee91f1e3e3811f0a763e047c284b50cee14dc2de8f89179a3d344b5c029239d25a611686c7128f23ac42947c7823e14ec33b85350a6e18d42e986751a12251c7c447958536338a3adc4130eb63dac19a8f870cea3e147c092e9114222747c4885911da1e54116871700c20a6c3c8829707863e2a3adc6bd08260cd47b58f851f0e19dc7c4875b1f161e4438b8913121e245496a892b10b2114411684b305360a841e78f7c8d7b1af47c1853f1f0d1dbe1b592c48d93101c02246bd88261af47b58f831f0e0cd433b86750d921f1c7c483c30f724afa35ecf8708263dac19a8f3b1f061b2435e8f888d9316547c28f7d10ae31e235ec5951f0a244c364865d1f15104e35e876f0825258624291d692bf1f9c8eb88b708da125a4abc4b51041235e33b88d6929f103c3a6494d801219d429782e30d9a092c14c894987fe07c23c9c4cb0f25251e2bd888104f9251613382489283028c5ec80a48edf1cb433b88e110b51cb6396876e927f0ffc49c493d89622d6c614435d86ba36fc12449398802092a494c6570cb215ba492c6630cd215ba3c2c7b90f09082e31d820a92470e340c149018a6a240429c4919881a0842480c60b0add239e67f8c9b18de33ea471cfb525d23e9a43ec8a108a11f5616582448ed30d441224747849a0912262c4730fc5104e35e84c50cee239c3b486bd098a104c47146918c1e1e92297c2e31b4d104e33b811f07da0c1419788e11a4a3d1c19d836106ae047c33b86751bbe1aec21881f107620f743ea80a70e8e0044133810b10fa104c30f8051176e14bc02c44138cf219d420986dd0d222f4494b818290fb13dc31b863d0c3d1f5622384b30faa21f426b824d0cd2)))) (q (q (ReplayFast.packedGroup 6 0x253486f498788a237042a78e5881df0894341811b0756009c04a856b01de465c496901a838712cc37640ef844a0eac04a8aff022e08940048b010a9e0cec581894d130e38940e180ee9607009c850905314be2bd4450846d089d2c06711894d22812bfe04a8d49129a3fda496c54f15ca496c3f088570966205c37640ef801a388c7148d4901de24b257ec9150cb92bee2f584b095eb19d400491b310821fc2579c78f12d12b8612680e100ad2b4e1508ae0958b21ac1404ac3804e3dfa532c00914c91dfe33a84f30aa20ba4258877f0dc9025608b868501292a1608d9032812b1a1c1d58ac5012a009c542904115a641743f188570d0641ac56f8ac295a702546b5894d209d2a160138ac5012a2a1456988c725ce150c577c68322fd2b9601387e295a7009c562809515a6446c86d8683054244bc571c33b23652b4e0138ac5012a46d4569868315c6371c3914ae385424abc4fc918295bf0a849574ad3a1d24564569836918e24dfa569c68322ad2a165698543150a4b9a569cacb129a2b3e341912e95971a0c7054ac58d0e2b141d54ac98aee2b1e01492bc91cb00244724ac5823602543428ff31a8640347e18fd3241225342bb81e1201e40041d28b7695871a148364abb822e3f2a55cc0fd014102563438094950b232c52fc0270fcd02561d580950a82009c52f409595761a0c33a8a8501d616f41d58027015a1f9c46585270a7e19d404a8fcb204e2ae47fd4abb8aee19d454280eb0b7a0eac01392bc950b0eac25986830236045c0138abb004e2a147e5853f24b52a162bb8027122e14fc7ed8ffb03c2475c3c4846d15092aee2a0925a9573099c3d04ab7800a3f8472882670492236c1a8816702912a3e1af824a950b200c40e8a8490930024424847c950b031460b814a94cb17d4516c67505c2351448249618046258250bc67505de4bcc5dd4a158052414a4f4c68521f1255e02a894780a611fc12691fa904f251c36241a38aee4af204ac005001203ac256809f0a2204443e9842d034602523d0c37304911af642b822c813f001400486bd014a028c1f4809e8d7b001400480eb0346028a246c48d04f917865f3937e81ef05a4010833b0a9e03dc09643ab93d2178408d81170d7a0eac4138683023e045c522895720fe3f1c7348001237e23743d04957823e045c50b8957148a28543428a2d201612148eb84b5203528b6516917917d6215c9bf824d177644aa516c7e711422a3a50ac11f022e255c5228e591d6e1f9c45086851d6a4c0c7534957a31240445428eac91bb12146694827822e046c4f485e10d7a0eac341811b022e255c50a88dd104e3f2c7dd8e4d0046294c29f86851f85209e50a811b022e29943428ab7207640cc19d8543090a209c516902e956f008c00091bf14da41b42428541089d29967368e5f0a86172429388c51182219c409884f24261bb246ec8dd14ca1a1455a8fd3150e3f6a532c0290aee223c72748dd91ba1a145208a65005215dc44790bc91bb1a1446e4ab580522ac62bb888e942b045c50a8e6720ee3f142a18a990d0a419a54cc023090a034250aca151cae4054543868520112a1e242853f0d39285650a8a65148229f63429170948312142a0869d8d3a113a50ac0291d6228462a1872092af046c08b811f12ae008c5088a1520923ef4536902c942b15dc50a8fcf0b9214a446091bf0d0a371c4498fe2942b15dc0118169142a42542a18525118620740a483511b9e423250ac57700461a146e389fc94233f9482186112205255e73085771a2e232c22ac0290fcd0eae50a86570cb619645ed83ab08aa135a1d5c0fd000a0eaa35ec68312ae138c2f0811b022e047c00486751422291450b8a7d150e1af483f90371f8e1f8c00087dd10ae46fc43392af11160a6c8418a43151e290235ec11f0d7a1f9c4508a990d0a402a54cc4851862406a35ec68502d2046c08f86bd2192432c85c84b5141d1af608f80090cea1f9c5f588b71142215c4458a8f22f2290435e92af0536290a547c485089e30c42a79196950f46248088a85a0e60cec0b48a850d0a45ba542c48525c129f608d811f001219d472c8eb71d5a39ec3f387e3116e215c44592af1d760a6c5218e9d05423ad2521c3c3052d284633b91a70bc2045c52149578d06284427185e1022e19dc8d38a430d0a255a529c5c90d81255e08d811711ba008c529895720da40cc8338fc314db1724535c5430d81255e0118a691f8a3f244ab8fba94d3150452fc7e71151294e011857714a6297c532900918023f4a532c16914b9297e8b891ed217929762a1833b25ce33140964a538aee008c2428a2f88fa1f9c45348dd945e39ac7328e4d11ba399a517c577005228bc7528ea91caa39dc2a189fc945f15dc5178e7d1c9e4c8c73c4a2f805215dc5178e5b1cae14fc4fe4a2f805215dc2a089fd1d6228bc7574a118d06284427185e102361a1487a90fb1c1e423a521ca430d0a297a1d5c33f0756015a508c5e10cee469c52e84471b8e138c08d811714be28445294a5f800a002407e80d714be142c26b86610c360b7405082c10856060c9c04a5f81fa00140049289126529762238dc709c6046c08b8a1109c6290c5294a118046121445185771421294e7308e831ce200a47434a43801203f40e54a0f8676153c0968a05a5a211424f0c9e100a517865078a050bc2) (q (ReplayFast.packedGroup 6 0x1e8c52f8a6494fb047c04a8a7d144229a43904b9f896624ca4f4c68713d1237e83586892109069e0d388de973b23dc23a849a95972b2c4964b999f0e1a247bf4aef8d0a2bba532cff514ca3cfa5cbc4e50fe12e5604a8a7c8417082c91c894d88a61e32496c94d125929f63418a7c972721dc1684a458d0e29125c8cb91023a046481a4b91a1860454839447788ee23da5bec68716f9069e93881a6971b1a0c8a34b8b8a821c8a5c4c68322cd2df6341911096f71a0c8424b798d0640825bac683231d2dce7ea81151f892dc634190ee96df172491a853f17912db62608a05940a4752522c6832205288634191888e431a0c80a44638fce228445b84b5092e11b42264095823e0252156c2671775027e1538080812b0ab404f80950d0e118a04ac09f055a0254014868706ab045c8224095812a0d5404f82ad0fce22843439109243a130499645d9854e0a02246c11b2191118e34290f6812b027c15680950d0e3be21aac09f055a03be34186872215027e08f809f012a0ab40778b47053e1c8433a800500122dac5b283050676070442b8ab714421ffc419853b0a9e020425984af095a16f48ee83a5022e18dc6b79069148a420c23183550bb212325b2c1171f8d1c8608f8720969734b40404721855a03bc3904849822e41f2390c11716cd03be04f82ad012a00a442480ef16c6047c79587411dad03be4248029055a025407787e70fc61f844508857102e047c0028ed70a9e237419d937f025a113c71f824d02cf059c390484980520ab404a884916c6047c5a54ab7853e46ca04fc11f013d285655b905c930f1a0c81d409f930e0ab404f8a15022e417a04fcb65055a261c04f87e310ae045c7e383d920f92dae08b811b206d285608b8a14813f2d94156809f16c52da615492d8942b009c7aa8a6514292d9e341907e96cb261c1568095168f047c08b8ee4930f0ab40148987168e2d8e342811f167e402c8bb833b16b92d7e322820c96bb0aa48d94b598d0642f25a3c987168d2d463429154969f1a1478d4b4b9e5a1a2478d4b3f8d061a148bc472188fe016204fc2ad012a027c3904b018d06433a570c683232d261e0148849160203be08f82ad0fc6215c08d80ef130e153c48d4987800246fc3ee87fd000a406c26082a923ae261c03f822908fe2b82077d0c907b203ba580c11f012a0ab45a5884900523c5476b833b16022cfa5a5c11b023e3bba59fcecb14ca3c22077c11f01dd21264248029055a047c04fc683013e40740e087dd232e1ff458cc4c105520202424c2ad012a047c390c6831e590ab634282ad0e422c644248721055a025408b811b16771a147708fc320662c2c19d854314412cc6598868d0d124122598d0410d1641b2424c2ad0e4221243428b19822e1a1c8204b139dba1a3477048498236045c39082ad012a1a14770905d1f8640cc55b884916171a0c8364ab7804e2cfa390c0290d0e1a0c3428ab71b8e1c8255bcb0b0d0a1a0c01482ad012a2adc14f87dd000246cc8d5884f04fe32b4165824d048e44bc586c33b1fe52c2e08d868500520ab404a8b3b161a2c2c2a1891b16252c2e34290011a862c2a586c6850d062c348ab4ab79e3e184476a48498a86246a182c29f255d0ab615686870d060c1404a8683169e1652156c029055a2c643f0881f0fce232c45385770cea2124973847f090a150429f86870d062adc8138ffb053e27e258cc0950d062d3c3914b098a7e4b9a52ed0611eae299482a491b8676050a472c81323a91cfe260925a855b1cfc15686870d060c1618288a38a8216564548b570fcd0f6615492ae860b19dc55d83d91ff20c147e443d98a7e13045a542ad812a2394112868316b22d3c59888a90b2a0cec40d8859122604bc09687170e2a08b411583d9034e0e1c17e891b124249b442e82ad04a61e8c01180008e7f15dc014873f0d06228c2608b510e41228e3418917170a14fc5848b188e7f00a42bb8095000a23941128683169e1cfc97384e31182228c23f848516b22cc452e87a302ce390446d8f0a96632cc478b4b599da624b47684b5788f611cc9af43e987d20a5a496c675001224b25aac4c123ad2c662a08b1896a3150429f9020969f150429f8ed896972d2c48b4b4d804e496a5a5c47b24b523963438cd51de6239477a4b49852a08c41234b47812a2cee3428ce116763c4a566cacd19592d062a192e6967f413c5328f50967723947824b318d0633c44728f0c965f4484596c2a91e052c367058b0c96131a0c6a88b08964714fc2ca4b198a7e4012589d0ab1b1a239484e4b0d8d0623948974b0b91ca3fca584c8e51ff52c1e17181f2960b1504454492d85c614bc14a824706220b2204ac685012903be08d8fd6813f046c8654095823e1a1c04a809f01de455408b90690052402c341917921ee0cec8d982a122ed1bb61658d8a813f047c34383ab0d0e025434180ef160a009c49687891006000440987e310d6215c33a8009022e046c583854f24b612cc25686ed013e138c822909301c207840604b07a43a406c150822904fe2abc7fb492d804e43b44969002960b458c572885710d61a1c8859197054208a413f8aaf22812c0e01180291cd92c0633a800915ea078427187dd236612c4417829b0b7a0a5c1cd819881df047c0774aff805240fa077c0ef012a38144a6912a81df1a1c07780951b6a) (ReplayFast.packedGroup 6 0x1acc6b043818d6a0e023efc0610fbd30962a09026983f1a1c60ec44310e5306e1388013047d305e0338296945b019c5164c11800e2cc2605c28d05c20bac6874b2d965a46ca1d5c8cb11420eaa5ffc443197505be37a816e977f045c5df4bab866a46ca50fca1f23a92b3e35a8ace870317d41708381051a0a541df826519ad2d9646588a10a7e0eaa4c3c6b3130d2bee3598afa83872d5c0e14acb8d624472175c36f05d6092a55dc6af0b3929f62e58ac891af1bd43ae87308e471bd491443278e020f4a0e1c11b11461c8c0e18acb14fa3f7c2bb85c723ca12d47ec41c38e46228c19381c30aee00a4463901917fe40920e1c117012a3f045d58fbf063e070c46b8aba8e47228c08d8095001a1c8c5b288728e47228c04a800d181615dc01487230a7e231c8159029181b1abc3f648c7918e4e22605c00d1756300e3808872864f02540068b59064d2e964e789de864f1ac45d28095001a31641938680974b3ff4358811b180615048538ba5227600a45294c03812a003434083290236300c25983a90b7a28944658ba524a615447c44c038a82114444e91d922a24d9c8534bf9869609025f9c2cb01a52fbe2de91dc97cf1bdc9164bdf804205a40a44bd9896e3c2a5eac5ef00652f4612e823c833307840cc4bcf896e0a7c04d4bcb8b9244f2413c82704512f2608b9052977f046c8174bbd823642825dcc02503c22e2e5c587e0909300940f088490fc12ed6357913895e70cd45794bab822e3f325d3c1171f7d2e9608b9058972b046c8534b9182363f725c5c81f02952e1608b905084b7324412d4b738d5a44f25b5c11b213d192e17186b10c952d9e37a8b66867b48440fb833d12951f4e0ea87d296cf1d7439b4b658e023f725b1c11b218d2d66380922896af0254006921e96a30adc1204b4f8dea1d743a54b498d6a0a625a3c5cd09310c7e002825d04920c7c11f43a78e6e0e9c3994b3f8d66490259dc7052459096e6e9935504b6387c124823f0612101c9c681f096634bdc12e823f253e08f2591d38d00892c4e35a8910961700847484af58d621f7a573c0211b752b3e3ef82b706fd0556359815494370e9450d4acb822e046c7dd4abb822e3ef2558c68321c52a1608f811b1ecd29b633a8009169129a619d854f140928860b48a212391281625b8a0494bb1c5c38a87c9024929160b4812c9443205c0964a118d063eca507c39b02a127a62e48d5d1449261e2f584ae923703840df80a291bf05a4507472b8e561e1a446ca4908a10fae1f58786910f0df4446487f804a475a424c83103311e8e3418f44891b101c17943ab88a21c7c293435597c621fa0d3c2a916710256343809481df047c1aa4095834e02540778117208d069e04a80ef034e047c88441a7812a03bc4f48b8b1fd1025607781a7012a047c424409581de069c08b848d11be070c08d809520ea40e4536802707562cec52e448d81de069c0e185410236045c04a90752072123422884b716f63b9c3d18a6c891b22748ec88868387045c7e441a781de069c0e1811f0d0a45da0e1c1a7005203bc08f898715c2153c246891b0fc2000492d81c31e55261e08f81a701de406a0e1c817109e070a0d3c1a700522ac407781a7130e2bbc08d802914223f624c3c5770052261c4fe853f142b15045bc4987823600a45348fd88ba3231c58441a781de069c04a811f230d069e04a80ef034e00a45ba90130a862d0448d88cb0ba23c8a0d3c09502364312077c095034e047c08b811b01de0d547de9043205a17244c3849b0932139425a84b907562c4a4c3c8af116646fc8ec8c1d1662148e2a1852681df069c291921d142a00a408f80ef0d0a261c87b45238d0a28545108577034e291499185c90d06371c29188c51802219c2728499075612e477b4a458d061a147f5892d1fc5288650a811b023e069c8498fcf0aee1a14991908e942b047c0d3809522023f940148a111489261e25a8a50925b12d45b741a78d0a069a447d33f09311c96272872194be2b9a231c4030419069e04a8721034e118c3928189111e047c08b8fc320d229b40138a1507562cea447c721034e045c5854725822e2a12231c11720cd069e39281a7096a118c5b7811f16ca0cec2a78b6d24b62d1c3d1c0270755118e2318799823e2daa231c53f16ae118a0d3c725012a069c08f811720e63f1429f833b16da3b8c45485d194be0eaa2bac53f0b29069e5c88b730a7e0cec3d188c1164622a429385251226206c2ba865d0e2e1c540968799034e1742392c725023e045c4478b67096a172424c88af237e30743418aba911f046c08b89868e4b025408b868320ed1c86014892d0e421c9408f888f16a21d04805488f925a1c8439280951442046c0148577111e42ac3a08fd29443047c8b7861120111c96390811f167e15dc08d87250e4200a44478b588e4b2e54390cb85125a00a404a8721023e1c948ad874120211c863908a20925b00a44968acb174a047c08d8acf16c642e48058b4f06760eac2728af4959f046c0148577111e00a45088fd295972e945658ace974b24b45c2c02908c529f608d8fd494cb047c53247218aee02543908541170a4b9c26088cb14be29f2510c095023e288253ec3ab0d063c92532c11b218524b60148095023e29f45d28a651c0624b48944ba59c2a24b489a4a65812a14fc97388c11196))) (q (ReplayFast.packedGroup 6 0x9741b48248817302e40ab8e790e020da4124822f11a648246c9415782ae02e421784391cee01741624dd78cbe087410f86671b2617b408d8d3980ca06d20abc0b90b9e35dc73c80b90b9e055c336865f0b2219c427b8c911982355443d81691362349243dc5771c491e0e65981691a8d055e73c866d0cce02e42e7865f0b22105430f887b0f0615bc3468707023e11140ab800e8f071c1c08f84451cf21a2c1a58d870d021e0c007487b885e10e400b82c482e709741224157801621ec34040b99cf202e40018221044605cc0ab4ca78e0233d20abc15701720a6c32f86671ba2371465380230fce1f8c45b886b05020e6c01985bd0bde126c03284e51a11342e1b5815c95d712cc04d49c3878a17a4019478383621e0c6c941578172055c43dc65f085e199c21c86ad058a38dc35541578e0e39e405c800b244502e6336865f0446087411080b91386035c43d86d9022e05740af836b0b1211140ab49c39ac600a46e2829b043a087c4e18d0b1b25270e6b18427085e10e421a8d390052374410e821f0d5a280c3828d83138611042228dcb15d6375a73ec5bd2579342e08d81b307364cda575c5770a8227f20abc707138502e66e881570cbe19c427b842703a239e468484e5053602e45758d0b092e02c48e64aeb885e10e473e49ff843a087c57580b3157d02e6111821d085e10e44ff89db017231a473ec4b3119e0b126c9c65f085e199c2138d929b4b019406b4d93879217cc01949c39cf210bc21c8681058a1a344e149a98cbe199c2f783c50bd92016111821f001226a2044c223043a20140444bd5800e1a0201ac03510ad212e42580549497197c10e821f0cce06d40d983c70bd9244621a842f0872109c488428b8cbe199c145806b17a9255e04e924c90ff12cc3388667088e39f48f78e871d3a045c14d844310fe255c0e1811f1bad255e0e180050536088c10e821f0442170c4a5811f196e36d46a48d191ade364c010816924a6078445091b3235a292a43fc1c3000a088c10e822100aa255c23f8db50232357c6d285c310fe3412754c0251ac53a9e67d8d1f1d4b4abc2a792d708a13066111822123ae000423f884f1832016a74ece7d088e19c433391ef1d3a10bc21c82c89d3b3a1c73e806f08864bea743c4471d0719c433384d68c171bf43054e7d885e10e404582c49223346459c8cea82f3344c488856e811739f40458179013a192474146ab806619b432f821d085e19c421386aa9d07003c0e18dd69cfb39e4045809d02f21a1c18f800e8d570f2408d86aa9cf310bc21c82c09cef088c10e8e7185de035a736c5bd073600ca4abc2230442255a735c701065d39a620283c89cc31bec9854e5f8c2615a272dc6850d4d396672381829caf006c6938cd704811a4e1b4869311c1395630f8d130b4e18f42c847a78f4e1eb42ea86151a25394612f82d9048d393e3d3927b1b761eaa726c3931129391e2d685b30a69390e18b811296c31a1c5b04e3f8b4e185413e4e3780be018c2f94e2b880e10042118421069e1bec1994e1f87622fc2374c4430dd128ee2038a3a9c1f1be439c4e0d87fe0dd2704c30d0dc537f603082b70521374e15882690479195637d834b0ca9371e188934c98371a1c60d4dbf87ca37ca6ddc55d18e125261c48948857b1bec00682bc8d930e2452186c92435275633a80610f2627521b6c2ed06d936be006867f065e0cc41c584309b4f09743d04d878df60cc26bcc11f0e0e31bc8e48351102e0cbc6b9c335148935a634284890d490b9e35a878c85af0b9c16b4d519aa235a42e485cb22e935a68be85cd22dd354686090b90b8e42da6a7c6b11b461b7a6a2cd452132424c2e390909a8b441c2e685cb220134b635b806f076e0b7c14c48e391c6344a693c01b2531345e89b912909823c1a5e5cbcb228a42842e6913497972f2c2e585c7213d2f2e5e590a89a271c1c912478591221e12537cd1314de4d444fd4d138c1a12742f94d0786860d6c44a4cd38c1a17ca667c34b0d1608ea662c11f0b0a0dac0b2435d822e0d72661c70106d21d4a65fc3f123c60fb2654d24702950fa603583e90365328e64a912b225e150c7f94c95992a4c5c7fb4c958a9e15048a04c9388120cca645c2b5068e0a5c33a867b048200141984b5f81ae2d7c06d48958e0e225263cc701066531de25a90da929701ac964487990f2252a63ac20d01b9195632a833098e31be429b4c61880e0c3c0f84c5f8d0a4a2a4efc6f90abe14d23c2c5a71279182e35687848a57182c29589de98ab315493f4c5b896e12625adcb5b255612c262ac4691ad214da629c3950d4d31263de874c988b133c2324c438b962122620c2a9045930fe34184fa98731c049114c3780c601b47754c338a362ea20e2c07103890b1e33b82c6811b0014046438180ce0e02567c061159d05562218154985f110c9a74b3f88862cfa57ac06115e920a63598828951f019c5474c118d0e30420b7c68302dd235e34188d68a5f1ac429748e18dfe2382521c6b514850c8634483208d9b018436646098df218224c3c06d130d2bee0368afa91031abc440421b802231d201cc21b007125364a681bc9087110c42142d785ae07c22fcc2cb169117d62fa85f898170b8c1f9412b902e04aa547c2e10bea2a3c605477f80de1dfa616c5bd109128b62fa8a2c96631a1c5984c298886) (q (ReplayFast.packedGroup 6 0x270c6b68d7b0f5235c426e84b90f2228ca11ac02d066a08d429d89730e12199c336856f004e26bc00d870f140e2f424d7c5cf1ac525ce016870912e508d60168709086a10bc1a7802d0b9e26bc11a8d2b05361c342e78a07146f356c0e0807b0ffa009c3ee4a078236107437480b893e3359c4dec2a71ae126be38680ad0b9e088c10f89bd135e272469585430a9e35bc6b58d130e7627ea4d7c5cf0e1a088c1108a07134e26bc4f84a078ce202b432f84f70b9e1c34111821d043e01e469581c11ab6046c3f2806d1ade06d42a1873b145126f638685cf0446087c11089c7135a28dc4d7c1231a551c3e2e7870f1a551f9610e821f15491c362e780e319421c2421a802d085e0d3c6488d62806b01dc56d402d8b9e00b46b5870d006a22ac6664035805a1c344d784b30b9e1f946b58223043e018c0538d2b07fa2ba414d8d5f19420cec01a92ae935f173c6b58d6d103712d46b8470d8b9e1f9401687090cda19c4333870d1a5615bc26b8a3e8e1b1f942e7802d1ad61c243368667044234ac2b789af147e114443f88a110b21c34666806306fe0ff40088d5f19420cec9bf803714f11c362e78d2b0fca1c243368667005a15bc4d7870d19fe087407187e71d5202bc7658cb48e1b1f942e7802d0e1219b433886670e1a01c4695856f137a28fc26c881b108e281a51fc21f0442301458b81211529281e4de802d0b9e35ac3f28d6f03862a842de89f29037173c0168d6b0fca1c344de84511142206c44d87fd1a56356c8ea81c114a20cec5498710937b173c0168d6b0e1a22ae2608d708fcb173c0168d6b0a9e34aa386c5cf005a35ac111821f199a0174293870b81461a5e43f837e8a4f173c6668d6b0022093c65043fd8446087c00b89d1011500b62e7870b19fe00b4666801900ba1a5c1bf81cb1cf10e1e3c88968805b173c2938d6f005a0fb20fbc21d043e0e1a016c0710e1a0e6c2e783fd1ada01c43f28d2b03ee14ec2938d6f0446087c1108d5b23aa07048ef8817137a293c2e688550fc235ec01688451ace0c1438843fd80e21f942e78d2b0e1633fc0fb853b0a4e35bc2208223043e088403488471ab647540e08817137a293c3f0802d023e0ff40074847823a179c4f947e58b9e1c2c67f85271ade34ac21784390676357c08f868d00360904162844109411c2e2e78d2b004e1c2c19d8d5f0d1a006c1208697053633343868d5b0382173c00087fb00f6038c388ccb51ac51c2e01381f70a76173c695870b199a1c34387c1431ab51c362e78ccd0a4e35bc1f6839b1a5610bc21c841d1ace1c346af868d00360b14120470d860a0a7c948470b8b9e1a5c6af85cf0032009c8d9829b06fe01846b3838f1ae11a5e00c821f04460764346824113a202e20fbc5cf0a4e35bc69581f70e12087c1f68895082a344c20c86970e161c3c0938711166d1c2e10f822111561c2c53d4697885e199c3bd87a887fb0054650438780ca06ca0fbc5cf1a561a5c1108a79043a2d4c50389af0a4e35bc22087090e0e0fb444a84151a2635fc20c85bd1826303c31883fd070e16940fb88470fca05dc016803700021f9c42788b726fe357c34689fb0d0212cc25184991ad91a5e2e785271ade34ac384821f0cce088419d8d5f07da225420a8d1308321a5c51f8121154e1c345544a3f964e1c3459446978ef61a5a503c5cf1a5628fc2e78223043e07645038ccc954b179c03681b4940f173c69589af01c63b5a293c5cf1a561c2433686670a3e150c2b48527135e281c76b4a9f88fe0dea51fc5cf015a197c10f8671044235b427b84e5153e2c7c0908c08940f150c2e78223043e007c0718ccd03b2006451f8d5b000249d4427829b01724abc4e88d5e935f088c10f8221140e272409089ae8a4f199c384866d0a3e15a42e78d2b0a86087410f8cff1dba32845528d5b023601940da85bd0a4e3b8e4658ee180461f9a552c5cf194228fc01186850fce232c9b38b3f1af528fe0c4851f0b9e197c1118667044235b42f785c914a628fc0168aa49dbb199c384866d0a3e15a467e4ed982364ac276bccfd19413b560ec80b89da732d47544ecb86762d4a75dc5cf1b1a34444248d6a9d6f088c10e85c31bc13ad638283c3066534e61e183f09a170f0c2a84cef8cbe199c22184450bdd2f069c9803e97670f0c019490b8d6232622e7c5cf022e342a420c4e31215030e061884100f52ba6111821f0022028a515c4b318d1072e111821d00ce072a4f9c21d043e34e24e5c7e1106247724ddc9cb13e601e4515480d8446087410f89bb101a2f045d9807315d12f0605980b716fd2c462de84990936138c4dd45cf8b9e3782127c66d0ce2093a045c223043e0dfc04580a2849f12441274a198d6a10bc21c82e3053233bc14949eb8446087c4f58b11143201cc5e04bd18d0e2f42758c65f0cce01ac42185f29d5f02e4053445d88ba14da756c39b12d92bc603681b294f72bc40918a7a9d3b0014001865f043a087c3338033036617ba36cc65f0446087433884f70db2035a743c4b714a1342e10e82211a15389625c8c6893ff386c6a38a511c05279634d86e29377088c10e89ff1c4a26ec03c89d3017a27924ddc223043a087c4dd80bd136d389610e821f00ee02d403a8ab293ff27bc03a89fe93df088c10f89ef00f2271a117c65f043a087c333800b001a11142f681b482af) (ReplayFast.packedGroup 6 0x47c0a180030cbe199c71b8eb1057e1c3c0fb808b07da129c6708e03053e020c40dc4990972381a041c335010622ba253c65f0cce38dc19a84a7198e00b40128335236620561508cec894f1c3c383811f0b7a00b414f822d10ae470c62d8d9d1a29022e0168de90116337215fc39b0ef2047c019814300063ac432f86671c6e16f40168435085e10e421385f30fca01a425382bf1b123374686880b0382350215fc39b0ef20fb401985bd005a0afc1d28cf71a52202c0e08d56857f0cd40168cd11a02009415f8d7d069634bc6cd8a510982365a15fc42f0872089414f82bf045a20345d788528fcb363470883a51bd11ea6014802c8287197c333839b0066087410f8779023e06cc2f981431b1a38441d28de91816372a0a1c65f0cce0e6c019821d043e1de408f81b30be60fb438384450b9e10d4217842702861adc6718c0b197e003c9b487ed069d050e1cd821f0ef20fb411184390f520e6c3bc83f1043a087c08f81b30fca0da46cf839b0ef20fc41b4821d00660fb419a85bd005a088c0a183a51aae33dc0e0880b1ce234a20a1c435085e10e42138d4102863372405c02503c24caa0a1c02d0b9e19b432f8591082a00a429d81428fcb37146c183a51bc91ea605383fd08251de6019865f043a087c33385f10bda046c578473b8fce2d92388c1c319d51a5e09987e28837197c10e821f0cce00cc44b81b2868316f48f5428b885e10e420d40bb8e5a2b12045cded1a1a12dc044d253101500b62e78089005a35ac0e1811f1add00b60458089000a02ec25985cf005a35d432f842f0cce109c928811b05160f243bc428b8b9e00b46ba8689167e173c05d84b30112201466686971ad9022e2e780bb096602240068005005a35d408d811f1ab635bc0e18d6b0d1211a4045853b0fc247649b38be71af5022e2e78223043a009c0458cfe81131cec20e85cf0fca1ea467f80bb096600b46ba8689011211a400c8ccd002a32840718d2b0e220a6c51b40898e221cec2e787e50f5233fc0168d750d1211041a08d6d0cbe199c29d855f1ade0a2c5258d5b0bde172401982850112138c7098b3b1af51c462e783411ada02ec25987108e770d0439d47118446087c38847e58b9e0d046b680bb103635aa3d4c34103961cee2e78d6d017612cc111821f01721c460538ccd0d2f12e46b8435387520f221a0c34106a6173c0168d750a4f1a2460e44fb8a7646a21a9c5cf005a1bec6ba43418b9e0d0466680bb115635aa1a0c0bb0966088c10f807100c6028c0ec85268177173c05d8d6d0d5e173c1a08ccd06a633fc27d8d6b0e222ce46508697004e306234bc5cf017635b4221802d0d2e35d2388c5cf017635b4221802d1aea1c4434bcd5f0d16167434b47118b9e0d0466682a91ae11c3e08e87e489f7173c0168d750d1202ec6b6844309f51c2e1718e008d2f173c6bb44d9853e09fa1a9c5cf017635b4111821d00d239c44d743418b9e02ec6b68223043e01c40ec80631ad6149c0d842358df20f4a0d8c223043e1c2a0c5c0110d2e2ba205dc5cf005a35d4111821f092602ec05c81b10316029c35686710cce2a0426b418b8b9e358c11a81b1092602ec05c85cf005a35d410e86710cce1ab40c58a8109b22d0a0c5c341046a06c424980bb0172173c6b3802d1aea088c10e821f0ce2199c35682ef1502035c06e84d900ca138c56b8d5b031649121a0c2350362124c05d80b90b9e359c0168d7504460874338866719fe1ab454084d906a508d62e78ccd017627c20d8c493017602e42e78d67005a35d410e821f1b2606c43558ccd023606d400187110176124c6c981b10066046c2e789f319fe0e6c6b384e5248906c605d84931b26173c6b380b90cbe087410f86670b7a17b424c811d115e22dc3fd87e9036206cc0fb8e3719fe333411a829f04fe01fc1a080b716861cec5a24235846a1f9a0d8c5cf1b2602e46b3839b03621c3c1404711853e357c3458bf88e1f173c111821f0ce21c3c3e88ccc8e1f173c4de470d94be22da05dc5cf01764dec67f40bb8b9e088c10e808b8b86358a016c5cf086a088c10f842f0e1200b405d8ccd011627441a7408b8446087c2e780bb199a1c24016870d0116018c05c80a700be364c0058435085e19c4333834f24924a2c6bb470d886a10bc610408b8b9e088c10f808b06fe3b546b540bb8b9e02ec67f802d066a1c2421a842f069e34ac112870d0e221ea4387811b13e6211c2de86c11add1ea62e785430a9e35bc6b5811f00362ffa388c5cf00461c42386c5cf1a561c240168071066a19b4111821f0ce2199c6b6870d1ad615bc26c854f096e28145148b171ab601cc20e80b9178d1c362e78d6d0e1a356c695802d017633fc19a87a90b7a17240198d6f0736344c0e5853b1ace475440a91ab137a0a023d4c5cf1ada1c346ad8d2b0e1210d4016842f069e01c419a86710cce35c426e84b913f6126429d88e5115d1c363848435005a10bc1a7801b0882173c05d8ed919fd08d62e7801f1da502ee386802d0e12173c21a842f069e34ac05d853b0a86153c6b78d6b0f52009c4fd8d5b09660704998807c8177173c384802d046a1c3419a866d044608743338973083a1ea46b3856913ba02ec05e87e310d61ecc6b849738b9e34ac111821d043e356c38781c1017626da3d4c709085e047c38680710b9e088c33886670fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c0c485ef0e0633bc111821f0156274467282e30d0233b453693388157022c1cd8a1881071ea41cd80330fce22dc2de8223043e09dc05c80a7057e339201cc02d0cbe088c10e821f0cce020c0558171007203940c4813b011617cc01981f5100a029c030818b050a035c1a9844b8042009464d43538cbe199c0c485f3005a0d4c1bc81e101ea1e2438385391a2620742b8853b028e496c3c184b50b9a38c21bccd150b9a34a21a9c02d1092345468d84b5239d07d60168223043a33dc67285cd1092331c2e18cd8827707d40558171007203940c4802d02760ea42de808310920a2e1188cc683eb02ac0b8803901ca0624016813b075216f4037828b0e0e047c0418223043e029c4e881b1031621242538029053646cc0008335109e0cc41148285049a18a41238d0882770a2c016865f0446087c2178667084e33741e480a70d5638dc1fe818b07da0a6c6d48cab066a00848d940e5807205c40558223043e10bc21c813b01ca10740368cdd014e0ff416040e5807205c40558cd101ca362209dc03902e202ac045841d19a2039603081b1031600ba045c223043e3abc66e40898b9a473a01cc08302e207d40458d93039600b401c84b71b1e345401281e102a207046a340398cbe199c2f9802d086a10bc21c8427007203946c78da11a0236542e3808881cb088407a8d151a5203942e68a9681eb00b407a8e15054638a207ac02d1092310c2e48e1c81cb00b468a8d19123e04ec41040398cbe199c2f9802d04460874110811f0e0e14e468985710a7603d46478e1d1b1e34540f0884924a600945dc815114c227642e285bf11420de4072844b0b4600e207ac65f0cce17cc689853b005a087411080f506a634042e68b83152e04cc8e742a38b9a212207ac02d054634a2045c0ab00e207d4045841d1bda05c425b80f50b7a126445b87a90fcd03d608d841d01ea344c686853b06a700b4151c02524b5022e20e8ded1bfe375c6f885c7011507d6055802d043a087c0fa841d02361c3c0368df1036a16f41188d0d004a068a0fac23103e90a2e32f842f0cce109c3bc85f106a508c6034932683eb02ac0fa8d890cbe199c1d485f10e0e047c03780710b9e19b421a842f05460b8c1e98e010516091c48082310b220d3c47042a39b0607d60558083005a10bc21381f507923434616803283eb00b404183a90b7a212444b41718156020c6f4841d03ea0ea42de841d02e107d66c68e110446087470185cd1d76170c6e5417190c23aea055c083005a197c111821f0cce09dc055817119c2029c3558e3705362ba4140933b195d05c605582770106088c10e81711b26380c08d81f510963442117c223043a1f9c8fc88b70596126c27180dc83eb02ac04181f483ef088c10e821f16862acc03a89d282e302ac04181711a2207d6016802501e31f748d5828101770a9c70340ab84ee020c111821d017603c46c9822f023607dc0558d151bae019476c80d705960a0c43582a303ea32ca151c707005a004c6d8829f0f9907d65f5802c815709dc6c980b9096e0a740fa8497115622dc44187e9015507d625b811b0312088c10e84e303ea27cc06e85bd059647c462d41f5853e00b40fa8d05050621ac5f58c9b1922342214ec02d043a08841408a7116861a5c43541f5990e00b4111821d0426088414e82a319f618bc03989ab03ea2762317c02d043a084c10f8221157a29540fac3f90c5e07d40b58cda9157088c10f8a27178a01cc58a488384ee364c111821d09c649141538da51a3507de0788277017202ec041802d004a2394165880d09c607dc423c4b718d107de6e88247049a07dc97b8db083ef0a7c9488cac838f087c1108a4d00ea29c2078c083005a071c4558083017603c413b802d0872109c44182f30052211c6928a3d03ed239601688ab804a47e244bc029139633ea0e3c2cb0176020c4418897010602ec01686af1106009442384430fc621ac140829f1156071c6de48ab8cda19c4648849113d6121491187011981225e01680250fc621ac14082a71bb5220e07880bb010600b4014884703ee362c68441f78cda19c42488c9b090a27aa078c0830446087403480f1050621ac3d487e281eb10bc213803313e60f2205dc083005a07dc05d8cc70052220c07a91f8910709dc6c980651cee3362425c06513e6036406b85bd09c60b2c8f940bb8446087c053829b017600b2253c24f194907de0169253005a00940418223043e07dc25380a7108f0a6c99b44a7994e123601680250fc621ac3578281088633b4150922319a907de45b82770446087c05c8d93014e33dc67281f7057f126425a8cec83ef339408d88a1116e171c674870702874ce46764083805a19b432f82230cce08841cd80330ef2047c38383ed07e20d440a180031c6e3ac415f870f03ee020c24684a719aa331c1a58cc9120233c42b8854f24a631bc450884b192d129e1cd80330ef20fb41f8865f0cce050c71b811f00063ac415f870f03ee16f4041848d0172129c25b8c5b116e211c682834b11064bb2423d2530059129e1cd877907da0cd41f88707023e00b43368223043e387468a8db1004a0d2c6a389011c362edc528854f24a6033c48a876b0e2d123605c83510e0e047c016866d087233846d68d111c060d2c6a189010ae2494c63788b7195e2c44648848c81070e6c01985bd0ef2) (q (ReplayFast.packedGroup 6 0x20e017802d0446087c11080831a22072c05c80a70276338405d8133027f01cc0a0807501e301e44d340bb817616f40178223043e020c68881cb0172029c6708e030fce22dc40d40bb805e088c10f80831a22072c05c80a719c204ec7018de9017636340168033073604fc0c68141026603c20a0c223043e08840398a4d00ee269209fc033073600b4111821f044208bc099807314b201d44d94083805e02ec6c68039005a078409d80b9078600cc01780bb1b1a16f40418ce101cb039401a4083805a00bc05d8d8d03c204ec05c8e03007201842728082827700bc111821f014e02ac67040bb807200bc701802d043a087c501841d078a017c0328de9017200cc6708d11004a494c3f188b710d62c4416580bb04fd03960e08d42806b00b401287e11062050a017c0e5027610e4217802f00e200b401a81e1058a02aa01ac13b005e00e401a8987027e166c29d802d004a1cfc6cb413f807200d44c3802d0276009421a842f0872109c6ca87e7119604fc69785410a4904fe2bb802c827700e401a8987005a10d42178439084e04ec680806917ae17dc2de8ac91b2904ee072802f007200d40168223043a084c10f8439084e088409d8069190e04fc0a0817902e233ec17981c11392295c5608b1715da05b40b481e5097612fc17c817482f319b4333856682e300b42e7866d0cbe087410f822119f6070452b8ac1026a04dc57c8b2506d216320a0c14119f504fe35985cf0bca12a468485e52412395209dc039006a17dc09d82311a3104ee0168577006a00e435984af0b7a2b1c01640e5807200d44c383a900de137c0e585bd0bca138c072921b05c63422072c02d00de009404187e71196109c2178435087236545128d2e805f00e401a8987005a00bc66880e5075201bc26f81cb0b7a138c0418cc681cb0a2c66e802d086a10bc21c842724a6232c07285bd0bca33ac5128cc881cb00cc1cd8705091900be01a8039130e1acc111821f085e10e4053806301d60ff457484ad0b7a0b0414d802d0396112c0e584e300c606c41fe8443005a0004427802f23a6020c67d8d1f255e129a041c8490fe20e6c2fc40358446087c01a808301ca334405380b900c206c4574802e81cb020c01c8435043a087c2178439084e04ec03580e5098e2014388413b810619b421a8223043e10bc3338439084e02e40538ce5199204ec6758567027e33b4016821d044212d49848a9502662e0209dc02d0446087c0538039043a131c9a480650a76331c012931519d9039610e821f00d6131c5254083810612dc2608e16810700d401c802d0446087404181cb017201cc05581330fce1f7445b91ab01ca36246c7849709c6365c09d80dc81cb087410f8065140502ae07281f680e7087c110807314a9020e01c8035010602ac05c802d004a1f748d580010ff605c46f68e17054e09fc97e80b303ed05c605c802d004a1f9c45b81711bea125c24c84e30b7a203401982cb073647e20b8c02d004a1394712413b854e2eb2055c02d007200d404180250fce22dc0558bb318f6363a055c02d004a01c410e821f00d60c041e384c7053606cc74e8b39038632dc0c880aa8107087410f8d01010604ec03583c7098e06cc0e18d188277345401680b91a1a04ec0108d09193632440398d0502660a7c0fb4073844608845388073135504ee3f388b7093216f468d8033054e0e6c14e4083805a087410f8221157a295409980010ff6020414d83011a1a0a9c68d40358072087c3d480830fba20bc01a81cb02e212dc09d817919f6070452889631626347a0bcc4b7005a088c10e821f044207840728abd167207046a68c9d16aa004c41d4171805a351c68a81c1028707840c98e6d101504ee00087fb0276341467d8d152362346a09dc02d043a087c0f080e5157a2ce40e08c9d183234ca072c223043a087c0728abd00e62762072c223043a087c03c8077136d02ae6da8911183232da01ac7a9010600d405c821f015603946a38e17038213041538ad681cb1f8c43587e7116e173c111821d043e12dc62d84970b7a172422c84e300660a7c153839b1b6e38848fc861f0d160d2c10c82cb0ae209041a8880d01ba004c47340ab817200b400087fb0fce22dc10e8213043e08846468ded1a7e37d425b81c10e7e2b5c55e807d14aa151c2a5849705fe0aac0f281e309fa076a01ac0b901061ea433686670ade02ac33686670ade088c10f8d471c3627fc0e0854f006a2722055c7e7116e12dc62d85bd0b92344c6a48a511c45022e25b925a81071ea421a8223043e10bc21c8427010602ac05c808b014e1f7467291ab0502039440a925481cb1f748d5828305961f9c45b8223043e029c01c821d01ca331c06e84e317ca33b2072c02d0cda199c42485bd0b921ab4674844502f102ae04187a9005a00e4111821f0d6a072c05589d119ca331c3f38849116e22842e48ce9088a1c0c3408095028502ae01c81cb010600b407280ab198d039601c81cb0d6a020c111821f014e01840d8829b000e039468a8d051a3612d46b08ea681cb00b401c80ab909216f45d940838f5200e41cd80830116072c0558d0900661f9c45088b70cbe199c0c485ef0e0603944028ddb26723742072c0e50d6a10bc21c8ce502760b2c164829282772e5c01640e58446087c4e88cd88157022c35a839b00661f9c45088b70cbe) (ReplayFast.packedGroup 6 0x1d64a288db029e0e34988404786d631e201ac069008d00ce04b8ba8805f0e340c3402d806600bc10f8223005a076402f80190142107405c402d806600b40368667006a19c426e402d8cce00d433884dd0066087410f802d073601d2016c033083a00b2039c4410d121672016c0330e1e00b401487e711961f8c4358073043a087c08d81b50b7a15e471085d91be101d608d81b280e701d4674802d0aee00a4019807319ca01b473e813280e700d4259803300e6124c016807501ea00d42598033043a087c01487e726f622dc66384991bae16f40c981b480eb00d42598033005a087410f870f023a339403a81b50b7a25aa03ac0330e1e339401a84b300e701943d49379198d00d607a802f01ca01cc6638035027e0abc64d40358f5200b42e7866d0cbe34642c585770fce22dc03a80830b7a00d203ac21f017234540a180f1093201dc03a8adc80e703943d48033031200b42e7866d0cbe088c10f867100e6321406281ef015633a42c5857700f21f9c05c84f719ca229c4d884e526f611f45e98b211472141c2d186b88157337464287a9006600b432f8223043a087c33882210e1e13dc6728cc909ca04ec3f187e70b7a21ac45b81b7092e0e6c8fc8281016626b44e380ab02da0f5427f88f2818b01cc66e8c8501ca1ea40198189005a197c111821d0426087c3388221019e1c3c05c84f719ca33242728b7f168a04ec4ed8abf0fba0bfc1ea85fb244e073c0628a630e6a0b3c0b5841e819f01cc072802d0b9e19b432f821d0ce233a42c5857700f213dc67284e5170d01e601685770f5239f4041407381ca1ea401985cf0cda197c217843900e61c3c041858b0b7a0b1403c40ab805a04dc5174079805e00b405580f101c6064409b82af025101ce01685cf0cda197c1118213043e19c421c8427017213dc055818d101a07bc0f680b505e601cc09a80f10b2201e44f689b913ce13e430387430e9227dc06787cb0b4a28343db407981e202ac0168073026a088c109821f00f2271450583d504861d0c3a489e3146228d41c182fd0f964a6a03cc223043e01e41b489be81e300b40558073026e088c10f89ba80e7088c110807301e20502041c0830065050e10e821f006616f40db8d150b8e0f14694413f806600b411182210e1e02e467d8169027d03960198065043a087c0a180e4832700cc032802f0882025473b928b1bc106460398077038d063610f88ab13de01dc03a8ad8828700cc1188065005e088c10e80d90db2050c11889a900660194017866d0446087410f86670366106c002811d012a036423485690db22a02099c133006504ee8e6813a83171a340d2413b89363392094d2bd196d03d620e8032806b4af468c40338276367c32f8667025200d42f9813b0cda173c2c880330c3e00b443d839b01ea062c01a865f0cce04a42f9813b0cda173c2c880330c3e0e6c07a83791d6e364a0c5c4270252197c33380350be600cc6c9813b0cda173c2c8802d086a088c10e821f04422aac5c78b2b026a308c1ba831d0b8630540908cfa806b04a409d802f005a088c10f842f084e076471c8d9f19ea00a43ee882f1aaa00d41e48dfb00660e945f74035827600bc10f822303b2367c430803482f300545ff417189ca125a01accf51a4a35540e08034825304a4910802e82871c1c64c413b82761ab4017813d8e02326209dc129005e11042178427027600cc5ac83c8827700bc22081290cbe199c60185f282531a14017409d800a117201bc443187d00be04e8443005e00dc43f84b3005a173c336865f0ce2199c270807100c6062c1bf80050052093c92d8c9d0a7615042a78cb7197a1be4638853509461fb42c840bb82d2472440b81288083004c5b040398b8e232201bc7a9007216f410e821f006e010404ece83005d00de01786710cce135c6c6803709c600e42de8033085e109c4d083c90d6612c403180690176338201bc6670ce200bc01b84e08107087410f804180da039201bc0411c06018c01c85bd043a087c041803701ca3632041c4f3027900de0208e030f1220743ee91ab244e0004427802f007216f4019839b005a088c10f82211a221fc40f082cb0182020c14d809d050237a44e88dad0452093401b8053195d00de126802d006e372c3b48144810700bc7038063005a0874110837f002e00446a18dad195e05a45318a5b093e0a8414a8de8808328ac0174039805e3a0c09d8ce10072344402e808302861acc0204143810600e4688813b19c2218435540838072344409d8ce100ba00bc111821d051d00e60418e05015a05c4387814302763384111821f13a236b409d8ce102e2018c01c837f0536020c702870f005a00940568ebb236605d61cd833507d900e60418e0502e21c3c6c6802d03c204ec670802f00c60094056821d0442027400b80111a8632bc0b48a670fba3aec251849d23560e6c14b803882e300b4012802f0966473c70141439d760e6c3f285e5006504ee3338671005e01c42704133843a087c072c11b036902ee0728d1081072b2401640399b5a381c111821d085e10e46f482c1054209fc5a280b713a500be0168039005e020c05d829b02663444012813b19c2018c4678d431b5a1f8c42b92af1852382a09dc02f0266344401c8083130e03946c641338462020a05dc02f0072020c4c38d8d005a04ec0f082311a21))) (q (ReplayFast.packedGroup 6 0x249e2d580aa924700240e3491980120bbc06f49178972171c8e74911881a101c0ae48a5914a0a7c1508ecc92070a7c1548f909203121404748f3898221c245fc50f0dc904963e581248c7716a428d80aa8c43036427a863a86f318841bc45fb8542209a1bcc3790bf622fa473d0590aee450a472c0f523fd18ee27680aa8b73100402243998b720e640b2863b01550c0e46b8a0106052386383811f116e1fa4457884f05422fda3c1c8e106d21e0a46dc7b91cd1233e31a85910cc217ca3c9c6b107120c743c982130531211669c81e51089148603583c10aaa13fc14b436f8fce229c45b852111510d7e1b7835f010523261a28349010522f62f49349126e0f14356932091571acc2f284a8914b3b141538f74912f1bfc29c437f85120e941bf483990724aba441c2af19fa123c0208c1b04e2025c43fc05b0f3b0e4c98845b78f3a16dc827479d80260abc247804104e2240a2dbd0550f3a414400b84b512be009c7a680fd183609c4029821b072616dc0c1479d8b2a41643438c028ef712d403c4595888a414c220904f0f3a1dec2ca479d9f7e415422290530882413c2a0844320a212d43da891720b641643ae879c90f712dc03c4879921a12e407188af0ff64bf2430c11b0e020f042e1484b85d2019c14a803301b520ee02e80fd16bd20ce46e92d726fd20a601187e290371c141e1921b00120cc240ac297259618645d84781806a1e042a844bf81b2284c06d43fb8012000c142c68905090bd61fd82f5097d0fe631b86e4867b0fe419e477ba626414a07cc6190f5502c63bd927a806300c417c80b101f120362d485130b02235c30c80aa900b046438383670fcb1e0c19747df8cb619a42c547b78d0e48623d4c4c9015507b62bf81ec86331d7433a83030d4e0c6413a4785912a1e0e39a83f08ef3157c638473587b624fc11b87348ed301a40c947518ab602aa3a4c4b5238e126239ad38d0105064693f83030a2a0642395c6f50eba1d3c2bf858701551c4627584ac81ab191406a891882530064094409d8d12157c37c8461013a49fa299c485004611f424d85710b7a113c29d8532828f207c0a343df887a24c41ef81dc8e1f04742ef8438885f045c21746d98036072a20ec06308391b260b08ad50e9d1aee9c9803c8d73370c16246ab8b92470c8ed8b9c8d2f08dc0414673988e020a338c11f005919be22192ee8cdb020c0c6866b84d608f21bac37504ae020a333c3430089197e33488bc80eb099c03a46558c7619542f8825500d2035430684ac8cab18ec9a546078e0a181a290c47d0a42126a0edc3db03b5194e31b850b015516d62da87648c970c2c21984250d6a050a323c75d0dea2d9c30a87328c631a1c0e78680821f018c0c940c787fe090411f838b027d0216267823080eb091c220848f002a33f4157807500ae145c00780c7010a043a317ce590b66248c726462d884210b4179462989820a9c36346078786170e19885c3066517e600d868d124e08f419a824d148a2b9c29d8a9e8b9f1bfc29b85350ba615ec05541b5837a06d41ef8df68b8b13046e045c387120fcc6718e3b008916fe02c931106f5168e03684ae8b3b37bc1098e008b3701bc0c9444b836a112c0dd44a7894e1b722c6c4c105524b6a2b4c6770bce15a429c40778cee01da2b4c6770cea179c03681f10a6d159e2f285368ac719dc33a831d0e55153630f81f11a25152e08b81af041e33122a3c333065619ec05c829689ff046c1988a7f008913f6382806b258a07942b644e78cd61f8221fc411087d131e3dc86ad0dbd0136026923e867b18c405e833c897f484443c82d089770eec3c6840b0665043e186810e894f103c3e1449f8ab6344a24ec6770a6d12562d480aa811f4a8404782d6805b00b473043bf87ba020c1df82c486370c6c704448d8916268a22ec2fb2419116634284608897100c108443f8c8e083221ecad1035900ce28b803285af142416b44398dfe160429c443587b61004041442f86ce1a0c37d814f04421a02213c939027d107e03581c6883b1abc099c4cf0265106e2888e4287fb143405543e983f205721eac63d0c7e1b921c1c29f263d0dfe4358833032d0de627c849509cd0d4e14f8f0a85ff102c3a542d7860e03e215fc29f1599057e0e0880a805f057c0b285b3005d06be6628585008e06bc30f42bd853e08b215dc0950d010aae31d86410c3d0a761e0833284c70ecc1f4425f84be098c04140e78dfa1ab4073428f89121192145c535136a14e2142c6f90abe087a094c68508ca134c094427d89ca36ca10fc21f0a69093e00480da845f143428c921484470ccc197893f07b6020a016c02d0ca9088601682bc843f00b462a421d805a2c8a10cc02d1475084e01682d683ef00b471f41f5805a31820f8c02d0f0907be0168b5a83db00b449e41e5805a1b220f1c02d14dd076e016894883b300b472b41cf805a30420e5c02d1661071e016864a836300b457a41a5805a1f7a0c9c02d105106460168562831b00b415d4185805a1aea0b6c02d26e905ae0168a88829f00b49b24143805a343a0a0c02d0ca504fe0168cd6827700b471a4137805a38b2099c02d0c5901160168044825300b43a840f5805a19ca078c02d0cdd03960168184819f00b42a640c5805a10fa05cc02d087902ae016827c810700b40f840798a7e48da03bc5851149) (q (ReplayFast.packedGroup 6 0x41e08380dc9157001404a927e87fb1ea42ad88ab07fa11923d4c4cd0f511c460348710949f2f342c2853b25e2225a4f7c8b713dd29361d28a4c916314a44588bde949b172c43a4a4b804a3d82524c5cb074a4e2443a88c50f5e46ac5f986e4947f0e946214a3b898228ea51ec33307b60cba51dca49089926ee2ed89ba947302ac27086350951240e5a5844c843b0a9c14f911083a308740e8466b8cd6020a452c8a51d92240c7b64a3784fe0a9c1508ef6946b4d5c431425990d6218c3ff88f500fe023c362425784ae096404149dda36a2772519c11706ce053a49cc93915e6235a518c4b50d8d28b61f087389457114496f889b066a46ac62783ec945308b496f88570a76470c63d8d12944f3c5c77e82a11e61286693f8e5f08c92856009823c94270edc0414a1180d208c401a84f30c1a20fc06f82050be1283e08b8606941b1abc61f4a0b823e1da22b1c6750e0a0fc42b192be940f44cc2e3912a85ab0b541728045086a305a231c2ab08c51f0e33a86df187a190c3e14677862a1b7a0a9c15301ad0f4604a867717720f444244a0585424daa169c2d3075a020a500c5b1082927fe7858a051e56029c4ff8a011dce2a1c720894506d23cca502cf330f063c2a501c06f0a9927fe3428f1c915323244ec4841a5d212d458e47a78c722d3c49446bb823e1e9c1f38e1e8a8b039c30583b10f4d14e6689811d07da36fc0dd447d8ad225ca15fc5431a7909ee036811d0325052e2bb814a844f01bc0e340c38a8a120c22740a7812a19e413d8a05044e2e2403080a70a5a281a053caef014e284401380c316ea1f9c45088b7114e139404a84850a660dbc570422781862dd40538a11004e139457782270fce0afc570846f86de112445442bf81862dd40538a1109ca009c57791eb0b7a1f9c45088b7114e2e3413d8a05012a19dc29c85330ae2281c0748b01057e0b2c12583511772280a15fc78910064a048fc427b81862dd457784b7044f030c5ba80a726f62842053cb7d171a28b45c4846f10ae21ac05382bf1409029e053827b140e258457740a784f6281c0118aef090a2e3404a8b79145a2e245be867714022dec053800117fa1fdc1138ae6814f008425991b3144202ec14d8449037e1aec07080a688df09ec5038b8d17d6280a13dcb8d145a2e240618b7516fa2bbc04a8679143a281425b827b25aa470c3f1844d075711bc24b427b90ae21ac15f40c395de09ec5c480c3141601bc1d540c384f62e24061802708f9030e13d8b89018611f64ff8a1081872c0423e827b171201bc04a86790cea003c5bc8011140a1f8400081c110621fec06184e3134212b42de84b3032a02d403e40c388fa09ec5c4806f0cf202545c68b790f12200c00087fb001e004450281c10cea030c42087f11405210616580b3141e0a6223eca0b11422bbc503847d15c2121450a844e88fb09ec5c48023141622844538aef012a19dc2428961089e12cc29d84df108214d213dcb8d08fa281c04a827b140a139e008866e84f709ec0148a02875715a457083ab16f109ee5be829f012a19dc00087dd156e213c8d58335195a093412382cb04f60e6c198447d80462834508847d00da2c045c68a0104462dec1a881e109ce05a45bc43ab8cea15041d5447d8046282c45088a715de025433b867508f928360118a0b1142229c57780950cee19d4034847d890a113422784b30a7612b4271847d0ae214d450a8ae094172e34500845516f5281e3418ebc940b1a0c7984a0396f628061b3822293ff28b45c649f7812a19dc33a806b10b614824f9c0950cee27c63ee87e710ce27be4509338936f26dc197404f809e30ca4f6c39108691f6604b87d893d7019406f49e787160e4444a42438716090a4f1c5a90b15271621289c484bf097c12340a18142028c14d8aea93bb0e0c5578cac93b719dc33a92e4844708dc04a867704464e34197409f8972070404f49d99c3e2f741ab80828f171c14199878b06620f9c1c4808293a7008c7404891812a00248f389630b8222442d789d189e202aa4e4c5590af614c20a3c1e102d2051c8e449c789de02aa4e2c31716bd178627189188a47178429148539aba148a097c54306760a84957883910ae214c40c91ab025e063c14049c38b8e47aa4dfc39b0b7a039a201c40301ad26f6259875a9377174c05549b9896a4ba4226853b08fe0c0a4dbc735066526d637886a282b310240ac49b38c1a0a1c2f949b18c7a13da121c30b048609d2186c309061a27324d7c331018e39aa4d6c75d0d0607a43538519092116fe00a85be935719d49cd49a98882317a35dc0210d75212e358884a86eb0e2c1ba462f8e0e18ba41cc543107112ee38284ba934f110c55d41e38c6e078a0ecc68d03b126963438b708063141c01849a382364b32323c6830c8d159e3818566835f045c0d7429d82360a7215dc00d057525ce2218c0292d70b4c6a74963803231124a4c0131ba524fe1d68c8a927b005c567425b8026096a18fc687063d24e63418b6691a71c0446940b187c202c2329c60d0ca515a608e8568808f045c02346cd8d621b320d5c5f5035524c63ae86f50d061cc41f38b669113020c0c6826b03151aee0b486ba86fb004c421410d97fe110c007805500c6043219cc2a110ae21ac114822d050209fc1be82f706720fbc44446418ea61d344e787df0c82) (ReplayFast.packedGroup 6 0xd7c0d1804f8e0e242a019c33906be068c03a828d120a0994130806705c20d841b3808302862d7c1d6867b05220ae41f1804f006629e419841c78006071a1dac35f03461ad465841a392be22d43cc8721076a0ce454583690cca373c56c83690f42068c2e3850321a519961b486649517257c3cc83b506721e0c575496b849a25d24afc7a106720ed445a8721206242d41b48783215e15dc6e78a8b1b651e6639083b506721e843cc902c916b0d7c4d483b48f330da490490990f06424c2bb8db31b9e13947af4721876a07cc19c45238f3226da1dac72106721e841da88b5212e435c86a85c70a462b2481e452386ce09241268522916b1c841da835f08820ce43d086890df61a0451990d7207a1ed60148adc876b1c841af8339212e433440288b50f6a40f429d90d51fba0cec51083b48f6b157c45a472186be0ce43828735234a425c85990d1207a435401482a115c62e445fe43b580ea39fa1afc3390f421ed4390895f15c20d7c8608b07206615dc2fa827d1ec90d7e570895f0e421ed419c87a10d6a2a3c7b284e5160e40cc2bb8d590b7a1ee417180e70aca25ac26383b50a1e13dc1af863d0b2d2b864af90ab211e1c8419c836915c12bb615d89b695c3140c85d4adb804e270a544c8b718b5257e3da81c30e4226dc19c47218f6a425c85f87a112be0ce486b85c70e42434456d85f521651c863d08f6915121c824afc3390f42434425a8adb21660e047b4802712bd2b6e25a89611cfe099c5698bbb15ca3da216cc2d91b711ed619c87b515b642e484987a115da432425a82e30bea362c7b38ae11cf52bb68578aeb86d207cc4a290371cf600841b487010492092c12682cb236e31f48fc4ae9896a4de2573c4b726f52b866e091c102e12b6e3da878306712b6601480271e912b3e37784f6954b02549454735822e1c141b38735166922d64028ace8a5b0184296486981720a4a3dad0cd217e425c19c87a121a212d44d590b30bea3da40b888af237e370444f8e7e8ccb2b645cd448b916a126a19cc7a1214e0ce43da866509151df6140886912d9199685485c70efa2b24817448b8f6a0ce484690a721421bfc24590a51fa2428c332890b2135199615092af10ae1e9433247b58f420ce455287b521392a9684e90a721422a94851484da5d2213438b4aa58f421e948178029023e292e37f89f093c71bfc422c44515b51996396902e83cb079475a4339a14e0ce44d4909c8673429c84687a10cca0ce442290a50a7e09dc0e186fd0ece3ad455290a303ca12d40338a4b24b50ce628f87671b0a36043d0909b13c6429429f83392145199633290a093c74284422c1c30f421a0c4f1909b1082428a332d0a7211a1e8422287a5205e199462f909c8ccb428c4d58665213621145254665a14611144d5909b13e619924e4c6ff0cc219642f989c8938f33f44e382ae95bb171c0d14059891e0162245c6ff0d0a157c04e893111ae122c24480f901e2480430784948efb1c040f3804706d60f6c3be49d580c21b344ea885b01052b6e341922892730e6c49c4ad9854240e219cd2e925aa0ce2420c2a110811e962c287a492730cd493b4841896a24e429d884125be1e3c19a816e93c7278c75a4a81804e2a02291c5231fb90c8625982ae813b157c04e832108c218d466946518f2219423dad0a921461ed42a08fd095af1dcc568c92b121d2b3e68988cf08292b3625a8170958f0a6c14949e393c62b060068b3a93570a8425a89aa93c71c140f2800b167507961e181e5066126ae4708a2b09321f9629d85bd1a2505860ae8e1902c11e863f287a10db2427a3d0d0c72122431484f8369158107ce3d081f303ce011c13089ec91b31d7437a8369085e236462489e313551f9685b87e5218d22a692c88a88fcb427c3f28ac5838626de3808369136d2b0684f8c590a0642b255fc8c91b0d2af610180d680b3005402c817b14312aee22086f50eba1fb418c8e5b071626aa3becc990efa1d743b1834e8c1309741a58671199e0fb400b85a125ed03c653183210c122d3c31c80f08f4b187c20a836b198a165c3d247e5a18e427c1b487e4955f1bfc48547e5a186047c3f2909e955711141fd8648908b019c422477d8e9a1df43588e688fcb1c1c3f24aa992524d42063c895018e0fb2553c5590b9d1cd639a832e954b2a9482d90a9224e0f040234aa5954a40bc84d83c3008d2a961e284fd008e41320f7c70309c213742af85570d6607bc53a4a9fa4f2020a493c635124d2a5e31c8752892b18d424a41ff83fe036254ac29f266d281e50391289527143c36f4a8b9ec613948564a899ed2139486341f18dfe14dc0f888969503139451749c7896614ec24c92332559060672381808f4b0aac9a8449f8f4a1a4424f45cf8dfe173c2ed853689d30474545938a89531abc25484e9138d0e861f083a08153006405449d189121182275c4eb13a1081608c8583040a00ba2d7c5af0b52105253dc5d3093d29e6002809508c912b635784ad095e13a44dd4a71823200ba478c0ab0b5616c44784a6f862e145c048804302250fde383811f0b850f9e1fb87ab07ce315a536c3e30589299e0e0837e94c7157c37c853094c3005491d4a5b85c609123a8c5a70ea12966072896282831c1c2e189e7075a0edc09f814094af02ac3428a54893b156c24e8a558ab62a0a521c0611485)))) (q (q (ReplayFast.packedGroup 6 0x35c20d80ff17b92ede1ae8065176e171c7e6846b0046228c73242219b9e0d741104b3186ba373c1a882ef1776019410a8221178200a42bb8b8b03be2cc44f54bc186ba2eec12682ef00ca2edc2e3846b004639ba235d1eb257a138c23580db1cde03845e04bb786ba422a110d0790aee0d445a7414f829e2edc1104bdd86ae061404181d3037606cc2de81df0be12f6607e801100a52f4e1778dcf17a6362c5ebcfe706a23a141b3904518de26dc93448b18aee22c25e9cdcf06ce26dc1b082ef23ee0b645898fed2096184488b4247848e2ffa533c29f14cd2f3e1508f32978b172c1bf46cf8d9e4aba0a7cc3f029e2ede1b083571627061455f4a6f96261a922b0c6890ac1091e03484f305de091c11845618ac211822f8c0290aee32a2123c0db14de091a278c5f100d2196c27893449767066c46246c982321b221b9c11906e51da63b486b30952039241ac5cd18b620d48ee4a838d122a0c46b89310f552ec67f0854121b52d9e5b3883e84c7108c1314aef80d60f042b68a7f15dd2ebe2e68724975b111408c8cba975304742228a1d0b0a2f340fc8a708ea31bfc00c811d043e155c09488970bbe295c147c4d3051d04a62c0875102512e864ef8abb091212525cec11d0bce07c240ac01924b908d6344823484c710cc1ac86528133110c03791b90d6e0f0454881f90366098c04c93848def1bec29042e7902a1bdc1734b8f89be26842f187a8971b1f9c299c8a7116e2284299486f8ab221ba5c4cd131bba187a45cc3a50fce22e25c3c44507be14da329c8c91741130e28b865309851d4624487508d93161444b43738dfe0dcc2c286c886bb0d9c0fc886d06ba4cf25c1d1f50bb12e0650e8e8a96ff04742f38778960f2c1c1994b7da3ea1eca5bdc7e3054e21ac1444b798aae23922ddc57b0b752dd67f69119212e3bfc5b885cb13952dc688c83a5212d2d0e1ad8b42954f1abc031888103e22a9c4dd4b67a686130a3e9c0190cdd028e07080a289ab006402f84d50fa52d8600f89dc951f138c07084c282d705ac5474b5b853e0a02501c02524a648bc00088b710d61fec5014b53a6362f625a8cc9f23012d3e759907918de405a5a5c1c101752d262e683a516792d162e683a523b92d0e1a2832e96770a841444a29896e14ec5148d13066a16f41f6839b179d2ce615382a921b12cde50e8e98966b005c5a84b318836035a50ac29b0bf109a61348a1490470b2c4114b2b896e471c62d4209a51a082420487529653047c3838180964f004c3384b2581ca36aa591c5e700da1532367c6cf0cb92c869be80d2963f327c8c84b17993e44da58ac6ff0d012c4e2da86a296230e948fc4b07865e28f41a7842307912aa630f8aa908292c0611f8dc7048128c63c88a3095f3445c3c8911295eb3afc637902285b70f0403580cd127e4e0a12fc08305b6097a56ec35706c2311c0c28083068e0cc2563c68d24512a7e08f870714e9280e48684b90f6602dc97e49d98d1a486227cc01700590ff62ab83fc86f313e41bc49d58cae2b1a170c55705c10276344809c8f170e2c54f44bb89761e2a3d3c52b0f4d271618589c4861b10b418649af8e0226ba35dc65715b9186604a89d4893f1aec24f43e78c320f9a0a3c01f028d1e9692c89d88c5f047c31741af835e1e92274c5e709d1050608f81408c93111432449ed8d6e280a4d8c50d1361275e34389d690b7025442d4927861627b240ac6b51029064634281908733249c1cc4af38b9a47aa578c54f109b1e44426479380d615b43c9829c95df0d3c1f18d988a430a7429084070aa92bae08f870713e12b86383811f193d2b1e08f85d7158e344a56ec60f03ee344a560c11d15812b1e30b844a9583175c6dd42a3874a0a8a555c05f023a195c0ea85d708952a3e0338b4895170f1c0194a8980ca29824a3c095158110f600691d287bf10f430b83de85931bc4164433f81fa251c19f4a798b7a151253ac7e7116e12dc9398c5a946b1bc426349bd8aee41ba4b1c2dd0105257e14d8ae2908728d426c477f88821dfa1f5c6ad0dfa1ee41f58842917b4bac24b40498bd222f41e286bb0091241604a9218805f00bc29a48bf8b621d2a45ac6ad0f7222fc2634891873630b22b1c7b90ac60fb2425c3710b2d17de15785f719f9210e3dc86fd0d5a039c3d6c7870c1e1eb211cc35104711f0e2598d308f331724392478194a614ec23484b31041079638281e48bef14ec4de453186a23ad2258c7e7151107be1e18bf081cb1c0c2f286b30012001404a85f7096207bc266853101ca49fa0aac10f012a0552062c019018a258a3bfc11523d11d863598cb08e4313cc42582308e2312cc07546659eb21fb47ad459b8e060aec2cd41ef8e06132430985e50cca00240f746658bca1de46d587510c7f18fc53a45478a76344a281d25f032d12a626787111121123600a8842876b12cc118435f8032133c2e080eb0d0a0314232432b8d66110c1954339967e0254303432b8efe1e0434042e188b6156c25442df80ce0ba470042d3958e08a215cc29f096e28aa146c0151555068e14f8bfc80670ce401989f5034505863b08369136e0924002869f1431050e6d187c2806700cc1af8339076a068c3d0814302c2435c81e87b52199058603a91cb06ce045c125824905be0b4c0b0854706563224001848d030d09861b38c588287) (q (ReplayFast.packedGroup 6 0x9c3828b5122b1069e0b081a6836b0cd41cd87b0834f069c7d781a7036a07748b291991b2242020dac027034e077465c8131070606d4019811b066e1bec8b28c9f23310cde0ee8027066d0e0e01381a703ba149c19bd16503d746648ce82a115c6407a0eec9f505c61ac436b855500663ebc130881b13ea06d68409253116e462c2f8919e834f01d40b081eb034e06d47ca84411f4e3ed4342921f1f72171c5648d911eb506d60f581b5004e069c22081dd0df64694344868114660e0c3448336870746448ca9079054228fc5b18bfc83bb32e40ee87990066046c1c18367153a2e6c14f8bce87071a1419bc3370e3e422a19bd25326f6232c25984fa83bb46448c981dd1b2241e20eec611202d06d60d38cb922c21c7c8b641a78446149c35781a70bc232c44528f951f6a3ee47db8e4b1a463b3c3c880230fce0e0c54a8ab711f60fbc1e583370d8e1b0c25e845c834f1abc2f08cb1034e06d40138ae510ae07744ee8f3283bb0a84114824d1aa639bc5b08ee8836b1abc0988ac90b7a22ec51f88d9023601b42578a23099a13bc22581dd036923667788b611cfd22ee7618b611e69069e3578cb1034e419445d8f18834f3a8c8b4916d1e32069c564806d0b9642ca45dc367049209345728857126a45a2293c6fb0a4d0b4e013896a83d727d417186b104c21b5c2aa803303d63e9c55a8f5a83d71ac41718ae510ae242c62c81eb064a0934169422386d2088c4b946d780de22ea0b0c701193223643808c990d0a0da412586d702c21d324b5d1f9236e0b2c4b548bb85c61ac4485852f05320edc19282371175292608d8a9c90d3046c4db481b96ae496435682e3078607ac434881a940b138c52449f9804e44144f891128c2b1ee438186150a6d10de25c843693b7139443c41dd842210840ee49d1a232106c82545a38b7a12cc2d149c18aee4e224dec29f1d49264623c847b1b6516d62da86a4931f1394237c0270fce11bc9bd493189ca243231fc2a109ca2c3a1fec55b0bca2c9431f83fc8eff01ac3bf471f89ca2b6a0d3c71f034d22ee45d80828fab09343ea49198eba1be439889311c9d22c62b48c1c89f715dc97384fb15011856305861513b51d4634287509157263c46e48a98fc247642e3936108ea47aa453c4e51385222e2e68873874a1df239ec5c50e7a18a2416c683134d207e23a92bc902b13942428c828f8b31fc3e247eb80de1adc52f8b648f9f110c3e1c68310e51e2e37c85268e3f1c7c56447358dfe32622f8c4e51115166e35a859a8bc31abc1af44e988822052255c6890abe479a24ec4cf0bce15a408e84e9093a296425545c18232139a294c01905090b8690c85e505c2159a23bc4b7096a3bea062c0950012170426780c5095d0e065b489ee86bb17345334323938226b215fc4450df21faa123c60514ad05660ac82468337128c4e889ba81ff03fc1c082bf01fe48248b282bf01fe4824191835d23320bbc5dd80ff16ae091c12692090d5a462c0cd917a86bb32e407f4323a412443215fc0ff16ae0afc07f87051776093439a86ad1b9e26dc92c82d924961e2c3d283b1066a12ec2de822b10ae476c2948577137a28947e642bf81fe1cd4904904b0aee00a47f6920906460afc88b43238e0a1ab415d82d91151077e04a80050da617243e1419b85422ccc25a8991104d052e23a91ec81ff17d40a58dcf01fe0da48b240ff81fe05645dd824d1b9e0da407f811b029600cc0cd83a5221a28148cc419b8296443c8cd82a113f2467a0a5c5f501fe070c3e7811b0296354412a81171b9e00cc19183690b1e26f461d8477074a45620a5c5f502960d742e38ac901fe052c1ae81df0f9e046c01981171b9e0da412a8075033641920efc5c701fe045c6e7835106d2077c825435d82961f3c07f811b022e1e842e58dcf06d22b2483c414b81fe1f3c0a5811b022e373c019836906b9052e08b907b00521f9c45380290fc2476440f814a88772e7c24c41df8aee36cc2f085f08297373c1a885770052052c97381df0a76246445584e3087517860ef85e08dd7001400483a505121bac0cb47cf82b203fa0d4d367256e0a220acc2ef1b9e00d427986af105a06a467c815888ef45d455a907088d700a43ee441b8aee36ca19ec5c725790bae17582d90f9e24c404140ff8bea03fa156c33b148903fe4db80fe8443470c8ed87e308ee222a07fc22122ca088407f8dcf06ce106a07fc24701fe424c6a28fe7221e0bbc6e783a5067a0d9c1b09045107600a4156433d97ae373a156c9cb1df10886156824701fe088401991610b92373c1a88ea3200e22c41b390648443091c07f825504420bbc6e78bbb00660d9c1b0824d033620ec19e835d08d62ad47e6446b8b92299c55a8ee886bb2ad4845433d867a172c80b8a671e4d0cf683d8f290e5a215c656419b9b9e0d9c5dd835105de0d742e4858f049a0d44569819b0aee3f347378a67004611ac02e8ee883370e942e48c01123e23dc5fd8a4d16ee231419e819b15e92b4e761902b1162422a1aecb4f0aee41e2110c0ff048e35146e783671592412a07fc2ad136e088412391651b9e0d841a882ef177601941ae916122da171c07f85f086bb0d74832422185de362c4db8bd306ba088420dd0810e5a2b4c8cc42219b9e0d840328bbb049a0d441778247166208845db80290aee2e2c07fc1df13d6) (ReplayFast.packedGroup 6 0x3e9c4d58fb4864b1c1c45841dd83ba02fc06a88051eb5077606a80bf064a00a40ee432581aa0c9405f839e864b00a419280bf01aa0776383811f03b90c9605f832501aa050c7ca4325821e03520d3c0bf01aa20147ad80d5100a1c1c0d380bf00520c9445883a308b90c96225802901aa20140d380bf023e0c94169845d9f6a3edc3a08f468897490c06a41a7817e069c20f8f94834f069c24980bf01aa0e7e0a28f94834f02fc06a8707034e22c420f8f8c834f035405f83251f1a051640d839e817f03543c181a701aa02fc0a287071162009c08f8b1f15c213948c0813f0fce3ccc29980e91d7d069e06a80bf028a069c38388051162047c83c908711c224c454e8ee8834f035405f8145100a1c1c45883a3004e047c03a8b1f09ca112c8d090231d7e0cec0d38a208897047c01383f38e0e327a1d1c11f158214a43bc89df0bbe164415cc6690b5e13742b040bf828a035405f8805004e1c1c08f8c9f210d02fe06a8145057200cc05f80270e0e047c1d185710c3e16f41f943a397720d443c240bfa432009c383811f193e02fc8c842b9804e043c15c85710c3e16f4383811f07460fce4248c9f074a468a15cc10f004e0ae4383811f0747327c86842b984ee009c15c4325855a03520a2c0d50f0603544028145083e41940a2841f01aa1c1c4588049023e0c942b884150c3e45848b6853b0b7a139424d88af237e23a41d1915925d245a21d1c53b13be45a48b58651200d0c960a2841f01aa1c1c4588027023e45842729169064a27c48ac432580ea3a8c8038d79034f1f948f5414581aa20141928145034e41941cfc8050e0e047c17186b10706233c20a828b26a218e42b243838c3e0f545c441a7828a0c9406a8805028641920a2c32501aa1c1c08f81450066069c2b884150c3e0a2c2de93510c72159419ec72522c1069e01381a722c21394579916c834f0b8c0d38707023e2ee41a883f1147a08dc5094145864a009c06a8707183a050c19e8571082a187c859916d0a7616f40f0925310921e2448a839b073e0e8c40e83f107da0d4419a872f028a46dc8d9916b05fa297219ec0d5064a050c01382b921650c9606a881b2432009c3838325249645644f99168864b043c40d916085a71de446789de85731c1c08f8bb906a222541f88a3d066a0f248db84010e8d0ab638382798d0a3072132c36907e248243498707116230741e488db05da1d3434a8974848b22540da83f083d714ec15641a793ce26120a1c1410286296a05fc0250e0e047c64f87e303462ff443589ff017e0d4444a83f1066a0e6c8db87d5050502fe14d80250fba489c92988b703c22ee41e8857104f2187c05f85bd01c2202c24c81bf0ae5043e3568805023e17942b3810f1b560b845c48e550b4e195c32d8a38827f0ae414f8a2881ab04fc06a81a71eaa07cc7d741a7827e03540d38fb100523ebc4fa8f8f04ca2a144db41a7827e03549048fae81ab04fc06a81a705a609140f581f320e6420c5d7852283d7462c840826103d50b4e09f80d5048a0b4c192836908960cde5d18b96864b035409f8245034e0b4c2728027233e2bcc019841f03d707ac8b242d3804e46348c589f522b6099453289b684cb0da45d18b10848b04fc06a81a724120c948c581eb8c7e46620d5c8fb0c5104fe0d381c3136e04fc0d388a31e8d04fe0d3898f034e04fc0d581c30e020da4199839b1cd60cd416941ab81aa069c4519016827f069c56280d522c2206c09f826120f104fe8ca81310aee163c0d5841f0066095445640d581aa1abc09f83831f5d04fe06a813f004e1abc2218383187e07aa09fc0d5027e0254491897322c904fe06a8325066e01bc69682e313ea1c2c0a183f3048a099409f4325a412206c8b2414385c60fcc037852f1a5a0d5c19280830286307219bc9b722c9035622181a703861abc06a8337067a11741b381f3049209344a28e4b10663d1a22ec9b71eb50cf60e1866506ce07cc1b682370ca63eda19bc0290ba20cf435781c308860cdc1b48e6b12e60cd405382a1045a216458287a2867b0cf422e81f304c23e5222ecf4f13ea3d6a19ec1c3067a2a1c4db8f95113e392a19ec6af08860cdc4fa87ed1f250cde61f8fb681ab069c19b857501aa070c451833d06ce07cc1b682370ca6409a19ec6af088630fc7e540d58aee494c4658b0901aa1c0437d8c250a49035606a8c1c866f069c0e18337067a1fac22e836703e6092412689451d4620cc803445d936e419219ec6af08860cf461f906303e645aa19ec6af088609844fa8c3f21110cde01381a70ba2069c35781c30886089c4db8c3f22d5077664f8fb481ab009c0e19253193e232c58480a6819b1adc2aa80cd01aa26820d3c1a7066e07747cd916f22f61c040f9836913ea4824834915522fa0a8c019811b11a60ccc19a839b05a5077619b81a703ba3e647cf81f31ea200a42bb9209067a3e820eec337034e077422e8799089511764fa920903e645d48339153147e112e434803283bb009c19b81a703ba45cc453918483bb2d5c40d81dc866f069c19b917b0e020da435789f5057645547358333066a0e6c3d89176866f069c19b82231f3d0cde111833687071c045764337834e0cdc1c186af004e110c61f900d22b2460c19d91b3054246021c1c6af05c609841f985550736461485f8c4320dd0cde5ab860703bb))) (q (ReplayFast.packedGroup 6 0x14bc4678aa88a5f344c4948b888a5714ac45f856e8a4f238c30f45258dde35a2134c083031a09a2291c3b9066513ee2a7871689df004c13886b90081135613880411836123c1578cfd0fb221fa268c599099b019406b81f913c1130e00982710082123c6e1859900ad12f6009827100821d746e189b505890ff63c584bc81cb039414283fc897b157c142925124fe047408c8513050e13744d9866114c620342c843fd8e0603941fe8566895b1bfc2c2802e859f13cc1188035059e2d9a254c1150dd1127e178896288df000c3d984b9121a0b2c66f92fc88bb006c142445b800600140c944578bca1b22225c6af077d107e357841a813712dc04d441b888a2c521f5c6b1077f111437f922285331bfc53a421380d6084c14c4291856208f4185829087671a1c59a433780d60ad41d98d9885330a6419b829481370e942e6809a87471eec1d143bd831a08f20b5c3bf02d50e8e3d6878c873f0bc455e43838f721bf435692bf07d60902099c0630d6604ca02cc059067d0b5616a829486db0cbc7068330867f09c424785be80b31a341388058866f0ac41de8082848f006412342db822a2e1a169c44716a50b3e33484c28133045404c42cd8cc61352152c11b05b50a0e04285e0818b12a4062427d8dea2d0a132c06d1739098633186ba84bf437c07fc0ff017d092e08c8a4e8413004419f41f393da0fdc2de8eac81ab02fc06a8f6a83db1ac409e4143874a050a0d3c6ef09b904962e389c681d3314410440d581aa02fc86f80bf01d204940f691a5034d07b60748125017e30a486e412581d202fc873812509ca171c24d88b323b207b486d8a251fc107b687390e509ca009c8708e251c263bcc29d8a82824b02fc07490e5105a4372074c0d5017e437c05f80e90249069e272846f21b505262de85c91516039a074c0bf21ca26a40744125a1b615d487140eb8cb213bc5c740e981aa02fc07481a703e6437c12586af004e1c0415d90d921b6439c87190e10a7e1e44075903f0aee4b9c46188c5118220748d588e9263a1c4c19a8331065e0e6c1a882830502052416782cd054a0492075c7910e020dac0f38047066a0e6c38b8913121e476c8d5892b26ce17644b687731de630dc2de87af01d61d4c26881ec8497436c87190e721ba14fc111c4e51c2507ce07480bf03e6088c11bc6af0279088e87190e721ba43842e384e50f22126c45988cd0eea0e6c023841b207d07ce06a80bf21bd069e07480d5017e1ac40d390df03e6436c87390e321c2070c29f870103ba1e442e1908d07361b420f9d0df0d62436c87190dd21c20774496908c83bb1c0429041a78d6204f40744161888a1abc37f868102c2173c33484c9095905862ab845b0959051622286f908ad03560a286af01aa02fc39a90e4828b02fc06a90e50dfe009c86e90e109ca047c3428e251de6006410f81290682187a06ac0d5017e05840a2859b21b1051605f814521b5058605f90db01d21bfc0a286af05761114340816100de07c42de80bf0ad2439c55890e1211a1e442a583f7207e0e6c0a14161817e035486c414581d2035405f90d921ba1bfc35882bb004e27c487040e9817e439206ac0bf21ca1bfc222802701d21ab494582bb01de436c87090dd156212d406a40ef888a4a2c35685e50ace185438e860a81d302fc87380e921ba111487286ff0d5e1a042b4908d074a438455887910576436c013854b207e03bc0a185bd1a2614ec273873f1de5050e0f0923081df436c74088490e7a25842de87111de503a605f90e121b6009c56688af237e23d405f90db21c212d487289b921c603565288fe0817f03a406a8783017e3de407480ef01ab058406a410f8b8e21d2077c805017e1e0c825878301d202fc077870704f24412077c10f01d202fc65c8493100a047c16980ee821f201408f80bf021e26dc825410f817e03a43c18707009222c440283a3220a03be24f8025100a139488c8af900ea3a245948fed02d22a8c8f585bd1ca903a605f80ef1ef203bc05f90fd017e03bc0d380e9221a201482540e9817e03bc0ee80e9044607cc0a2810f028643c20a2c14521d5088e20f90f081d303a40f9811f0e0e088c08789f8844704c401391050d5e425c88c8b711622212416585bd070507ce074811f092600cc27292530fe21bb411140e9804e1c1c0f9823701d21e141b0835704be10b469a88c9222e3fb47438efe846f1c1c08f81f309ca494c111c5331d1107ce458910483bb02fc07781a7221903be0d380bf01de1e0c7b940ef834e02fc0ee80ef136d07760d380bf03ba21a4249803306d20cda0eec9f50e0221a40ee86af04ca0aec0f941dd8f0644020d3c0bf034e07745628f6e83bb48240ee8577158a43fc111827d21e907ce1b48701147a0ccc4fa920903e639a41e4874d19860bb42d589750b1618f44f241dd83e62b1482041a7817e3de405f90fd034e441422186af187e15d488b41a7931e43f206ac0bf1ef202fc88680bf034e046c06a910509ca32e488c85c70836412c1b3836d046e194c88b88531fd9035605f841f21e2009c3578527222e444c0ee904b06ce0d7c12580d51dfd07763088fec834f02fc84b81a7220a139465c911913a20d9c130824b104643c20d3c0bf004e1abc3b086d721e20d7c5ba40d585962df205fc0d50f06035405f81a703ba107c7ca83251f3e) (q (ReplayFast.packedGroup 6 0x213c4098f7d0dfe116c7c583eb01aa1a140f5800300323b1c54a8b45060a0e6c7b08f870a7227545d041eb850a087c0f58f8687d7008c00088130d1a006c2b2821f073614ec6b983ec838b1bfc22281c51efe3cec1f58ac701a90fae1f58f87064239140e28f7f09d23b1c011833b16ba3e121f5c1c51efe1bfc2228689245107164f183211c8a1bfc22d8f8b088a3e1c7c292290f221a1c06a81c51d8e171426082a916390c861908f7f1f0a1bfc26e8ec70a963d3401483eb13e23e021f5cf8507d63df4153845b1f1600a4523847d1ec11376190845b09ba3d342f280d5077e17043578f808b83116c19084dd1e9a00a47c28a4b1efd13762e084dc8bcb3e141f58f7d05420c847bf86ff08b63e2c22280291e761b3c4f88f870f863e0226ec445179a1b243ed87a726a10fae26e83eb01a9137626e80290a963d3226ec3211efe3e1411286ff08b63e2c2228a4b1f021adc1e987ed1f0e1e4433484dd1d8d0c86557832101aa152c26a43219efa116c7c58015050a3e1c7c28f3b06761e44150832112d1116e22d87b7017e1794561863193523e22170c11905c117963db80bf08b600a47a686310bca3e02318c7b7017e116c0148f4d0c62092c25a8f848c631edc05f8f888bcb115c7c4445b88b602fc38186ad0c6104ce359813288b73e242228aa50e063e2422d92431efe17943008f808bcb179434a860a8c2b1ab430a841a88b7116c3848f89088a2e64945445b88b63e04381860193e23e1222dcf89088a1acc3f643e982b202fa02fc05f0c010d6640280fe862701941ac831318cd0e5e1c98397047d045608a83e886b320fc91e8c6682671c0c5058631017d039622d813301c9050617692f680b71c1c0a0811f0b5e391c02d41638afa0d640b146bb80de0fdc448854c8c9b019c17484f30c9a036a35cc095001a154419486808d6b451c1548f0c8d2b1c0c34a89250a6d1a56381853723fe24a40fb4693928e07922fac5f5017d19ee4cd808f12a116ce3818b790a690d5603280da821b28642d9810c826f04ec09b829b09664cca195c2e90aa20cac279803514220d5233ac02700462cdc7c4466d8d661654342924f20b119a60e28f7e8cc310b418889cc841319845ed80fd002205ec25989cd0536082232ac0231ca5194625a85c9123e11c43a4464b8dfe4d1a258cb2b08e612c2315c7ed229d18965728f8289bb1f8c26082a911f21b1a164c6b105be0ba427982c8850f243c495877083231a1400a82af19fa123c14386130322195426e46218f221c5c2f7c7e712290b2616486e0814303f4008805d0b9a0e9405045eb9556149a2f1c86b10ae0a7c5fa8b5a8b6b09342d3c21b0daa24ca2cec0d517023c0221dc3a513822ecc9ac40a1814206fc0cb837f10620a6c459843a8b0728f4199816510da080c1e444138582104c1ee833089d7061c56a857f0e9d137e1cd8b8285b72b0403286f905b511be2228a1d00ba1be456081f9005e160c2be80ab0202188216dc2db03f2177c43781058156041431044598aae11621d4c4451819058620f809502c10e9e3f187e70fba21ac45b87fd08dd09de37f83f107da1d0c1a48e4f0e6108165e685850d92081453881f926a1087613b821d144d0d3626f83a90ba613aa16ac68b069a09bc11d42b1880e253a078c0f1048f160412341ff80be03f427a81fe84271ac434586f517aa0cdc109859d069a1d7c1d3416b80ce05ac158864b047905ae03386b505aa0ad40b542d585aa09021cec26d260d01661388c1b091e314c02c40eb82760ad409b86b7042603ac13787630c4a1ea2173c06f130e2bec2f583c7073a1b6c1734555891e09c402082af0fb2352a0c9c9050325039634680e4887b111408c9304877b017455c43a3888a220c02082af0232255a14ac6ad077d0a463828290819f005c1de40078d0e15cc21e8007052a033c1d144cb8d0e09ac11e831514dd10f63828573000e003431f8c6507060a4404143838d0e09ac4da86f10b69033e02086870ca21a1c1c183bb0b72063451a80ce87670eec1b2925687471a1c38285730d5a1ee40058007001a0a5495f863f18ca0eec18e80830b2e1d3413586f10b561a9495186dc85cb1a2c38286ad087a2f5401642a58d5a18ac1fc85ee85230eec1484295800e00344d742918d5a0e8a0d0c6b124522f54006802c819b01bc49f86b7054a2a442aa82b1081a020c33389a306b230d42f180cc8223005c15b8061127e044433a89f710b60a541d9830d0b4d0446030893f056e005c0d28b351bc64b1c33d8291139a0c5c04183b71bfa0b9420384cb02220ccc33181a0849f093c64980dc8cab19a42448a18858f0b1c27744f18d5e110c61c42cf8d5e0b3c01a82311422183432a84f0858f1bc413582c68ccb224c74f46518686379a31fc687068609bc11f4565a3921e2499b88170ff22852108c11b00361a3438089af0b9e0d0c2b288888377006c3468b0107ca181a0dbc70102360ccc0dd81b706ca019410846079be637dc23445e18466333a2e8d1d118de219c2b888248b9f0d1c69a4233846609ac69a80828b7f1a3426145a78686020a2cdc5cd25d916664f78801013d15ce343921e863706bc5d6854a853b0b7418d80dc8523017c00b89f7078224fc6f1829d1bfa0a44203808288031004134456586ca148a2b0c0170d0e031c1a1866c8a67) (ReplayFast.packedGroup 6 0x5462218057006604242228237021a1e64060c445046e1104221912b226a009c3f388b7159a44fa051c10d0736111400584432472165401381e102a644d4272845502a21e2445b81bf1006125c06084b30145054e2218441001a11141cd8595004e054c16581e102fa44a42ba8577188644e45dc896f227a0d442c783bb146a194a0a9c15302fa15dc62191f9177244f4298911c82fb17244244153972e44d2084c04500ae0424212817d02a603f400580110cc105f60be80450212015c006867f065e09cc19a8433085a109407e80ad088600cc2228237088219e4005802b03fe0a6c2dc8315056646f41e484e3069e131c4da87270cf62ec489d822d17c222120bec045021210b402b8445046e0034220867f0016110c895913504be09cc10d817d08fe0cbc19a81ff05364b6c104c4b5227d07fe07e8011139905f6212815397b20b7407e800b02a620ea084c00d0cfe0424197817d071a0e2c5ec417d87fe0044218808307ba0ef2084c0fd00160f6c08484350806020a084c39307222f62022c057088a08dc006867f00220ccc198838902fa097c084810d01fa0674022808307c6074e1f283bc808b111411b8109021a19fc006833301fa0674220912b06620e2400581d30b2a20ec4e28029008a169a0e9c42d01fa111411b8441225619fc0068333001600440e94109888a08dc221913509ca009c006867f06620cd42228237001619f4221801114be1c948d988b70b7a2f2c14d8497097612cc08480a4833b002c0ce417d888a08dc0ff85950886015c0198ab502f907fe2218057006605f42228237008e43940238445046e1104898867f001a0ccc1b180470662111411b800b002215d43cc914d021a0d2455f80fd03a70824330830d01ae17f45ec417d8886015c019800d0cfe0cc41998445046e43740be8047227505f6222823707120d4400585950aee2ee408680fd02fa0676203840901ad05f62218445046e1654014844122520cd441d80450b6a46da02bc443088a08dc02b8441225244d4082c8a31fe9015e22282370cfe19f42908057021a0354006844100160414895911b09ca44b4150913102fa126c45988b723b21fa4140839b008e15e4827417d8b7a171c89983c50ede2532082c057088a08dc086898f088a08dc33f867d0a42015c08680d5223e00340138c9f227d015e082843300ae03f400882730999041602b800b01fa035c0fe800d0cfe0044082833114fe020c0e983e30779041602b800b01fa035c33f867d0a4200441d7819d05820ef202bc67f0cfa148402b843308560b0433f8249088a08dc33e852108660bcc0ff80fd14fe002c00880a524ea186c0ce810502fa2f644938dae80af19fc124867d0a42111411b801100ae0bcc04183af03a613fc1de40578882002c2218011061604241848057014a49d4289861b09ad092620381ea846f19e412d80fe804b00940864131817e04c412482371f5d0926997870106d239ac124832d000a02542138240846f0b340988321017e043c05f827704ba349c7258a871f3d04c61668131017e4cbc1a58347046e0d841b4837501061a1c2658a6f061e482a166c23706d20d9c7ad4237a66a02fa087c34b04ba0c7c97b886509f216846c3410d859a043438482371f0218c40878f8a821b09dc11b810d0b8108de16682371f110b360e28f831efe228c79d410d8c62043415784b319fa14ec34281c51f063d3426a80d5059a3e044088f851d8e0aa47c48c2f1f164b9c462851911d61fd413b42cd838a3e0c31881251f1504367c581c51f0604340928f80821b045c24782af0d0a33f400a81c509921464086410f838a3e0c08781251c89043e2448277021e3dfc1668f88821f043c7c444899f0a07147c180231d8e122448b8f808913146413b42cd84ee006416685191f010b360118277005607147c184471732167c37a8f850236179419a834b01aa2aec5ae852309123b1c7a682cd06d61caa2f2c6f502de191c69a89370f55170672280231f0211040e28f830d0a3cec7c4854314a63d847c285c1066a0cec06a811b003626ba2e0c1c51f0622649458f8a8b3f1e047b045238052242c7c28c9f1ef9043e37d81c51f061d7428c8f810a46011c1b5839b0e9e1d342b887af021e1ee47c545238a4614647c081c51f061bec7a680290aee1f1c34e89fd1c8a11fc7b08bed04e203543c98f8510823df2291c1c51f06150479d45198d06269c7c444dd8dce275a1f5c3eb0f0607121f5c3eb064207121f5c3eb03891256383811f0abe277c3bc84890e62098424a43eb817e4cbc1f5825d0d0e29bc26e859f0b5e146436c849089bb332c500876487d707141d8c609017d0ea61b38e6084ef09dc7c386d900ed0dce00b81ca80ef3e7403b8fad1f6e3e1c05f83731b4e3d621b9c3211c9229047a24321885202fa03bc27700ee3d647ce8f8700521a1c2148e491f6e1bfc2428001237e30747d28c311f6501de13b8f871f6e01dc12d837284ef02fc7c3425787760ec412b41eb8236148a0e2cf89023e3cec0e28f7d0642152c7a68e4500461bfc22d81eb1f020ea422387d31d8e00041f5884f01aa0c1454a8f8717320e6c2af827713bd0ea61908e4500463dfc1d48f8708fb31fc46e43a983d60ea47c041eb8642391401186ff03d618047bf41eb864239142a58f4d038a472441880230002))))) (q (q (q (ReplayFast.packedGroup 6 0x23b4116829b226e0f6432e82a11e0e44f4521911c8213042489b4123835e44ea05ec54101a1015674884470179014686e805121ba44f402a913680a31a1c02840b5a27604f45658b73016a44da076c2a7111a114444d87fd23564bf4615827f0bb203b495083ef1239042689d8707054206bc3e69050809b014c7fa80fd0236013207ed13505421d9c3d08bcb074a06a41bf81270f610136026804b20a101362208701009a03f205ad13b22721e443b38053226a3fd42a180b50f422f2c50d40b580a644d489c81091fea02d4085c0e91e0d042602990dd054204243b387a1179621ca084c10921ba046c026ca890099042686e82a1009641440128ae31fe903f601282a1193e4cdc04a8b6b243e0e9489e40f3935244f2074c0f301d244e2079c51f0df644dc03888a3225232645658b732276064462e8b8316f60e6c5b59277193e0d2c86e40e9a27644dc038851f0aea44a409e819118ba1844828804709be2b2a073c34b1835033e391913a8183469489e40bd9a2e258205ac6870146046c00b89af0686063400b811b135e0d0c38085cf0cd6028e380836503d5025e34381a4810f021c19d90dd00ab1a1c02a408780a644a43c884fb122644ec0d780578e5a414202acff522761e4402991290a9e06bc82880290e7e3c1c00b80c7066a17bc27d405380a644f408f870700aa006c346802d018e087c7fa9139066a0d0c29d87910e2e244c89d8819035e414419f8a451d21015686e8053010e44e47fa833b00ae005402a405780ae1c1c08f8c5d012e3c1c3a8913a812f068c049c7932239021e08f86890abe246489d4057823e014c02b91390abe1de44ef86350be6098446b913a80af3fd4342833b0e0e1114340913b159606bc1c7802920a10156029913d22721e44383811f088a3fd4342821f0a761c5c48a868110b22b7c56540538d0a014689d844525150136380804b20a22c2c64f404b83ce06d4023404580162872008c2092269002e008802b088619f433c8441088a08dc0228225034a002c211837704da0e5c6f5839d1bce2f64029829b012615ac6518389072a0744086896512f626044ac8977133a085c1fa82f70f961694128885f10ba34843eb8177079a009499b80c0801719f422180550146015c0058453081a039c32280ce80170114222823700ae043402a805111ce163c05185b7001a110433c800b002225bc0f08087132602f405a897d12a605f42038983026a256c026804b131208fc11e879d0126025c4cb81b3131a112484e4087808a015c221801101d213dc941810b010d03a622180570cbe111402a80510b1e08dc02288e712de028c2db800d0cfe002c33e86370c86267c0a983ff130604d40c1895a80af028c17880fd014606740568055088a08dc02888e70b1e01c401580f312f9014605180550016014407e80e901ae07f402b40e980a20bc405140518146003433f805102fa4c62067ca9309ed0146222867d00aa028c33f805107fe10143a687530b560f542c54051808a111411b80550b6e028c210867f0212033c02886590f82060c091820101d1048e32b8443088a003433f800b0cfa054494e81230b7a054a091c10d088a110c091816704a9048e4b8896712ba07840918fd082a30034005867d07f206f2028c04500aa111411b8441014604240678ca300221d740a889cf00a209c40b64109888a11042b581090eba054633f82ff0e9d042622284411749033e2218441088a08dc02280550b6e009405180cf225644d498a913e819f111433e84430aee265c3ef87bf0dca0f5427b40c1a23e44744c7911a814719e4067804480ab19e402280cf018219f4051805503f6081c206841102121b9202ac0c1088a00340a8816500aa0304051867d02f606fc0be86e4837f003433f833282f7108433e82190dc9059606080a3001a4dc41b1816480ab111411b80c101460434006867f001619f4221805502ca101c20583ff01ce1b7c28784f70c6e054c4bf897101662552073c67d0dc90156060801101ce05ec2d4805481cf4dc42228237021a003433f800b0cfa110c3cf85890c6a039c0a9817d07a9054e3c681bd1795039e4ca8971016a2552051c00d01fa080c0ce8165014616b40ae40c18016030407e839f008a19e4008818d04d2074c12040c1808a19e406080e7019f09c406740e78cfe19f422183710f7e1d4c37286df07aa2b3a060c0e7008a111411b86790cfa0694006867f0016110c316817d04d2103c20682b106e21d4c2c38153037a2f2c3ae80c082a71114006800b088609542f681d50365039e33f867d0f72039c0be81530f19039e3dc80450cf219f42218167116a1b94073860b09ee0f841ea884b04d105f633c867d008a069422282370c5a10020a9c15302cf19f422187b9116a1b9431b84f682a7111411b86790cfa01140d2800d0cfe004431687b904d21e1c15883711222183c1cc810b045e021a0a8c40b02a205940bd879e82a31044205815c8213002c221801109ee198c288850b128103ce222858f11ce254c4c182f901e60fd45c98806818311142208ca30ad62662051c445001a002c06c81650c7a162202bc4450cfe002c07e883b01ae067421f8640808b110c02b8033088a08dc2208011008a042406a810d014603040a89129004e0004409913b03ce0cd47fa91b70a8204b4126816701a1) (q (ReplayFast.packedGroup 6 0xcec50f40e5855244fa067c90703cd03360f6914281871ab437040a9979a0c6c0d7845f12e5026e2ba80508127470c3ff84b925fa2a3c486405fa24e178c873405180a645040288093225d014e02c8053214a014489780a921c601548919219229e017c82b81190186009c011810d1d2e10f400980411e1a2ffc14d809b002d030e3f3914d00be415c08c805900a244bc37f841b228e27bc5da405f80b248648a78053214a014489780a921c6015489180290fce291c450829b00823a5c242914d0836451c6188bb480b302a434390e280a70164029905700520474028912f228e292c8a64053888a014489780a921c6014c74b801325661f6c254810d1e1a2b9c00b4053823a00ac029810d03f212b48a6405380a6016600b8569083e4532029c051225e20548a340518152438c02a91230882006c8a38053214a0164028801701863a5c02f8f0d019a06b44ed810c819b03340618e9700be3c3402c802300aa448c028801700a6429408e91470152438c82b8ffb03761594501839b26520432066c05500b2014400b914700be3c3425c80c31d2e008c40440c380b202a487183a300aa02a42df90e280b302a4871868d00b23a5c01180cd229e45048a380a921c61a34220805f1e1a245c5da92032299017e02990a5088202a4871811b00bd014e05490e30d1a110402a80cf002e10740288f0d00a6450407280c3229d039602a91230b960dfc0e08ffa819f015489191470152438c3468441019e45042e48c7310d624bc90f914f074a0a243bb877505361ebc35f818b0eb64d6429d857106f6453434f8466819f124c8a380a921c6006c34680552246033c8a783a50b9a2d247868ffb01ca22cc45b88310fd20a0414d8c57066a047c383821f0a76039c086819920ae06bc8a640e780aa448c05490e3087a028482b8a211d2d039605490e30d1a01548919147019e453c5a48f0d14aa3fec1d281890be22d1c08684b317b610f474b905716061592067c0a913b2438a066c0a921c61a3422080c3a5164532060c2f707de0f2c44340a9a29a03043578701057602a48a340c1a29a015489191470542005c06090a50e02030c8a086510d5644bc435924b0512453a061c70100aa448c150804b023e1f3482b40c180aa448c8a382a1229a0304140886b0e5a012c82b40a98e020154891804b0152415a060c05522460a841cd8701008e046c19883350d7a1cb482b40b5823a17a430a40a98052015464f91228133002c296409391463fea043c4730fcd015602a90a5229a01ee380879280ab015400b808720ae2ad48a0811f00f644bc02a8017010e415c55a91410e0e11544f79146810f01ec8978055002e021c786809322821724258409380f644bc02a8017010e3c3425b824b2299021e08b807b225e015400b806103ca453c2e68055002e1c9408680451d2e258425a914680f707b48a6405b804e043202ac4430d6e015487180992282024c82b80971e1a016c00d80291ff604dc8528ed90199016e35b805521c6025c78680992282021c8a7805b225e01ec85285cb0982328c550409980aa438c35b83bf2299021e221805521c637e48a6405580de1adc02a91410d260cac8a7810d004e45340ee90a50e5204f4651405580de1adc08f8b230a9a0fdc04390a50b7a0e6c82b884900aa043402287208127045c1be8e97141e453c7fd81111e1a024c85285cb0046147c09b8ca30d81024e04c80cc810f021c02ac6b71646429478686b500aa3fea043c3f7075a0edc35b806f0a9a2c8c3838117088614b444086cd0e4226ec041820f1c8e058a03dc6b703ba4532036cca30e7d016e05383272299015602a806f0d6e07042a685bd23ba272c415802700461fec0868e97235e01ec25980e100b60d3202ac39b07ed01467fd8a7b2246014435987030ed2039413d835f05c20434161821d214a075c7869057041607840e08ab280a3014453d914f228e01547868063099e127485283a5266e0a6c15080a921c64a741f28c5680ab451c8a7805100e20a9c02a90a500da179c99b839b0a7101560288a4680a73c348a3829b0d6a0a9c871813b2245014601380230052043474b9057002a2eb2026cb2f05420d4a00bc017009a44d408f805102124472028c051018644a2028c04d00a644d200bc01721b9013608291291fea0144026810a80a3041405a9128802f01547838017012644d200bc08700a2005c89c40558182015489440c1809a02d202ac0512272005c89a80512272070c27c401780aa005c3384051844a04140289134812703a47fa404da26e1bec04984f921ba242c88e913b009a03ca049c093170a2dac02991351d2215dc77193890181024e04980e721b9024e0298ff50d12110404980cf2239024e34486fb012611043408b7301fa44da049c11b151204340138b170125030e06181050df6211489a408780a644a202bc05521ba3c1c06186fb023e048c02b85e280ab014c043912922722c9c02a40879e0e3fd4029912900aa153c60d9137066a021c5b6913d00921e82029c053226d030e89c8ff50a9e049c22780c308e62b8a061d1391fea153c09384510676030c42a88ed09f61afc89b40c3a2723fd42a78127089e224c061833b045604d438a891308e2476c89d8d65226a06bc8288455122904d617e838504a621744908758824f0cec450889d10b2) (ReplayFast.packedGroup 6 0x44c2010c02102ba001402a861102ba001404a8ab5002e0c9c7fe40218042046c0508b9116823b8c73f8075172902860028095001a2d62010c005023602540068b5921a9001608f800502a2008408d909b022e413405d8095001a487c53e91268043046c04a8021214e054c08d80210176045c817857702462d5c854936126b23b8c25982af1ce5008604a800d01fa490407e81230176045c08d811f001200842de85cb179612bc82d8fff018a12cc014914b1e220a9c999402181fa048c0b18021018a02847ff81c11e21028605d83a501422e9c7fc8ed113824adc2ec40a18176045c0e08ac91dbd00860b181230176045c00b8135038200840b280a11dbd059605d801701fa15dc5028db28043045c82d80211e21058e09180bb022e059c00b813502ca416c8a5802102c605da0b2c3a502ca065a09ac135002d059e07e81230176045c062816702ef3b7c78883a50a0627020b3c0bb022e2b2482d9055054e0dfa07ec0fd026a1abc00b4135974e02ec2bb8095001a172490f8ff908763ffa07ec1230176045c04a800d026a03f476f86af002e059c050c17701421e647a64177812a0014058878081fb04d409180bb022e070407e80170cda415482d82a7178903f60b19054804302ec2bb8123002e008405d80170b92048c04a800d23ca23dc2fb84b3118a20bc8d580fc826b02ec3578ab5002d048e05d81c3022e046c84e904f0aee048c09a801682cf487c82d4165905e20c446288b303bd058e2e4809f0972223a0a9c973002d03f6375921f1d3500860108095000a00240b4878910421fe4259846508d211fc29d803d123603f205dc11f02ba045c8298029023e054c0ae8bbd02ca093489f87f304be045c8298095000a058c14d8241017609c47494163823e058c5de4165823e059412f816702db0a8489f4167823e045c8298bbd0052058e04a800d02c5059608f8bbd022e414c04a800d000a08f414d802902c7291c90f914482bb047c002815082a7047c002911f02a3072c07f414f87b628b20a4c7ed2261051637d8792827b436c27e851f0926281c3588cf30dee0a6c02888391fe504ee86d912d021a139456191310276446c15089c323d64cdc4df9132827704348988ac309ca124c4e191eb029244ca09ac5c9025f3004095c4792579048e89884f1019f436c067811d0245033e00b80cf0f320432067c01721b6033c091d11b024644b2067d0db0b9244c416f829b15921aac8278857019d04662e78118824f048c8958707023e2352091c12300a2147c0c482a122621a0c3ae89a7002e1aac435827f05022cec165839b2266131c02385ff0f72164c37889cf0549048e0978ff2807744c44b9868721b644b408e911b0542110c35787ed00a202b401a84f3046212cc30681231e0a0b0c27086ef0a261b8490a82cb22661a4451b884310e21e4412c803b1785048e89889730d0e436c896811d223602540228e8f00461c0464f411da26225cc34380950e02170c1d6811d0e420114164411da26244b422186af0fda014419c91330f2225cc04a87010b860e6c086811d0c320d6c3b1874d0f5e2b944978772823b44c40868ac312e61a1c86d912d1e0a0aa408e904f1756079a08ed13112e6025438085c307360ce48998861213a1abc62186bb22550466051856081e7020403e829b01c603ca088c8a31da1042e9bd810c82130b5437d83b90bc200b2082cffd015302a47df802900361a3437f811f043e341c07c83650766028c1f88fff1fa210141db87531fe204a47688b7b1ff103e600d86050dfe1a3408f8347043e020c2ad826b047a0c543338d69015610e431c85dd0bbe078c37140f181523ff2058c02919cd0276058855f06921be40788767013a16bc34484150b561cc407c8460813b044408480b1068a157c68984150c6a047c14680f10ece1be42c881870eae232404e83f10216057204ec0b10abe105408881091a2618d42c886f9068a0a340c387571192110431380f10ece041408f852906921c6c2de857108ba0fec344831d02b606cc04e803308fe125434c890b02320a742718a2f0046317471e8e9516923a3208cc3eb1362009c37187dd059646ac069833c8163157c68986f90d121ce405883ec8223047c22e855f1a2610540788767136e02fc16c842f029e1e2c467410b92162bda084c11f08ba0a343448abb0eba1252078c6f90abe469407881090216047c3bc85350a52117431a8111119e164456082b882230bac05f410b823e05145bf8a7b021203c41fd86f90d12157c3bc853508ba128c2ed84a5017e118431d84be821303c4519814481e346942af80f1179a4542082c6890abe066c0a240f1a34a3ffc82d8029051a3a6c078801716fe12ac11a914b21523c448938b4b02ea2e0a078d1a520b600a437c80f1000a00643bc8f110b7a47ac272890b021a449c1d3914a81e3124c8d286890abe0a14928927f023a144c8a883fd139203c2073cff7020a0e6c1e180cd228a1ac47fb912b106a005c221913f187e0aa407341058aa204349bd8027002e1e5499940fd82d204ac8e440bb866a3fdc51080bb0d161a3465140bb866a3fdc510853b01762d2c78480fd0696328a07ec0211fee1e243fc87e1102e1f7443385f913f6479c14d82b70966005c88f8499031e4cda079c0411d2503a608b826281cf01447fb8ca3255e))) (q (ReplayFast.packedGroup 6 0x24ac22884b3079d0426012822700da0254784406d804a089c0368ff6800b00140844207800a0db2100c005075107fe002846e83fb001427c41ef800a07ba0fdc005160d07e600285b283e300142c141ed800a178a0f5c00508250796002859c83c7001433a41e1800a0b6a0efc0050b3103be00280ee830300140c041dd800a0e020ebc005123100be002802e83ab001458941d3800a2afa0e8c00504f9072e0028aa68387001454441a3800a068a0dfc00515b906f60028a60836f001464f41b5800a27c20d9c005136d06a600281f0834b001451e419d800a23920cdc00511e1066600289ee832f00143374191800a1e920c7c005135d06360028438831300142b34187800a0a2a0bec0051cc105e6002817882d700146c3402d800a00b20a4c005043d04de0028e2a825b0014638410b800a4c1207ec00517fd03de0028a8c808b001402240f3800a2ff2007c005001d03ae002833280e70014198406d80da009403982270656043401380010ff6097c89f90a1038204dc89584c101e501b6012822700e60cac086802704be44fc03782e7228603ac109806d225501ce0128227227e1adc195810d00e64284430914280e7009c154933316ba130419d912b228601cc02840bb800a1be42ac87370b5614d2012c2270a3e0cac35b8443187e014408687eb023a02ec01280950a3e1adc221832b021a009c34283d324061bec7878ffd00a20cec5ae9148819f033c84e40bb8176047435b851f088630fc19580510fd60432062c7ed013502ee002806f0175009628f8024817b110c0a440a1800a29d202ac00500aa011400986fd0d0e306c35687b900f625242a8816b03b61e5a03dcc1b00820f8c0af92930ced015608584b7096a1a1c945800b1e15002600f91330012005c02a905b005201ec788817d021a1f744338acd229501ee002803d00aa416c014801f2266002400b829922a1015601e800900f5007e01e8009003e439c02a905b00f706bc8a8401f803e002400b868d01ed0156002803d003e00540048017018a043401480451e2211142509127053e1c1c5fe401f800a00f474d802300f6449c00f90e707e6452a00fd151000a00f400480171d36007c899868d003601ec893805520b6008c37f8fff043e05a48e4853b0aca205c47e812c80f7002400b8e9b003e01ec89940558012005c01e8e9b003e44cc062810d040a454201ec0bd21ce00f400480170d1a03dc74d91450036110402a80a10046043482d81ad0f0242a205ec005007a1104004801700aa043408d8f111ffe02f400a84a1224e0a7c07e40bd9ffe00f4004801700aa043408d8f111d3620a4011885700f602f4893403da28a3ffc4519132801300f400440bb888602ea004c0092265060e25988de82ff00143378063046200d427983250122176c25f405f800a139a004c00502fe002474d805f09ce3c42004c17f00123ffa0bfd0e70d5e110c8a88687083618ac2ba914480eb12dc96a91c30fc60eac713405f80ea014402f915082fb0014022801f1d3505ee416805082ef13ac0bf416b927a05aa0b3c26f0465059634584bc800f0b940034163808e06da0afc68709dd0576219838282a31084148413580320a3a098c3eb0261026600280988247001453b411f815a035207bc0050882004c02a810d008a128426140e384e21a1c35286f109dd02f614f8005266e0e6c8d98305066a361c02840218d0e306c16386808013002400f80168013002408683b512c1007e24280231902452a004c005003e002400b805509ca44cc0108b8d2289002600f8009228a0084899803d8d0a25cc8a84021890a02f2004c009015a152c8a84009800a0024788905b0fa644cc5209145088603dc01080508013416c0b4801f01c631ac00088570fee00f4242913300f602848939145060a002208dc0050429045e9a0849881fb00142498a89055e42a45e584b3111e46ba02ac07b224e4544062914509ca009c8f68c69215212cc1578e9b00aa439c8a5887904223c4202ac07b224e45440138054818b001427291510dfe452c386849b126216f47888897025214da050c0290142439c03d912722a201568a582a100a9028600280a11e22006401680510c223ffa050c0a11d3615dc0148d0319f9028600280a121ce00a48a5807b224e2e0c55b839b066a49dc8a840a19dc64b9c29d89fb07ce454446b805116823ffa03dd151018a3a6c011807b01fa02845e5914508821ac43158a6b1ffd03f6342832722a1031600280c5091a005a062c005002a1104250810d004e0abc259937880f701ec8a840bb8036003a050caaf22a1025600284e880bf1c24221805f0052416c31586b7224e012c8a5405f800a01d402886f5088608943f1862b0d6e017a03ad14b09820aa47528ffe80ab00148d98939266d014e1df912480431be43e1400d886610ac1628dee801302740294005804205740028117023e02540068009177e2f2402a869316b21ae482d88e71e9a009c46340558d620012012c32b01a900860ae8021023e00940028095064e450a012c15d023e00840128ff700ea001408d809500121a4c35886b903622f2c086815f1e110096010815d000a047c0048ff704be1ac402a86b90df60ca4012914112be0a5a03ac02102ba046c08f90a08043008437d8055800a02540069228804300840e1815d0142) (q (ReplayFast.packedGroup 6 0x199204cc44523a6018429d806b0066027404c802b002e027c06480cf00ce2baa067c0252241032609f89ab1e15027e012844508ee1144976889b0b9a1ff40f28fef21e6027c88a40618d061be40eb80608187233c72a409980d6111437c86830d02474c04e809907da048c06484ed0d96030c13a8425197e2724248831881931be404c812307e20fb4035844523a6032406182750486109418b80dd019b0aac10640c98692048c378841703ea093c464409980d6111437c86830d02474c012846301320f24211842507fe09d444a80c3082e1b2c09b80dc81871a0c37c86a303d21c9c030409988560f6c1f0816f040d01ae22291d30d061be404e8dcf0f062eec16c82ef06c2018413388c903a615741d084630e661a6c035801d0c92026406e8e5507ae061a04cc0c902261b8c32d8e2e80d701745af80df020213d40cd4067804a2bfc0588029008a4134827813f1dbd018696088cf0259009604c806b004a018431186b105c63164033824103b60a4a033c02505c647dc0308623056a019a04cc1c70049025e0c68581152d01ae343806080cf020c0308141004901862fa80248073049400b402580721bec012868b0341013e7478e3d1ce620d4729402580721bec3c9806700c2013c0128017019e00cc2e48799021a342c0048221125e1ac42a882e907361ddc3d786e509c6270c4f4865480cf00e437d879300c2013c0128017019e00cc2e48799021a0114258811080c300e437d890a809f013c066804f2256013c012801700ce3c24030869300d62f2c392810d008a3a4c04ac01112c101ae0a2803880cf013c033825f00721bec0128017096e039c3c990a080cf00e437d804f004a005c07b802d03fa0d2c850801b1e1207bc0b58ff7225600241cd8834807300e40278067019a44aa033c039009e019c12f8051004a005c7fb8c95067601ac78480610d260024426913e80d700e4027806704be01440128017096e039475240678072013c012806722560044035807d9136113403cc4730fb901ae0288039009e019c89580250022005c43388eb02e2043417482df05360adc89f8a310d8a3c2448680090dce138c0614067809e033401cc0390132014403586b101aa42342a882df073601e486d868501aa019c03c90db037a274c01280170b9201f40c98ef313963f8203ec4410b924394355924f125e25b40044079804a005c0ee8b6e80d700e4028806b0d0e01e42ba81b10d6244b47828025002e4c6c03e8ff280f315d484e406b8072009400b8441088e1a3400d809700d61e048518917027a429a035c68d0362111c22080970036009400b87811dd900e601c806b0882026403c801b129501e6012801700e203540e18a0905d20b7c00483130b8e2b2481f406b80d601442ba8ff280d700e4038809900a2013c2a1857500d615ac86d8025002e15d403884db225a4c6c898898b012e37e448b800880d715d42a1806b01aa0b7c0e182e90626184481f406b888201ac01280170d1a006c04b86c10b7a171c08b8008807302640288025002e01e401c8ef311463c14220868d00363c2c7878095027b4a2c00440958a86226419a818e8073014403c85430132009400b809500720adc180800905be088c0864039804a005c06a90db05be28240ee8039001101e602880791fe602547684079804a005c03c812b896a3fe203cc53f004a005c03c84510b8e226c004886702e204aa04cc225004a005c04c8033025f17240a5812e82572824086409989fa02640118025002e00242e3881f004a005c02880090132008c2e3822523da00cc38f810d05be0a6c41c82251ffa1c045774099829a009400b80090b8e0144095877b10f63a5404c8f0a8257009400b85c7044a04f4019814b025636ca0a5c47b029504f61128025002e0f044fb813d088206543bf80471d3106565ac9058829b009400b87b50011045e1e383370c0e0532057c01b005901f601280170b92070441086d3022e22bc459829b0ff620c403e91dd032a0e6c0578c170219078e154838683bb009400b84b505a6064e15b90e0823b12d41698109808a3a5207bc34b0ad9025e0138023021a019c07b800f00363a3a044c8f500820a6c518406d80520282027c025002e1c1c027806d1fe63ff47fc81af033211547df406d804a1c1c22292290d0e1ac415f8051009e005c03683350676225487090e521b60dac084406d804a1c1c3c9844524521a1c01980170d620afc028804f00da02240d7809721c2436c084caff15d5025e04b912d209e3c140148b5c812f0b4c5348a5100523b7a044d131229243940ee8f0e80db00943838793088a48a43438033009e005c030869300121734392810d008a0b7c14d806d03c606bc058406da366022463b90e0804b00940278227023a0094113870700da01be3e7805080db07cc01281090bce1c1c1e9868704160354113806f032600248518fd1012e01b20f9c227004a1c1c1e986870416043403781930012082457281f32291082e39080450c990826113802502120fdc1cd85bd00de064c004810d0a962124572905503e724bc0f9410993da009204bcad10cb901b6113806f004a064c00486b7164607cc85140379e0a272c7f940258d6e00dc0128227021244ac35b806d1e12025c12f8ff7227e01bc349800900a2328c367865d0f220a6c489890f25aa) (ReplayFast.packedGroup 6 0x1a0c46b86810d5e4582047c8f9238601f602b8025011d01e60368057004a01f48e18079011f42c46898087804a16f42f38c5b22bd01e623f84c1004a1be409685bd18b601e203ec857090a11fc03684c100e2009403e8ea101c643bc8b582a90452310437f86c5049a0cd496086e70d52106444a407d825a0094038805708fe121437c807d0bce001203ece7501c61f3c01940798d060c0c074406d89820a9c036890301021ff403c406d80b61304036862911f24b54262844c80db0a9c260806d027224ec4b087ef00fa113451d8b551136009c3fe82d725f901f609c893b184e1fbc2608961054e120401888f325fa1ffc47c81c90d8900c6153803110d6218c57288f505ae1b12018c2a70f6600c43f188f925421b12036c2a7098201f497e806d14761b1404388fa80fb1304037c7fd00f901b6260806d089a01bc04785d880df1304036844d00de023e262886a80df1dac3b684c100da113424187b3120214243e48603042e02dc05992a1121223bc52f84710c6501b6183889b114246ac3d985d907de4a8447f887714be0b4202dc2a709821144446889b11421ff497e80ed14be023a02bc057100a015c036806f00b61c1c3c191a321160a9c01487e301e623e405d911880b7015c3c1870300ae01b402d90870142009c1f58a0b20f2077c7e640a1a10e1c0c0da813320f1016e381805700da00a43f187e710d6228402d81330142464202dc7030e7e06d43d985c50a760b2c0c48d8b1d65015e036806f014e002402d9059229200a402b405b80de01b4004870301a60394014805b00c2077c7df40e581a601b4037800900af1c0c038873f036a14ec0c4805681a701bc03680090e06415401487e303da0a5487040a780da1c1c0538017035e45240ef8ffc814f01bc0368009004a282c0c4845708b614ec8a482a7098228ac003811e80db0094053870300da4494077807f01cd01b640280a702661e0c03680a70e06034a036c0a70e0600948ae806d20c1034e012916101ca4192053c06f004a00243c1916c80df01bc2e684b080ff00940d780a680df1d9c012806f019e01fc053c805224901fe3b3806f019e01fc05340cf8e0e00942a5836b0b0a07c2053c805229101fe1d2851f054e13042ec886b10c61ffc96a88f500fe02048d7844d08a218a436285070c06120c3c883070aa6318c468406f814e005c0538071004a01bc06784c101a64134014896123ae3a3423f80e281a7029c03780cf098200948268b3900524ccc7f8406f874a1c1c06985d910c623d4314879100dd034e1d2870720aa00a454a8c1f21c1029e3c1812b00521f8c4358137014e034c52382cb05360fa4343825d17a2482c11d40a7805200048df87dd0ffa0094053916921e22c640e09006826f1e0c012916100521f8c4358783074a17648c8412b8f0641e43838c1d0d0e0fa2093ca470065047608d805a822f0af40ba8b5a8187030c0c341138e5a40fa088c2ab17c62e22084c6f90f9e0012001c00301bd019e033805a806f072c01b40e9983a458205dc2a709822d54362847f09b9029e2148ea30b8a45a204cc5cd028501ae00b810d09ca009401491eb15e616f484d91250a0a2aac32580370af604a42b74061802e282c004404f890a04ac68e402d89ca009c8f581b50b9a428a002c6f9006e018459381af0402005c035834b07da0e6c34580bb013a00940fe817d06c603a422291d3001200141e4804f029e14ec1698ee110f9001601681fd02fa1a2c2e78167000a020c2d083150d4a1244286865b1c661b8a035c09d040244c2030c037035e02741ac913100c2009401b8359035e4492030c03706b206bc37c801700c200cc04c806b0046029c7f090e113a6077c0228ef2814f26ac08480c880d70d640358aeb21c101861ac806101330354035c9ab2291018604e8445035a07fc0f0801c806f027401b806101320444089806b014e03dc81f40a780521be438481b50e5a215c05390e12292028c2f2875d066a2324115824d1369044e0fe86f902fa0d443048b2701620b4c0da90551ff2174474a41118132027408881fd164e0d2c3048f051d1e0fb4414839b10d61764896411181321be404e806b21b6413c01481b72259026604c806b00c202740128609223641347f8817d03fa2c9c1a88f031d1a12dc2e84061802e0184035c0bf05de47dc5dd8dcf006e111476c8065013a1e0c1b081d51ca20c4418b801d06aa035c2768e55033e1f42030c609002d00de0358111006e049c00b403780d6044437c809d004a00dc0938116806f01ac0888037024e40bc0148112806f0444035812700d6111409b802900c2474c04e8009074a17340fe803680c304dc088844523a60184004853b0b9a115497688a11126047209bc09d088a413c82a84b523a60184004853b0b35049e17792f6822f039c88d41138df2027484e81b521450446035809d02221e8456c83b1038a427427281fd108e3bb2088c1110762005a088c3b100d6071439285cd05ca0022035c03300d602fc02d810d002e13942228af323a6002207bd04f1356415204cc6f9013a0264073c025002e413489080e5805206d204cc025223501ae019809d004a01ac04c90db2236027e8968127209d026622291d300c214ec0358099008a005c04f90e101622baa04fc09f13562a6474a409f804a02c43f38aeb1142)))) (q (q (ReplayFast.packedGroup 6 0x12c898405b803a00c401d8016806300c402bc0010e0e010c00e800d004a3c1477980c9009a005c01a823100d213cc2e984b309c2145c1228a2b00b614ec76f92c102b60362021c01d00e1006600e8eed00624272006c019002603f40028001004a1a1c0af8271001a057408181af13c100be00e8f0b225a015c85140198032006c34680c70032490c00c868d003600bc3838148805f00bc01280010032006c346800d013a007429d85571896193c3b29149003a002419a8051004a1e4438b8f0f003e243c0ae82a7235623ac536827f0d861b1c5398be90a020bec0dc402f804a000400c801b0d1a003400e809d00a2111437f841f251605240048205037614ec2ad8557018e0cd40548347093e00bc05584ed00ba020c02186f30dc602c43d780670736058c2de806d0f220a1c38b406d803a3a54510905480cf007404e8051004a019c3c891211d2a159482a406795ae1c5a02ec7bf0dde1b8a021c083041a041a017c68d0036031c37f809706ca03e200cc01d0032005c1188001006a174c27085170a2a176c50584f300d21abc01784a701b500be00e80190896005a00cc001003a006474a8f0b225a008c54f40198002006401f8025003a446c0008f05054e3a3c011931b092606bc8278ff3266611ac5c1909d10ce0e6c0328c7b0a71006600e84930e0e00640d780b10369006600e80311e1d0006000811b005e10f402e40018e0e0004022801d00860064033868d0292031c29d8335020a416400e8a211d31019e00e800121ca000401b801d00021c1c021801f023a06da021c02f00860176000801d002e007400f90e5006e26ac01f4043888a042a01fc01d226100de00e9148805f00d444089bb00ba08c425985e70bb602142798493000200740cb809101b612fc165857d082a14ec030801f0076429c5908450803f0074007c0252249000600080ef019e05fa000c44502161bfc022800f0002007c2c28203005d007e0078001014600dc00780010dfe00940a8836503f5003e37f80ad003a009404e811d00a2003c32d861d0e1e16043de818d006610540fc874b0b7a14ec00f8755007e43640938b1105ea22e201fc01d0fc6244c38987150f220cec7fc400f8052003c52b40298af6155c20a400f80321bfc02e802509da040426980a503d60b7406d4003813a0074028833b15c60a848db8e95049a288429d8525048e1052000c6ff00062ea401b80b5003a0144004801d002e0114012806700023fc486c91211d1a22ac88d4001803a005c000801d002e3fe47f089ab1fe5000600e8001237e003c89681b721b5003e00e81b511ba3a52001c003059600cc00e8445035e010c00b806723f20e6c1d280090ac6487a001c445008a017400780330dfe0074014803703022d7c080806d019a000c271803f00de005c2e68008808700740128043223501be00e801700ce47aa021c6ff003a039a01fc6ff088a487c3dc8545098e175407a868f0a5616ea014c2050b0a2f3445a85930b62067200ec7070f0a00a40df8029064a0014024878506ae20143c18445017e2eec17780651db2093403781110556121c1f68b89066a16f400e80db0dc60384021851d1c86046c01f91191fda43f488b910515e2444a01fc22b007e46548b990171d66464c4559190807f215c8e192d510a21fe424d847908da00fc72e8eab1d7e4c0c760401d817e0bbc6c58783100a1e141ab8029017e2eec17784451db201bc1558b890bae13b405585af06c204441f680b900ca067c19280cb0fa2203c22c801c80df01944f580d709da010c18b8e43030a0232014c78506c220143c180cd00f20fa405f8bbb05de00a403e80771b1601ba03ec707018500a6222921f0d0a111490f8079017e2eec12683e9100a1e0c6ef8267142e06442718335000a14bc2de807d209600a48f5910480fb08ac42b91c3093646dc01180291ccd01e63c2835706c220143c1807907da076403e83eb02b22eec00282570a6501f605683b100f22014383878506c20d5c1f681d90f06311c0c88c1f0a6501e63c2836106ae0d1c33940778cc6196c2f98b8880e30094890911b00623c0a037c0dd01be0174721406d8b5e1244286851b0cb60d5463a405b805206da018c07100da015c02d85490a9e01bc3d980310bb101be15384c110d6218c3ff88f525fa020431486c525421e6c07d4031898201bc1f7806d00b6153c2a48071054e130402b92fd01020be41e681cd106e20f443b87ef184e0b449509325006228ea02dc05b00e301c42de80770bce12c401291610f06005a03bc057004a01da038c057004a01c403bd0b30f06426a038cd13098214ec0388025088a01dc1ef86c9169a3e5203bc4c10a76114444e88ed00da111c3848929124a187c5c4852703ee184c30b853b004a01243c1862f00ee1e4438b8a9b163604847f84077804a449a036c057004a01b408490b100ee457c2b4841f22d501de03684c100f214ec228889b10ce042401280572162021c0388447088a05c403b83df20c600a40454079898201e4226806d1136219c03e812d0b7a2cac4758057011e1a0c154858d0d8e0cd43c78e0e811f1be401289a5011e1f3c3d0408f825a00949a485e703ae458203cc06d0982009424280790f1e0424750808f0d8e0a6c154804121dd01e60368025088a01e447c91c3011e1be409685bd18b6) (q (ReplayFast.packedGroup 6 0x4340128ae500be3c14010803721b500a600d802d08821a149458009024a054a009c0010026006c0148ff300623fdc69d8d37008a00b4012857500a205943418fe1134e00dc03a8016805300040178ff68027000400d8031008a00b40128029002644ac220868502f2070c2df928b002e428412f835d0011004e000801b005a00a46ec8dd5006201140128013002e01d44358913006e097c02a80411836038c0b2800905360cd423f805105022cac3b684fa806f21ac42b8cad057a2d6c06084d88027000422180fd0d5e08c400987ed0966097c4de8050805300c4451802f005203f401a86af002616f405e90db00a20a7c41c4029800200bc0188045004a005c01486870d06436c89684db0586328c2b5829f09722f1a014c02f002e04bc84e8031008a00940148013008209c46e1863f093e1342014c01721b60a7c014870103462644004402f808a00ba018c001008a3b4478488a31e0a00be34282af091e33f400a81790c26069c350402d80363a647fe8005114644c434282af091e12cc00a8e5b0d42093413891490dce17ec87240158002005467e848f0d0a16c450c91a50e32002413c80388037000401280ff04ba10a4343932f02ae3ae472e88a31d56006c057818b1a4e370c0ae8a6d11120d8400080ff02e60bb434b4029802e009494584db225a0b0c98d8978803b110c00e401f82f6005a00ec6af0189006626080ec801b1f1402840079152005a002c0012285000e000810f01fd0006001800d000a000400e8007002e26ac0184003806e000600e8007002e0004086800d000600140848019225a009c272854b0192007c8518aab0682149a00fc01d003200040868027000e005c00684e50a96415408482a3001229e48f54019803a042402886ff000e005c000810d001a00140018019096a0664125925301ed006600e8007002e0004086800309ca003400282250e12006401980b500122c340144019801a000c0028001003a0062003c00d00060014000801d0d5e007c1328007213a00662a5809e800f0034002801d003e03bc00486af057e014401687910542099420f8001021a000c367802f00320e94122854b000e0d4447d83d10c523b7a017c00d000a00b4150801d003e03bc00486af04ca0afc028806303523f442de8872805b007435782bf00a2007c077800904ca1bfc000810d001a00140018225004a44b4851802f004e3fe41d280630a9e1534068854b03f616f4238823920a9007e01b8031003a001400f800d05421abc15f8051005a00240c4853b14561304787402d803a001400682a10f22001c0d58f0e803f007435782bf00a20554004802d003d00c6001803e805b003400282a100061b3c01f401f803a3ff2006c01d001a1abc15f80510006010c0aa8009000204340128027223644840028ff10fce2bf2006c0250006007488d8001021a009c8908ae9002d000e00e8001021a0014012809d0d0a014490c80090006448400f8027083e3fc419d807f209a01ac5964003855a007400b800d003a0274028800506761a14000810d24320024012802709ca00a48a4854b20aa2b8c634804d09660abc0014029800a1e4415088e1000e126c48a85bd0a8e1c5a006c685003a005c04e8051243200240028001021a08947fc80f10f223ff47df804b005202647688033026a295438780aa800f001442c87e9045a05d414040058002007406a870700a6007400080d5021a009c024800d004a124c272800500a2001c004802d225a44c43c8854b209e38948f580991e0a16f42f5909c805b007400080d5004a001c0048493000a0144086802d1ff220545668e53011222ba016c01d000203540128007001204343838493000a014427280310a9e452445e82d3023200b2029cc1f002d012600080d500361a343838149018e0d0c1a3809d0aaa3224024854b02ba1d5c0414049803a000406a8025000e00240868555004e006c3468707029214ec0638105066a0274028862100d9003600e8001021a009401391211fe2003400b800509ca0144018911b00361a3400f86ff02921f9c8f588b70b7a24c428281291e0500c656691c126050036357801d004a014a000c001003a00c400680090e060124925802e801b015c006801d0062438400080252242016c064912c80b7015c2498025003a0004006803121c24484785805b00ca00cc1ae8ff880b7007404e8051004a0004006803121c201340de8e9500462b8c7fc4057801a007401890e100023c2c0129121002e018401a85e70b7a428c5338ff880630074018805700b6005c0348161003d016e012801d001a015c86c80011e0600c404e80510972017400481e306763fc202bc01d00620034000805700ce016c00e8ef30972124c153809d00a21e4436390e511f206bc0894067801a007402b8031002e01a40b090e480af0074018809d00a20004012804d00ae005c030803500d2179c2de81610efa0e948534057804a0074000804d00620274028800d0926015c019805d1116002202ec707249600c202dd2430011015e01880010386009400e804d013a014402480090f22012c71e802315c63b42025c94311f621643f4811680630004012800d058600740218057054e00c486d88e100b6124c98d849909b600142de80511a26012c0198065009214e400483a11899012e00e90db013e) (ReplayFast.packedGroup 5 0x447c34189a702fa005c12f8841227d004e0008011001600ac0018023114644c41b581e7066a004c2b8857f1a7a328c4d6817d049a46dc86d40138002079c19a870106d6000c01285970e9e07c43aa875d021a01446518a5f0e8900460008003002a004c000801500060044086800b003200148958701003625cc60f87cf046201640c1825e8037000404a4019800200540018011021a002c52085770076005c0978ac918de42746038a06802b0004008800b0006008c69b8d3b1ffa3fdc7f98fbf090a2a1c3e3870100a214f43e7801706de2b241bc896080230004005800300223ff47fb8ff31f7e2a1c4c7801e8023000400180110027413c4519052802300040058003002600148958a5f12c2228446e80510d06269c00840138002002c0b48003004629042bb9131028e42743088ac918da01441a88683134e4b145034003800203fc0ab800101fe1b6400180150026002c00d801d204e403476d90230a7e006200ec0010016004c07f825d0036008c45191811e422ab45be401b8002467480f917b1e5e46642a78018802b00041b980fe8027000407f825d039e00940d99165200e15cc5dd916d02621c7c8b086af187e0574009818b1a4e1074536401391464562005c001004a006c005911f001e3fc474680131146446c2208685055e123c00a855525161a9c35084b301aa002412686e722420494413801710220132009c001004a447c7f888a3005e446a005c001003600b40058e531d26228c74784410d0a4a2c0048013003a0084013c0171322001a010c0011d2600d416785bd1592398a00ec0011ca63a4c4518e8f08824a2c004810d004e25cc00340138002006c0058e531d26228c7478441005a1a1494580090506005c2e3811b021a139470988530a762a0c028400b800200b400d8013021a009c00e8ff7004200a4895800b01aa1a1c4b9801700224de2005c0010016009c01886af0fda01440b68ae28063009c00b84e50002005c0088c688053043401382af102212cc9bc80168043000400d801d1bb23754009810d005a3c24010912b0d0a0abc2aa84b304be00dc8e1817102a500860008447003600747848dd91baa004c0868027005a009431287e7006e228406a80e302ca11fc651844e803b006c009810d004e00b401088a300523ffc00e80068053006c01088a3005a004c08680311da234ec69b8027004a1ab43dc807b00523f82018c001001600c401e91d3013500c600580270e3e005c35780630fda1cec02840298fc600da010c001003600b4009810d004a00a401080170e3e00f435687b90dfa04ec911800b00f5008600d801300521abc2218dcd1b92))) (q (ReplayFast.packedGroup 4 0x2f2c39240078002004c006811b0006005c3428441004a487c0048007000a447c7848047073644fc2ec8b3d10d6024c5e540138022003434284410006004c0029059243e002400a8611002e2834028401380020034342844100060094009911f243e25cc013800880270034342800302a6000400686850882480c00580110006008c0098019002a1ab401e401980021c048298565227e06dc12f40158016008c45440138002124c00686850882000c90f80090026001c89f401380021c041cd80eb06a2124c008800d0006002c01183a50026001c8298f0918de11d471240078016000c011800680271c04075836500e6048c0098a490065004e1a388888023000400686850882000c7fe8ff7251625cc7ff80170b8e00445648fbe8023000401280031fe21a147fe8973002e3fdc220928b1ffe171c7fc870106d6011c1cd8b3d1da2046c08684e50936122c45987af119a1d344b6875d00a100360008003001600ac012801100263ff47f9836b008e1c040d2800d192a1a0c3ae89a703a21d3400b817711b6045408684e5009d00360018ffd03ce0cd4380800b1fe612141b5802b001a1d740be874f1fc215fc191400d8002002c24280031fee008c00640138002004400580030046004c895801508fa014200ac001000600141b5912b004a) (q (ReplayFast.packedGroup 2 0x2c0088023000a1f743fe8003000e00343428b3f0012004c220802b12e61abc1418f0f187e0b3c8a482a716f6014408690a714d6168c6154005800e0034342800312e60012003c0010026003434284410006009400b921f000e0024086801509ca001488f804703ce0e6c19a913f0f6210dc12f8f090422) (ReplayFast.packedGroup 0 0x3800d0d0a000c4b9800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41911 : (runProg 6 (evenMask 217) (s41911,get4 s41911 0) p41911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41911 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3380,(R Z7228 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z766,Z4821,Z766,Z766⟩,⟨(R u96 Z1600 96),Z5597,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z6492,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3589,(R Z7381 u59 59),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5001,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u35 Z1819 35),Z5872,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6793 u19 19),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z383,Z3827,Z7539,Z383⟩,⟨(R u32 Z1216 32),Z5140,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6110,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6958,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4488,(R (R Z7761 u59 59) u118 118),(R Z613 u74 74)⟩,⟨(R u32 Z1426 32),Z5278,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,(R Z6297 u19 19),Z2227,Z2227⟩,⟨Z3150,(R Z7099 u19 19),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z7284 u74 74) u118 118),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4865,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6634 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z294,Z3641,(R Z7416 u19 19),Z294⟩,⟨Z1102,Z5030,Z1102,Z1102⟩,⟨Z1901,Z5966,Z1901,Z1901⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6826,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z471,Z3862,(R (R Z7573 u19 19) u118 118),Z471⟩,⟨(R u89 Z1287 89),Z5166,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2084,Z6160,Z2084,Z2084⟩,⟨Z2984,(R Z6999 u59 59),Z2984,Z2984⟩⟩,⟨⟨Z650,Z4720,(R (R Z7846 u59 59) u118 118),Z650⟩,⟨Z1481,Z5342,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z6346,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,Z7136,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3458,Z7310,(R Z165 u2 2)⟩,⟨(R Z934 u81 81),Z4887,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5743,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2434 112),(R Z6726 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3697,Z7452,(R Z322 u5 5)⟩,⟨(R Z1143 u118 118),Z5066,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1943,(R Z6022 u59 59),Z1943,Z1943⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6881 u59 59),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z530,Z3880,(R Z7615 u19 19),Z530⟩,⟨Z1333,Z5211,Z1333,Z1333⟩,⟨Z2145,(R Z6188 u74 74),Z2145,Z2145⟩,⟨Z3032,(R Z7046 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z676,Z4757,Z676,Z676⟩,⟨(R u89 Z1509 89),Z5464,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2306,Z6398,Z2306,Z2306⟩,⟨Z3256,(R Z7176 u74 74),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3515,(R Z7338 u118 118),(R u65 Z226 65)⟩,⟨(R u116 Z1022 116),Z4928,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1759,Z5814,Z1759,Z1759⟩,⟨(R u112 Z2477 112),Z6765,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z353,Z3741,(R (R Z7496 u19 19) u118 118),Z353⟩,⟨Z1186,Z5101,Z1186,Z1186⟩,⟨(R Z1976 u118 118),Z6062,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6922,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4148,(R Z7665 u59 59),(R Z562 u67 67)⟩,⟨(R u89 Z1397 89),Z5257,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2176,Z6240,Z2176,Z2176⟩,⟨(R u116 Z3086 116),(R Z7069 u19 19),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z735,Z4782,Z735,Z735⟩,⟨(R u96 Z1549 96),Z5498,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R (R Z6442 u19 19) u59 59),Z2335,Z2335⟩,⟨Z3323,(R (R Z7202 u19 19) u74 74),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R Z7249 u74 74),(R u65 Z28 65)⟩,⟨Z771,Z4839,Z771,Z771⟩,⟨(R u96 Z1604 96),Z5625,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R Z6552 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z282,Z3614,(R Z7395 u59 59),Z282⟩,⟨Z1072,Z5013,Z1072,Z1072⟩,⟨(R u116 Z1856 116),(R Z5887 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2556 113),(R Z6804 u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z3831,(R Z7547 u118 118),Z391⟩,⟨(R u96 Z1229 96),Z5144,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6118 u19 19),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R Z6964 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4568,Z7800,Z618⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2236 u99 99),Z6302,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3155,(R (R Z7105 u19 19) u59 59),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3439,(R Z7291 u74 74),(R u35 (R u1 Z103 1) 35)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4869,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z6650,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z298,Z3654,(R Z7422 u19 19),Z298⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨Z1918,(R Z5980 u19 19),Z1918,Z1918⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6845,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3868,(R Z7589 u19 19),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1299 89),Z5176,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6166,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2989,Z7015,Z2989,Z2989⟩⟩,⟨⟨Z657,Z4741,Z657,Z657⟩,⟨(R Z1489 u25 25),Z5386,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),Z6354,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3207,Z7151,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z182,Z3464,Z7317,Z182⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4903,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z5749,Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6745,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3704,(R Z7469 u118 118),Z330⟩,⟨(R Z1147 u118 118),Z5070,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1951,(R Z6034 u74 74),Z1951,Z1951⟩,⟨(R u119 Z2815 119),Z6889,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z536 u9 9),Z3885,(R (R (R Z7625 u19 19) u59 59) u118 118),(R Z536 u9 9)⟩,⟨(R u89 Z1340 89),Z5224,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2153,(R Z6206 u74 74),Z2153,Z2153⟩,⟨Z3044,Z7053,Z3044,Z3044⟩⟩,⟨⟨Z680,Z4761,Z680,Z680⟩,⟨Z1516,Z5475,Z1516,Z1516⟩,⟨Z2313,(R Z6409 u19 19),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7183 u74 74) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3522,Z7355,(R u65 Z233 65)⟩,⟨Z1027,Z4933,Z1027,Z1027⟩,⟨Z1763,Z5837,Z1763,Z1763⟩,⟨(R u112 Z2481 112),Z6772,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z359,Z3759,Z7502,Z359⟩,⟨(R u119 Z1190 119),Z5106,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2006 119),Z6074,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6930 u59 59),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z567,Z4200,(R (R Z7680 u59 59) u118 118),Z567⟩,⟨(R u89 Z1401 89),Z5261,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2185 u74 74),Z6248,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3108,(R Z7080 u59 59),Z3108,Z3108⟩⟩,⟨⟨Z739,Z4802,Z739,Z739⟩,⟨(R u96 Z1559 96),Z5506,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6454,Z2340,Z2340⟩,⟨Z3328,(R (R Z7210 u74 74) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3399,(R Z7265 u74 74),(R u65 Z62 65)⟩,⟨Z775,Z4850,Z775,Z775⟩,⟨(R u96 Z1608 96),Z5636,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z6566,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z286,Z3618,Z7403,Z286⟩,⟨(R Z1089 u81 81),Z5019,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1866 u99 99),(R Z5934 u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2666 116),(R Z6810 u19 19),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z404,Z3847,(R Z7558 u118 118),Z404⟩,⟨(R u96 Z1238 96),Z5148,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6130,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z6970 u19 19),Z2965,Z2965⟩⟩,⟨⟨Z634,Z4620,(R (R Z7810 u59 59) u118 118),Z634⟩,⟨(R u96 Z1450 96),Z5303,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u99 99),Z6320,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3163,(R Z7113 u118 118),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z148,Z3446,Z7295,Z148⟩,⟨Z922,Z4873,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5721,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R Z6686 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z306,Z3665,Z7431,Z306⟩,⟨Z1122,Z5057,Z1122,Z1122⟩,⟨Z1923,Z5992,Z1923,Z1923⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6860,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z512,Z3872,(R (R Z7595 u19 19) u59 59),Z512⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5185,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2130,(R Z6176 u74 74),Z2130,Z2130⟩,⟨Z2993,(R Z7028 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z664,Z4745,Z664,Z664⟩,⟨(R u89 Z1499 89),Z5417,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z6370,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3233 u55 55) u59 59),Z7157,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z3489,(R Z7324 u19 19),Z187⟩,⟨(R Z1010 u19 19),Z4910,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5785,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z6750 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z341,Z3712,(R (R Z7481 u59 59) u118 118),Z341⟩,⟨(R (R Z1173 u19 19) u55 55),Z5078,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u119 Z2822 119),(R (R Z6904 u19 19) u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z542,Z4024,(R (R Z7632 u19 19) u59 59),Z542⟩,⟨Z1360,Z5237,Z1360,Z1360⟩,⟨Z2158,(R Z6222 u74 74),Z2158,Z2158⟩,⟨(R Z3050 u115 115),Z7058,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z697,Z4767,Z697,Z697⟩,⟨(R u32 Z1531 32),Z5480,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z6418 u19 19),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7189 u19 19) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3528,Z7361,Z247⟩,⟨(R u116 Z1031 116),Z4957,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u51 (R u35 Z1773 35) 51),Z5856,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u112 Z2485 112),Z6779,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z372,Z3763,(R Z7510 u59 59),Z372⟩,⟨(R u119 Z1194 119),Z5124,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2018,Z6090,Z2018,Z2018⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z6944 u59 59),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z580,Z4236,Z7745,Z580⟩,⟨Z1405,Z5265,Z1405,Z1405⟩,⟨Z2189,(R Z6274 u118 118),Z2189,Z2189⟩,⟨(R (R Z3126 u53 53) u57 57),Z7087,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z746,Z4806,Z746,Z746⟩,⟨(R u32 Z1575 32),Z5540,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,Z6466,Z2344,Z2344⟩,⟨Z3337,(R (R Z7215 u19 19) u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3418,(R Z7271 u74 74),(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5652,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),(R Z6612 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z290,Z3633,Z7410,Z290⟩,⟨(R Z1094 u81 81),Z5025,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R (R Z6816 u19 19) u59 59),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R Z7566 u59 59),(R u65 Z447 65)⟩,⟨(R u96 Z1245 96),Z5160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2975,(R Z6980 u59 59),Z2975,Z2975⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4656,(R (R Z7825 u59 59) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5308,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z6332 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3175,Z7129,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z159,Z3452,(R Z7302 u118 118),Z159⟩,⟨Z929,Z4877,Z929,Z929⟩,⟨(R u96 Z1655 96),Z5733,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R Z6710 u59 59),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z317,Z3672,Z7446,Z317⟩,⟨Z1129,Z5062,Z1129,Z1129⟩,⟨Z1934,Z6004,Z1934,Z1934⟩,⟨Z2748,(R Z6867 u59 59),Z2748,Z2748⟩⟩,⟨⟨Z520,Z3876,(R Z7609 u19 19),Z520⟩,⟨Z1325,Z5192,Z1325,Z1325⟩,⟨Z2135,(R (R Z6182 u19 19) u74 74),Z2135,Z2135⟩,⟨Z2997,(R Z7039 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z668,Z4753,Z668,Z668⟩,⟨(R u89 Z1504 89),Z5441,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2287 112),(R Z6384 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3248 119),(R Z7172 u59 59),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3496,(R (R Z7330 u19 19) u59 59),(R Z191 u67 67)⟩,⟨Z1017,Z4916,Z1017,Z1017⟩,⟨Z1753,Z5809,Z1753,Z1753⟩,⟨(R u112 Z2473 112),(R Z6757 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3724,(R Z7489 u19 19),(R Z348 u67 67)⟩,⟨Z1180,Z5094,Z1180,Z1180⟩,⟨Z1972,(R Z6050 u19 19),Z1972,Z1972⟩,⟨(R u119 Z2829 119),(R Z6914 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z550,Z4096,(R Z7650 u59 59),Z550⟩,⟨(R u89 Z1389 89),Z5247,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2165,(R Z6232 u74 74),Z2165,Z2165⟩,⟨(R (R Z3077 u52 52) u59 59),Z7065,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z720 u74 74),Z4775,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1535 32),Z5487,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R Z6423 u19 19),Z2329,Z2329⟩,⟨Z3318,(R (R Z7197 u74 74) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z267,Z3543,(R Z7375 u59 59),Z267⟩,⟨Z1044,Z4984,Z1044,Z1044⟩,⟨(R u51 (R u35 Z1784 35) 51),Z5865,(R u51 (R u35 Z1784 35) 51),(R u51 (R u35 Z1784 35) 51)⟩,⟨(R u113 Z2509 113),Z6785,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z378,Z3816,(R Z7526 u118 118),Z378⟩,⟨(R u32 Z1209 32),Z5131,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6100,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z6952,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z591,Z4336,Z7751,Z591⟩,⟨(R u32 Z1419 32),Z5271,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u59 59),(R Z6288 u59 59),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3133,(R Z7093 u59 59),Z3133,Z3133⟩⟩,⟨⟨Z761,Z4811,Z761,Z761⟩,⟨(R u32 Z1580 32),Z5561,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6484,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R (R (R Z7222 u19 19) u74 74) u118 118),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7231 u74 74),(R u65 Z20 65)⟩,⟨Z767,Z4828,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5603,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z6538,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z276,Z3595,Z7382,Z276⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5002,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u35 Z1820 35),Z5874,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6798,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z385,Z3828,Z7543,Z385⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6112,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R Z6959 u19 19),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4492,(R Z7766 u59 59),(R Z614 u74 74)⟩,⟨(R u32 Z1430 32),Z5280,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,(R Z6298 u19 19),Z2228,Z2228⟩,⟨Z3151,(R Z7100 u19 19),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3434,(R (R (R Z7285 u59 59) u74 74) u118 118),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4866,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5693,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6642,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z295,Z3642,(R (R Z7418 u19 19) u118 118),Z295⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨Z1905,Z5970,Z1905,Z1905⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6827 u59 59),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z472,Z3863,(R Z7575 u19 19),Z472⟩,⟨(R u89 Z1292 89),Z5167,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6161 u59 59),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,(R Z7011 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z651,Z4732,(R (R Z7848 u59 59) u118 118),Z651⟩,⟨Z1482,Z5362,Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z6348,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,Z7145,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z179,Z3460,Z7312,Z179⟩,⟨Z967,Z4896,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5744,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R Z6731 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3699,Z7461,(R Z323 u5 5)⟩,⟨(R Z1144 u118 118),Z5067,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1946,Z6026,Z1946,Z1946⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6883 u59 59),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z531,Z3881,(R (R Z7616 u19 19) u59 59),Z531⟩,⟨(R u89 Z1335 89),Z5213,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2146,(R Z6194 u74 74),Z2146,Z2146⟩,⟨Z3035,(R (R Z7048 u74 74) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z677,Z4758,Z677,Z677⟩,⟨(R u89 Z1510 89),Z5471,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3260,(R Z7178 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3517,Z7340,(R u65 Z227 65)⟩,⟨Z1023,Z4929,Z1023,Z1023⟩,⟨Z1760,Z5815,Z1760,Z1760⟩,⟨(R u112 Z2478 112),(R Z6766 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z354,Z3756,(R Z7498 u19 19),Z354⟩,⟨(R u119 Z1187 119),Z5103,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6924,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4156,Z7670,(R Z563 u67 67)⟩,⟨(R u89 Z1398 89),Z5258,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2179,(R Z6242 u19 19),Z2179,Z2179⟩,⟨(R u116 Z3087 116),Z7070,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z736,Z4790,Z736,Z736⟩,⟨(R u96 Z1556 96),Z5501,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R (R Z6444 u19 19) u59 59),Z2336,Z2336⟩,⟨Z3325,(R Z7205 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3394,(R Z7250 u74 74),(R u65 Z30 65)⟩,⟨Z772,Z4840,Z772,Z772⟩,⟨(R u96 Z1605 96),Z5632,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z6558,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z283,Z3615,(R Z7397 u59 59),Z283⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R u116 Z1858 116),Z5895,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2557 113),Z6805,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3832,Z7549,Z392⟩,⟨(R u96 Z1232 96),Z5145,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z6120 u19 19),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z6966 u19 19) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z621,Z4596,(R Z7801 u59 59),Z621⟩,⟨(R u96 Z1444 96),Z5290,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u99 99),Z6304,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3156,(R Z7106 u19 19),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z141,Z3441,(R (R Z7292 u59 59) u74 74),Z141⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4870,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5707,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R Z6678 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z299,Z3656,Z7424,Z299⟩,⟨Z1115,Z5042,Z1115,Z1115⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R u116 Z2680 116),(R Z6846 u59 59),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3869,(R Z7590 u19 19),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5178,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2110,(R Z6170 u74 74),Z2110,Z2110⟩,⟨Z2990,(R Z7017 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z658,Z4742,Z658,Z658⟩,⟨Z1490,Z5388,Z1490,Z1490⟩,⟨(R u112 Z2274 112),Z6356,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3208 u118 118),(R Z7153 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z184,Z3465,(R Z7318 u59 59),Z184⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4904,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5757,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2457 48),(R Z6746 u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z335,Z3706,Z7471,Z335⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨Z1954,(R Z6036 u74 74),Z1954,Z1954⟩,⟨(R u119 Z2816 119),Z6894,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z538 u9 9),Z3886,(R (R Z7626 u19 19) u118 118),(R Z538 u9 9)⟩,⟨(R u89 Z1342 89),Z5230,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2154,(R Z6208 u74 74),Z2154,Z2154⟩,⟨(R Z3046 u115 115),Z7054,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z693,Z4762,Z693,Z693⟩,⟨(R u32 Z1520 32),Z5476,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R Z6410 u19 19),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7185 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3524,(R Z7357 u118 118),(R u65 Z237 65)⟩,⟨(R u116 Z1028 116),Z4935,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u35 Z1770 35),Z5849,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2482 112),(R Z6774 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z360,Z3760,Z7504,Z360⟩,⟨Z1191,Z5107,Z1191,Z1191⟩,⟨Z2007,Z6076,Z2007,Z2007⟩,⟨(R (R Z2865 u52 52) u55 55),Z6932,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z568,Z4212,(R Z7685 u59 59),Z568⟩,⟨(R u89 Z1402 89),Z5262,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2186 u74 74),Z6254,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3109,(R Z7082 u19 19),Z3109,Z3109⟩⟩,⟨⟨Z740,Z4803,Z740,Z740⟩,⟨(R u96 Z1560 96),Z5508,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z6456,Z2341,Z2341⟩,⟨Z3331,(R Z7212 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3412,(R (R Z7267 u74 74) u118 118),(R u65 Z64 65)⟩,⟨Z777,Z4854,Z777,Z777⟩,⟨(R u32 Z1627 32),Z5637,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),Z6568,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z287,Z3619,Z7404,Z287⟩,⟨(R Z1090 u81 81),Z5020,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1871,(R Z5946 u59 59),Z1871,Z1871⟩,⟨(R u116 Z2667 116),(R Z6811 u19 19),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z405,Z3848,(R (R Z7559 u59 59) u118 118),Z405⟩,⟨(R u96 Z1241 96),Z5152,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6132,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6972,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4628,(R Z7815 u59 59),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5304,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u99 99),Z6322,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3164,Z7115,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z149,Z3447,Z7297,Z149⟩,⟨Z923,Z4874,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5723,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2427,(R Z6688 u118 118),Z2427,Z2427⟩⟩,⟨⟨Z308,Z3666,(R Z7432 u59 59),Z308⟩,⟨Z1124,Z5058,Z1124,Z1124⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u113 Z2724 113),(R Z6861 u59 59),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z517,Z3873,(R Z7596 u19 19),Z517⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5186,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2131,(R Z6178 u74 74),Z2131,Z2131⟩,⟨Z2994,(R (R Z7029 u59 59) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z665,Z4746,Z665,Z665⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u112 Z2281 112),Z6372,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3234 u59 59),(R Z7164 u118 118),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3491,(R Z7325 u19 19),(R Z188 u67 67)⟩,⟨(R (R Z1014 u19 19) u52 52),Z4911,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R (R Z6751 u19 19) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z342,Z3715,(R Z7482 u118 118),Z342⟩,⟨Z1175,Z5083,Z1175,Z1175⟩,⟨Z1963,Z6044,Z1963,Z1963⟩,⟨(R u119 Z2823 119),(R Z6905 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z544,Z4028,Z7644,Z544⟩,⟨(R (R Z1381 u19 19) u25 25),Z5240,(R (R Z1381 u19 19) u25 25),(R (R Z1381 u19 19) u25 25)⟩,⟨Z2159,(R Z6224 u74 74),Z2159,Z2159⟩,⟨(R Z3051 u115 115),Z7060,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u32 Z1532 32),Z5482,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R Z6420 u19 19),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7192 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3531,Z7370,Z261⟩,⟨(R u116 Z1034 116),Z4964,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u51 (R u35 Z1775 35) 51),Z5859,(R u51 (R u35 Z1775 35) 51),(R u51 (R u35 Z1775 35) 51)⟩,⟨(R u112 Z2487 112),(R Z6780 u19 19),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z374,Z3764,Z7511,Z374⟩,⟨Z1195,Z5125,Z1195,Z1195⟩,⟨(R u119 Z2019 119),Z6092,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2876 119),(R Z6946 u19 19),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z581,Z4240,(R Z7746 u59 59),Z581⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨(R u35 Z2191 35),(R Z6276 u118 118),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7088,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z4807,Z747,Z747⟩,⟨(R u32 Z1576 32),Z5541,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,Z6468,Z2345,Z2345⟩,⟨Z3339,(R (R Z7217 u19 19) u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3420,(R (R Z7273 u74 74) u118 118),(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5658,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z6618,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z291,Z3635,(R Z7411 u19 19),Z291⟩,⟨Z1095,Z5027,Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5958,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6817 u19 19),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3859,(R Z7568 u19 19),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1247 96),Z5163,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),(R Z6150 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2976,Z6994,Z2976,Z2976⟩⟩,⟨⟨Z645,Z4660,(R Z7826 u118 118),Z645⟩,⟨Z1466,Z5309,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6338,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3176,Z7130,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z160,Z3454,Z7304,Z160⟩,⟨(R Z931 u81 81),Z4878,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5738,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R Z6712 u59 59),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z318,Z3675,(R Z7448 u118 118),Z318⟩,⟨Z1133,Z5063,Z1133,Z1133⟩,⟨Z1937,(R Z6012 u118 118),Z1937,Z1937⟩,⟨Z2749,Z6868,Z2749,Z2749⟩⟩,⟨⟨Z521,Z3877,(R (R Z7610 u19 19) u59 59),Z521⟩,⟨Z1327,Z5197,Z1327,Z1327⟩,⟨Z2136,(R (R Z6183 u19 19) u74 74),Z2136,Z2136⟩,⟨Z2998,(R (R Z7040 u19 19) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z669,Z4754,Z669,Z669⟩,⟨(R u89 Z1505 89),Z5453,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2292,Z6392,Z2292,Z2292⟩,⟨(R u119 Z3252 119),(R Z7173 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3510,(R Z7331 u19 19),(R Z192 u67 67)⟩,⟨Z1018,Z4922,Z1018,Z1018⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R u112 Z2474 112),(R Z6761 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3733,(R Z7491 u19 19),(R Z349 u67 67)⟩,⟨(R u119 Z1181 119),Z5095,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1973 u118 118),(R Z6052 u19 19),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2833 119),(R (R Z6915 u59 59) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z557,Z4100,Z7660,Z557⟩,⟨(R u89 Z1390 89),Z5248,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2167,Z6234,Z2167,Z2167⟩,⟨(R Z3078 u52 52),(R Z7066 u59 59),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z721,Z4776,Z721,Z721⟩,⟨(R u96 Z1546 96),Z5494,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R (R Z6430 u19 19) u118 118),Z2332,Z2332⟩,⟨Z3319,(R Z7199 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3564,Z7376,(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4988,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u51 (R u35 Z1785 35) 51),Z5868,(R u51 (R u35 Z1785 35) 51),(R u51 (R u35 Z1785 35) 51)⟩,⟨(R u113 Z2515 113),Z6786,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z379,Z3817,Z7528,Z379⟩,⟨(R u32 Z1210 32),Z5133,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R Z6102 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6954 u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z600,Z4396,(R Z7752 u59 59),Z600⟩,⟨(R u32 Z1420 32),Z5272,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6290,Z2218,Z2218⟩,⟨Z3141,Z7094,Z3141,Z3141⟩⟩,⟨⟨Z762,Z4812,Z762,Z762⟩,⟨(R u32 Z1581 32),Z5572,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z6486 u59 59),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R (R Z7224 u19 19) u74 74),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7235 u74 74),(R u65 Z21 65)⟩,⟨Z768,Z4829,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5618,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6542,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z277,Z3596,(R Z7389 u118 118),Z277⟩,⟨Z1070,Z5003,Z1070,Z1070⟩,⟨(R u35 Z1822 35),Z5879,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6799,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z386,Z3829,(R Z7544 u59 59),Z386⟩,⟨(R u32 Z1219 32),Z5142,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6114,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6961 u19 19),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z616,Z4512,(R Z7768 u59 59),Z616⟩,⟨(R u32 Z1431 32),Z5284,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z6299 u19 19),Z2231,Z2231⟩,⟨Z3152,(R (R Z7102 u19 19) u118 118),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3436,(R (R Z7286 u74 74) u118 118),(R u1 Z99 1)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5697,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z6646 u59 59),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z296,Z3644,(R Z7420 u19 19),Z296⟩,⟨Z1104,Z5037,Z1104,Z1104⟩,⟨Z1911,Z5974,Z1911,Z1911⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6840,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z475,Z3864,(R (R Z7576 u19 19) u59 59),Z475⟩,⟨(R u89 Z1293 89),Z5172,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6162 u59 59),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2987,Z7013,Z2987,Z2987⟩⟩,⟨⟨Z652,Z4733,Z652,Z652⟩,⟨Z1486,Z5363,Z1486,Z1486⟩,⟨(R u48 Z2261 48),(R Z6350 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3205 u118 118),Z7149,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z180,Z3462,Z7313,Z180⟩,⟨(R (R Z984 u81 81) u115 115),Z4897,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5745,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),(R Z6735 u19 19),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3701,(R Z7463 u118 118),(R Z326 u5 5)⟩,⟨(R Z1145 u118 118),Z5068,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1948,Z6028,Z1948,Z1948⟩,⟨(R (R Z2757 u50 50) u53 53),Z6887,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z3883,(R Z7617 u19 19),(R Z533 u9 9)⟩,⟨(R u89 Z1337 89),Z5214,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2150,(R Z6196 u74 74),Z2150,Z2150⟩,⟨Z3038,(R Z7050 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z678,Z4759,Z678,Z678⟩,⟨(R u89 Z1511 89),Z5473,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,(R Z6402 u19 19),Z2311,Z2311⟩,⟨Z3264,(R Z7180 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3519,(R Z7341 u59 59),(R u65 Z231 65)⟩,⟨(R u116 Z1024 116),Z4931,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1761,Z5816,Z1761,Z1761⟩,⟨(R u112 Z2479 112),Z6769,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z356,Z3757,(R (R Z7499 u19 19) u59 59),Z356⟩,⟨Z1188,Z5104,Z1188,Z1188⟩,⟨(R u35 Z1990 35),Z6070,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6925,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4164,(R Z7671 u59 59),(R Z564 u67 67)⟩,⟨(R u89 Z1399 89),Z5259,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2183,(R Z6244 u19 19),Z2183,Z2183⟩,⟨Z3101,Z7072,Z3101,Z3101⟩⟩,⟨⟨Z737,Z4799,Z737,Z737⟩,⟨(R u96 Z1557 96),Z5504,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R Z6446 u19 19),Z2338,Z2338⟩,⟨Z3326,(R Z7207 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3395,(R (R Z7255 u59 59) u74 74),(R u65 Z32 65)⟩,⟨Z773,Z4848,Z773,Z773⟩,⟨(R u96 Z1606 96),Z5634,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6560,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z284,Z3616,(R Z7398 u19 19),Z284⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨Z1859,Z5907,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6806 u19 19),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z401,Z3842,(R Z7550 u59 59),Z401⟩,⟨(R u96 Z1235 96),Z5146,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6122,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z6968 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z622,Z4600,Z7802,Z622⟩,⟨(R u96 Z1445 96),Z5293,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨Z3157,Z7110,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z146,Z3443,Z7293,Z146⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4871,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5712,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R Z6680 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z300,Z3660,Z7426,Z300⟩,⟨Z1119,Z5053,Z1119,Z1119⟩,⟨Z1920,Z5984,Z1920,Z1920⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6856,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3870,(R (R Z7592 u19 19) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5183,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2113,(R Z6172 u74 74),Z2113,Z2113⟩,⟨Z2991,Z7019,Z2991,Z2991⟩⟩,⟨⟨Z659,Z4743,Z659,Z659⟩,⟨(R u89 Z1497 89),Z5389,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2275 112),Z6362,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3210 u118 118),Z7155,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z185,Z3467,(R Z7320 u19 19),Z185⟩,⟨Z989,Z4906,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5759,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6748 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z336,Z3708,(R Z7472 u59 59),Z336⟩,⟨Z1151,Z5072,Z1151,Z1151⟩,⟨Z1955,Z6038,Z1955,Z1955⟩,⟨(R u119 Z2817 119),(R Z6896 u118 118),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z539,Z3984,(R (R Z7630 u19 19) u59 59),Z539⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨Z2155,(R (R Z6214 u74 74) u118 118),Z2155,Z2155⟩,⟨(R Z3047 u115 115),(R Z7055 u19 19),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z694,Z4763,Z694,Z694⟩,⟨(R u32 Z1522 32),Z5478,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z6411 u19 19),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7186 u59 59) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3525,Z7359,(R u65 Z238 65)⟩,⟨Z1029,Z4942,Z1029,Z1029⟩,⟨(R u51 (R u35 Z1771 35) 51),Z5852,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,⟨(R u112 Z2483 112),Z6776,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z365,Z3761,Z7505,Z365⟩,⟨(R u119 Z1192 119),Z5108,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),(R Z6082 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2866 u52 52),(R Z6933 u19 19),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z569,Z4224,(R Z7687 u59 59),Z569⟩,⟨Z1403,Z5263,Z1403,Z1403⟩,⟨(R Z2187 u74 74),Z6262,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3115,Z7083,Z3115,Z3115⟩⟩,⟨⟨Z741,Z4804,Z741,Z741⟩,⟨(R u32 Z1573 32),Z5511,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z6462,Z2342,Z2342⟩,⟨Z3333,(R (R Z7213 u59 59) u74 74),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3415,(R Z7269 u74 74),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4857,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5638,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z6602,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z288,Z3620,Z7408,Z288⟩,⟨(R Z1091 u81 81),Z5022,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1873,Z5951,Z1873,Z1873⟩,⟨(R u116 Z2669 116),(R (R Z6813 u19 19) u118 118),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3849,(R Z7560 u118 118),(R u65 Z443 65)⟩,⟨(R u96 Z1242 96),Z5157,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6975,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4632,(R Z7817 u59 59),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5305,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6324,Z2242,Z2242⟩,⟨Z3166,(R Z7116 u59 59),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z150,Z3449,Z7299,Z150⟩,⟨Z926,Z4875,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5724,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z6704 u59 59),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z309,Z3668,Z7433,Z309⟩,⟨Z1126,Z5059,Z1126,Z1126⟩,⟨Z1930,Z6000,Z1930,Z1930⟩,⟨(R u113 Z2725 113),(R Z6864 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z518,Z3874,(R Z7605 u19 19),Z518⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨Z2133,(R Z6180 u74 74),Z2133,Z2133⟩,⟨Z2995,(R Z7036 u59 59),Z2995,Z2995⟩⟩,⟨⟨Z666,Z4749,Z666,Z666⟩,⟨Z1501,Z5436,Z1501,Z1501⟩,⟨(R u112 Z2285 112),Z6374,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3235 u55 55),(R (R Z7165 u59 59) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3493,(R (R Z7327 u19 19) u118 118),(R Z189 u67 67)⟩,⟨(R Z1015 u52 52),Z4912,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1750,Z5801,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R Z6754 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z346,Z3716,(R Z7486 u59 59),Z346⟩,⟨Z1177,Z5092,Z1177,Z1177⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u119 Z2827 119),(R Z6907 u74 74),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z545,Z4032,Z7645,Z545⟩,⟨(R (R Z1383 u25 25) u59 59),Z5242,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2162,(R (R Z6226 u59 59) u74 74),Z2162,Z2162⟩,⟨Z3052,Z7061,Z3052,Z3052⟩⟩,⟨⟨Z706,Z4773,Z706,Z706⟩,⟨(R u32 Z1533 32),Z5484,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R Z6421 u19 19),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7194 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3533,(R Z7372 u118 118),Z262⟩,⟨Z1036,Z4969,Z1036,Z1036⟩,⟨(R u51 (R u35 Z1782 35) 51),Z5862,(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u113 Z2507 113),Z6781,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z375,Z3810,Z7523,Z375⟩,⟨(R u32 Z1203 32),Z5127,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2023 119),(R Z6094 u59 59),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2921 113),Z6947,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z588,Z4248,Z7747,Z588⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨(R u35 Z2200 35),Z6282,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7090 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z748,Z4808,Z748,Z748⟩,⟨(R u32 Z1577 32),Z5557,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z6474 u118 118),Z2346,Z2346⟩,⟨Z3341,(R (R Z7219 u19 19) u74 74),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3424,(R Z7275 u74 74),(R Z87 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4862,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5671,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,Z6626,Z2401,Z2401⟩⟩,⟨⟨Z292,Z3637,(R Z7413 u19 19),Z292⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1899,(R Z5962 u74 74),Z1899,Z1899⟩,⟨(R u116 Z2673 116),Z6822,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R Z7570 u19 19),(R u65 Z450 65)⟩,⟨(R u89 Z1281 89),Z5164,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2076 112),(R Z6152 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R Z6996 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z647,Z4664,(R Z7830 u59 59),Z647⟩,⟨Z1475,Z5310,Z1475,Z1475⟩,⟨(R u48 Z2254 48),Z6340,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,Z7134,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3455,(R Z7305 u59 59),(R Z163 u2 2)⟩,⟨(R Z932 u81 81),Z4881,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z5741,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R Z6718 u19 19),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3677,Z7450,Z320⟩,⟨Z1138,Z5064,Z1138,Z1138⟩,⟨Z1940,Z6018,Z1940,Z1940⟩,⟨Z2750,(R Z6875 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z522,Z3878,(R Z7611 u19 19),Z522⟩,⟨(R Z1329 u25 25),Z5198,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2138,(R (R Z6184 u19 19) u74 74),Z2138,Z2138⟩,⟨Z3026,(R Z7043 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z670,Z4755,Z670,Z670⟩,⟨Z1506,Z5455,Z1506,Z1506⟩,⟨Z2295,(R Z6394 u59 59),Z2295,Z2295⟩,⟨(R u119 Z3254 119),(R Z7174 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3512,Z7333,(R u65 Z221 65)⟩,⟨(R u116 Z1019 116),Z4926,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1756,Z5812,Z1756,Z1756⟩,⟨(R u112 Z2475 112),(R (R Z6762 u59 59) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3735,(R Z7493 u19 19),(R Z351 u67 67)⟩,⟨(R u119 Z1184 119),Z5096,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1974 u118 118),Z6054,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6918,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4104,(R Z7662 u118 118),(R Z559 u67 67)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2168,Z6236,Z2168,Z2168⟩,⟨(R u116 Z3080 116),Z7067,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4777,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5495,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R (R Z6432 u19 19) u118 118),Z2333,Z2333⟩,⟨Z3321,(R (R Z7200 u59 59) u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3566,(R Z7378 u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4989,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5870,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2516 113),(R Z6788 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,Z3823,(R Z7529 u59 59),Z380⟩,⟨(R u32 Z1212 32),Z5137,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6104 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6956,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z611,Z4400,Z7753,Z611⟩,⟨(R u32 Z1424 32),Z5275,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6294,Z2219,Z2219⟩,⟨Z3146,(R Z7095 u19 19),Z3146,Z3146⟩⟩,⟨⟨Z764,Z4817,Z764,Z764⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z6488 u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,(R (R (R Z7225 u19 19) u59 59) u74 74),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R (R Z7236 u59 59) u74 74),(R u65 Z23 65)⟩,⟨Z769,Z4831,Z769,Z769⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z6550 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z281,Z3613,(R (R Z7390 u59 59) u118 118),Z281⟩,⟨Z1071,Z5007,Z1071,Z1071⟩,⟨(R Z1844 u52 52),Z5883,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6803,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z389,Z3830,Z7545,Z389⟩,⟨(R u32 Z1221 32),Z5143,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6116,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6963 u19 19),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4536,(R Z7798 u118 118),(R Z617 u74 74)⟩,⟨(R u32 Z1432 32),Z5286,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,(R Z6300 u19 19),Z2234,Z2234⟩,⟨Z3153,(R Z7104 u19 19),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3437,(R (R Z7290 u59 59) u74 74),(R u35 (R u1 Z101 1) 35)⟩,⟨Z894,Z4868,Z894,Z894⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z6648 u59 59),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z297,Z3651,(R (R Z7421 u19 19) u59 59),Z297⟩,⟨Z1105,Z5039,Z1105,Z1105⟩,⟨Z1912,(R Z5978 u19 19),Z1912,Z1912⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6841,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z478,Z3866,(R Z7577 u19 19),Z478⟩,⟨(R u89 Z1296 89),Z5175,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6164 u59 59),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z7014 u59 59),Z2988,Z2988⟩⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨(R Z1488 u25 25),Z5368,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2269 112),(R Z6352 u19 19),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3206 u118 118),(R Z7150 u59 59),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z181,Z3463,(R Z7315 u118 118),Z181⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4900,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5746,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R Z6743 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3703,(R Z7466 u59 59),Z329⟩,⟨(R Z1146 u118 118),Z5069,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1950,Z6030,Z1950,Z1950⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6888 u19 19),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z534 u9 9),Z3884,(R (R Z7624 u19 19) u118 118),(R Z534 u9 9)⟩,⟨(R u89 Z1338 89),Z5217,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2151,(R Z6202 u74 74),Z2151,Z2151⟩,⟨Z3041,(R (R Z7051 u59 59) u74 74),Z3041,Z3041⟩⟩,⟨⟨Z679,Z4760,Z679,Z679⟩,⟨Z1512,Z5474,Z1512,Z1512⟩,⟨Z2312,(R Z6404 u19 19),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7181 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3521,Z7354,(R u65 Z232 65)⟩,⟨(R u116 Z1025 116),Z4932,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1762,Z5834,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z6771,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z357,Z3758,(R Z7500 u19 19),Z357⟩,⟨(R u119 Z1189 119),Z5105,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z2001 u55 55),Z6072,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2840,(R Z6927 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4172,(R Z7679 u118 118),Z565⟩,⟨(R u89 Z1400 89),Z5260,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2184 u74 74),Z6246,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3105,Z7075,Z3105,Z3105⟩⟩,⟨⟨Z738,Z4801,Z738,Z738⟩,⟨(R u96 Z1558 96),Z5505,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z6448 u19 19),Z2339,Z2339⟩,⟨Z3327,(R Z7208 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3397,(R Z7256 u74 74),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z774,Z4849,Z774,Z774⟩,⟨(R u96 Z1607 96),Z5635,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6562 u59 59),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z285,Z3617,Z7401,Z285⟩,⟨Z1083,Z5016,Z1083,Z1083⟩,⟨(R u116 Z1860 116),Z5923,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2665 116),(R Z6808 u19 19),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z403,Z3845,Z7551,Z403⟩,⟨(R u96 Z1236 96),Z5147,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6124,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R Z6969 u19 19) u59 59),Z2962,Z2962⟩⟩,⟨⟨Z628,Z4604,(R Z7809 u118 118),Z628⟩,⟨(R u96 Z1446 96),Z5298,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u99 99),Z6318,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3158,Z7111,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z147,Z3445,(R Z7294 u19 19),Z147⟩,⟨Z920,Z4872,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R (R Z6684 u59 59) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z305,Z3661,Z7427,Z305⟩,⟨Z1121,Z5056,Z1121,Z1121⟩,⟨Z1922,Z5990,Z1922,Z1922⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6858 u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3871,(R Z7594 u19 19),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5184,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2115,(R Z6174 u74 74),Z2115,Z2115⟩,⟨Z2992,(R Z7020 u59 59),Z2992,Z2992⟩⟩,⟨⟨Z660,Z4744,Z660,Z660⟩,⟨(R u89 Z1498 89),Z5414,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2279 112),Z6364,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R Z7156 u59 59),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z186,Z3488,(R Z7322 u19 19),Z186⟩,⟨Z1001,Z4908,Z1001,Z1001⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5760,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6749 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z340,Z3710,(R Z7480 u118 118),Z340⟩,⟨Z1162,Z5077,Z1162,Z1162⟩,⟨Z1957,Z6040,Z1957,Z1957⟩,⟨(R u119 Z2821 119),(R Z6899 u59 59),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z541,Z4016,(R Z7631 u19 19),Z541⟩,⟨(R Z1359 u74 74),Z5236,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,(R (R Z6216 u74 74) u118 118),Z2156,Z2156⟩,⟨(R Z3049 u115 115),Z7056,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z695,Z4766,Z695,Z695⟩,⟨(R u32 Z1523 32),Z5479,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R Z6412 u19 19),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7188 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3527,(R Z7360 u59 59),(R u65 Z239 65)⟩,⟨(R u116 Z1030 116),Z4956,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u35 Z1772 35),Z5855,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u112 Z2484 112),(R Z6777 u59 59),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z366,Z3762,Z7509,Z366⟩,⟨(R u119 Z1193 119),Z5110,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2017 119),(R Z6084 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6939,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z573,Z4232,Z7741,Z573⟩,⟨Z1404,Z5264,Z1404,Z1404⟩,⟨(R Z2188 u74 74),Z6266,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3121,Z7085,Z3121,Z3121⟩⟩,⟨⟨Z742,Z4805,Z742,Z742⟩,⟨(R u32 Z1574 32),Z5537,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,Z6464,Z2343,Z2343⟩,⟨Z3335,(R Z7214 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3417,(R (R Z7270 u59 59) u74 74),(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4858,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5649,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R Z6610 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z289,Z3632,(R Z7409 u59 59),Z289⟩,⟨(R Z1093 u81 81),Z5024,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5954,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2670 116),(R Z6815 u19 19),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3854,(R Z7564 u59 59),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1244 96),Z5158,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6140,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6979,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4652,(R Z7824 u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5306,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6330 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3167,Z7117,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z158,Z3451,Z7300,Z158⟩,⟨Z927,Z4876,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6708,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z310,Z3670,Z7445,Z310⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u113 Z2726 113),Z6866,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z519,Z3875,(R (R Z7607 u19 19) u118 118),Z519⟩,⟨Z1322,Z5190,Z1322,Z1322⟩,⟨Z2134,(R (R Z6181 u19 19) u74 74),Z2134,Z2134⟩,⟨Z2996,(R Z7037 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z667,Z4751,Z667,Z667⟩,⟨(R u89 Z1503 89),Z5437,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2286 112),(R Z6382 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7170 u59 59),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3495,(R Z7329 u19 19),(R Z190 u67 67)⟩,⟨Z1016,Z4914,Z1016,Z1016⟩,⟨Z1751,Z5807,Z1751,Z1751⟩,⟨(R u112 Z2472 112),(R Z6756 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3719,(R Z7488 u59 59),(R Z347 u67 67)⟩,⟨(R u119 Z1178 119),Z5093,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1971 u118 118),Z6048,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 Z2828 119),(R Z6910 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z548,Z4088,Z7649,Z548⟩,⟨(R u89 Z1388 89),Z5243,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2164,(R Z6230 u74 74),Z2164,Z2164⟩,⟨(R Z3075 u59 59),(R Z7063 u118 118),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z719 u74 74),Z4774,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1534 32),Z5486,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2328,(R Z6422 u19 19),Z2328,Z2328⟩,⟨Z3317,(R Z7195 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z263,Z3536,Z7374,Z263⟩,⟨Z1042,Z4981,Z1042,Z1042⟩,⟨(R u35 Z1783 35),Z5864,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 Z2508 113),Z6783,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z377,Z3813,Z7524,Z377⟩,⟨(R u32 Z1206 32),Z5128,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2025 u99 99),Z6098,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2924 113),Z6949,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z590,Z4288,(R Z7749 u118 118),Z590⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨(R u35 Z2204 35),(R Z6286 u59 59),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7092,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z4810,Z749,Z749⟩,⟨(R u32 Z1578 32),Z5558,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R Z6476 u118 118),Z2347,Z2347⟩,⟨Z3351,(R (R Z7220 u19 19) u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3427,(R (R Z7276 u59 59) u74 74),(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4863,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5679,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z293,Z3639,(R Z7415 u19 19),Z293⟩,⟨Z1101,Z5029,Z1101,Z1101⟩,⟨Z1900,(R Z5964 u74 74),Z1900,Z1900⟩,⟨(R u116 Z2674 116),(R Z6824 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3861,(R Z7571 u19 19),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1283 89),Z5165,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨Z2979,Z6998,Z2979,Z2979⟩⟩,⟨⟨Z648,Z4676,(R Z7832 u59 59),Z648⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R Z6342 u59 59),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R Z7135 u59 59),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3456,(R Z7307 u19 19),(R Z164 u2 2)⟩,⟨(R Z933 u81 81),Z4884,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z5742,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6724,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3684,(R Z7451 u59 59),(R Z321 u5 5)⟩,⟨Z1142,Z5065,Z1142,Z1142⟩,⟨Z1942,Z6020,Z1942,Z1942⟩,⟨Z2754,(R (R Z6876 u59 59) u118 118),Z2754,Z2754⟩⟩,⟨⟨Z529,Z3879,(R (R Z7613 u19 19) u118 118),Z529⟩,⟨(R Z1330 u25 25),Z5203,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2144,(R Z6186 u74 74),Z2144,Z2144⟩,⟨Z3031,(R Z7045 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨Z2305,(R Z6396 u59 59),Z2305,Z2305⟩,⟨(R u119 Z3255 119),(R (R Z7175 u19 19) u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3514,Z7336,(R u65 Z225 65)⟩,⟨Z1021,Z4927,Z1021,Z1021⟩,⟨Z1758,Z5813,Z1758,Z1758⟩,⟨(R u112 Z2476 112),Z6764,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3737,(R Z7494 u19 19),(R Z352 u67 67)⟩,⟨Z1185,Z5097,Z1185,Z1185⟩,⟨(R Z1975 u118 118),Z6056,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6919 u19 19),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4124,Z7664,(R Z560 u67 67)⟩,⟨Z1395,Z5256,Z1395,Z1395⟩,⟨Z2170,Z6238,Z2170,Z2170⟩,⟨Z3082,Z7068,Z3082,Z3082⟩⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R u96 Z1548 96),Z5497,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z6440 u19 19),Z2334,Z2334⟩,⟨Z3322,(R Z7201 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3572,Z7380,(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4992,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z6791 u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z382,Z3826,Z7530,Z382⟩,⟨(R u32 Z1215 32),Z5139,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z6106,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R Z6957 u59 59),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u74 74),Z4404,(R Z7760 u118 118),(R Z612 u74 74)⟩,⟨(R u32 Z1425 32),Z5277,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,Z6296,Z2225,Z2225⟩,⟨Z3147,(R Z7097 u19 19),Z3147,Z3147⟩⟩,⟨⟨Z765,Z4818,Z765,Z765⟩,⟨(R u96 Z1599 96),Z5586,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6490,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3378,(R (R Z7226 u19 19) u74 74),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41911 ok41911)
