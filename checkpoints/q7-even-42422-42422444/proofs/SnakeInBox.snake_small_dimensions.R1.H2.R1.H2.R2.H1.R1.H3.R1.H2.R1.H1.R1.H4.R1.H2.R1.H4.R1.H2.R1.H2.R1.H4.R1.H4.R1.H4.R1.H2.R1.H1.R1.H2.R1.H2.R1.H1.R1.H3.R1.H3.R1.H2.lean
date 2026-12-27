import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22421 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9372026952319524274228) (lf 2113542) (lf 2113542)) (node (lf 105015642841239) (lf 1062930883167813644) (lf 105015642841239) (lf 105015642841239)) (node (lf 137453719216338) (lf 1062940782531280932) (lf 137453719216338) (lf 137453719216338)) (lf 3391797)) (node (node (lf 116558702772373) (lf 141298250317836) (lf 116558702772373) (lf 116558702772373)) (node (lf 8523341883) (lf 108861583425550) (lf 8523341883) (lf 8523341883)) (node (lf 15369543845) (lf 7748515314347014651954) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 52228882915343) (lf 141301337702426) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125705) (lf 137447141703694) (lf 119310502125705) (lf 119310502125705)) (lf 135805995245751) (lf 9298077831044803428376)) (node (node (lf 130304812884133) (lf 675614712372772872) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 1107993270539550742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260675) (lf 7527055295275178770462))) (node (node (node (lf 109961364504713) (lf 9372026955618059157562) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639529) (lf 4966268940) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 1126008769500626980) (lf 14832803997) (lf 14832803997)) (lf 3293509)) (node (node (lf 10256777044238889312262) (lf 88520752545806) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 516145) (lf 7784841230) (lf 516145) (lf 516145)) (node (lf 1639378441600868428) (lf 1062947376379822130) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539327)) (node (node (lf 1351717) (lf 17248600230) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 891810592686751764) (lf 42336231399437) (lf 42336231399437)) (lf 1702429936701104218) (lf 9371657643955939688476)) (node (node (lf 11879702697) (lf 747680010642571272) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415315) (lf 108862657298458) (lf 135804250415315) (lf 135804250415315)) (lf 3260685) (lf 9371783745845017919518))) (node (node (node (lf 43432789794823) (lf 9372026966613175435342) (lf 43432789794823) (lf 43432789794823)) (node (lf 67623924949019) (lf 115459861659660) (lf 67623924949019) (lf 67623924949019)) (node (lf 17114587351) (lf 97867675893810) (lf 17114587351) (lf 17114587351)) (lf 3342675)) (node (node (lf 101715094462613) (lf 141298385453076) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515681) (lf 16510140430) (lf 1515681) (lf 1515681)) (node (lf 17114734799) (lf 1126035159927177284) (lf 17114734799) (lf 17114734799)) (lf 8043564121643404345360)) (node (node (lf 1384489) (lf 141300398456900) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 1062930883705405460) (lf 5436448785) (lf 5436448785)) (lf 68727732084829) (lf 7379535384781250838556)) (node (node (lf 133603213615283) (lf 1062940780652232712) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 108863596937242) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408153) (lf 8855247895680004816936))) (node (node (node (lf 82209907429036952849072136) (lf 88519812956168) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 115462009143308) (lf 8389107765) (lf 8389107765)) (node (lf 2105567) (lf 129753513033802) (lf 2105567) (lf 2105567)) (lf 3309933)) (node (node (lf 33537051025429) (lf 88520753315862) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276964864197) (lf 115462009143310) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16846315731) (lf 135254024028242) (lf 16846315731) (lf 16846315731)) (lf 6198817661073102192664)) (node (node (lf 1433773) (lf 1126015366369067090) (lf 1433773) (lf 1433773)) (node (lf 185823505596499) (lf 882796796496609302) (lf 185823505596499) (lf 185823505596499)) (lf 17114816703) (lf 8043735265026314502172)) (node (node (lf 103915996995749) (lf 945830694042025992) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564270233) (lf 137452242026522) (lf 14564270233) (lf 14564270233)) (lf 3178789) (lf 8043699245025388494892)))) (node (node (node (node (lf 1122313) (lf 8043681238323460374586) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 91269531615244) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 891810593760493604) (lf 6241869853) (lf 6241869853)) (lf 3506491)) (node (node (lf 1237015) (lf 107762944606220) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 801723200399654926) (lf 8523341855) (lf 8523341855)) (node (lf 925737) (lf 1062958375656849458) (lf 925737) (lf 925737)) (lf 3309947)) (node (node (lf 122056529404054) (lf 16510099482) (lf 122056529404054) (lf 122056529404054)) (node (lf 7969930299079227113608) (lf 7748308132271480815636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117028513516011702) (lf 6346391615862070296604)) (node (node (lf 11879702695) (lf 882780298318823432) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 108861718429718) (lf 121510330785989) (lf 121510330785989)) (lf 3350935) (lf 9297969747952281223198))) (node (node (node (lf 24740957921293) (lf 9298140907827865796680) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 91270471254028) (lf 12416639129) (lf 12416639129)) (node (lf 6376087631) (lf 1125990074983989284) (lf 6376087631) (lf 6376087631)) (lf 3244363)) (node (node (lf 118209782161559) (lf 17248337934) (lf 118209782161559) (lf 118209782161559)) (node (lf 466993) (lf 108862657298446) (lf 466993) (lf 466993)) (node (lf 132507057823917) (lf 1062958376864809028) (lf 132507057823917) (lf 132507057823917)) (lf 5829873768000938803216)) (node (node (lf 99517413531813) (lf 17248338036) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 801722105317441556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204713140443) (lf 7527046286976412385308)) (node (node (lf 11879686289) (lf 7748308125674411048968) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 135250936365082) (lf 122609976631495) (lf 122609976631495)) (lf 3244303) (lf 8043735266125826129950))) (node (node (node (lf 9961593105863934074886) (lf 9372026973210245202010) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 138001394393267) (lf 137450094542860) (lf 138001394393267) (lf 138001394393267)) (node (lf 17114587295) (lf 107763280199748) (lf 17114587295) (lf 17114587295)) (lf 3424599)) (node (node (lf 7969822190145161576584) (lf 141297177231380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105505) (lf 97861501337614) (lf 2105505) (lf 2105505)) (node (lf 17047617742) (lf 137452242026570) (lf 17047617742) (lf 17047617742)) (lf 7527109330774125920272)) (node (node (lf 92919941079177) (lf 115462009790546) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 82468338352150) (lf 14027448521) (lf 14027448521)) (lf 114852675792889672121417788) (lf 8043618171436002656284)) (node (node (lf 133053390700723) (lf 891810591881445384) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120901717) (lf 135251876003866) (lf 8120901717) (lf 8120901717)) (lf 3195163) (lf 8043618178033072422952))) (node (node (node (lf 936845490254913672) (lf 88519813054472) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107381) (lf 7785234444) (lf 12685107381) (lf 12685107381)) (node (lf 2105565) (lf 1062964971921309778) (lf 2105565) (lf 2105565)) (lf 3506545)) (node (node (lf 85837127663781805736280084) (lf 1125988427595989014) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554316997) (lf 115454224449550) (lf 125358554316997) (lf 125358554316997)) (lf 68727597867093) (lf 9297870665461944008728)) (node (node (lf 1417261) (lf 1157562559026380908) (lf 1417261) (lf 1417261)) (node (lf 133055269994707) (lf 91269532385302) (lf 133055269994707) (lf 133055269994707)) (lf 2105473) (lf 9298140883638609985564)) (node (node (lf 103915996881045) (lf 90162369511436) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 16509386778) (lf 52232909840411) (lf 52232909840411)) (lf 3326245) (lf 9372080991117006307372)))) (node (node (node (node (lf 40133852274697) (lf 8043708259921224646714) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 945838390622994444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 882795691884707876) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 47830433718279) (lf 115459526115340) (lf 47830433718279) (lf 47830433718279)) (node (lf 17114325179) (lf 945838390622994446) (lf 17114325179) (lf 17114325179)) (node (lf 8121098313) (lf 945853783786209330) (lf 8121098313) (lf 8121098313)) (lf 3441021)) (node (node (lf 270367) (lf 90170758610980) (lf 270367) (lf 270367)) (node (lf 1486237360290627659) (lf 882796796362391572) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13872528070710125068344) (lf 6862900449926877265948)) (node (node (lf 1433767) (lf 74774575431688) (lf 1433767) (lf 1433767)) (node (lf 121510330671253) (lf 82471157317654) (lf 121510330671253) (lf 121510330671253)) (lf 3514795) (lf 7379535385880762466334))) (node (node (node (lf 1206988891270283277) (lf 8855419052257054507084) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622837) (lf 945846087204503564) (lf 16711622837) (lf 16711622837)) (node (lf 6376054815) (lf 1108015261711958052) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 963870386419859607) (lf 115459526115342) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 1125990074983677966) (lf 1564849) (lf 1564849)) (node (lf 139104127590605) (lf 945863679390859332) (lf 139104127590605) (lf 139104127590605)) (lf 7822122127965194256400)) (node (node (lf 98967590600869) (lf 141304022745210) (lf 98967590600869) (lf 98967590600869)) (node (lf 1062970472298815684) (lf 108861583867924) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 140204578660539) (lf 8043564128240474112028)) (node (node (lf 1466419) (lf 74771756957704) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 13288914970) (lf 135804116164759) (lf 135804116164759)) (lf 3490065) (lf 9298140884738121613342))) (node (node (node (lf 26939175854093) (lf 9372081028500401651824) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889723) (lf 945853783786012684) (lf 16845889723) (lf 16845889723)) (node (lf 761945) (lf 1126007670123216964) (lf 761945) (lf 761945)) (lf 3408225)) (node (node (lf 50031738724379) (lf 91270270861334) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857270853) (lf 1125997771565187086) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7584194641) (lf 129755660583020) (lf 7584194641) (lf 7584194641)) (lf 9371864802941729341456)) (node (node (lf 101716168319113) (lf 141301337702474) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432081) (lf 747687708163604502) (lf 14027432081) (lf 14027432081)) (lf 1153060609606779068) (lf 9371783744745506291740)) (node (node (lf 29140480991253) (lf 882780298721918984) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384981) (lf 945863679390810138) (lf 14564384981) (lf 14564384981)) (lf 3326235) (lf 9298077839840896450600))) (node (node (node (lf 46731190542357) (lf 141296371925000) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 135254023749644) (lf 12685058221) (lf 12685058221)) (node (lf 1777825) (lf 129753513099372) (lf 1777825) (lf 1777825)) (lf 3309941)) (node (node (lf 120957017759892) (lf 11141390362) (lf 120957017759892) (lf 120957017759892)) (node (lf 14362935495) (lf 137447141359630) (lf 14362935495) (lf 14362935495)) (lf 1675407239156768852) (lf 7822230218754297856024)) (node (node (lf 11068532865974057410572) (lf 91268592009224) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 48933972369477) (lf 891810592820969494) (lf 48933972369477) (lf 48933972369477)) (lf 1056881) (lf 6715371534432717832222)) (node (node (lf 1499191) (lf 13287669772) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 16509730842) (lf 67626072694811) (lf 67626072694811)) (lf 3522861) (lf 9372026949020989390894)))) (node (node (node (node (lf 110511187435657) (lf 9150566947541339553850) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639543) (lf 1125982378402168844) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 945864784405479460) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 47832447049751) (lf 17247928332) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 107756703137806) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930637) (lf 8707809056576439468082) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)) (node (node (lf 1319071) (lf 1157562554194542628) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 91269398167572) (lf 1679437) (lf 1679437)) (lf 69827377979483) (lf 8043492070646436053020)) (node (node (lf 3288702993) (lf 7231790284410349322248) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 135249997496342) (lf 1761367) (lf 1761367)) (lf 3293449) (lf 8043618172535514284062))) (node (node (node (lf 17043571204103) (lf 9372026965513663807564) (lf 17043571204103) (lf 17043571204103)) (node (lf 1531963) (lf 97867675353100) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 108863597887538) (lf 14967070927) (lf 14967070927)) (lf 3162451)) (node (node (lf 84628054252200188107210772) (lf 725162013311025172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 11140677646) (lf 1548465) (lf 1548465)) (node (lf 1135039063399366828) (lf 1108000970208067652) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 7526983229984559317008)) (node (node (lf 100617059377319) (lf 1157562555134066738) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448519) (lf 1126008768426885140) (lf 14027448519) (lf 14027448519)) (lf 1135045111048782010) (lf 9150395794262824747036)) (node (node (lf 168229171789875) (lf 882796795557085192) (lf 168229171789875) (lf 168229171789875)) (node (lf 9076798002144061571270) (lf 11141021722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326229) (lf 9298275992726942973982))) (node (node (node (lf 26939175837705) (lf 10805583898) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124077) (lf 108864805044236) (lf 4094124077) (lf 4094124077)) (node (lf 106390194915959185433296928) (lf 13288915060) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 1270064576834273307) (lf 108862456905750) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178126521466949) (lf 107759924707342) (lf 178126521466949) (lf 178126521466949)) (node (lf 1153054011597390000) (lf 135254023749706) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 5829873772398985314328)) (node (node (lf 828755251310133384) (lf 137449758998602) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728595) (lf 738672810045767702) (lf 1728595) (lf 1728595)) (lf 14093889002893577273406) (lf 8043699236229295472668)) (node (node (lf 93091568025198314593337380) (lf 9224254817156718952456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 13288161306) (lf 14564368585) (lf 14564368585)) (lf 3490077) (lf 9150666016837537234984))) (node (node (node (lf 1243039680132513813) (lf 141297310679052) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091053) (lf 16509730828) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 137450094542964) (lf 1990885) (lf 1990885)) (lf 3424633)) (node (node (lf 17044242358287) (lf 13288874010) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 1126015363751493646) (lf 114912455614661) (lf 114912455614661)) (lf 140204444672243) (lf 7527109335172172431384)) (node (node (lf 12684992677) (lf 1062924286097981448) (lf 12684992677) (lf 12684992677)) (node (lf 64327135158341) (lf 1107983374934753302) (lf 64327135158341) (lf 64327135158341)) (lf 2105585) (lf 6862963501421172195358)) (node (node (lf 101717107859607) (lf 16508895244) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967399051474) (lf 882796797436133412) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227955) (lf 9150485879449511854132))))) (node (node (node (node (node (lf 1006706695) (lf 8043618185729653817398) (lf 1006706695) (lf 1006706695)) (node (lf 100617327796375) (lf 81371645247500) (lf 100617327796375) (lf 100617327796375)) (node (lf 137453853434066) (lf 91270471909412) (lf 137453853434066) (lf 137453853434066)) (lf 3424565)) (node (node (lf 116560313385109) (lf 11141390348) (lf 116560313385109) (lf 116560313385109)) (node (lf 4228309023) (lf 81368826675214) (lf 4228309023) (lf 4228309023)) (node (lf 129757741613220) (lf 1107993272418598962) (lf 129757741613220) (lf 129757741613220)) (lf 3219847)) (node (node (lf 52231030431771) (lf 129753177489434) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912455598217) (lf 137455463251982) (lf 114912455598217) (lf 114912455598217)) (lf 140204310192311) (lf 9371864807339775852568)) (node (node (lf 1062952877965025444) (lf 74768535633928) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102762974726248130400518164) (lf 9224254824853300346902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293443) (lf 8043564129339985739806))) (node (node (node (lf 109962438246537) (lf 9298276008120105762874) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639513) (lf 129749620047884) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 945846087204814884) (lf 16980353229) (lf 16980353229)) (lf 3342661)) (node (node (lf 10256777044239291965446) (lf 10804740110) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056831) (lf 16508993550) (lf 1056831) (lf 1056831)) (node (lf 1639371844329504812) (lf 135251876544562) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 7526956208386795044880)) (node (node (lf 160531650773029) (lf 17248337994) (lf 160531650773029) (lf 160531650773029)) (node (lf 59928551710733) (lf 801722102498869268) (lf 59928551710733) (lf 59928551710733)) (lf 1702428837122097210) (lf 6862945485923151052828)) (node (node (lf 11879702673) (lf 6567716504954852261896) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 90164919828506) (lf 119311441748119) (lf 119311441748119)) (lf 3293453) (lf 8043681222930297585694))) (node (node (node (lf 43433863667727) (lf 9372026969911710318676) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091634) (lf 129753513033740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038111) (lf 135251876954162) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 101715094446217) (lf 108862456889364) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105529) (lf 137450094542862) (lf 2105529) (lf 2105529)) (node (lf 17114734767) (lf 115462009143370) (lf 17114734767) (lf 17114734767)) (lf 7822230214356251344912)) (node (node (lf 2751766537) (lf 141303754555460) (lf 2751766537) (lf 2751766537)) (node (lf 5436416017) (lf 91269531648022) (lf 5436416017) (lf 5436416017)) (lf 68727732084797) (lf 7527109337371195686940)) (node (node (lf 102266796671155) (lf 91268592861192) (lf 102266796671155) (lf 102266796671155)) (node (lf 9076798001593970114710) (lf 97861501337626) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537) (lf 9150395800859894513704))) (node (node (node (lf 82209907429036952849055752) (lf 725160912994074632) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 129755660517388) (lf 4094009373) (lf 4094009373)) (node (lf 1826977) (lf 11141021770) (lf 1826977) (lf 1826977)) (lf 3285391)) (node (node (lf 51129237069845) (lf 141297311449110) (lf 51129237069845) (lf 51129237069845)) (node (lf 116561924391109) (lf 13288505358) (lf 116561924391109) (lf 116561924391109)) (node (lf 16846315699) (lf 1126035160866701394) (lf 16846315699) (lf 16846315699)) (lf 6862900447727854010392)) (node (node (lf 1532077) (lf 1157562557281550418) (lf 1532077) (lf 1532077)) (node (lf 120410953392339) (lf 108862792450070) (lf 120410953392339) (lf 120410953392339)) (lf 17114783967) (lf 8043744272225569259548)) (node (node (lf 103915996995733) (lf 74774575923208) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711884953) (lf 115454224449562) (lf 16711884953) (lf 16711884953)) (lf 3195173) (lf 9298077842039919706156)))) (node (node (node (node (lf 13745036271623) (lf 9298059835337991585850) (lf 13745036271623) (lf 13745036271623)) (node (lf 135802505322663) (lf 801723200399654924) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 801730898591891492) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 17044108140551) (lf 141300398063628) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819325111) (lf 882787994900283406) (lf 12819325111) (lf 12819325111)) (node (lf 991305) (lf 108863597477938) (lf 991305) (lf 991305)) (lf 3375485)) (node (node (lf 999903581619609750) (lf 137449758998554) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 972891882211819656) (lf 81368826724372) (lf 972891882211819656) (lf 972891882211819656)) (lf 1144050661371592886) (lf 6420178592157042720796)) (node (node (lf 1450159) (lf 108860778070024) (lf 1450159) (lf 1450159)) (node (lf 121510330785941) (lf 135253219000342) (lf 121510330785941) (lf 121510330785941)) (lf 3416479) (lf 6863008537417445982238))) (node (node (node (lf 42333143965709) (lf 9371927884122838220872) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 801730896981164044) (lf 16711622839) (lf 16711622839)) (node (lf 8523604059) (lf 1108000968060583972) (lf 8523604059) (lf 8523604059)) (lf 3260747)) (node (node (lf 100066162573463) (lf 97867339808782) (lf 100066162573463) (lf 100066162573463)) (node (lf 1056817) (lf 90164919828494) (lf 1056817) (lf 1056817)) (node (lf 139104396091597) (lf 108864805437508) (lf 139104396091597) (lf 139104396091597)) (lf 6641530507245635469328)) (node (node (lf 125905692598437) (lf 16510140577) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960629957) (lf 891820488291549204) (lf 130306960629957) (lf 130306960629957)) (lf 139105067229403) (lf 8043555121041219354652)) (node (node (lf 11879653521) (lf 9224047651573859532808) (lf 11879653521) (lf 11879653521)) (node (lf 122609976631447) (lf 1125990074983677978) (lf 122609976631447) (lf 122609976631447)) (lf 3375377) (lf 8043744273325080887326))) (node (node (node (lf 9961593105864873598982) (lf 9298276025712291807322) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16845873339) (lf 882803388063301644) (lf 16845873339) (lf 16845873339)) (node (lf 778333) (lf 945863685028069444) (lf 778333) (lf 778333)) (lf 3539287)) (node (node (lf 7969822190145161560200) (lf 135250735955988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9445588753034933305504) (lf 945853783786012686) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17047617710) (lf 115462009421906) (lf 17047617710) (lf 17047617710)) (lf 8043618164838932889616)) (node (node (lf 97318121824393) (lf 13288874100) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 945838390623027222) (lf 16174948559) (lf 16174948559)) (lf 114852675792886373586534460) (lf 8855274910680699322396)) (node (node (lf 1482805) (lf 801715505429102600) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1125997771565187098) (lf 8120901705) (lf 8120901705)) (lf 3244315) (lf 9297996775047603634216))) (node (node (node (lf 936845490254913672) (lf 91268592181256) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107373) (lf 16509386764) (lf 12685107373) (lf 12685107373)) (node (lf 1810593) (lf 115459861938258) (lf 1810593) (lf 1810593)) (lf 3539313)) (node (node (lf 85837127663781805736280076) (lf 1157562553255018518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 129749620441102) (lf 118211393167559) (lf 118211393167559)) (lf 68727597867061) (lf 6715371531134182948888)) (node (node (lf 59926403915789) (lf 141304022384756) (lf 59926403915789) (lf 59926403915789)) (node (lf 133055538430163) (lf 135251071516694) (lf 133055538430163) (lf 133055538430163)) (lf 1056895) (lf 9371927859933582409756)) (node (node (lf 846777897163571364) (lf 11140186124) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 67626341195803) (lf 115456506216474) (lf 67626341195803) (lf 67626341195803)) (lf 3391789) (lf 8043591159733843034158)))) (node (node (node (node (lf 9740205152083120300038) (lf 8043735281518988918842) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9076653869361651925142) (lf 1062931982679457804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1107993271479074852) (lf 8389369885) (lf 8389369885)) (lf 3473729)) (node (node (lf 47832447000599) (lf 129753177489420) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 1062931982679457806) (lf 12819292335) (lf 12819292335)) (node (lf 8121098281) (lf 97864320106546) (lf 8121098281) (lf 8121098281)) (lf 3473789)) (node (node (lf 270365) (lf 141298250973220) (lf 270365) (lf 270365)) (node (lf 181424653697099) (lf 108862792433684) (lf 181424653697099) (lf 181424653697099)) (lf 1153058410315055288) (lf 7526983236581629083676)) (node (node (lf 1564847) (lf 135249057136648) (lf 1564847) (lf 1564847)) (node (lf 990910679573217476) (lf 135249997152278) (lf 990910679573217476) (lf 990910679573217476)) (lf 3547567) (lf 7527109338470707314718))) (node (node (node (lf 1207006483456327693) (lf 9150566957436944203852) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416524441) (lf 1062939679260966924) (lf 12416524441) (lf 12416524441)) (node (lf 6375989279) (lf 135250937020452) (lf 6375989279) (lf 6375989279)) (lf 3457357)) (node (node (lf 117659959279767) (lf 129753177489422) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564833) (lf 97867675353102) (lf 1564833) (lf 1564833)) (node (lf 139104127590573) (lf 107759924756548) (lf 139104127590573) (lf 139104127590573)) (lf 8043483056850111528976)) (node (node (lf 125355869667493) (lf 108863597846578) (lf 125355869667493) (lf 125355869667493)) (node (lf 1695823) (lf 945864783331737620) (lf 1695823) (lf 1695823)) (lf 1144052860663513306) (lf 6862999529118679597084)) (node (node (lf 32439284441139) (lf 747687707224080392) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804653068487) (lf 11140677658) (lf 135804653068487) (lf 135804653068487)) (lf 3522833) (lf 9371927861033094037534))) (node (node (node (lf 44531361898509) (lf 9372081032898448162936) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856947) (lf 1062947375842476044) (lf 16845856947) (lf 16845856947)) (node (lf 761937) (lf 13288915018) (lf 761937) (lf 761937)) (lf 3440993)) (node (node (lf 50031738740763) (lf 141298385469462) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 108864805044238) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 13577380161132188794928) (lf 16510402676) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7822347307946563190800)) (node (node (lf 6789194545579406164104) (lf 129753177489482) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 891802896239460374) (lf 16174948553) (lf 16174948553)) (lf 9445872513899808129212) (lf 8043681221830785957916)) (node (node (lf 64324987412517) (lf 7748515291257270468616) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 107759924707354) (lf 14564384969) (lf 14564384969)) (lf 3391773) (lf 9371864816135868874792))) (node (node (node (lf 46732801155093) (lf 1157562552315494408) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 1126015363751493644) (lf 12685058205) (lf 12685058205)) (node (lf 2105553) (lf 135255769268332) (lf 2105553) (lf 2105553)) (lf 3342709)) (node (node (lf 120958896832669) (lf 17248337946) (lf 120958896832669) (lf 120958896832669)) (node (lf 14362984647) (lf 1062964968028782606) (lf 14362984647) (lf 14362984647)) (lf 1675407239156768820) (lf 9150395792063801491480)) (node (node (lf 90673421238059478307602444) (lf 108860778053640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610195) (lf 801723202010497046) (lf 64327403610195) (lf 64327403610195)) (lf 2105599) (lf 7379454321087469649950)) (node (node (lf 1396149973103861782) (lf 115454223958028) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 67626072629275) (lf 137447141703706) (lf 67626072629275) (lf 67626072629275)) (lf 3506479) (lf 7822257255745224917044)))) (node (node (node (node (lf 110512261177481) (lf 9298140900131284402234) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 90162369609740) (lf 3825639449) (lf 3825639449)) (node (lf 14832853149) (lf 1062958374717325348) (lf 14832853149) (lf 14832853149)) (lf 3178821)) (node (node (lf 47832446984199) (lf 137449758998540) (lf 47832446984199) (lf 47832446984199)) (node (lf 9371806279240076607646) (lf 13287768078) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68727060930605) (lf 945853786067976242) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 1319069) (lf 97867676262450) (lf 1319069) (lf 1319069)) (node (lf 44535388921925) (lf 135251071500308) (lf 44535388921925) (lf 44535388921925)) (lf 69827377979451) (lf 8855148809891132719132)) (node (node (lf 3288670225) (lf 891794099206782984) (lf 3288670225) (lf 3288670225)) (node (lf 12617996333166656897046) (lf 1126035156840169494) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3326217) (lf 8855274911780210950174))) (node (node (node (lf 25840603766799) (lf 9298276018015710412876) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232283) (lf 107763280150540) (lf 67624059232283) (lf 67624059232283)) (node (lf 17114587355) (lf 97867675549746) (lf 17114587355) (lf 17114587355)) (lf 3227987)) (node (node (lf 84628054252200188107210760) (lf 88520618360852) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 115459861659662) (lf 1548449) (lf 1548449)) (node (lf 1080994217999302828) (lf 9224317900536851087428) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 8043492064049366286352)) (node (node (lf 11678318759) (lf 107762944655428) (lf 11678318759) (lf 11678318759)) (node (lf 14966972615) (lf 945837291111792660) (lf 14966972615) (lf 14966972615)) (lf 1144052310303523002) (lf 9297969746852769595420)) (node (node (lf 168229171806259) (lf 108862792335368) (lf 168229171806259) (lf 168229171806259)) (node (lf 8191327264458147414166) (lf 16510140442) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543) (lf 9372062969021915398174))) (node (node (node (lf 44533509398537) (lf 10805583946) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124061) (lf 1062957271447273484) (lf 4094124061) (lf 4094124061)) (node (lf 1827037) (lf 16510402726) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 1270064576834289691) (lf 88520752971798) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 117111747322053) (lf 135253084110862) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846348531) (lf 129750157590602) (lf 16846348531) (lf 16846348531)) (lf 6641530511643681980440)) (node (node (lf 828759099802173576) (lf 141304022384714) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 50033618231379) (lf 1107975678353244182) (lf 50033618231379) (lf 50033618231379)) (lf 14093889002893577273406) (lf 9298077833243826683932)) (node (node (lf 93091568025198314593222676) (lf 108860778561544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 115462009143322) (lf 16711885013) (lf 16711885013)) (lf 3359007) (lf 9372026945722454507560))) (node (node (node (lf 117110136316053) (lf 10804740108) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341815) (lf 137447141703692) (lf 4228341815) (lf 4228341815)) (node (lf 1982692) (lf 137455463612538) (lf 1982692) (lf 1982692)) (lf 3449251)) (node (node (lf 34636696870935) (lf 10805133338) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125765) (lf 135255768793102) (lf 119310502125765) (lf 119310502125765)) (lf 140204444672215) (lf 8043618169236979400728)) (node (node (lf 15906218149) (lf 74774575415304) (lf 15906218149) (lf 15906218149)) (node (lf 46734814781461) (lf 9224173760060007530518) (lf 46734814781461) (lf 46734814781461)) (lf 3162371) (lf 7527046288075924013086)) (node (node (lf 135802102669479) (lf 738671705165299724) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060556427474) (lf 108862792564772) (lf 122060556427474) (lf 122060556427474)) (lf 3277107) (lf 7822338320538517733428))))) (node (node (node (node (node (lf 1543577607) (lf 9372026953419035902006) (lf 1543577607) (lf 1543577607)) (node (lf 135801968418983) (lf 135249862492172) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869901) (lf 135251071631396) (lf 6241869901) (lf 6241869901)) (lf 3506487)) (node (node (lf 116560313417877) (lf 17248337932) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228243487) (lf 738672804676943886) (lf 4228243487) (lf 4228243487)) (node (lf 991345) (lf 108863597133874) (lf 991345) (lf 991345)) (lf 3244411)) (node (node (lf 86441664369572614550798350) (lf 141303082745882) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502109321) (lf 891795199523733524) (lf 119310502109321) (lf 119310502109321)) (lf 1144050661371822294) (lf 9372026936926361485336)) (node (node (lf 1433647) (lf 91268592025608) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 108861718085654) (lf 119311307530437) (lf 119311307530437)) (lf 3318163) (lf 7822230222052832739358))) (node (node (node (lf 109962438312073) (lf 9372062984415078187066) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639157) (lf 7784841228) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 90167738712100) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 100615985504407) (lf 90170758299662) (lf 100615985504407) (lf 100615985504407)) (node (lf 499769) (lf 91270471254030) (lf 499769) (lf 499769)) (node (lf 1639378441399271468) (lf 1125997771565727794) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7600743184681767469072)) (node (node (lf 160532187643941) (lf 141303083221100) (lf 160532187643941) (lf 160532187643941)) (node (lf 59928551661581) (lf 7748434233061047418900) (lf 59928551661581) (lf 59928551661581)) (lf 1702429936633724986) (lf 8043537106642709839900)) (node (node (lf 16174686383) (lf 891795198718427144) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 945846087204503578) (lf 135804250415303) (lf 135804250415303)) (lf 3326221) (lf 8043699237328807100446))) (node (node (node (lf 9961448981879765196806) (lf 9372026971011221946454) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11585104751533025091610) (lf 11141021708) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587343) (lf 1125997774518566962) (lf 17114587343) (lf 17114587343)) (lf 3424597)) (node (node (lf 119307280490633) (lf 88520618754068) (lf 119307280490633) (lf 119307280490633)) (node (lf 1450145) (lf 882803388063301646) (lf 1450145) (lf 1450145)) (node (lf 16174932143) (lf 13288505418) (lf 16174932143) (lf 16174932143)) (lf 8043591143241168617488)) (node (node (lf 97318121824421) (lf 1126007669787672644) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965201) (lf 882787994900316182) (lf 7583965201) (lf 7583965201)) (lf 68727732019261) (lf 7600896313666168111132)) (node (node (lf 133053122248883) (lf 135251071401992) (lf 133053122248883) (lf 133053122248883)) (node (lf 8120901719) (lf 945853783786012698) (lf 8120901719) (lf 8120901719)) (lf 3490073) (lf 7379517376979811090472))) (node (node (node (lf 114359947894920) (lf 1157506477221642248) (lf 114359947894920) (lf 114359947894920)) (node (lf 8389107757) (lf 13288505356) (lf 8389107757) (lf 8389107757)) (node (lf 1810649) (lf 16510140490) (lf 1810649) (lf 1810649)) (lf 3457393)) (node (node (lf 33537051025421) (lf 135250735972374) (lf 33537051025421) (lf 33537051025421)) (node (lf 125358017413317) (lf 16510402574) (lf 125358017413317) (lf 125358017413317)) (node (lf 16309182643) (lf 137455463252084) (lf 16309182643) (lf 16309182643)) (lf 7526983234382605828120)) (node (node (lf 1532079) (lf 141303082811500) (lf 1532079) (lf 1532079)) (node (lf 133605361377491) (lf 91269532041238) (lf 133605361377491) (lf 133605361377491)) (lf 17114783935) (lf 8855419025868775440412)) (node (node (lf 99517816152213) (lf 1125974681821200392) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 129749620441114) (lf 1794139) (lf 1794139)) (lf 3260709) (lf 9371864818334892130348)))) (node (node (node (node (lf 22541666164743) (lf 9371846811632964010042) (lf 22541666164743) (lf 22541666164743)) (node (lf 135801968320663) (lf 882787994900283404) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 7748434241857140441124) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 30238650343447) (lf 10805133324) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325103) (lf 108861717659662) (lf 12819325103) (lf 12819325103)) (node (lf 991273) (lf 135253219229746) (lf 991273) (lf 991273)) (lf 3391869)) (node (node (lf 122058542678175) (lf 141304022384666) (lf 122058542678175) (lf 122058542678175)) (node (lf 972891882211803272) (lf 747687708029386772) (lf 972891882211803272) (lf 972891882211803272)) (lf 1144050111280234678) (lf 6641539521041959993372)) (node (node (lf 11879702695) (lf 74771756859400) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1126008768561102870) (lf 117112149942421) (lf 117112149942421)) (lf 3449251) (lf 8043600158137004769310))) (node (node (node (lf 42334217707533) (lf 9372026963314640552008) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 882795691481792524) (lf 12416622761) (lf 12416622761)) (node (lf 6376087583) (lf 9224317882944665042980) (lf 6376087583) (lf 6376087583)) (lf 3293515)) (node (node (lf 117658348617879) (lf 107762944606222) (lf 117658348617879) (lf 117658348617879)) (node (lf 96718788214909369626001440) (lf 945846087204503566) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104396091565) (lf 135253219377220) (lf 139104396091565) (lf 139104396091565)) (lf 6862891436130552741904)) (node (node (lf 125906229469349) (lf 17248993446) (lf 125906229469349) (lf 125906229469349)) (node (lf 120960239378628) (lf 882786895791685652) (lf 120960239378628) (lf 120960239378628)) (lf 139105067032763) (lf 9297933718055750565916)) (node (node (lf 16174686377) (lf 91268592123912) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 97867675353114) (lf 135804116164807) (lf 135804116164807)) (lf 3440913) (lf 8855419026968287068190))) (node (node (node (lf 1187857) (lf 9372063002007264231514) (lf 1187857) (lf 1187857)) (node (lf 12819325107) (lf 108863596937228) (lf 12819325107) (lf 12819325107)) (node (lf 778329) (lf 107763280543812) (lf 778329) (lf 778329)) (lf 3318163)) (node (node (lf 32437673631771) (lf 88520752578582) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 97864319909902) (lf 1613893) (lf 1613893)) (node (lf 16107815086) (lf 135254024699986) (lf 16107815086) (lf 16107815086)) (lf 8043699229632225706000)) (node (node (lf 101716168335497) (lf 16510402721) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 82471156924438) (lf 14027448465) (lf 14027448465)) (lf 139105067180253) (lf 9150422815860589019164)) (node (node (lf 31339638579237) (lf 1107983373995229192) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 108864805044250) (lf 5973286937) (lf 5973286937)) (lf 3277083) (lf 9371783751342576058408))) (node (node (node (lf 1220629) (lf 91270270746632) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 1062964968028782604) (lf 12685107357) (lf 12685107357)) (node (lf 1777873) (lf 135254024437842) (lf 1777873) (lf 1777873)) (lf 3178869)) (node (node (lf 85837127663781805736230924) (lf 90170758299674) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570236615) (lf 7785234446) (lf 117661570236615) (lf 117661570236615)) (lf 66528305913909) (lf 7379454317788934766616)) (node (node (lf 59927477723149) (lf 675614712372756488) (lf 59927477723149) (lf 59927477723149)) (node (lf 133055538446547) (lf 1125991176375058454) (lf 133055538446547) (lf 133055538446547)) (lf 1056893) (lf 9372026939125384740892)) (node (node (lf 846777897163571348) (lf 97859890429964) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 67626072694859) (lf 135254023749658) (lf 67626072694859) (lf 67626072694859)) (lf 3457325) (lf 8043618181331607306286)))) (node (node (node (node (lf 9740205152083657170950) (lf 8043744288718243676218) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9076653869361651826838) (lf 82471156891660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 9224254832549881741348) (lf 14832853205) (lf 14832853205)) (lf 3506497)) (node (node (lf 30238650327047) (lf 141303082745868) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292319) (lf 82471156891662) (lf 12819292319) (lf 12819292319)) (node (lf 8120770601) (lf 135251876200498) (lf 8120770601) (lf 8120770601)) (lf 3506557)) (node (node (lf 270361) (lf 141303754293284) (lf 270361) (lf 270361)) (node (lf 181425459003467) (lf 91269397823508) (lf 181425459003467) (lf 181425459003467)) (lf 140754200232120) (lf 7600770212876601507868)) (node (node (lf 12819226791) (lf 5534689829625983565832) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 1108000967121059862) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178761) (lf 7600896314765679738910))) (node (node (node (lf 1207006484530069517) (lf 9298140910026889052236) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622825) (lf 90167738400780) (lf 16711622825) (lf 16711622825)) (node (lf 8523603999) (lf 1126035157779693604) (lf 8523603999) (lf 8523603999)) (lf 3490125)) (node (node (lf 1253401) (lf 10805477390) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 107763280150542) (lf 2105535) (lf 2105535)) (node (lf 139104127393965) (lf 135253084160068) (lf 139104127393965) (lf 139104127393965)) (lf 6346391609265000529936)) (node (node (lf 125356406538405) (lf 97867340005426) (lf 125356406538405) (lf 125356406538405)) (node (lf 52232104534031) (lf 108861584211988) (lf 52232104534031) (lf 52232104534031)) (lf 1144052860663513274) (lf 7822230220953321111580)) (node (node (lf 1378133375436881971) (lf 891802895299936264) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609976533143) (lf 115459861659674) (lf 122609976533143) (lf 122609976533143)) (lf 3178773) (lf 9298239963929923944478))) (node (node (node (lf 26939175854089) (lf 10805583884) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261234) (lf 97864319909900) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1056857) (lf 115462009831506) (lf 1056857) (lf 1056857)) (lf 3473761)) (node (node (lf 1270046982769180699) (lf 801729254424723478) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 178125984563269) (lf 107757106135054) (lf 178125984563269) (lf 178125984563269)) (node (lf 16175177937) (lf 137452242026612) (lf 16175177937) (lf 16175177937)) (lf 8043708236831480463376)) (node (node (lf 828759099802173604) (lf 10805477450) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399313) (lf 738672807227195414) (lf 14027399313) (lf 14027399313)) (lf 1153060608667254972) (lf 7600977378459460927516)) (node (node (lf 64324987412501) (lf 8707745983091911983112) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 135253084110874) (lf 16711885015) (lf 16711885015)) (lf 3440925) (lf 9298140890235679752232))) (node (node (node (lf 46732801187861) (lf 10804641804) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 129750157590540) (lf 16980091061) (lf 16980091061)) (node (lf 1712289) (lf 1126029660355772524) (lf 1712289) (lf 1712289)) (lf 3252619)) (node (node (lf 990895282853224596) (lf 97867339808794) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1646665) (lf 115456506216462) (lf 1646665) (lf 1646665)) (lf 1675405039931916340) (lf 9297969744653746339864)) (node (node (lf 11879686309) (lf 74771756843016) (lf 11879686309) (lf 11879686309)) (node (lf 51132995625029) (lf 7748434234160559046678) (lf 51132995625029) (lf 51132995625029)) (lf 2105597) (lf 7895963155152276619294)) (node (node (lf 101717107957927) (lf 129749619949580) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 137455463251994) (lf 138003542139091) (lf 138003542139091)) (lf 3162419) (lf 8043618184630142189620)))) (node (node (node (node (lf 110512261243017) (lf 9371927876426256826426) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 11140284428) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 108862657953828) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 10256632915856673923078) (lf 141304022384652) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 516157) (lf 4966268942) (lf 516157) (lf 516157)) (node (lf 62129722466349) (lf 1108000969000108082) (lf 62129722466349) (lf 62129722466349)) (lf 3473791)) (node (node (lf 1319065) (lf 107763280912452) (lf 1319065) (lf 1319065)) (node (lf 59928820162635) (lf 1125991176240840724) (lf 59928820162635) (lf 59928820162635)) (lf 68727731871803) (lf 9150296715071022415900)) (node (node (lf 7583703057) (lf 666607516607741960) (lf 7583703057) (lf 7583703057)) (node (lf 1540282755513507862) (lf 91270471254042) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3178765) (lf 9150422816960100646942))) (node (node (node (lf 43432789811215) (lf 9372062994310682837068) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450035) (lf 13288914956) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967070879) (lf 945853789423419442) (lf 14967070879) (lf 14967070879)) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 738678859507204116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 129753513033742) (lf 2105533) (lf 2105533)) (node (lf 1135039063399170220) (lf 135253084504132) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 9297870661063897497616)) (node (node (lf 12215189671) (lf 1062957275004371012) (lf 12215189671) (lf 12215189671)) (node (lf 122059751022790) (lf 81371645689876) (lf 122059751022790) (lf 122059751022790)) (lf 2072701) (lf 6863008536317934354460)) (node (node (lf 102816619602099) (lf 91268592517128) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 137450094542874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277079) (lf 9372080983420424912926))) (node (node (node (lf 82208726765350394861289480) (lf 137449759055994) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8389107771) (lf 107759924707340) (lf 8389107771) (lf 8389107771)) (node (lf 1827033) (lf 137452242387066) (lf 1827033) (lf 1827033)) (lf 3178861)) (node (node (lf 1286173) (lf 945844442500841494) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1126007667169984526) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577880275) (lf 16509730890) (lf 16577880275) (lf 16577880275)) (lf 6862891440528599253016)) (node (node (lf 828759099802157192) (lf 141301337981010) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 185823237144659) (lf 9224110709665224228886) (lf 185823237144659) (lf 185823237144659)) (lf 1720445434923302974) (lf 9371864809538799108124)) (node (node (lf 101716973740197) (lf 108860778905608) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368537) (lf 13288505370) (lf 14564368537) (lf 14564368537)) (lf 3408159) (lf 7822230229749414133804))) (node (node (node (lf 117110136348821) (lf 17247191052) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341807) (lf 137455463251980) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 891820490304815154) (lf 15906676933) (lf 15906676933)) (lf 3506553)) (node (node (lf 52228882915351) (lf 17247584282) (lf 52228882915351) (lf 52228882915351)) (node (lf 110514274869385) (lf 1126029657402867726) (lf 110514274869385) (lf 110514274869385)) (lf 140204444672183) (lf 7822338305145354944536)) (node (node (lf 15906349229) (lf 135249057120264) (lf 15906349229) (lf 15906349229)) (node (lf 64327135158293) (lf 882787995303313430) (lf 64327135158293) (lf 64327135158293)) (lf 3195139) (lf 8043555122140730982430)) (node (node (lf 135802102669463) (lf 108861583425548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967399051474) (lf 91270471565348) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3309875) (lf 9371864822732938641460))))) (node (node (node (node (node (lf 1543626759) (lf 9372062982216054931510) (lf 1543626759) (lf 1543626759)) (node (lf 135801968418967) (lf 738672804676943884) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369947) (lf 1125991177314582564) (lf 8389369947) (lf 8389369947)) (lf 3359035)) (node (node (lf 954862087519273109) (lf 97867339808780) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341871) (lf 91269531615246) (lf 8523341871) (lf 8523341871)) (node (lf 925769) (lf 945864785345003570) (lf 925769) (lf 925769)) (lf 3277179)) (node (node (lf 86441664369572614550765582) (lf 10805477402) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 972891882211819716) (lf 675621312932266004) (lf 972891882211819716) (lf 972891882211819716)) (lf 1144050661371822262) (lf 6198817663272125448220)) (node (node (lf 1360121175547961358) (lf 801715503818194952) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 119311307530389) (lf 945864783465955350) (lf 119311307530389) (lf 119311307530389)) (lf 3326211) (lf 8043591150937750011934))) (node (node (node (lf 900812294652559497) (lf 9371864833728054919240) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639145) (lf 16508993548) (lf 12416639145) (lf 12416639145)) (node (lf 6376087639) (lf 135250936676388) (lf 6376087639) (lf 6376087639)) (lf 3195211)) (node (node (lf 118208171548823) (lf 11141390350) (lf 118208171548823) (lf 118208171548823)) (node (lf 499761) (lf 882795691481792526) (lf 499761) (lf 499761)) (node (lf 139104396091621) (lf 1126035158719217714) (lf 139104396091621) (lf 139104396091621)) (lf 7822104113566684741648)) (node (node (lf 160532187676709) (lf 11141390452) (lf 160532187676709) (lf 160532187676709)) (node (lf 100344827939109294114947084) (lf 8707664924895688933396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204713140467) (lf 6862963500321660567580)) (node (node (lf 11879686313) (lf 675614715862499336) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 90167738400794) (lf 119311441649815) (lf 119311441649815)) (lf 3211535) (lf 8043708244528061857822))) (node (node (node (lf 9961593097067841052678) (lf 9298239996915272777818) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12685107379) (lf 16510140428) (lf 12685107379) (lf 12685107379)) (node (lf 14966972575) (lf 108864805847108) (lf 14966972575) (lf 14966972575)) (lf 3359063)) (node (node (lf 7969822190145161576596) (lf 1062938032678469652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105521) (lf 108863596937230) (lf 2105521) (lf 2105521)) (node (lf 17114456239) (lf 16510402634) (lf 17114456239) (lf 17114456239)) (lf 7379517363785671557136)) (node (node (lf 101716168335525) (lf 1157562556342026308) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448525) (lf 108861717692438) (lf 14027448525) (lf 14027448525)) (lf 114852675792889672658288700) (lf 7896044218846057807900)) (node (node (lf 133053390684339) (lf 1125991175435534344) (lf 133053390684339) (lf 133053390684339)) (node (lf 5973401625) (lf 97864319909914) (lf 5973401625) (lf 5973401625)) (lf 3522841) (lf 7896026211044618059816))) (node (node (node (lf 114361021759633) (lf 725162012505718792) (lf 114361021759633) (lf 114361021759633)) (node (lf 8389107741) (lf 16510402572) (lf 8389107741) (lf 8389107741)) (node (lf 1810641) (lf 137450094542922) (lf 1810641) (lf 1810641)) (lf 3482023)) (node (node (lf 51129237069837) (lf 135249997602838) (lf 51129237069837) (lf 51129237069837)) (node (lf 125358554284229) (lf 137452242026510) (lf 125358554284229) (lf 125358554284229)) (lf 1126035163082014898) (lf 8043492068447412797464)) (node (node (lf 12483674284) (lf 1126029660020228204) (lf 12483674284) (lf 12483674284)) (node (lf 119861130461395) (lf 945847191279910934) (lf 119861130461395) (lf 119861130461395)) (lf 9445881521099733975230) (lf 9150566931048665137180)) (node (node (lf 101716973625493) (lf 1108000966181535752) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626206978075) (lf 7785234458) (lf 67626206978075) (lf 67626206978075)) (lf 3309861) (lf 9372026947921477763116)))) (node (node (node (node (lf 22541666230281) (lf 8043699252721969889338) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010591510958326464662) (lf 108861717659660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 891820489365291044) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 47830836387863) (lf 17247584268) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325087) (lf 82468338319374) (lf 12819325087) (lf 12819325087)) (node (lf 598057) (lf 1126008770440151090) (lf 598057) (lf 598057)) (lf 3416479)) (node (node (lf 1318945) (lf 91270472278052) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 891802896105242644) (lf 50033081294923) (lf 50033081294923)) (lf 2039929) (lf 6715326497336932417564)) (node (node (lf 12819226791) (lf 945830694041534472) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 945838390623420438) (lf 119311307415701) (lf 119311307415701)) (lf 3482023) (lf 9297978755151535980574))) (node (node (node (lf 42334217805837) (lf 9371900864724097204300) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 108862657298444) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 1062939679798427684) (lf 8523604055) (lf 8523604055)) (lf 3342667)) (node (node (lf 117659959230615) (lf 10805133326) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564861) (lf 135250936365070) (lf 1564861) (lf 1564861)) (node (lf 132507057627309) (lf 1126008771648110660) (lf 132507057627309) (lf 132507057627309)) (lf 7600761199080276983824)) (node (node (lf 125906229502117) (lf 137450094862458) (lf 125906229502117) (lf 125906229502117)) (node (lf 129757137731789) (lf 882786898610257940) (lf 129757137731789) (lf 129757137731789)) (lf 140204578857147) (lf 6862972507520915324956)) (node (node (lf 16174686353) (lf 108860778168328) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 107763280150554) (lf 118211661586583) (lf 118211661586583)) (lf 3457297) (lf 9150566932148176764958))) (node (node (node (lf 9346855575561) (lf 9372063014101892137072) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610995) (lf 97861501337612) (lf 138001528610995) (lf 138001528610995)) (node (lf 778321) (lf 135253084913732) (lf 778321) (lf 778321)) (lf 3375457)) (node (node (lf 50029859676187) (lf 738678859641421846) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 135251876003854) (lf 46734412161093) (lf 46734412161093)) (node (lf 17047339182) (lf 1126015368852095058) (lf 17047339182) (lf 17047339182)) (lf 9298077826646756917264)) (node (node (lf 97318121808009) (lf 115459526115402) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 135249996759062) (lf 14027432137) (lf 14027432137)) (lf 139105067180221) (lf 9297996768450533867548)) (node (node (lf 33538661834789) (lf 891820487486242824) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901657) (lf 107757106135066) (lf 8120901657) (lf 8120901657)) (lf 3293467) (lf 9371846801737359360040))) (node (node (node (lf 29139004497941) (lf 88519813791752) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 115456506216460) (lf 16980091067) (lf 16980091067)) (node (lf 2105561) (lf 1126015366704611410) (lf 2105561) (lf 2105561)) (lf 3277173)) (node (node (lf 103364831715476) (lf 141298250317850) (lf 103364831715476) (lf 103364831715476)) (node (lf 13826064583) (lf 16509386766) (lf 13826064583) (lf 13826064583)) (lf 68727329169461) (lf 7895963151853741735960)) (node (node (lf 11068316686594672459788) (lf 738665108095467528) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 7231925400095752077334) (lf 1744981) (lf 1744981)) (lf 1056889) (lf 9298275991627431346204)) (node (node (lf 846777897163456660) (lf 107756703039500) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 50033349713947) (lf 135255768793114) (lf 50033349713947) (lf 50033349713947)) (lf 3506477) (lf 8043708253324154880046)))) (node (node (node (node (lf 92919001391241) (lf 8855419042361449857082) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655833) (lf 135249996726284) (lf 3825655833) (lf 3825655833)) (node (lf 14832853197) (lf 108862657609764) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 47830836371463) (lf 10805477388) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325175) (lf 11140284430) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 1125997771565383730) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 270353) (lf 1125990077601628196) (lf 270353) (lf 270353)) (node (lf 181425459019851) (lf 945847191145693204) (lf 181425459019851) (lf 181425459019851)) (lf 2056315) (lf 7895918118056491204636)) (node (node (lf 3288719377) (lf 747678911130927112) (lf 3288719377) (lf 3288719377)) (node (lf 990910679573102740) (lf 9224317875248083648534) (lf 990910679573102740) (lf 990910679573102740)) (lf 3211529) (lf 7896044219945569435678))) (node (node (node (lf 1207006484530167821) (lf 9298239989218691383372) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622809) (lf 135250936365068) (lf 16711622809) (lf 16711622809)) (node (lf 14967070935) (lf 882803394640117810) (lf 14967070935) (lf 14967070935)) (lf 3359055)) (node (node (lf 13745439023113) (lf 137449758998542) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 13288914958) (lf 1548473) (lf 1548473)) (node (lf 1135039063399366860) (lf 1126007667170033732) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 6862900443329807499280)) (node (node (lf 125356406571173) (lf 945853789087875122) (lf 125356406571173) (lf 125356406571173)) (node (lf 1504253957957607438) (lf 135253218983956) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 1144052860663316666) (lf 8043591149838238384156)) (node (node (lf 168228903354419) (lf 1107975677413720072) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804116066455) (lf 129753513033754) (lf 135804116066455) (lf 135804116066455)) (lf 3277077) (lf 9372026940224896368670))) (node (node (node (lf 44531361898505) (lf 10805583886) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124085) (lf 135251876003852) (lf 4094124085) (lf 4094124085)) (node (lf 1056849) (lf 129755660992620) (lf 1056849) (lf 1056849)) (lf 3490145)) (node (node (lf 1270064574955225115) (lf 882794047717539862) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 178126521434181) (lf 945863679390810126) (lf 178126521434181) (lf 178126521434181)) (node (lf 16175177905) (lf 137455463874682) (lf 16175177905) (lf 16175177905)) (lf 9372026932528314974224)) (node (node (lf 792726454291169416) (lf 17247928394) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948497) (lf 7748371183765775745046) (lf 16174948497) (lf 16174948497)) (lf 2089087) (lf 7822338307344378200092)) (node (node (lf 64324987297813) (lf 882780301540491272) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 1126007667169984538) (lf 14564384921) (lf 14564384921)) (lf 3473693) (lf 9371927866530652176424))) (node (node (node (lf 1243039680132481045) (lf 88520752545804) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 135255768793100) (lf 12684992669) (lf 12684992669)) (node (lf 9445732885817342951584) (lf 16510140532) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408249)) (node (node (lf 1302559) (lf 107762944606234) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 135254023749646) (lf 4899512329) (lf 4899512329)) (lf 1675407238955171892) (lf 7379517368183718068248)) (node (node (lf 15906250925) (lf 945830694041518088) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045651) (lf 801723204829069334) (lf 64327672045651) (lf 64327672045651)) (lf 2105593) (lf 8043537107742221467678)) (node (node (lf 101717107957911) (lf 7784742924) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003676356819) (lf 801732004143317028) (lf 138003676356819) (lf 138003676356819)) (lf 3195187) (lf 8855337974269622157364)))) (node (node (node (node (lf 92369178460297) (lf 9298239979323086733370) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825541145) (lf 13287768076) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 135253219115044) (lf 16980353237) (lf 16980353237)) (lf 3260741)) (node (node (lf 10256777031044749778950) (lf 88520618311694) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 516153) (lf 115454224056334) (lf 516153) (lf 516153)) (node (lf 68726792233005) (lf 9224317890641246437426) (lf 68726792233005) (lf 68726792233005)) (lf 3506559)) (node (node (lf 1319057) (lf 13288915105) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 7231925398996240449556) (lf 59928551710789) (lf 59928551710789)) (lf 69827243499579) (lf 9297870667660967264284)) (node (node (lf 11879702701) (lf 675614712641273864) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 882795691481792538) (lf 119311441748167) (lf 119311441748167)) (lf 3244301) (lf 9297996769550045495326))) (node (node (node (lf 43433863553039) (lf 9372081008709192351820) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450011) (lf 11140677644) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038159) (lf 1062947379735265330) (lf 14967038159) (lf 14967038159)) (lf 3293523)) (node (node (lf 84122774184073) (lf 91270270844948) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515697) (lf 11141021710) (lf 1515697) (lf 1515697)) (node (lf 1135037413527748780) (lf 1126007667170377796) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 6715371526736136437776)) (node (node (lf 12215238823) (lf 107762944999492) (lf 12215238823) (lf 12215238823)) (node (lf 5436465169) (lf 135249862934548) (lf 5436465169) (lf 5436465169)) (lf 68727732084845) (lf 8043600157037493141532)) (node (node (lf 133602945179827) (lf 945847190340386824) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076770979996205891734) (lf 882803388063301658) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375385) (lf 7379508369780556333096))) (node (node (node (lf 82209907429036952849072140) (lf 141296371073032) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 135253084110860) (lf 4094074909) (lf 4094074909)) (node (lf 1827025) (lf 115459861659722) (lf 1827025) (lf 1827025)) (lf 3244397)) (node (node (lf 15944730714125) (lf 1062938032812687382) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 13288161294) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577880243) (lf 137447141703754) (lf 16577880243) (lf 16577880243)) (lf 8043483061248158040088)) (node (node (lf 12550791341) (lf 135254024396882) (lf 12550791341) (lf 12550791341)) (node (lf 185823505580115) (lf 801732003203792918) (lf 185823505580115) (lf 185823505580115)) (lf 17114816759) (lf 8043708243428550230044)) (node (node (lf 101716973740181) (lf 1126008767621578760) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885001) (lf 16510402586) (lf 16711885001) (lf 16711885001)) (lf 3490079) (lf 8043618180232095678508))) (node (node (node (lf 98966516727957) (lf 90170758299660) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228341791) (lf 91269397381134) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 882803388466102322) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 34636696870927) (lf 115459526115354) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614601) (lf 16509730830) (lf 114912455614601) (lf 114912455614601)) (lf 136905775308983) (lf 8043699234030272217112)) (node (node (lf 130304007577765) (lf 666607512983814152) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 7748515298953851863062) (lf 64327135043605) (lf 64327135043605)) (lf 3227907) (lf 6862972508620426952734)) (node (node (lf 105015642841255) (lf 945837291111350284) (lf 105015642841255) (lf 105015642841255)) (node (lf 137453853442267) (lf 945847192219435044) (lf 137453853442267) (lf 137453853442267)) (lf 3326259) (lf 9298113875234985246772))))))
set_option maxRecDepth 524288 in
private def p22421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32c2d980170dad16ce2bc85730332065c3f381610fe10f2e30785dd0b8215d42b9857910a2099c0898577109e15a423982c9058e13ac10e89430e0a16cc22683c50796211441688e3014e02a43db880505060ab403386d710f215e42b9846f05860a840cd80510fb6041c00e87b7014e34e243cc5730af215dc42785b3079620b41e28845089a17044a18705043a183c2ee857510a2099c089856910f2029c05487b7100a0a0c1568107033601543ed801d10bd16ce2b985790aee213c10e857510a213ac33b85690a21005e00b80190b65250e10e8113079e01bc05c4913822a104c03787e88ebb04543ae483f80120572308c2ad017618442e1c67b0b8520f630882ac9073162c33b8510905f15e42b984ca904f045405e80630b5b170c33d85ac900f15d42b9857910a215dc42784e909d6210c03d88008ffb11cc234832c8b8b19642e247e984ce03b2368c4eb1b1d16ce2bc85730b66124436845b38af215cc2d9882c8fcb0b1c1618d4e8bb7176c32747d388b216be2e1867b0ca5163e2c785ae8bb71a6c2ed47cf88fa0ba23aec0bd0d1e03b2381c35d1a1a06da24ec0bf015d12662bc85750ae6126424e88508da312543ed45b389261f3a24ec49d0fd112662bc85730931127e2bc85770ae6213c3ed84951059126624c849f0fcd164e16182bd03d5098616c80f5900e049203ec5930b65006e00d8913057a0b1c03e8182803701f448985730aee20f42ba883f0af220e423482c9058e0b0c15e87e50922124c41387d302ba006c3688d9701e61d7203ec1210aee15cc41e8575107e15e441c846905920b1c16182bd0922124c41387d3122a1b4403e8117105e04a43fe826112ca03d43ae8943043a002400e8703079e01bc05e81db1ab617024b2c5770ae620f410e8575107e09842bc883909261f4c248882700da076c300858b0b822594004801d0e060f3c05e4965858e0b0c4a1cce902b520be03e85730af220e44898575107e1f9424d896480fb15cc2bb883d0af220e4248882709261f4c48a86d1122615d441f846905920af427584e90ffa20bc09487e51b2e1d7403e80f4922b11cc16482c7003601aa489cd9b039615d42bc84bd02d215cc2bb883d107e20e4239846f08d2244c274882f1b3a360423c847d07261244413830719ea250c6c589149b3b15d46cd8579097a04bc6c049139b3615d42bc84bd0ae615dc41e8839122604a424987d29b3715d42bc85730aee20f441f88390ffa13ac489847f1b01244e2ba8579097a05a44898d8108fa250424884931b330b5440381228d1f174c34785c08ccb163c3324d97893600a444a47bb900a02343dd80891b2d1eee2bc85770ae61edc24887ba9b2f118416482b50215365609481ee9b27056c6c8c191027d25461f989509b1f09842a54d8d8d1e1a326c5c2d10c46162409348078bce188632686208b8f164c2e348058ae615dc4038579090a20126c4c3610c7b000431e86630b01165634085949b0f0ebc1794d8583ae049a6c1c3ed06bd36062bc8575096d1cb620d80f2851f0a3c086426584ca097412c872c84cb1c9c132874e86130d3c1844d6b9ad603b26bfc2b508c204322acc4591afe15622aec4590aba35fe34c864e9afb068409c815a9ae735cc1fd4d7b890204d2184c2db061135562bc8d549117222444582ca9af30b6c20e832c89b315e426c4d77882a105c17443df8aee0f7c28a4d758c1e0ab26b9c36706d213841ff4d5f9abe0ab2084c119021135c626f81c69adf164c32d4d6d8272083a33cc58d0cf135ae22c85d30d1e19426b4c68f0bd5195e2c8865708b1359e1328d629acb069c6a74d63881e127c0b983290bde18d632c86349ac30ab42ae8d5f8c1a1a6634d86988b771a0c2dd4d5d985a0fbc6144d5b8d1e1802146c28b051a04fa6acc0db1aaf18ec2e5c6750b9535561a984d89aa7093c0ff888189c6072243fc88110fe0b2a48bc91712320b2a6a8c11d1a7211bc1654d4f825205726a6c4db08f5352e0948d4984e207aa6a3c271034e0b2a6a2c2db0619230645f88c105951b8608c811d0dc1350e2b084ca9a83079c0a381349a7f0f7469c4d3d83ca01fa69dc47d08f5032608e83e1019134e608e80c89a6f0c5469ac5e90c75349e1338d269a6719d42d44d31890234be271847a8c0f1a6c3034d2d890211ea695c55f0a1934a62af84c88abb15ac2ae4d278ada104c15680ed0c1e349634785d29a470e341b54d218c761a1633a86848c7f137c23d46378d36191a2c2c69b0c6d13de1af863f09ee1614338465d8d0219722dec6630b79347e27182530a6933fe67f83168aff15fc0004d1d99fa172a2c1c0010b0a160a2e4c0f901b6012c2e485a78d06169a314c47308c20cf41d780b28bd319d431445898b1217a268dc61b0c7134462bc85751a2133be0008cef024d16d634085b49a33037c06c4d17837234341af4d158c9a18fa689c6630c7934460bd84b89a1f0d840dd8d0d8c7e19342fe4d0b82c604da684c0df00f1341e2fa85e18d021782682c1d303711676340859c9a070e3404245fb8cc617ea680c31519ff00043148cfd8cea15fa67dccf705a918b6326862c99f30c7c18a4cf78c4a186e340861a99eb15dc2b983ad0a0933ce0928cf1800233be2f086810af533b60b5832319d7037c01b4ce98af215cc0c884ca99cf0b1c161813902a9) (ReplayFast.packedGroup 6 0xe5c24080a706620c646c08894814f15cc2bc800900ae210c00c88fd064621f2052c113014d01ee00c8017011215d42b9857910a2099c20981130aee213c2b4847308de11a416482c705860af4063880700f601b440080e90baa17642c685910c061a54052854b0242125c0c181d88033005c04485790ae611cc237846908c20b2416182b502161edc06680cf104221241fd80190e0a031c403838d113225044ab832d0642006a02bc017011215d42b9857910a2099c2098577109e15a4237846908c20b2416182b509d20f2410c810b0f6e033c42483ff07f6145c1ac85470d221634322838100da01c402b42198ae615dc2bc884f079215d442884e9002e02241338413022615a4239846f08d20b2416182190e0a031c03680e90baa17642c685910c8a1a541c1854b059a0cb400d8325113108661e48113044601c4053c0bd0d1e03a202bc0c70e09014e0de8254803315cc2bc82b508c2005c04482c902161edc2ba88510aee213c2b4846f08d20f3c111808f011a21144028363077a0ff4280851708f600642758393100212040de85928033099c209854710721a3200bc5750ae615e44288267082615a400b858b0d1a014c24b854900321f9c28b85750ae615e4428846908c2058c0b740198aea15cc2bc88510826044c00b858b0ba60b0c00c85690aee213c3468053092e1b4440082bd03de01b43f4847305920b1c014805680a7014c2398469065d014e00c85790ae60b1c15e801b00a6060c3f38499005e2252029c01b0032005c2c5868d0ba615d42b9857910a2104c0898577109e15a423982c9058e0b0c15e84970da220040f7806d0789006600c847f1b0215e42b9857510a215dc4278267002e162c34684130ad2006424b854b09d2210c05382db0ff900662398469065e005c2c58053014e006400d85790ae615d44288577109e11bc23482c3057a08642758801079601b41ca81ed09ca0cc444a853f093222740b18534866315e42b9847305920b1c19843cb8ae615e42ba8851002e162c00d85d30826044c23982c9058e0f163f483318056015a10cc8990ae615e400d80a70aee213c01586d7122a12343ed401980361a342ba85730af2214413384130aee213c2b4884309d20f242a582190032088624082e88433190c2e9841302261fa41928382803315e42b982c705860af415a80710e0a006436b802b111e0c7c44541db89020b9a0ecc32f0932006a053c121002e162c34686010aea15cc2bc885104ce104c2bb884f0ad2127c053880109d608742a381d90362145c2ba85730af221442348461057a0ad412a816f904214741ff8848814f048400b858b0bd615cc2bc81290fce15d42b9857910a2099c23982c9058e019c36b8029033205ba026c04d00af019c36b404d8af215cc026802900ae1f9a052c4eb043a076a02bc1290045014e00b858b0ba615d42b9857910a2104c0898577109e11cc16482c700d61b5c05284eb1002015c3f480290fce04a424f85730af211cc16382c900d61b5c2ba88510826044c00b858b0ba602942bb884f09d6200402b87e90056006c029884308de351202bc5790ae6014c4218473058e0b2403586d70c62174c2ba8851082611bc23482c300da015c06583970e0a0b3416d801b00560d040538328814b15e42b980170b16014c4218473058e0b2403586d70d1a174c2ba885104ce104c2b4846f0586151c2a58497014a01b4065870500de200402b830d05b6006c01580a78932217c094800f0fb5015e2b9857905920b0c237806d01961c14037880108e60b1c03586d7105a127c02b812900521f9a052c5170ae615e423982c7059201ac36b857510a2099c209811308d211843f480e90056006c19882db105a02941c683fd12ba0fc442440a58ae615e423982c7059201ac36b846f0586032c43280110e09014e2b9857908e60b1c164806b0dae1a3432185d30aea21441338413022615dc427856908d213a41e4854b092e014c3f4838300560b34198801a80a715e42b9846f05920b0c036807100a5015e2b9857908e60b1c164806b0dae15d442882670826044c23782c301da217c036801100a7032c38240178aea15cc2bc885104ce044c2bb884f08e611bc16482c70b820f2c40080170e0a0f3c11180bb01720024038806b10861b5c00780110fb620b4029812102521f9c014830d03320b3416d801b0682358a029c2c70586057200bc46f05920b0c00b80c7100e238a00bc5730aee15e4427847305920b1c02986d7002e01aa029c5730aee15e442780a7108a0f1432885dd0aea214420981130ad216cc14f822104321f6c40287f1014a02fc3db843108b2041c02b805310bd16ce33b85730af215dc42780a7108a0f142b485b3100e14422d9c60f022615d42b9857910a2099c2b485b3055a19443f882c9058611bc065804d004615cc2bb8579109e0f142ba88510826044c2b4847308c221e43db843108b20d0419f801b10821ff417e833c90f315e42b9846105920294402827b051e20823f8c2c9058611bc06585730aee15e442783c50ca215d44288413022615a400e882d068611642188d7f0f6d029e2b9857907962004307857510a2099c0898577109e15a423982c9058e029c05487b7100a086414182ad0fe202fc03586d7033606643ed87e50fcd1fc62b985790aee213c23782c90586)) (q (ReplayFast.packedGroup 6 0x31a6bcc34b05dd357e6af855a9adf17a418a4d6d826604dc6b5c22d02b50b4616882f505e224861cc89209ac70e641ae4d5b86ba354617a839905e1352e11385610425351e002857e92bb15fc48a85e912b9349e2fd85809a3f13841b58369073e254268ec339109909be29d853304de1552688c2750aa93436115851292af13841b5836905c60fdc4ab488f85de223c1784d0785fa0bc267ec3e506d60dbc67ac84105b10e2e1c5836a92cb0b544aec6d70625255e1e983c092a30fd41fb8476928713841b649418c360b52490c35d0c7618e42f4861b06261b5c168491590820b5247ec0050b01238e0018aa891930c5c44ccd3506bd223e19d83bc91170df41ae48799a6a0c5a438c36f06bd219617982f110bf0ccc17a885399f60c4a428c2fd05cd213e1118616909b0be417748498bbe0ab2304c5df0c11211605f80249087074c0db48418c36000241cc1f1028204f2416c1490261209600185869043000c2c1481d8b0617f40db48078492071a402c227042520060ea81b68ffb120409b47f183d204da3f4c52708f51f9e0a382128fcb06340a2813a8fb70d2c0d684d88faf050409147cd8286048a3ddc1f1027d1ede18b876d87320ccc179476b87de0bbc178833307320c5c69a86628ea30ccc2f483168e5b00142c147219a2a179a382c1d10d191b5e17a86d186660bba360c003009e15fc2cf80348d37074c346c1b71a0e049a343c4e304060722341c37906b91a0605f80808cf713bc0dc467586460c4a337c1bb0cdb17fc317466786660c5a331c3ef06c1197e26986650ca116c60898d6a873b0d0c2d84115822a0e72075c11301d519660898d268a0315b4280464d8ade1b4230cc22d1a8d182e1138d6c81d3044c07440ed822603b22adc56b0ab5017608b805c8a2315bc2884063822e018a02fc11700bd02f608a80bc8173045405c40bb822a02ea2a3c56d0a8d152e2b6854a8a9315b42a444d38ae2134a2f8c6190be1177e32c85de8b0f182c2c345ff8c1617fa2e8c60b0ba116e630585b88b4b182c2d2459b8c16166a2e7c64d0b9d168e32685a28b3319342cc46338cce18ca2f6c6670bd9192633d86488cb7198c33745cd8cc617322dbc6630b6d195633a865e8b3f19d42cf45978d06165a329c6810cd9116632d84588ca3195422c464f8ca6116230ac65108b1184e3278458855b1854156457b8c260ab2000c57b0001161e2c380008afb15f4000410582220412030c11700c1041e08881068b1b15d42c645af823e16ba2c8c11f0b21076608b81d886130f64184467782361cb2147c119051d191e1a78d788c8b08b46a54065823e0192033c11f00cd03c608d80f081df046c07740f3823603ca065c11d0195031e08e80c68aab15d42aa45158aee1452289c5770a25043608c810c8acf15cc2b345538aea154a2a8c5750aa101a608f8068870704741c14617855a11646b786168c1b18341564643855a186430b45818b020002024c04f009118c667489208c1f15d42b98d1e8c07198c34346018c022544480460187e20fb447e40178aee15cc00b884d09261f5a2f5c5790aea005c423851b102d17760af84b88bb70fcc18b41bd8a3e14740de45d98ba6010e35d80430d81174e01e803f0f0516ce41a883109361f822d4c0f9000e012c0008cfd0b5116c600881990052209a2d7c1a900cd0d5e061808280d30d5c0d780688b270d3c20b84768b230d54033458d883e15422c5c5750462144a2b4c4df06d914061338548870702a41148382893f0f4c21f834908ed126622c85db020d11be08b802b082203b21e5c11304c600a407643c983a6075c59043c58002347406a439d84460f3c22c85af01710e0e1eb80c687030bf40ae43638d36191c1ce433188fe3442164c4dd19e9086632c85b083b306741a2805e837b15dc2ba857310a6121400b40eb88261fa4075854a82df0ebc056410b85fa0b92075c695014f19642ec40a585fa009202bc0570ed61d44069872080af015c3d080cf103901ee2ba85730a6d01ae00b85770ae6209424987cc80af034406687b2809b090468740178af215cc23482c9057a005c079876c80330bf401040178aea15cc2bc88510aee213c23982c9058e0b0c15e82b5002e0224026806b1aa21b5c3828019003600ac42f800f0fb6226427588010fca12f424c8894803315cc2bb8579109e0b1c15a82bd0586005c044804d1aa21c1411183cf08e60b2403586d70aea2144133841300ae13a42758843100200646bc882d093e004442f80a5005201b46ca87e680af11cc2b98579058e0ad415e82c3002e02240268d510e0a0b2403586d701ba21c444c80b70022003c01488c9105a1f6c3f38d790fca021a026c1130aea15cc2bc88510826099c00480571086006405380eb009a0cc400d404d8aea15cc2bc88510826099c00480571086006403d87050aee213c1e78223014a01b4237846900de200416182bd072e07bc08980a701d611cc16482c705b60132053c5730af2002402b884300f61c142ba88510826099c00c8577109e0f3c11180a500de200403680170ad211cc237846908c20b0c15e85d90b221a541cb81ed014e006c16d832f105a125c3dd8549037a145c0b740a78aea15cc2bc88510826099c00480571086006403d87050aee213c1e78223014a01b4237846900de200416182bd03de) (q (ReplayFast.packedGroup 6 0x48a4b4c191099920f60a0801e8f8b0bd4010416f823204740b747738b8620f22d9c29d053e16cc07646f780e201bc07a46ed823204743b9808d0dd91b1e08f811d0f8a1bdc00786c692c7138c124853492b708b4112813c92a311e41388275097d251e1f883608b5f007c01283550b5d16b6012801f07a60d5423b43c384460f3c05d85ad00c10efe1e1845d077d24e61138d7c9263000c4dd492d87e20d7a1ecc3d907a20bc2494c50d0a0e0e9428a417f830205fc165492586ba248e68d82d68b1b09d42c6449f85d6127c172841d03b524666aa8d7909b1245e104813e921b16e4311438187022416114813c8703007c2c8838091e70c3417848ef831e0b2a475c3790f8d234e2aa8536917f111414b856685230a442b348a98992069626781a509b1127e24f843f03b60f4423b4575886e15d244ec32105a922562218da2910b0fb4464487d826e08b4099415182a204d2439c2f705a9212e1e883c0908f1744317483b809e004a419c149106520de20e8476906704cc138813490630edc057482f87aa14522cdc59b0c4520ae11980aa903f0fb440f4829887210fc1b64823831206b409d457587a615d240fc317101b34d41b04449832211246c88295021911262238449099d09ae0d3826b0595202e1bf82d68fff0d7c2dc86408ff30bac19e47f7919e219c3edc11f023a1f6a3f0c8f101be22fa3eac119023a1f523edc149003d1f6608d811d1a791f1e16c877d9a360d7a3bcc11b023a020225cc4e506d1108e25c84bb04ea108c2a8477187a210fc23b473b8abe1412394c4cb099e1f6c09d46f5873202d40f880ae8d3b138c0e3422b84561452347c4ff1a1918c6138826b056e0abc0e382128c530ec426e83688c3308d428a460f9ad205c210ec21d09d61442300c441052e140c2b345c9876e0bca2d9c68f01710f8e1f185148b27105c20e836a8097001c2d385bb00961db40514017802e34422bcc0171a3d15de00b89508aeb005c2c9449f802e127a2b9c0170c3111de00b84768597005c16544b7837a1ec2239c7ff0dea01c439d4469819e1d3a1b2c72106bd03d607a82d6858f0a242ad401b8b7a027200bc01706ca006c163446189c211ea1fcc6990ab50d9625b847a85931d643d280cd101d0b0e384877d01a21de200dc63100360b2434e401b8fee11a428b846107f2180400d853f19d224a200dc5790aee15d400d42bd862e0ccc1b282f2856b1dc43e3808f0dd506f640d80cd0ed1005e00b8ce9124501ae1d7836c8037212c2428846802f005c23485730aea11e4299846107f614d411c83e50af2132c0c284c906660b0c15a8ce90c1e06f447988a9021a08442e4862911a5005e035847308d20cbc2bc857708c20ffc3ec8017120a25a41f98833090a20c200bc7d908d211841ff806b08e60cbc00b82c70b6601ac2398469065e1f6400d85790aee15d428c8837090a20ea00bc2bd08d211841ff85790ae6132c095815f002e0b1e6748930857b1f64234846107fe0af4079806b08e60cbc16382c3056a060c3f085b30ff2245c486889d02d61ca408680cf0ef51fe603582bd058e060c00d857507e6146447787e302d621f22d9c5790aea16ca3f0c06b057a0b1c0c187d908d211841ff80f308e60cbc44a890512d20fcc3f087590052019c36647d98fb20c8c3fbc06b19d224923eccce911091f5610180aa8f970fbc1af47bf86f20b5a3d0c5fb036d1a362f08126809b0fc402645c9800e17222f5c7970f16024c371450b8a321e8225bc4db0d390e060a4802486cb0e641b0406b80d615e42bb848b090e123c1c087d886630524099407b83ae0492035c82f0af215dc2ba857308e611a434e863106620b240de807b0bd60d94035832d096e11e428285070732339c00b895b12c6251c44e837906420b5468d835c80d70d942f5869d037a01ec31883310af215dc2ba857308fa12e423d816909be0e0400b89391232074c03582fd024e1a3443985e703e21cb428583b711d50e0619882c7058633a40aa43658bd61a740de807b0c620cc42398469058e0b0c3df832d12d60d941c080168f7f20bc2bc85770aea15cc25b847912d6141c67380168bd7059441741bd8c620b24234846107f501ae0d885790aee0b0c15e81eb1232074c3fc87bf09261fda00bc5eb00d606f400b45eb8af215dc2ba85eb037a146440f882309261f2a2f5c5750bd6202c24987d50a361f22405c5770aea212c28d88188d3b33a4496436588fa20bc2bc857506ca12e40af869c86cb11f428b882f0af215d4234846108f612e40af880b07f20d94178469d837a15d42b9869c901715d42b988091056146c414469d901a146440545dd8d3a134a03dc82f0af215d42b9853300f611e42ee4db18bfa06ea6d7c47f08f518566c686148d3b199434e4dad829204ea032c06700ca06ac01240f181e203cc13980829b57119422e83dd07ae35ca6d4c42104da03ca6d3c41507fd369627181e5038d368e14c810c9b43007411980ca8f7706143dd45a58b4a18ba6cfcd8d1ae9367618f82d9062a0dbc1f2836a9b3707c409e4d978b3e15fa6cac14703ea04f26c7c00712b9362e2c085cd01ad3446138819f0595240629d85350832344247fc90111fe0b2a6a1c1951a8536061bc8b1892430c7c1bc82d185a218742f4831306662484179480789c607844034d7f87ba) (ReplayFast.packedGroup 6 0x90e15d846b11a5061e08d81bd019e11d4162818709b21d2a0c3c139023606f4067867f00b611c41608119023a090c0c3874d09fa13ec39e80b1011a23a42af8512830f047c08d80cf0d5a1cbc01d8345033a15c4216867f021e0f3c33e86570be6061a121c139037a047c08d80cf0d5a0d142b8842d0cfe043c2638745007a19f4121874d09fa13ec39e8747011a0f1c24c4243879e090a33ec11b057611ac20385550e9d090e08f811b0d5a0d142b8810f0c26161419b4139823e046c0de80cf0d5a19fc02d811905420a2407f80fb050a0a0c02b872f0e7a130c27e874b0e9a0d141e1800f0e46151c09c892f0abe19f20dec24308ea0b140de8db68d43204426287ec858f10d416341bd823a090c37d823b10321a8408d8749023e1b2c08c8799021e0aec235876703790766004800f12721f22073c773068a067430b82ad01c6039c10c85c503b203e405c4773833a1dca3b3c19d079e088c13387670ee7040c08080fd055a08642e28dbc8ecf099c2098345033a0f3c111861708b203fc07d807d03b2037c08a46a1848611d416285711b6d192e08c879902360a24141805709fa200a0dec5550379151623886188863171410c83cd0c95090e02d811f0232043c08d86e70862033412d86bb0486113422a83c7079e1eac3d785b909f6015c31b821f0a8a190a10fc4710232087c30c87768c6f1a842ad44fb88e20b0427d85128b73046408d827b05021e3427e80568487046421880cd023e1aec12d86e700b6043c08d82430eee003c0cd821f0b72015c3b387ad0ae20d142a1827b0f1a13f424987ae8a87087c0cd800f055a150c10c86368ecf047c08c86bb021e130426187a70f060cfc2e9827d10ae35f22dcc6e7043e047c08c80cd0d76066c007825b021e15ac14085430c860ab406f86a10432018c227855a8487046421880cd023e1aec373805b021e046c15d846b0b72090c14f821704461e343d78db30f5a0d1427e80570c0e13fc3d5842f0ab61a7c32b85551b71181e23882c10a2513f623882c109fa144a121c431019a046408d824304fa09ec14087830f1a015c09c84c30f5a151c303867d88c60b0415985670422138c29c4607823213f424287ae8a8f0aec2358554848710c4066811f02321aec1218545833a1512121c431019a046423882430c321eba121c431019a046408785b904b636cc3d6860d0c0e190c34b82bb08d61554218825b019a016c08c811b1b721ec4280854709d6126c3c382c30c8a06c4121464b80220d0c324c0bd0c6f037c03145b9823215c42a2cdb30f59150e007819b0ee602f2288c009061510c608d823b0ece046c162847509b212143b2439b8b72342211dc4710582145202dc4630232046c15d846b0566047428b85531ac2159c11d84fd09f602c402d839b0dce144406681bd0ec61cfc04c84308a23046408e80b108d60aec28b85530f621e343d580930863237c29f88e08737046408e846b0576145c2a9811f021e046c23a82c50f321b2c40d87490df62054401856d0826099c1e38431042e0a0c26c8817033a0d1430b405b8a2e11ac15d85530232043c08e83e707e20fac151867f08d215b402d80cf0dba17ac3cb83c70c9e19241cd405b8ada046408e80b1023e043c08d87110d5a1cf43a3808d042e0a0c1e3839b11be192c31b85450b8e1834309805b01750a8e08c811b0a2108ee6b0846b0576145c2a98119023608ec151851181a6034428e871e8547047c08d874d0546144436e80cf0d5a0d1419f874b09821d12288c67f079e088c23582bb0a2e154c234856d07d60f9c08f810f023611d416286570cfa136428885430c2e1b8c06786ad033a1d2a371c11f02321adc0ce879a854711ac15d85170aa611a433f86e305451d3608c811b0f3a033c3a644698232046c23446e3823e046c36e80cf050a1ab4397834509861d2a36ec11f02321adc1a2833f0f3613043ca467f8232046c08e86dd019e1b8a151c2a1053e0a8c1f583e70232043c08d8475058a0f3c32b867d0cd21364288853f09a61e6c067874a8477145c23582bb0aa6047c08c810f08ea0b1408e84d90ed208ec3cc86cb10361bec40c88170ada099c11183cf033a0d1433f807d0b8e190c07f80fb1b7b076406f80b88477047c08c810f047608fc37380cd0f5e1ec435d8dbd0f591da608f810f023604743a487690ece1acc36f8765047608fc6dec56d04460f3c0ce83450c8619fe33f866b0a2214fc2694dbb8ece03343d74db9819a104c3d846e78232046c08e86e7019a1b7a6b0c46b0576145c2a9811f0232046c23a82c500ae35e46b486cb1ac206746db4d6182361d2423582bb0a2e154c40d826702321e6421a82890ad6043c6da8d609b6f136440b4db5823a1bec23882230436206411887f49b6711d416284d89afb01842c7857a9093023410b8849020d35e608c811b0a3e146c25b4d698232046c28c846988d21e7a6acc2bb058a060a6aac8fb10f60c8c481482f8abe141c4178d2a9a7b089410a4d2185de0bcc17a839912490d3e1868353069e12f268fc247038d23ce68d88f2846308c428a4d1b85e20d241794d1189b614ea686c94707e2356203cc5810b6e17ec03c80d1037133a617d82e68ee30d1c270859309c2250c3b8836a99cf0dec1af46098b6e1792122c35f1a42148a082c27f048a1824082496b82d6)))) (q (q (ReplayFast.packedGroup 6 0x203c02b84130a960d0421a86148173047437d84710172085c1118493020708ac24d40b9801a0aec23581031036154408e86fb08e202e4036807110260e5c1ca847d08c102e608f86cb08de1f7c0cc80e1023a1bec082810f0172115422883cf0796126c053864b055902e608f86cb08de1f7c0148199023a1bec08284710232046c23a839d101202e42298411081a209c164881309d700246a240b9823e1b2c08e86fb08de1f7c014819901c204643cc810508e2043c1e5875d0baa029c00785c30f9202e430c80fb093615bc1564103823e1b2c23787df0052066408e86fb02321e6408284130476126c1e78223020601b432c80fb0b65040e11d849b09d2204c27587f5023a1bec1118103023e1b2c23787df005206640708105001a125c23882c1057611ac0f7839702420b6c0b98809086217ba081c4710582203c118811f0d960d0423787df00520664070811d0df604643cc810508e20b0415d846b09d613a41e782230fea204c081806d03de0e5c09082cd1acd040e209856d0cb2040c2d8446f81c2047c365811d0df604643cc8105001a11c416082bb01ca12dc2b6841304be0aa40cd819d0f92205c28a84af0936203c27583cf068200ac3fa812903de01b407685b10baa03f42e180b884bf039425b811f0d9604643cc800d04be205c257880f068200ac237858f00be00ec01e86a088df047c365800d01ca12dc12f8817095e203c01584a901c2047437d847105820aec23585d708de244c03680710fea07b4409839509ca11ea12fc56d023e1b2c08e86fb02321e6408284710582043c3b382318a2a126a072c0e1023e1b2c08e86fb001a0aec23584ad096a15442598817101e00ac20880e50bae03b4036823100de1fd2118c2c1057634bc0f640e5823e1b2c1a2819d001a125c33284d281c3041400682a5054e098c072825f01c2099c3ef87f5103612b440b8553023e1b2c1a2811d0df611c441383cf0462126a2a9c7df0fea047c365811d0df60b041628009001e353c3e445478236047c3598749020a00340cc819d0e5612b428ec11902361d9406687ac8937041424d8818896f041408c811b096d12c623882c1057611ac036807100de07b41ca87f2894b05ec0b3449b8232046c6dd4493820a046408d88030f16033c39e4105820a04e4484424389621fa209cc55f1a2104164848139020906f608f81190f4e1b5401d87ee820b242c006816702f6228c47d82c105760b14159810507da23fc26e836d075a23e2082c119120e23b4160811f0576041447a81eb03a61e1c362803b0fd5041608288f082db13741d6836c820b137c10281c881d30674269405b833a0d1432f4035879e213a006c00d0926046c02d8d55057611ac43d803500521d643a180e90a2e14742a9875a81d303a4249811b00b635540b4887b006a00a43ac842d0e86240c0b682bb08d6242c08288d3007a059c2638754806b016c249811f1aaa1b243668035023e0aec23585170a3a154c367403580b6090c15d846b09350036121805b120623ec6aa80e910f6003448585390a7a129433085a30c5a0c4c01a803d1145003602d8d550486124c2a388ed001a11ac15d85170aa606f43f187d1025611ea0dec05b037a240a006c05b10f6124c1218d55057611ac08e800d0be61be437f86490937242c2aa8538801b050408f811d0d4600d42cf857f001a126a324c2bb08d6047428b851d0aa61c022f9c141023e04742b4c00f0935151e249824300b6240c6aa82bb08d604842aa89070a72242c29f8d590fc5142e0c8813a8937007c434449388ea11ac197424380b6355447d890305820aec23a846b058a0acc12184db09ba154c485890711fe14fc1f6832f1069090e02d8908847b203418a4139832223c2074c23d027203a211ec24301d1087610e851d0a361eca10ec50b0f3103a602d890b120603a40dec53f120d03a608c805b121611ac15d8553043a06f442c846305820b1415987b10f3e102428f825b0f7a159c24980e904f608f43c788f50a0615a447f83ed11f503a608c811f0d7a067408e86e908e2043c15680a701d201bc3c48231090a1ee2249c11d02321ba410b82230f1e13f43dc421d858a11d408c846b057608742a9805b121613643cd87ad0a3a1ed210ec21d08ea0b1426c846b057604642aa87b4843b14f429b813980b604e20dec11b023206f42a3871e837b046408d87190e22016c29e851d121614dc09cc55f1211016e23882c1023e0464087811b057611ac08e805b037a04e406980d10db21aa46d9871b0ae20d142f9821d00ae090c14085530ab61c7c34c84070c260f3c28a871c843b06f409c80d301a219242f9811b023e04643548db30e360d140ce8571023a1b6402d84710582043c15d846b058a19f42af855312ce1c7c203825d0936193c32b82c30cf2145438e82230926087415687070e1a09ec09486450e1e08140aa467d8236046423882c10a26121438e46498236046408e86d9078e0f3c38b84fb0e3917ce09c81bd01a6034408c811b0856015c213871709f61c746d984850e3504e623a82c509b2046409c81bd04761d34242879a8933171c03e8648830f046417584910f2104e608f811b037a033c3568db30e960d1408c818700ae15ac09c842d0cfe016c23882c1021e0aec235855b0d3e090c2a98469080e195c1e785150e99) (ReplayFast.packedGroup 6 0xd608c811b00ba1c6408e86df023e1acc3a4810505820b1401a808f01f200ec01e87310ebe131c07282a504b2095c395873701c6126c1e780ff017600240078d4f0e4903fe08d805d011e046438c811f0d6600ec398803d0ebe131c3a4810500ae03fc080827f07f216fa072c1190236041402e8035011e1c6408f86b300761cc401e875f098e015c2b580ff020203e43a4827f023a1b7c0878103020e126c0728d5e820f0f3c1118610820703fc08d805d02321c6408f86b3011e041408080350e9209fc08e86df001a0b0408782c50012003c3928545093615bc111860d0d3203842ad810300ad03fe01a82bb08d603fa047c035057611ac04780ff8a2e1542047c11b00ba1d2408e86df023e1acc047800f00161c942c185e701fe096412b872b02461cdc09488a481ff047408d805d0dbe00d408f86b3011e003c39285450936088c2b7874902321c64004827f001a0b0408782c5055a177c07080ff0207149c6d7815c81ff046c02e874902321c6413f811d0dbe0414160810f0566015c688853b086a138c08388490112084c39f40e1857611ac2a8408f88e20b0404780e10a26126a070c11b023e017435980e100c2086401a874902321c6413f811d0dbe0034160810f056615bc11183c3055a0224046825904ae1cfc3958737042612cc073c1bf08f5023e08d811f00ba1acc07080610b561a6410c874902321c6413f811d0dbe0414073849b0786023404780fd0e7e1d8c2ad850300ad039e01a811b00ba1d2408c871904fe003408780e501ce0ab412c82570e561cdc25980e309f211ea073c11b00ba1d24082800d023215c42b5885d0a3a015c29384a708f5039608e811b00ba1b7c10b821b0e7e1cdc27e80e2806b038408d805d0e92041408c871904fe047c35984b7006a112c207840b05921d8407280e700ae14dc07f810300c20fe42d54103823a046c36f811f0d6600440058753122a0b6c4a240ff80ba046c08c8719023e1acc01e875f00761cc408280e700ae00d407280e10e92003424b84c5058e177428e40e78236046402e8719023e1acc073875f01fe00ec263873081ff017408d80e70ebe12dc01a840b0ec20464082840f0592112c3a4825d0ada038438c827f023a1b7c08f86b3021e212439f84fd0936088c2bd82ad0b1e177c03081070012004404787530ec60bac18440e78236017425b803508161d8408c8105081e0b24225874904ba15b4070871904fe047436f811f0d66043c01e88490e7e13f424d82230af6163c03080110c8e1d4a072c4b70232046c02e8719023e1acc2a080b90ebe00f445a4035823601743a484b704ba15b407081190e3209fc08e86df023e1acc082810f01ca146c02b80b90ebe00f42198849006a1cfc27e849a8173046c08284b700ba1d2423882c1017214543b440e5823601743a4825d0ada046438c827f023a1b7c082800d092e043c2a4868b0d2e1a64321821704461cfc24d84fd00ae10d42ad40e1823601743a481190e3209fc08e86df023e1acc082800d092e11c4087845708a60d041a2833f059214743af84af095612dc13280b90a921a5c32182170446040c39f40b9820a046408d851b00bf130402b405d820a003424b811f023202e437380cd0d76039407380e1053e08fc13e85b909360f3c02f84b71b72140434886930d2e170c2c780ff017a126405d80df067e16a402e40ff820a02e40668119023e1aec37380e501ce038413e878304f603fc3c6405f820a02e437380cd01ca039c07085b909360f3c08c811b0502015c13e878304f61e3408f86bb04b6003424b810f098614741a28173058612d43d2802b0822076433482190c6a195c02f8327066a131c3d341d9823e046435d834501d105ce1a2802902e217bc10c806301ff002400789390eed039e08f8119020a02e406686bb001a15c42b6851d0f6212ac3d2802b10a9039608f8119020a02e406686bb032e06743c1851d0986047c08c81050172033435d819d0a3a003408d8199058612bc3d2802b095a12dc29b821d1135038608c81050172033412d86e7021e046c15d846b01c211341e383cf0f56126c27d821f00ae190c31b85170aa235e2070c119020a02e406686e7001a125c08d80e1042e088c10d878d09361e1c27e805701c612dc6dc8d790a021a2c34c855b085e1eac27f860681c711c415d846b0b1634442a840e1823e046408280b9019a1aec12d86e708e2043c08d84750af6190c6ba82ad0bda18cc33286971a4a171421887a301c2150c07280e70c2e1044071840d059202f427587a881cf041405c80cd0232047c35d825b001a125c22584d30a3a039c25b8549043a130426185d30f4d039e08f8119020a02e406686bb04b61b9c0068497023612b425582c30f4a00a40b983cb0dee0ca2072c10f0172096c6ba80e10af619942c7811f0232041406686bb001a125c08d805f005200ac16182c9095e03a428e40e1823e046408280b9019a1aec12d800d092e046c1a083450592147425782c30052183a05cc11d0df608ec24d83cf0ade36d4070811f0d9604643cc8105021e02e440b819d068a039c07f80fb050a0a0c1e187ed03b2124a05cc0b9023e1b2c072825f0fbe00a444b40e5823a1bec11d849b079e15bc05c80e1023e1b2c08c8799020a003424b810f023606640cb87df0fda039425784c3096e)) (q (ReplayFast.packedGroup 6 0x1904331418787de0c5a0b9c3a306d105c6129805e82b3105423b40ff81fe0bca0abc76b152d04562f085f51a09043e1d68368820f0fbc68041058c7a24b2081c39903e2143c28440ff898e143207ec24107e2345a064cd3901920f5c17640fb80fe34fc04240eb8c7a0d7a074c1490701039e240849e81cb099c075403d868e00f2071c4e506d903860ac82bf02ad034626d8d2a817b136c39d40bb8322133a05cc23707c5023e1ea868e80fb0f846d0406389ca0722030c48105c9017e27281c680b70bdc16b4059827a04fc0a3814511dd015e1a68066807b119c2368349072a0b8a01dc40308b6100201ac18d027d003e106813e801b0f6c28a40098232046c0068497020a00d400480d101a600f402b803b001e112c22784290e2a016438f825d0a921a4c332811b023e046435484c101d21c6a02cc1190236041401e8057006a002406980d1001a00ec00783e9023e1aa40708527048611ec38984b3058600b4446403b857611ac28b85510545003e08c811b020a00f402b803b006a0024068811d01a61b641e7811f0d5215bc0068497021e016414e827d0e16017c007871f0a921a5432b834509861c6a007c00d007615bc0828035001203440698119023a046c36c83cf00b20a7401e805700be01842f882a1023e1aa424b810f001e194433280630e2601f402d82c280fb00b40b84063801e125c08c811b00c5017e08c811b057611ac20384050e3e1c4c121855080b3046408d8105007600d400480d1023a034c36c83cf023e1aa42b7800d092e0164335805f058609640cc806108a6101c202871f0e26018e25584d30e35018634b84970232043c08d84590a92003c38f405f8236047c08c86a9021e017c22c8341068a1c4c257871a80bf046408d806080b300ec08280350012034408c811d0236034c36c8223023e1aa42b7800d021e017c161805900c3101c202871f096a1c4a02cc1050236046401a800901a6043c01d856f01a2047c354811d0db2088c02f82c3079e003424b80590e3e016e256805b0e35017e12c81990c85016601d8105006a00240688119023a046c06986d904460f3c08f86a90ade003424b810f04ba15243218695033a066432b871b05860d042578712807b00ec08280350012034408c811d0236034c36c8223079e047c354856f001a125c087851f08560a0401e871f080e09742a486950d2e195c3218341068a0664389871b095e0b0a01ec009050200d4215851f007604140688119023a046c06986d90446047c354856f001a043c01e84050e2612ac25a871b0586067412c8d5e807b0034082803500120344069800f050210ac28f803b0232047408d86d9079e15bc0878558801f046c08f81190d520d041a2871309561c6a004c11b006a041402c80cf00121d2c242803a8013047c08d8035020a016406786ad085a00ec33f8223079e15bc00684970232043c030800f0e4600f422c86510cae01f42e386330d2a018c393819900121d0c255805f08d2099428c861700ae0a14261872e80c7018408d867f04460f3c24b82c105760b1425684690c9a1ccc09481ef00da20fc05e4009823e046c356847108ea066401680630652002400882cd061a1d0202fc061092e046c25784ab04ca1524234403d806a041402c80cf0236047c356803b0cfe088c2b7800d02320d0419f87430e8a12bc39384c10332015c144808f0171003e0068105006a033c030811f02361ab4216803b0cfe088c1e7856f0232043c01e8341067e1d0c3a284ab08d2003c28c805e801f033c08d811f0d5a043c33f842d00c200f41a08743095611a42578265001e066c24b80b90a9203ec34885c30175018608d8407080a11a42558742807b003c0cd803d08b201f403040b9823e046c3568497021e114c1a08743095e12ac13284690c861a5c2a440598232047c35b8105001a046c02c86e30332065c161877f095e1e4c1a084c30171016601a811902361c44204811f0d6e00ec082867f044615bc0068497021e016402b808f01720d041a2833f0f261e6c3ca84af0956131416184690efe098c2a482871b3d02e608280350232046c02b808f08561c44204803b0cfe0f3c2b7800d092e11c423182c1021e0aec23582b3023a195c34a850108d21544688853b09c6138425881150112084c1de85ea811f0aec23585170aa235a202ec0110686126422c4059806a046408d8711081200ec082867f079e15bc00680590232047c35b810f00ba1e6c26086dd09861e54309877f0b0a00fc19b405d892e043c02d40598232041401a867f0076003424b844f0852109c3ca879709821e6c08c811b0e22047c35b8223079e11c423a818701d219a43358431093214443c8403b806a041423882c1023200ec06780d10a2a1e7201dc035020a11c41608515007501561db82f08077046408d874d01a61c7201ac471058208c4006805d006a041408d8749023e1acc0ce851d0076151c25b81990e5612bc3ac840f068212a40cd8725032e1cc415482ab02321c6408e86df092e043c15983cf00aa02ec044808d01fa1cfc32b860b0d2a1934073873680ab017401a8547096e046c08f86b303321cac00681050e92067428e84af0eb2103c1a082a70556046438c8497021e17042e18d8d0c9e152421980b90ebd00f607c81010fa602ea01dc11b023e1acc02c805510e9) (q (ReplayFast.packedGroup 6 0x364409d8d4b0e51013604e804d1a9a06cc24a84990a3a0de411b80070b0617f400085e108ae2cf404a81d88367027402684db036608de24b840c83672bb457585131b5e2aaa026c04d092a15c424c837919bd029e0c88d910c021ca2026caf1009a0e6417882f5046e2bb204ec09d0366099400380a70701099656081b3813a025c120823904ca001c24a83810c820de463c84db036611ea132c09704822b0c26d849b157e2af427c8daf154902766328ab9092a19042b88c6709b611ec04e82390367136c1ac855f0a7614d41f2841906c20fec1cc8264813b001c2c085fb037607c424f83e50ae2319c26d84950ce6157c111853318c6143c29e837909e1026e04d8ae5000e17bc1bc8cd28137026c24a85710c8218bc04e81b3012e114c237823919aa334426d81910abe132c0b384ad0a6906ce0d98c17013a06446d68cc50b56276a0d9c4f91989027604d84950c82314c2298c5881372adc56f80970472090457384db0322157c0b384cb0a6a12b4394409787de025c0cb857f094e160204bc3ef012e036c2e585f90c7606ec04d8662812f025c1e34095800e15f42dd836f01f202540e581b3013903b617b81431075029e1bc8c76813b0274041409f814e03b204ac0070b0217ec2de836f01f2027a026c3f1009a02546c4409f893e0f1404f81b88c170fbc12084d30ba217fc2a546099a721194079410386f2074c27a835d020606da2a5c54b0b0d181e0e58cee8be714f40b484be89570bd425545f187e233222f7cbdf0702331a2a9c49509a510061bc8552812b025420045ed800e16c2289c3790a2612622f5cd571a31177e2b78d410595012e07c804a8bbb07440db85ff0a39175e21880768bab11ac1fe45c781f2036a2e2c3c30375170e0bd81368b830fbc44c821e8b7f06ec2ff84d2894f172c2fd84a68aa7154c69045b986f212622d9c32105a116c61f685a58b0e16922d5c379068116966c4862f0f6d0c9e0028d891a8e0e6419342c786f20b1a2cfc3190a7a12fa2c7c5010b09162e00189c6846f0fc411b458586f2248c229457b87de319a07ec1d501f9154e1f6833311910d7e1af8124880f188c317855284af095c20340a3800e03e405185808ae30fc4120849f800e03e424f8580814716f4051456f82f21fc22adc37918c5156612a8008833f1f6c0cf455786661722198c3f30629067e4198dad02920cc409e8135033e0a4c4ad82ca8aa70c7c4b2454b81b602540dd401792b6005a2a4c49516cd151e18f88648a8b137423d454383aa30722a0c3ef063e0cfa293c07b0b12147213ec479076e14220fcc1f904f9147e11c81ba8a3b0dec24c451b85ee001448a45199152069422083bc8687075c1bf83210685144e2c485ff0475144600385828a030bd43b544f986f2074c11885f50c7213e400044ff86420b6227ec41907f513ee1bc84c481d72e8460e83ef06f203aa27cc35d013606da204c40903750cfe19f82d889a70fbc26944eb87de161c269c6410c5e1edc33144c987de21e467344c58b0e1262260c3b3096f0cec17944b588f2157c13d853306760ce42a68476813f072c06e835b010e02d404f44b1891613d213cc2790a6912be18f82d089370c7c24d44ab800e2452253c0db013206ea24fc5cd01b5126e10f876b0c4a0bd44a044998c82188c1634495800e161a1d2c3a505e1124e0b586c0853f0e9414f446f87de33e20d7c1af035a008a236c37f19e9115618f845488d30c8c67685a5062911660ea82a684df11e413741b5907206d222bcc2508fe336a22ac3ef1a6e114e1bc87ca86870d0c684445181ba035a227c44f08fe120452d444f945a11f4519444d86fe08c2225c16b19dd10d60eb8ca0886705ac6c244318b6a17d20d5c1ab00ad10b600f8591004910ae1928914885303e42004427832236b2209c55f0e5110460e88a02881f074c10e440d8abe0644394440b8322003a204c0db0b9e17f204ec0b50139101e0e88124880b0dbc1b24403827e089c09d4401848234321fcc1f107d302d405043e3839604921eac0b500ed0f3e09d813f044e057211bc379046d0f2e2ab80ba878f025468743c383e236421afc60900ed01e603c864106bd0eee0a1872d03310e7605b81d706fa050c03b860900f50e061f780ea868b0fbc67f4343921a0b620d2c55f034a34a21a0c05b000a210219fcd6f0c390cde5728335840a3642194c4391b4d0c9e3a882f2861b02fc24e889501550c262f383018c4218b44b242c98c423454163cd5b05ad0b0e1d782f0855b07ac13980808557037406c42a98a7e148a111c47904450a9e69381b8854b082c0ca813e85470a2c16542a1827e201409d429d88f20a7214fc30105e10a761cf83d906d10a2605f80c1015204f409f81a102b90a1e0fc882b02790a160ca813f052e133a13fc55f0a6509f60a6813c84f711e426484a70a65099e26b818d0999099623c845d0ac6098e286822b0a09096e1b4825b06d9097e19c84d50999097608e811b00fd096e20a839684b3049412bc7a10bc9090e19e8439087e038a11fc05b131508ee0e981d8846f1df416b42318bc2186c329812505ae125427a42238abe141a10fc3ef062908762f3821b8bfa07660ec8124843311e4284850707ae11041dd41d98282366c0db41bf840a07120cec53f0489066e17f82ee8333179c09241978b0e) (ReplayFast.packedGroup 6 0x1abc35280710da51166005864d0ef222e422c8261023e046c08e86b1010200c400582c1057607b445c837d06fe237446b84b905d6076a22cc0df1199098622c877908b20dbc13084ed071a002c239c8dd11b60e0446642618016236c018836f009e219c0e5811f023a235c19082d90c4611cc41e826088e7002c3fb86470b0d1166005804f10ce00c416082bb03de1f6c46843958016116445c406f88fe170a018c03100de002c46b88db064221da037c00b072a00c4238847508d6097445c8397065a046c08e87fb0eae01bc37e4395801600c446b811b023a0dbc1bf8087117100c600588a10016097445c84ed072a075c4678481026e05a443b88cd01be002c000859d0062013c3fb88d0872b13b41ca836f0016097445c887708b300042da8d0911990e56005839511ba097445c847105820aec235864f09d223540ea88a109da116440e81f10c9a145423985510a5214ac49488e489db002c08f811d000617ba274c11b00be11bc25c84f9011e14b423984ed00ea13bc3b744738236047423984e90cb114b615d846b0a5a1542327c00b1142002c12e88b9023a047c32844598016002427c823908b223521cac00b04ba22e4238811f08d604741ac837d072a193c328c6510cbe17be2f788668cbf002c02788768ca3047c08d811d0d861ac403786a68c9f002c450464d801623622f7c01911b115a6005882509231fdc32342578016233c08f811d0282007c0a188668307002c47b88ad093e235a0adc00b08e2118c6a681828023056c321800b05820acc10780110dda246c160864308e20aec23a82c5121e24ac17b84db123a11ec23e8515124e07ac26c81d30f8212443e14011823e047436386bf00221baa0dec17b0bdd056e160811f058a0474010815a830711841de416f89c6094c0e440ab8c9e004a005c00b0faa1934495400b8016118c23580ab07f5002e00589350232047447a891b015a22ac1cc818302de24dc1f786630c7617a40c881bd0666061a0c1c00b126502ae005816f126501ce15d82c5032225a423081670952060a005c00b02de046408e8073015608344a64073801606c416081190566047403980ac8423118c23583fe81a7002415d82b304aa138423d82dd06d5033e0e88256819b046c08e838d010101ce05583b10421002e32f811b023a002c040825d06de072c08c811d015602b40f883990e05002e00588c30ca2232a005c1b105760b040f6846b08e20e5432f8463023e0474005890703aa0df436186f100e623b41fd8009047206e42fa85e1024a05042b44073823e1b0c08d873508ea11ac43d802900561f743fd817b065d002e32f800b03aa033c0ea846b08e20e5403980cd0236118c23583fb0ec101ce23584630236047403980cd07f61b7a066c3ef12a9002e0d882bb058207b42358471072a047c08c811b023a03341bd837d127e252c00c886f019e1b6c355870d0016199406982a68ccb118c08d846b07f61cda067c0df112d033608c811b0e6a1e1406780cd1a2d197e4a4865112bd196639c80710de5193608c811d0c99195e26d8dae8ca3046408e83b70159193e2cb857c8c9b081c05545d989c236ba0dec11f023217640de464b800633c43e64649916a0dfc44f4647800e2342013c11f023a245400082f50bc21f5c013464588ea11ac196427f89b609fa321c143121d18de1f2823900110af668a862d05790e3e1c7839108ed18d626f81c48c67069c0ad441d883a0e5214cc035027e0a6416541a98902053c0d480268c330c8419f40c78c1e031a30bc3db06d118560c6813b035a1332308c4cb0676159a307c3d707ba0da214ac3d1083e11da084c295015e0422306c2490d3917c63068bd90be2330a306c60b199e0fcc5ed460b87de0fb45f045ef88fe04ca077c0f301dd175e24081328b7b0fbc06b45af82ea053c09941a9835204ca151c2250545108e26b84228b570df40ea85d7100115ee1be87ff1a1103f61be80fc8aeb065448b4571817e16ba079c07f01061084079456d953e2ba41f98af8812b064c04a45378a6e154e2a983ef07e232da2a9ccbb07e632c229bcbd717a20fb45e745339046132a290c52117562e941f68ba28a4335741f983f11845143e23c81c689fb13f46378bb507e6317a27ec4fd07e20fb45d944fd8af62ef227cc4e506d512b61d88207016512ae03a809a894f018c69e805e8937126c6258c4d06fa2c4224dc49b1b022c5a24dc37f06f631aa1dfc3bf077a0f4c177446f89ca071222bc4df039101de05b8076878f02f411580d0832f065c173436186420c520dfc3ed0a4106ce3318d35043d065e174857506d5045e0a0825881d30b9c17283d1106d03961f8849e809334cc024409d857e03a204dc56d01c9025e26e81be80bb045c02e409583160b2a026c09b0366027404481b1032e025404e81970366013404b8239011206c41ac81911b2204ec0b384a503e20504113864502d2084c14b8d43017612b419d853707f6106c20a8465010a0ef417882f50b0a30cc3828d990642280a132c4fd0a6908de0d689188367013404e8197081a353404b82390322157c0b384a90995065e04e804d0c16065c2a9849b15f9065e04b82390c1606cc0038381032e0de41cc8a7b05e20c8425541b39602064428984a51561013602681b3092a12641bc8cdc8367013457740958322))))) (q (q (q (ReplayFast.packedGroup 6 0xbc159800904aa002c0168213006211c4231847508d604f402888a7008a0ef40ad816308fa034c441832f002200a407c8868808f0acc005802d058200bc109811d004e047c00c846308d60b141ff83fb09c211ec240815d027a24aa022c045008d00be013802f090211ec01780270902138c27283970382342a017c11d004e047c00c802d001611c423182c1058a00bc1de807302a601740288045808a00c2039c11d004e047c00c82c503220f3a02ec463001611c41de811d004e047c00c82c1058a0acc10a8153008e0146321886c808f00c408c811d05690116022809901261b82022c03102320474377808d0ee900be01380cd05820aec0f78027023a047c00c802d00160b0416282b300be11bc10a8165079d00b6013847105820aec01684df005e01140668047075a038c02881ef00be14c40c140519a62009a023c02d005e0114023802708ea353423e81a4808f11d41214045805e118c23583fb004e0aec2358d4d04fe11f42aa402f805a00bc31f403f87da0c52017c211001208e4013847d0902047c08e802f019a1de416f82dd004200fc02288a311da3554481849310d101160048239011601744598323115d00fe43d808b10e900be01382c109020b1401684df057607bc0e28205056600c408f811b023a00bc00c8883121e249c460886d0fc2075c05b86da805f009c24082bb058200b426f81ef038a081448f402d807e00bc016403f805a118c23583fa805b0aec2358027005a11f42aa82b3001209fc12a402f88e2118c235802f078e0ffa017c02f004e00b4162847508fa13641d6846308ea0cf44b4402f80160b04159820f005a11c428a82bb0446156401684710582145423c800b0566083c284846308d6088c1fe83ad123d00b623182bb08d60acc6a683ff0ab100ae2d487bb0145009e322802d004e058c0044027804e23dc018802d115a047c07c811900561ae424a862f12760f94188803f02c21e02015c031004e014401688ad11ee03e4003893b1112118c08f811908d60c8c49e857d0b4e00bc0158045008e0614199830f0d760fec26684e1095211ea017c031000e16042e68086805b009c4448029004e00c445680f911ed009e013887b004e23ec01780311146001c016402f804e00bc19088fa805300a4276402f804e22ec01880271146001c2368906804f0244039857f0b9600bc06a8321004e039444f846d116903961908031023e046408d811d01f200a438984ed0d82037c0bd88c710c61f1421540d58062231445780df010f03e406a863708e5009e2c38623004e192416c40278062046408d80f900521c4c36080df10c6009c45e402f812201cc017802d864200b2017c051012201cc0188471023611ac08e8955115e03e401484ed005a0c944a9817b122233bc0e581d3010e24d40b88392805b098467a4029823e046408d802d0e2600a435c402d823e046408d802f005a1aa2039c073012200c40288217111a21d42c3849f0c5e188c1f7889109c2039210bc05100e6024401882c105760b14159887510fe127c2c183e50bfa002412988871a0a225a039c09100a201cc44141838a2a1412039c2390012161c311862f08c611ac1fd84e100e62234072cdaf1b3a224a039c2390012161c317846308d60fec1f2888d062e0ccc03940918062001c002811f023a229c43088af0fb6229400f802102820bd445a887506420d0c16a889f0c4609742c483e280a3095c02880910062226c44683f3093e21d2048c05110f501c61f98d0080a30e5412b818308c611ac1ff803100a20c8447d88af000e03e404583c509ca0db406f802f0732231405187d903e2244430381c480a3118c23583ff00620b0415d82c50566014402e88fb1216228c47f83ed00e1017608e808b115e22dc02e83f30dfd022e018808b129e14ac4b0408b8062127c07283ef12b1017601888af116206cc048810680a3118c23583ff0062047c08c811d09ca0db427c839906de022c42d895911f622bc07c849f092a001c05183c50dca1ae41f583e70c46085c02882d3079a0172045c46308d60ffc27c836f0062046408e84ef0a52228c1f987a50dfe022c680452b87e6127a277c03109de22da294c03109df001c67a418384ae23dc4a2893b07e6060a276c11f0232046c3bd870900561ad2274c1cb09231a3431242578472095a239c00701f2362a22cc0f901ad0e5e00484630ba90126024857e872b0acc15d825504af118c23583ff001101c60038d008063002c470800b10ee002c45082570062072c005807111ae0e5c1ca800b000612421cbc00b023e04741cb800310ce007c010814105ea03d21cbc00b072b116467a407184ae01c400584ed019a11ca130c36f0ef1095e1b7877900e30984018800b05820aec0f788b900e20dbc1bf88d709da0884466831901be365c0194071806201c413081cb001622e408f8119023623341ca80df00821aa2038c031039601c41b7825708d611c41cb84ed0729095e00588db0016095c466812100e20dbc27784e911ad13be1b7800b09da0e341c088dc89d30c8416c8cf50ad2188a22cc32111b5095e00588cd006201c416082bb03de233c0f581cb08c611ac46d8257024a179c31685db11d2094c00483e507f60c441c6832111ad01c601882c1057601c43bc81ee80e30984005811f023604743bc88b908b2) (ReplayFast.packedGroup 6 0x25e44fa800309891436536831d14c5131653a844f0a1a29b41bc84c514c51436531831d14ed14265098a63148611e4283c0af14ed14166d68149003d0ef622782cd08f2072c2828daf145e0ef44b78a07017e01ac19fc08300fe0f6419f4505839628cc53a8a43142625e40a481d5105a15c450044f7809a288a0d1c47514ed009653a847d14b9007e012801f034616421d0c601074113be0188615031a04ec0d68610874322fc17941eb840e02c20b9c17303d50c761d6802e84f7023c2af8d2907420c7413d44ed8406039226ac3ef0f8d134623c84c78afe161c2f486231b3910c621881c4822b045421e44bf823e04ea114c479045208bc0e244b585ee20ea254c167008e071a249c82309b111de5ab8ba5093e2ab223ac20501cb00d423c80e512b6071207fc0ff027d0b2e15982ca84eb138c0e48539038e09d4112803088e30bec1cf82f080f3000c2c38078814b341c1cc80a487d30bbc199831287a70f4c54383d5800e0fa2052c37d03ae222c03d8639028216d41ea80a480f701ec390888a88db341c4d643a585f60e92235c233120911962328c9f07e63242232c3ef07e2325a220c13f08060f3c158821284fb000c10d40b188f20edc260827d0a1a02e42b280b087d3000c4d043d3800e00144c243bf85fa1daa08bcd07014a0e641f440e783e2045a049c2ef05e60f4c22083bf01ce024c28c444188be110421b827b0a31086e00085830bc2086a231cc0f08fe32a222bc323020d104620888210bcd099623c82648887141c26382ee80ef0df403b443f86321702132c4c10abe099409c443d83a6104221ac3b70b92054c05f8447021110c613481c8885f10fc3fc442b838e01cc31a42cb9a0e0bf401e82cb05dd00f601e884c88430c8428d441182860492076c00301d90ff61fe87fc85670bf4159425789c6095a116c22d1ac906260c485328447089c11142d3882e0b4a04cc7e501310ff624087cf0b1a12fa1e8c32307da3402070c15d01c2089c09f426187a209821fdc3c506fa0dfc64043c987f6322c1e48c0887f70fec0e881d316690fee2a18b0e87d701444a1436386c6184a147c43d051d0cb620b83fb08be0cb2115c38d09ca00220edc30503b60f740104097812e081411543e7886e0f0423283fe83f7082c0fd803087c729ec1208a24877b06c41de81d503a627ea1ebc6211a2a0b1a1b6c4dd06d90e3e1f885eb12590d961c785f306ca36120a7c14f02610f3619088ea84a30944018410d817e0082058c10d01610f1e09f8154878b2c945948379163d0ef651a841114a9085e2b5821687731394101833b84560712047c0bd08f6023c068422b84d2018a047c479011e185c115426984d20a3401a833a872f078c306439586da0dac1c4c3a9071201121c7c37d03ae13da1c3c31f19f60c521aac48103ca01cc0e2435384820fcc18b83478c5618bc2e685fb0a950cee4ad8030863b135402842d589a20c74250411385aa1b5c1884111822604442de41838676060a159cd0705660bba19fc42107250cbe0f28d70802f11e409e81350276005c0994329832a1ca414b813e861f263c4c08987009a260a183c8070fca00c216fc0f7073202ca16ec3ad05b70db41b482f31a3610e420a83d90089032e13480ca85a710e41a38044859710fc06a4073851604dc09a822700e50b16240819e80ef06dc218807685830c8442942b3887e0aca0b9c38702e5070e100824d03850aee2b78135026e069c01842b585de0bcc17d83b500890ace17282e7068e034a156c2ef05e20d1c045406785b602fc00c81a906a2019a14cc083044a0a8a144c20d001e368c05941eb817e07aa139c289010602044ad829883d7009400f8355060d023605f836b06d2020c04083ab04e6106c0f5822d01190a8e1568082853309cc0f5429587ca0cfa13bc2b9057e07aa057c3b7041a02bc05c8508801b0ec4006862884d703c4040426187ae0202017c479005e0db200dc01b0b0106b60d682270061014e134828b00a509762af84ca84af093c29d82970391090e17e82ee846b0a2c0184223851601ca10bc42f0ab9084609d813d1af6175c00bc293002d083e5c88b5503a62dca0f6cb7916b6074c5cc41c185ee31f20cbc43f0882133a0c1c33900890426084810c82ff05fc0e8843482ff2c9c0e98b4082c72f9c5f583ed17e5057e15c82bf03d903be05f807f04ee03ba0adc0df08e5056621e844301c5054e05f80ac823f052c0a68030823b10fc172834701a9046e1b4832906d9046615b822d01e503a61e883b8801300241b440e786920d4c69440e5839207141468269006101ae23c806b075e00ba004c009032d005e0048016812b002404a40d5801203a2069c009071d033600482948197002415140b780120a6204cc0090bbd024e00484b480b3002402c4091801205fa046c0090b59022e00480e6810f00243b84073801209aa02ec0090af101460048576808f00242b94045801211da018c009059500be00482f30872346c1b4829d02b10036106813d0a1208d4006402d87da08f2014c20708ad009e05682290195004617e82c2801721c41104009801200b44a64009857600bc15980470012095408e8027023e0064005802d0582084c16280111b26009c2408475058a04cc0de815f09b211ec29784ca80230474013811f00320b04162815d0576)) (q (ReplayFast.packedGroup 6 0x5621afc17d02cd02361c6808c86bb2f8c16e8be886771394035430589ca0cea039c46f00e6017a16ec4dd05b9066e022818303350b3e18282ce8607157c05e83db04c509a613481c480532ef45a18253005104260e8835e815b042405642f98a6e0b2c2f8415982b2369a170c17b07f9009e1d7802684870edc05941b9848206e2011c2e10216090c17e802308f20d3418182e281030e341ab82e305fa0b841c683a9075e0b8c17482f905d611e41ca8045083602021abc38d05d211e41b4433f89ca0b6a181c38907d6046c17642e1870a0bec14e82e0804f009c05942e785ce0e3420b84391ae50b9e1c6836685570aac04242cf8606011214acb71158e03e45e0429382f61ff2138c62907620dbc14a836c845f2d140038a988193108c6b54081810a03240404229800e2a5a064c22f019105160a281470061088e173841d05c9018e271824f00c6017c14b890080d701ac1d78d8708c2046a10cc47904c5068e6058ba3184601345aa41758a9a120a0a7c479105103d612380f4822f001c268411389961334087c4450acd03d61388166817305d40a740a188f2091c2544025848e00c200fc0b9002b11e46d7801f1452007c51b801f002a11d4515401f802a007c0128a5508ea2912012c0f5017211f4012801f002a028423a8a3a81eb009405c801f002a028407a8475063a290207ac47506f203d408782f505e227ac1cc80070c7a0d72087c37905ae188c2c3800713d503d650482070225028618e8a5108fa292c0508479147202bc50589ed000e03d417a82f1073218f434140f590820b5a050c47906de0de40878a50803f005452b8a7901ea050c0a081a3022e02e4012897d08fa086452f8a4709da028409d801f13f20314003888f0b0e0bd431187be8433297c5238a050142075c2268639058e27e424a862281eb068c08b80b908fa009410c8a7914be03d42938a0481eb297c1bc847901ea0f5c2f38125039607140e3833f051608a40628215111e00740b2813a81eb02fc19f81cb01ea0bd4086c10d1089086653c80b908fa297c10c84ed148d08660d18379142e0d044be41a3822e29c2086c2ef0356043208bc025022e0e640358a17144e291c07281f1014627e20b9c2230979045e0178024818f071c0e484a7044a0abc0f740b9802a294c0d18a42814313b423a8a16804b28f400a8a4d08ea299a00ac015014211f451d8015014211f452c80b9002a00940e980a108fa08744f78583002a028423e8479000e28340578a5e802b031c00a83c3148900560638a45018e0054532831d14f100560638a65018e028453780b908fa1774501811712f608641b781730172050c12c81cb05ee00042ca8015016a020a10cc97b028609640e582f70bba280c23e892507320bc447983d907c2020a0b9c00313ed045e53785dd140611e40b981cb022e0dbc1ec83930932105420f85ff037608e429c83e282e705cc12c4117822e020a0b9c5dd1406050409d801f022f02fc50a804d1449031e05c80a108fa06c40e980c70282050c08b88430bee17f42fa85bb046211341b78379043205cc4ff89770276007c2c180bf078e28420b9c17313fa0c74502417388f20da41cc813d052625cc0b98a0f09160fe2149c13b063a01ac149897d0426256c1ab4219947a290418e8a46822f02e4063814103a611e40f8813d022e08c41b783790431045e05c80c7028207c409e8a3d08f217d431c8a47063a2904081c3d70ce2040a089ca47141202c451e40c7818e0dbc22740c7814202e41de81d3024a179432d85e708f236bc08b84b108f20dac1b482f703620dfc167811312e6031c2628a0e82270eb41f2862d0c42044c5354117814202e41de82f503a604942f384791b5e06c422783790886298408b82f0889f028405c83bd03a604942f2865b0961110e1bf837913fe2984178844304e628421dec1d3024a179c31087bf01ea0dbc40584791b5e06c41de844f13e220842c18973000e031c50744c58b06122e00389f0889f0dbc23c8369075a01ac50b8583000e27e21dec1d3024a0ef42f3847914c229c40578a110887160c1e3c00713e50ef623c8219822e0da45204117947a29041d68a46818f11e4035808d13f902e623c80a11b5e113c51a8a2f017200bc5188379093228a42c384791b5e27a451b8007015e281a05cc39908f202846d7844f145e28d408b80c714620de434184990c72186c3df858708f202846d78a2f089e28d40638a3106f219c405c848b13d213d400383bc822f11e46d78a2f146a0f5c0638a30817311e46d780b9145e031e18e8a3681730bdc23c8daf146a28c43df861b0002000c4f440a1948629d406381d30436028405c8978818f028426240b9800627d2050c509011206c452180a1146636b40a48505027a11ac14982130a1a13dc22740a194ea048424181d30a12290c05c8a01018e050409285e30bce29dc2dd8d1514c60c746838a6d0732028400389f4818f29d4090848303a61424521813d03e206dc2fb85070b76031a05cc0b91485031e08b8a62817301b4284808914ea11e405c8a330292141409e80b508d6031c0f885ab14d902e653a8121090629dc531831d014a29b2050c14d029602240d8847906ba0dbc15180b5003a02e405081f1078e110c10c43f9827604f41fc801e8a0f27d423c80071486298c2838a12898b) (q (ReplayFast.packedGroup 6 0xc8467e836084f3136c2af82790271018e14480628697138423d829d09c20d2c23d415582aa10b213bc2b904ee03ca1adcd2f053a0d2e01783a903350b9e27082e6867b0d2c19e41398abe136c09c834d8a6a10642aa41af835e2462168c10b05a22142197c38106de0ba4192c319020d0b461b7843e8567136c69d403d856600f2156c09502cd0aae076859b10e508a60eb857a8317161c168417784a605dc0c5816683ef094c34e4103981e01345a940a186de0d6c155404793e60c94579402983ee0712013c029004e011c05083350322003c5e08a9b0452040a050cba1008f009c050804700520cd40c8850b1b22082c08780e104ab0ae40d3821d84aa059a087c11d1a0e11f4053402797be009c0508047037a00a2013c02717bd02060c88575079e208c0c4810f12d1009e10e81b10142011c0148027069a08da013c471010200442248026843b2f7c5e48029008e028410e81bd846e06f46c8421d8052011c050833f09ca34ec053420384063642081cbdd03a6040c6c840a1808e00a41568029008e0cbc050821c869b064423e811d0881047e0c7811e843b0d345f881d304390d365e484e304a634ec34e81cb15462d3c5f78a27000e112a050c0a100520cbc1188bf0814300a40508bc8865f011c0148ba9055b136c134cd3b0819034e17e82ef1a0e02fc0108273076a0d34069422f9a3a0e2402e416389c201aa023c02900ee011c1ac826902c60ab429b8bcd044608bc2d242ad82c609a40148bcd09b62e7c111847b045e11d45df821b03a62f4a12fc3330175058e014804704d2097c156807702c6182c5ee88eb0642287a0b1c35900ee088c19a832f0a262d340b18aa10683001c2d2432f979610045e342d18c5e0d8212fc269055a00a419a825f005209a426d804706b211ec2af81911b2209940c484030416092c01842ad9742011c156807705a20c8450d430b849612fa134cba917be09a45ea43098006169213ec1d304f909a6023826900ee2fd45f883ed11d60c845134305832203ba134c029008e09a4116c2531aa61a740c8813b02ce03d408f822c84d32fc42898bc8808f09a45ed804704d200a45d28335178a088c1828b4a84470834111430597d606d454f42698052011c134830505ba097a182c2dd174109a604b802884bf097c5ee410383e22072023c04717d90286271820304d21a1a023c04717be00a403b8bd5175202845e483050a160504513810302490c160e98bf0814300a418284e5014108de2858d91032208dc1d084ca85db0c14050c47b03fe07d40c8850b014213ba023c0291752011c5e484e117e2074c5ef806b043b08745a7851115450b9e1fa838a84bf2f04118c1d301cf142c0738d9080a3011c0c880508453001c5a341b583a602f6288821c808f094c0b88d53032204ec023816680a3138423d82db07520a74035813f0882097c201819b00a2084c2a680bc82db179c2fe81b50249040e1908308817b0a3429c402980ee2eec5ce8029017a040c5d88bb9177a05b45db8a9704522eb40e98411135a341c1db82308453076c5a1822907a228720b6cbb108fa2ee41f6811d135a34ec26f8bad03a610f41dd85e7168618b433385c882072ec45dd80bd005205b45da40bd80ee00a45de8bbb175e02f41f68bb911d60c8450e40bd97620b745da4029973a2eec0818bb11772353426d8d3b176e00a45d681d3017a08c65a1822908962872014c4db1a76145c129816f005235c40e589010776140c236410385da2eec03b8bb117722ebc1bc8b9d09b60b9c5d681d3046217d431c810285cf145c0148a1d06420b9a176cbb51776136c04783ad17610b9e1148cf482db0eb426e816d06d20e141658da685c70eb42388d1b00a205b2165c43b04c50aee0e983791a2d07f631e8d82817b0edc02a80b1017a07f41ef42ad86f22e9a13dc4db04f505661d8815885130c74230423b83a633ca103c2070475020604083af05ce361a11dc4e5071a348c25c83e707460eac1ff84670b26106c17186810615081e2728081071a348c2c984b907520ffa08ecd0705fa04741774205847205a40b3419384a61184270806b053a129c0c9825704be0142031c25300c6129a029c4a500a604da0f5c0b50b5506f623e81bc81cb039469741bd83220b2c1d081998276062407040ef817e03bc03f80831b52059a03bcbb3033207ac5f481bd041608ec0a2807702f21ff203bc19917d22ecc0de820b047605141068b49040a2f0c0f88be703d60b144d88207039607a403b8b0a84772ecc0cc821103d5088e2e483b70486111c1444061855a01820f5cbd9179e081c5f3837917662fa40cc84c103d62d241a08427136106665d98ba303322fa41118bc317b22a745f381d3047611e423e80af17ca2d24003844b144108ee5d1822317862f9c0e98bd9040e06641ac82cb1362050c12c81f10379088e5f48335176506665d18be903322f3a0f5c3b7051106660f5814117ce2f645d9820703320cd45e141eb97ce2f641038bb3027a0f5c10285e70bfa08ec5e1419986f2074c1648198837b36445d940c9852606f40bd80c881ab137c1aa832e807b0bf4178803d076603520edc1eb0c7d019e240810b00ce21420d4c48105fa214411183a703b60f7417681a900ad070e0f281c30575081e1ae8bd8801b1374006415981c612e410384ad01a2) (ReplayFast.packedGroup 6 0x35342af8bf7053e01340918b5082eb05fc0b983ef018e0a7c0088175156635342af82650472127c0918b5e82eb06340b9817f07de031c14f8011009a3534260819b04ca05d411c827f05760a3c5b48435048607c42ee8b18831b05fc0b980c7186e2ad41f7829f00223534260819b04ca05d411c827f051e127c5b085c904860ccc0f8866f030d05fe06380111a9a03fc1324173818e0a7c0088d4d0982157c132819b047205d413f83e501fe2aec24f8b6702470edc10c40ff851a064418540cd9b22142c4b480a903560d2401040c7819a03fc0918c05018e0fbc0b98455186505ce07c8c2f079a28ca091c0ff018e0fbc09181638ed60bd40178a46824703fc063876b05ea048c2c28ca2824703fc06680c707de1dac17a838701f20644073817f039603ba085c119085903fe00880ff193903e60c8857501f212fa07fc01118560044670823118d903e6125835e819b033407c80ff09a62b3c24a8b7881ff01341f780ff16b20de42298639140e186c27f40ff81fe144c5b540ff96d236440c8850b03e2100c0a08a150426021c19085610c5a097c18840f9802232740088c2b172a338463681b515ed03360088cb9018f134c2ff8c13190632f442183c3189d01ae0088cb880cb2e0c1208b4480bb01945fe4053868e0d82017c32119f60d82008c02f0022017416e805318c90176017801109c20a246d7816318ca0ca402e8d95060d00be017806b00222ae4008809715dd01ae008806b002200bc19d84e5012e0cfc218839903e22e4c0518026805f004401782dd192900be008802f05ba2bba017c02f0022031a017c011005e01ae16e8c64805f009c01782410a2e36440c8850b05ba07c41138141037617d42f0812302d2059c146806b042500be0178011019a319c0b18b64819b36440c8850b03e2050412c80cf010e074c4108cdf02c62c1c0b1834b134d021e2f385fd024608140dd402f8022009c0178bfd000e021c61482410b0617f461381bb075a13740f880fe818f0b74613408788c20c74613402f804e00bc00882dd0482001c2c180871b6100be00882dd010e001c2c185fd0146210c1cc802f08c2337a043c1f11b223192032c1d11629014607c802384820fcc2044019826a18cc09b401385fa042c00c835100c90046011801109ca10c40fa81ff067e0e7c19d82dd010e34bc02883070906031c06682b9049218c42a7827507ea0d6c00940cd89ca10c40fa81ff067e0e7c01881ef04ce135c0c6805f0672060c09d80cd0b2605ca063c4e5086207d40ff833f073e0e5c17380310306099a043c02305da0042009c34f0025018e018818d097d008e16e802302c60044011819300c5008e008833b05ba021c0088023018e13946968c4e818f00440118ac1004e1394627822f040e08e4063402380460042117cc7b0a562daa0f6cac3000e2db2043c3ab1581008e52384e506b9004e17882ef073e060a008c2dd0026004401184e11b5e058c194805d9b221f9c285405188c23474017838500b9008e008801308c200bc14e822f00a2120a008c2dd00260044567805316062abc57f82db0c5a103a008c1ed0046000c1798087139a004464140879b0e0ccc16182f5010e214a179c00716f1008e0f680070026014c011806b1735008e03580230c5a0b6a0f6c01303da329c02982e283db07b400980530b0617f417181911b2207c41d081bb031208e41e78167021e05a460a869b197d0b8e2c3862f05b70e9c19985db004d014e029823683db07b400942c1864221ca029c47f00a507b62c3862f12ba0c8453e83a70666176c513405382f606440298d90810f0c8452b406b875e0ea2011c5fd0bce2d6c0f681d88027008c009806b010e0eb432b8abd05c6151c55a406b80262acc5618087075a13740358a8705e60ccc1a98a96810f2b04009c2dd0046004c16d8367000e138404382c085b7004c01182db06cf313c240846085b7004c01184e1098e1384160cdaf18e5004e011801300060b0462789c505a7120408e42c1800e0b045b54087863e2dac6c3885f0585004e04380010b2a160c3308c7b18ee313c240811d138a291c027801303ae032463941d78a7e0c8c2504013890e1224009408787122572011c36705122b04602836703ae310c63b8c4f03a610444e2801105fa2dac0038cf302820bbc011847105a6021a0ebcac1180a310c1b382db075e075c1d5c00716d5075e2c180010bce31dc0eb843d163627141a5c2e706950b6e27082da87130c84523436785ba0d9c6028ac1188631dc16081d3189e104400889c485830ebc1788d8705ea0ccc1608a4686cf2dac1b38c7b180a2b0462180070a2219c463b853f03a613cc2468cf286cf2dac1b38c73180a313c5608c4308fa14442f3811d18ee10f44e2436796d631cc1b384791582001c1ae801486cf310c6028c771582074c003851119de33cc3388169091a25742cf84f2859b0b341b3430389b60c0a13ac25704e9075e0eb844c8467137c215411984660462066c45b01990e161c28388802b125c00a4349869210ba1b2c37d06c9023e26e808e875312dc178850b0102007405643a79b220e8405d43a3848219bc2ed42ed89ca0b7417640cd8832033427c4395872a261c00389a2872b000c0028a88872711f4197427b84f615121c5c3ef004d0d9e1e283fb06f6326a1aec5870c5e)))) (q (q (ReplayFast.packedGroup 6 0x50c55d8003047631aa02bc057036200ac035c1910a1636441e7820b0572208c0d3825d0439015e0088c6d00ae06c401580110322142c6c883cf03e2069c0b38239037617f42fa88210bc210f457a406786420aaa02bc1b1005600444f34021804201dc015c02b05a60084013402b80ce015c015806b002200845da8d4d177a014c50e406b80ae00845dd406780ae00845d74057805600840cf802680a70fb4190802f1aa200b2025c96b0912128a015c02b0042012c0138baf08fe2ee44908bb6809700842138026805700840138011084e2ed2010c021009630ec02b80210096014c1628c0b1926029459180d316e60bf4177833305e20e640158ac880cb072c149406380ce06a2025c05705fa0084029801100ca00f402a8d0708fa0e64031804b18ce2ae42148b6480cb015c010804b18c9015e02b80211876008402b8ac90042015c63f805300ca088c5b984950c82188c1638c9280cb015c0108c9480bb04a40b3405780ba014c0108065009a015c035806f086a088c6a68b15147e319c03ac37b04820e3a037c02100ba015c632819f184d019602e8021002231240328cb303a601bc17c8cb7048206e465a85fd0446173c5be85c715a901be010805d1a9a32d2035cb65033e2d52032cc49033e3042031c47900220a7c132855f02ca133c13184cb05d606ba02ec0530042015c02e8c49009a2d946318c6509820edc21a80b1015a2c540f881ea80bb0084008850b029230440d18223184d015e02980210242015c6248a3f009a2d946328435162a01741bd839b0a39015e010805301ce36442858191039607440e981f10282021c2c18063009a0b241b7805704462e4202bc12100ae2cfa031cad5165a001c0778b7c80af072c04180bf041d014e008802118be00440108c910022014c2138c2280a700445748d910a16064407381f10282072c0e880871676160c0778007171d01462ba8030804301441df802080a300840088051009630f2028c021023a11f417e82ef1a3a0bc404583330022012c5ff8c6b18d229040e9816b092219d2025c11d08fa0bf468e82f1021e364428583290926103411380cd0425008601080570096014c23f819f00a20fbc62083cd1471014e0258057004201442138c3f08aa3102028c05700a230da025c057004200446408acb009611fc0cf8c3c8097004464c831f00a630f4008819f1b5a05241118185027a2dd40f8804b0c4e0cc418a8313193e0f94199809280af0084028805700d601d403780650cae072c02684d30bfe06e403140758042014402b806b189e195c1f78ab518a2090426985d10bfe171c06d81bb16c203dc0f8824280d7015c028806500ea013414f83ef0ed6134c17a82ff0ba217fc03580630482036c0dd80f703e2090c0178a0880eb2ad414f83ef0ed6134c17f85d10bfe01ac62882410372171c06c8b610b9210d41998b1100ea2212035c4db0abe06941a4826280cb015c0288c4f07de058a02bc0210022015c028806500d62aec03781cb0cae004463784fd048206e42fe85cf0c5a171c2ed855716cd01ae0088abb002231a4008812280cb00440288c6c80af0194028c4270043031c028802100ae01ac6228401188101ae0088c3c80af031c008802108ca014402b806b0446026c20085a5159a001c5bb409b95a22dec24a864108a63292035c0c700a2008402b8ca70802328a02bc0111596014c1118b75000e25741908a5080a7004464e402180a2031c010805307de013402b806b0482134c2e885ff01b606ec07b81f104862d441f785d101b603dc0f88243009a0aec5b4406b809a018e5b685c9086a0ccc2648b1c80af031c028802100a6015c5608241009a0fbc3b584d305ea17442ff85870222036c03181ba80af031c0108c7a80a700445ff805300ae0fcc120806b0b9201541db833305ea151c18b802f0c4a18ac30d85cd0bf6180c16b80d903723414255852280d709040088abb002214ac5b34057802231ba029c01118d9008602880c700a60fbc02680570042088c0358a068043031c028805300ae0134054802116b9015e02683ef0a26015c11180b304821dac26982f50ba217fc1c3802f01b2036c0dc81bb039e07440e68283013607cc122860506ea027a059c3ef143201ae280802e80af02a402b406383e203dc0808041103e2214429839906ea0dc418d80b311ce0d8a02bc04d0ed605cc5cd40538022015c57c856d0482018c1118a9100a627ca031c01115ed015e00880570a4230b41208063044611da031c0111855015e0bf80570446004403182410a56284419083610c320c04315836f02da17340e581d101b22c2406e808480c700445cb800702e9015e03582410a560634010c1f90aea018c15c83a71b2205cc1d48057004106360088b9482ff00441f9806b04462e5c00383f3002205d64ae832114e501ae0088ce280a30044063855300a230dc5fc8065189e2ad426985d10bfe314412081b90b8e34140e88b61086a2cba032c0111895014600880c70aa601ac028822300ca2b141a08b6e80cb019456e80a99b2209040f885be80cb088c26985ff092a01942e24051818e01ac64181751702014456d4021815200820bac76b02e70e9c1a483a880a30144660406b802232ec56b8c8100d6088c5bf805187860142091c547080e0edc2a440c7818e05cc0ba817f031a) (q (ReplayFast.packedGroup 6 0x6440b340158abe138400a836a807707ec09e811f027d008e2a28ae480370744225401584fe107c137400d801a019c604801518422e841208d9103e2305c0dd83a307e617e4199868507961492006c0670046321400a8c8f17820fcc01d800d158e29340c8804313923644201801b18fa0d8430c862f06de125415180bf16e1006e0f88ac7071a023414c8b71052a02d4003801a8087323c5e083f3000633fc2c383330c5e364405d833106c2180418c835718f900360338023158e00ec00a8a4d190a323c5e083f31642056c5b8800d191900ee0378067004600546438ac7190a00ec0218c7d191e29341f680d306c20e6431784950892054c5b8404397822934021847d065e001c03440438892323c64480a707a2054c0038b70807732146438c8f178200ec021406f80ce008c59080151782321c5638c8f149a0fc40ad806996e2102c646404387e22b1c4e48003068a0ccc224819112d2174c03480428047019c011814e809f17342fd804e8047008c037801500ce01ec0138081010a090429582310322039c0e580ef171102161188cd48103064428580e71b2205040e581f101de021c2888b8480f702f403d8027048214ac0428b05001a2cda03dc085167101be0118067002a01bc03d8081104217f401382410b89020601382410a562694006808080f7019c00a89df00ce005413e8cd480df019c044402380ce0214011806f16660644073850b1b22072c0a081f101de021c2888b8680df019c042802300de01ec1f681910a1636440a081f1010e009c2e785830482036c02083a280f70054033808500462ce40c880e70a1636440e5814103e2021c0778511171901be59884490322039c2858d91039605040f880870b06001c5c28117017e054c041819701d1008e00a806700f601bc01381910a1636440a081f10746021c01180410b0501be00a8067010a01ec6618b3113b6000c41085e70bfa076401381cb048201ba03dc12913bd01be2bf85cb07e204140508d88809f344c12083f1128e013c0dd4067802a019a015c0030055019e01081910a160f3c1588254809f026c06d404982d6192a01bc183056900d626d882e8057013c0554015802a00ac01a8037190e2b1c6048c7d004e01244e48a4d190a322c1a18b210322118407080ff1b22142c08781670296120c0be81fa809332140338a4c806f31f46428c8b17820fbc1e68a4c806b0054015819101b23232015c015005600840888ace80570044010802b02223272015c0210322044401383cf0c2a0ccc64a83450006273200ac02b006a2aa40248c0f182e00dc0378c19004e00540c8846101c236445a9810f03e2028c1cc808e802b13844da801508c101be01a8049006e303c0378ba101c2040a037cc17136a238c0754037982e303c5878191174201bc60c84e108c200544da80ff1b2228bc0b381f101be0c840b480370b4217ec4008c1c802b2aa44718825098e188c60d82c1002901be5d08b0f181e040c1bd85410702306c47180f91369012601a819101b2307a01ac0350092004455680b3004d012601081911b22142c08881f1136e000c2c185fd037608e40b381a7079d00d60108111155e00440568021004e309c4db8a3700de000c69d8457186100ae0248011006a0084091802b15062bb4574898d06fa0e740a18109151e01ec37a80ce824700ac042899d04fa2cf2076c3ef0451012601a8048817b2cc4042c1d101cd01261e480e6806b00d4042802b046229a201ac085004200ac01a81f10462278c57681430006013c41080870156061417a86d1009100d609e803502320572044c9db04fa3312042c08904622b8c091808513ba050c0764085810a331456f81d3029a02f45c2414d83a602fc13b842d0282053409282590546179c0f8836f1a2a358c24e4085810a053e1188ae2810b009c1f78231029e2e240038473070203741b780850396086a0a7c3ef017e053c0e58304829f09dc2168141029a049420282a28253000c0a181911b2207c42c18086824708c46654117970a003c106830c8223157c0c8819881db36440f8819101ce021c0e9882113b903860c88449050e03fc0778d4902cd022604481110022331a044c2e709c200440888089071a348c1b4826b07ee09cc30783c081130384088846101da02240c8810f80220a846a1810f050903b628581411b2207c40c8801101ce021c0e581d30b322e245718cab01da03bc4ee4111802211842af819101760974087c14f067904060038005131503860088101001a283c270826901c1040627080110202043c1c6836904e62e2a087c461002206446c8850b141e29644f8801f03e2050426882590006072c07789728203038404484e100220e34691802706d2255c1f283f707820c6418a82610c56037457285cd08b10386230801114b227c408b801e81b3136c69d841281a70c8401640ad815a3032066c47f012212ea063c3f306c2211c68c40b3954e2abc0268223150902b602b8c22815313e442580e2813f0ec41b6408d871a02fc046868104d611e421282e8813707c416f4093841a20c2045c97f000e2652037c1910a160f3c0d381890a5e059a035c3ed061100ae02b81b1005606442858d91004e03840f884d3034e17fc28f816680af015c0d8802b00de00440358bfe80df00446158057836200ac0088057137e) (ReplayFast.packedGroup 6 0x2b6a012c33700d200346ca802306520c1a011c00d01de00940c8898b004603d40078ae480470094006847f0046009403e8a81009a0184570837d15ce07f456f407d801a01f4046c47f1a82024407c813280fb00941528ae4808b004403e8ad6804b004400680ef004a263c5748af7008a2b5c1118a91084227ca022c061001a011419582e0804b00343f2847f08f60044030808d0422051c01284e7008a0cac1fe8181012207ec05b828d0aca065414d4025804a0032046c0610126023456d833515890236046833515a22b2402989ec811b2c0c0468aee8127003407781b108fe11ec0088061009a139c111807d06f212642ff80930212082c085409383960f0c0db407d95ba262456a8a8b07da0c9a030c00d01de044432b804d15ee01844c98adb15de0bdc2c28aa280c3003410881470205013e02780611569013e027804d021e2aec53f807d156e2b0401e80a50902019a03ecac1021e2aec1be8ab9156e03440ed83d307022a5a027cab7009e043c55d8ab900fa0bf40ab404f95662ae4027804c80fb261403e8a87016211f42408abd00ce1cb404985e712d627aa058c10f157601f41e985b11a5e2b0a049c1410286019c0f28d7a809f06c40498ab5004226140878abb01a20dbc1be8ac114fe013c03381d3087a050c12c85e703e218b4058872d150d02c62e480b101360ccc03d80e8809f06c4010810f157612041108d4d06322b0c2d8803f07a618ac0278a9681a3024c55a802115662b044c2810f1576034403384811a9a2b0c2d888850aae0f4a068c10f1576074c21e814304b20eec2f381f1150e34541db8d8301a22b0a049c021130a01340878abb05ee161454b407d83b62b02030cab9021e2aec54b83ef00c218ec2f4836113d501860878abb08a60136026806100fa0b1455f406180c201f60068abe80c3264408b8a9515c62afc026821100c2046403e809315fd046655f804d090215bc04c820900b1045e026848115da045c57a8005065e2a8208bc01115c5013655f8aff15c62b640088af504460cd454a8acd009a2a82080c10115190446008810f001a17642068ae4821f004455b41038fca030c08140259b2a040c3f28024821711fc09a813703020512084c47f026a04dc09f8147032a0242082c0031571040e0c884a480c3018400640ff80062b7a07cc47f01f103d600280031519017e12381e300bd032662b816b1479030e125825081470afc061810a812b094c44084e3038e08941cb80c902720254051821502ce069c2b840d984a6220427181c7044a00340bb815501ea0e5c018809501b2059c29a84b31a5d03d6129817704ea36ac2718881038e08940f7838302fa03d42a78963098634ec25e825b065903e60a280910fe103be23f819e81d7001c5b140e993d619d455e40e796260d9462c40e58b162b0a071c47d0c7d03861bc85b2803305ec23f80210526175c6b582bf02be0062066c03109ae0332014c1dd0051032627180c881b7138c06982531a5e071c0ee812f0559036614b816e81a7078468f40a3814600c2064c24f0145031623f80c8817700c41268201039102d60ee8150813f16042db8d08810f027c31480b51b4d00961268024803b079405d82330ade04d40e180f3018a007404340cf83ca15bc05e81c3015b02b407940bd83ce046409a40bb856e030c07940b588ba10dc16540b387da1862056c60901f5028e2b080a28157094c6d240a98042272a053c31f0642007a051c34d0a75028604a84ce813b0cc433681b8808b0e942608d1d0089025e0f280968137347401b83d919d1025e1aa81c6811f0ddc1b982168113000c25a40878022223a01ec011007901e604e800c80cf019c0068aa480cf019c03c8085801a2ffa03cc00d010e02145fd8b0d18060df40448bf7004207544d98079173902265fe8253004e0fbc34e8a29039615ea043c00d17fa0034601808717f2009c1f783cd1451021e006808517f6021c01089b30006009c514845718020acc602408789c60e5c129869d03be02540b38d3b04f23012042c00d17fa00346018c0717f602142008bf8810b00345fd8c07010a008403589b2810b2fec0428b51000e301431f847d1452009c22b8c00810b076c602407b88fa0cac1c882e880cf00445fd800d810a019c03d800d1855021603d80670022307a006c00d066a019c557800d00ce307c613802704062d6c04280e503e2001c051876d068902162f68c3480df139469d4067801a01bc04b800d00de019c1dc84e50022064404383e7010a12e2043c01101c6065c0544085823610541ff843b017501be006833500de2bdc037800d010a019c037800d010e0cd41018b94810f0cd4003808705c6338a043c33519b101be00683350112021c037806715ca2c0c046c05313f10226043800d066a2bba043c08700de00341168089066a080c5c58b9b00a6285a044c335045a001c2c08d13004e114c67285ed19a5021e037800d066a080c5c98007066a331c27d8cdc80f70cd4006406f801a01bc19b800d066a01bc56d800d066a019c0de406f801a01bc03d8085866a333203dc00d066a01bc033807b19590206001832e80f70034101800d0a16009c0a08cc719ae2e2c003852b19e60cbc11c81cb0a1d01be033800d00d30cd40c8850b1b2207fc1d084cb035a091c0b3817d046d019e116800c8087))) (q (ReplayFast.packedGroup 6 0x120401d4019809e01b400f848108f6047400d803300060f544e0809b02f60a4c6bb832b10fa254400c80c504ae0332019c01f090211ec01185b1065e01245db84e30031006e00f8481023a008c027801b0b620cbc0248d4d1775006e011800312e20c8c4d6802307de037c083821f0c4a18ac2ce85cd0066035c01c804e802b008c0048c55004a28f400a804d00360c8c62b847d06322ec41f780411626039c2bd806517f501060048c551762008c1f78025147a0054026801b0646315c23e831900f61f3c172832f06de1f2c31d85cb0bd2013c0c3893101d60ccc02082cf014602fc69d80d701ba01fc4a88c5b0ac6028200dc02300123154012801b06de0df45898bb107de041c0d9821f073218ac2e6804f126203ac0a9868101ee1142014c03f0c4a194c32e80808037002462a80230b822ec200ac379012100260088a3d002a004400d84e500a6120404b807300122c4c0e581e106de2ec404f804f126203ac2d7802880a7006c2728023002a00441ac805b00a6315c064832300aa2c4c691805f07ca19dc18a84e91a050156011801100a6315c191835900b6032401284330bce168c675802680a70054037801b802201840278015002230e4011835900a6161c317805518ae0c8c18a8c5b07ca151469184811626006c02d40559a760052029c01101d6316c1d886290606021a00ac011147a009400880151626311c1bf8054802b008c0278011188e28f400a84e500d2004400a815918b500560088c47147a008c190804f187201541b78bb100a601f44dd88250c5e005203ec681017e03c404182e70396027402440539762008c02983f300f90156011832100220b6467b801480a703ac0c5404d8116311a024c04d004631bc0298049180e120402a8bbd01ca0cba024cc5d0092014e6288c5d002231bc012835900a5000623c800080a7317463780531491015608e8c5c80932ef402780550092271a02ac2fd012a07b402a8c7a812b0bf40088c6f012a02ac63a4095802231bc04a8a48809329240a18003002231bc024802b18ea0bd4055c47d05ca0c94011401f803e022a014c0290175007e027801f0006008c0128379070202aa00fc023003e009422a80ab81c2287200fc0ab004a03842008a49003e34ba055c02112e20384012408b8046004462580ab16c202bc010808b07de2eba045c0111896022c4dc40af83b6313a055c0050022312c01184eb175d02961be819c812b115c011408b86122ad202bc01100ae30f2003c003000e0e5404589ab12da267c03a89a881270b3467a4091816601f61908c5d00fa024431285e10c36227416c8c5906f231542ec8bfb091e04940e581d302e230e2048cbb10626087c1998c5504f6316a03ec0150642189430d82d9113a18ac2fd865d0bc2315c62e8c5b09b6121c247855f094225ac29e8bfb0a6a036c01282390cf630e200ac0230642005403e8c55007e317426d8c5a80fb0054030c4dd18b50056011807d08f6315c190806118aa367430f865b0c3a195418a83e506d60dbc0128c5b002a3174040c53f03ae1214278407d80460c8418a8daf18b601f41c58c5480fb0c8455b827100d303ac1ae4061843e2ec202dc08500222fea029c0e1004501360088c5c808f008c1908a40808b01140d8802118a901160238a410902011409981370342072c153823902cd011e2408a411ada0116011848102f631a42bf85e906460cc4637803b9a9a31b201acb67005f076c6364025806a00942c38c591772134c0114025809e00940018c590042270a012cbb918b200946268023002231ac1f78a45064200bc6a8823c804b29140128c6b0076270c011804f0006115c1c98c70807700ec6018023008e2c64026802500890136011847d18e211a41f78034808f008c023803508fa31c422b8c59000a0bf40868b68808f08ac022cc6b05a2316201dc03b008a120406a80cf003a316a022c03b148a02ac63c8023189a3164008805318d500ee01d8a4500462ee46268321004a3134635849b09a900ee5dc8b19148a31640088c6b00460fbc240804f02b62da40318081138500d6635802580223162011c02318ca00946298021137a00d45fe80450076312463184811a9a0d64062810518c216043018060808b00ec62484811a9a319c0128045187500d60128c53004226f46328c3b007631240a18c63022a074c11c825903e200d46338045848201da01ac03505660adc09c4025807631240128bfd0902318c6298047162a04746978077008a319a012cc5318c600ec6248047162a02944de8c65073a009201dc55b18a600ec01089bd00b6188c412804e8077314c01d8b65009a318a030cc6709fa0aa2011c02318bd01362dc8495009d011e63280d5008e038c0118c5f18a6076c683804f16ca0e64003809509fa3622023cbfd09be11ec23e8c61137a28fc024804e807700ec6324045937a0df407e892d1876344c47e8c53004a319201dc1db18a500960ed8b64804700446294005800e013a000c02500c20004057802100c2008c01d8005131e2a44023851a800b0094026802306f213ec0228005061d011654984af151d00ee006848100461034022400180c20034026848100762b8456980690c36102c080800080771f9401d8179105901a61bc823e80c301340118af715ca01841bc8afb095e2bba030c00d0902) (q (ReplayFast.packedGroup 5 0x279403a89e0800f002c23c8009000a1f94201813f027604ac0b3828b0062034c0098011018604b4000823903e212046d6847f002a005c053895d000e003c00c4017933227644eb89d50a6e02944e940158022000c41085fd0376005429b85a5190100560538092802711e400480050fca100c09f813b0256059c145803101a6030c11c81f1028212040058dad0242004c00a8017014e006c2fe81bb158e29340e0802a80371884439401798fa118c6558bcd195e2cac52c832303aa027200ac9cf135e25cc4ef80c71335004e00480051b5a276c0048479000a1f94201813f027604ac0b3828b0062034c11c81f101fe16042fd81bb19090036006803080170014004800b0026005400b82af02f202342058019800a00243f281910e52059c06182910226117c26c40178012002c0098015000a1f940284015856e03040794013800a002c00982b708d603ca009c013000a002400580fb015a09b40bc80428017001400487e503ce07a4018818f122e002c6d7800c8027002400287e500f205246d6818f02c200c40f48130801b0ca4002400b8012001423c8017017a15bc04c819f00b202b40c7828b00b900260068005804600540048005004e002c045858f0049002e00a801300160014013800900461dac17e8d1d009e0fbc2d282bd0ed60c241e985e70cc20bec4b8803700f627040b583230095004e0058009000a009c0118015009e0fbc012876b06120bf44cb80ed12e1002e00280668013001400a80090046015c005801314820c8c634847d0c7e31b2009c00b0046001400a805700120214520801303ee013c0e58411137e0bf41f486250bc2049c0b580d918d1004e02480050012008c00a8057009e2ed4198862f092a00d2005c0150116002c004804f002a001401180570116363c01a400b8012011a002c015000a002400f8019162e013c00589bf000600ca005c021003a07940518479038a02e40e380d30469001600a8009090200140108851002602d4031801d1afd001600a8481003200240058b17000a033c61e80451769002e240800b0092353402789c50046000c1978bba8017002c0118015009e145c062806b1381002e01183ed003618b468a803f0632002a00dc68900460fb400a8025055214fc0df82810cc200bc00d886b064600a416a808f005900be02780030b62008a00dc48112e200f452340058012013c002800316ce018c4df40198032006c004804f000a000c5b389bf005e008200dc019003600ce004808b008e2574011401b80320024240811d148226fc00d804900660024011831906460b846344033809e000c004802300e22ed200dc0090032) (ReplayFast.packedGroup 2 0x800500121f940c88d91000604dc0658166800700140c8840300121f940bc817b00190006002819100120014240847900161f942018dad027604fc0a0812b025a07c40b3823901860a2c01880d300260044000800700ee003c00185810afa17ec2cb81bb149e022463f400f802225d4054899d13a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22421 : (runProg 6 (evenMask 217) (s22421,get4 s22421 0) p22421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h52 h57 h67 h69 h77 h85 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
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
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have good : Claims4 f s22421 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5649,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1398,(R Z6912 u70 70),Z1398,Z1398⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7496 u19 19),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3564⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6048 u70 70),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z7044 u35 35) u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2558 113),Z7690,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩,⟨⟨Z739,(R Z6324 u77 77),Z739,Z739⟩,⟨Z1853,(R (R Z7171 u71 71) u122 122),Z1853,Z1853⟩,Z3041,Z5027⟩,⟨⟨Z1139,(R Z6732 u71 71),Z1139,Z1139⟩,⟨Z2159,(R Z7360 u59 59),Z2159,Z2159⟩,Z3323,Z5226⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5749,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),(R (R (R Z6938 u70 70) u77 77) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2387 112),(R Z7538 u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3639⟩,⟨⟨(R Z536 u9 9),(R Z6106 u71 71),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1629 32),(R (R (R Z7079 u71 71) u77 77) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7724 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3886⟩,⟨⟨Z883,(R (R Z6416 u19 19) u35 35),Z883,Z883⟩,⟨Z1931,(R Z7239 u35 35),Z1931,Z1931⟩,(R (R Z3126 u53 53) u57 57),Z5072⟩,⟨⟨(R u96 Z1232 96),(R Z6766 u19 19),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2218,(R (R Z7402 u35 35) u77 77),Z2218,Z2218⟩,Z3376,Z5267⟩⟩,⟨⟨⟨Z318,Z5834,Z318,Z318⟩,⟨Z1485,(R (R Z6964 u19 19) u70 70),Z1485,Z1485⟩,⟨(R u112 Z2433 112),(R (R Z7585 u19 19) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3706⟩,⟨⟨Z594,(R Z6184 u19 19),Z594,Z594⟩,⟨(R u96 Z1653 96),(R (R (R Z7105 u19 19) u59 59) u71 71),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 Z2821 119),(R Z7768 u59 59),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4821⟩,⟨⟨Z989,(R Z6560 u122 122),Z989,Z989⟩,⟨(R u48 Z2045 48),(R Z7284 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3164,Z5138⟩,⟨⟨Z1287,(R Z6813 u19 19),Z1287,Z1287⟩,⟨Z2240,(R (R Z7435 u35 35) u77 77),Z2240,Z2240⟩,Z3433,Z5348⟩⟩,⟨⟨⟨Z378,(R Z5958 u71 71),Z378,Z378⟩,⟨(R u32 Z1532 32),(R (R Z7002 u35 35) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2475 112),(R (R Z7607 u19 19) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3816⟩,⟨⟨Z677,(R Z6282 u122 122),Z677,Z677⟩,⟨(R Z1759 u97 97),(R (R Z7138 u35 35) u71 71),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2936 113),(R (R Z7830 u59 59) u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4921⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z6650,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7322 u19 19),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 Z3252 119),Z5173⟩,⟨⟨Z1338,(R Z6856 u101 101),Z1338,Z1338⟩,⟨(R u112 Z2286 112),(R (R Z7460 u35 35) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3488,Z5476⟩⟩⟩,⟨⟨⟨⟨Z141,Z5712,Z141,Z141⟩,⟨Z1403,(R (R Z6919 u19 19) u70 70),Z1403,Z1403⟩,⟨(R u48 Z2352 48),(R Z7513 u35 35),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3595⟩,⟨⟨Z512,(R Z6062 u70 70),Z512,Z512⟩,⟨(R u32 Z1582 32),(R Z7057 u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u52 (R u51 Z2635 51) 52),(R Z7700 u35 35),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,Z3871⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R (R Z6342 u59 59) u77 77),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1866,Z7181,Z1866,Z1866⟩,(R Z3049 u115 115),Z5058⟩,⟨⟨(R u85 Z1175 85),(R Z6738 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2167,(R (R Z7367 u35 35) u122 122),Z2167,Z2167⟩,Z3328,Z5245⟩⟩,⟨⟨⟨Z261,Z5781,Z261,Z261⟩,⟨(R u96 Z1445 96),(R (R Z6946 u19 19) u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2403 48),(R Z7545 u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3665⟩,⟨⟨Z548,(R (R Z6120 u19 19) u71 71),Z548,Z548⟩,⟨(R u32 Z1636 32),(R (R Z7086 u35 35) u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2773,(R Z7736 u35 35),Z2773,Z2773⟩,Z4751⟩,⟨⟨Z920,(R (R Z6440 u19 19) u122 122),Z920,Z920⟩,⟨Z1950,(R Z7245 u122 122),Z1950,Z1950⟩,Z3134,Z5093⟩,⟨⟨(R u96 Z1241 96),Z6772,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2226,(R (R Z7409 u59 59) u77 77),Z2226,Z2226⟩,Z3385,Z5293⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5865,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1499,(R (R Z6970 u19 19) u70 70),Z1499,Z1499⟩,⟨(R u112 Z2437 112),(R (R Z7589 u19 19) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3719⟩,⟨⟨Z616,(R Z6224 u122 122),Z616,Z616⟩,⟨(R u96 Z1657 96),(R (R Z7120 u71 71) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7775 u35 35) u101 101),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4850⟩,⟨⟨Z1018,(R Z6574 u35 35),Z1018,Z1018⟩,⟨(R u112 Z2061 112),(R (R Z7299 u77 77) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3182,Z5143⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6830 u35 35),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2254 48),(R (R Z7442 u59 59) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3443,Z5368⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z5970 u77 77),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1546 96),(R (R (R Z7013 u70 70) u101 101) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2479 112),(R Z7613 u19 19),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3831⟩,⟨⟨Z694,Z6290,Z694,Z694⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7145 u71 71) u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2958,Z4935⟩,⟨⟨Z1095,Z6688,Z1095,Z1095⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7329 u19 19) u122 122),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3264,Z5185⟩,⟨⟨Z1350,(R (R Z6887 u70 70) u71 71),Z1350,Z1350⟩,⟨Z2310,(R (R (R Z7466 u59 59) u77 77) u101 101),Z2310,Z2310⟩,Z3496,Z5508⟩⟩⟩,⟨⟨⟨⟨Z159,Z5727,Z159,Z159⟩,⟨Z1408,(R Z6925 u70 70),Z1408,Z1408⟩,⟨(R u48 Z2363 48),(R Z7523 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3616⟩,⟨⟨Z521,(R Z6074 u70 70),Z521,Z521⟩,⟨(R u96 Z1602 96),(R Z7061 u71 71),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u52 Z2645 52),(R Z7705 u101 101),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3876⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6370 u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7217 u19 19),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z3075 u59 59),Z5062⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R (R Z6745 u71 71) u122 122),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2180,(R (R Z7374 u101 101) u122 122),Z2180,Z2180⟩,Z3337,Z5258⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5807,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6952 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2408 48),(R Z7559 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3672⟩,⟨⟨(R Z563 u67 67),(R Z6142 u71 71),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),(R Z7094 u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2777,(R Z7741 u101 101),Z2777,Z2777⟩,Z4761⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6448 u19 19),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1976 u70 70),(R (R Z7257 u35 35) u101 101),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3147,Z5110⟩,⟨⟨Z1254,(R (R Z6785 u77 77) u101 101),Z1254,Z1254⟩,⟨Z2231,(R (R (R Z7414 u19 19) u35 35) u77 77),Z2231,Z2231⟩,Z3397,Z5305⟩⟩,⟨⟨⟨Z356,Z5871,Z356,Z356⟩,⟨(R u85 Z1507 85),(R Z6985 u70 70),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2461 48),(R Z7596 u19 19),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3759⟩,⟨⟨Z628,(R Z6242 u19 19),Z628,Z628⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7127 u71 71),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u52 Z2852 52),(R (R Z7788 u35 35) u122 122),(R u52 Z2852 52),(R u52 Z2852 52)⟩,Z4875⟩,⟨⟨Z1029,(R Z6604 u101 101),Z1029,Z1029⟩,⟨(R u112 Z2071 112),(R Z7307 u19 19),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3207 u122 122),Z5147⟩,⟨⟨Z1315,(R Z6840 u101 101),Z1315,Z1315⟩,⟨(R u112 Z2269 112),(R Z7446 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3449,Z5388⟩⟩,⟨⟨⟨Z472,(R Z6020 u122 122),Z472,Z472⟩,⟨(R u96 Z1556 96),(R (R Z7020 u59 59) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2483 112),(R (R Z7624 u19 19) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3848⟩,⟨⟨(R (R Z719 u70 70) u77 77),(R (R Z6298 u19 19) u77 77),(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7151 u71 71) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z2967 u50 50) u57 57),Z4984⟩,⟨⟨(R Z1119 u21 21),(R (R Z6718 u19 19) u70 70),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2138,(R Z7344 u35 35),Z2138,Z2138⟩,(R u48 (R u32 Z3284 32) 48),Z5196⟩,⟨⟨Z1360,(R (R (R Z6892 u35 35) u70 70) u71 71),Z1360,Z1360⟩,⟨Z2314,(R (R (R Z7486 u59 59) u77 77) u122 122),Z2314,Z2314⟩,Z3534,Z5583⟩⟩⟩,⟨⟨⟨⟨Z185,Z5744,Z185,Z185⟩,⟨(R u32 Z1420 32),(R Z6931 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2377 112),(R Z7532 u35 35),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3620⟩,⟨⟨Z531,(R (R Z6092 u70 70) u122 122),Z531,Z531⟩,⟨(R u96 Z1606 96),(R (R Z7072 u71 71) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2748,Z7713,Z2748,Z2748⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6400,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1924,(R (R Z7224 u19 19) u122 122),Z1924,Z1924⟩,Z3108,Z5068⟩,⟨⟨(R u32 Z1215 32),Z6754,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R Z7395 u59 59) u122 122),Z2189,Z2189⟩,Z3357,Z5263⟩⟩,⟨⟨⟨Z305,Z5813,Z305,Z305⟩,⟨Z1466,(R (R Z6960 u19 19) u70 70),Z1466,Z1466⟩,⟨(R u112 Z2429 112),(R (R Z7579 u19 19) u35 35),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3697⟩,⟨⟨Z588,Z6170,Z588,Z588⟩,⟨(R u96 Z1649 96),(R (R (R Z7099 u19 19) u71 71) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2782 u117 117),(R Z7752 u59 59),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z4775⟩,⟨⟨Z967,Z6532,Z967,Z967⟩,⟨(R u119 Z2009 119),(R Z7264 u35 35),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z3156 u117 117),Z5124⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6808 u19 19),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2236,(R (R (R Z7420 u19 19) u77 77) u122 122),Z2236,Z2236⟩,Z3420,Z5310⟩⟩,⟨⟨⟨Z365,(R Z5895 u77 77),Z365,Z365⟩,⟨(R u32 Z1521 32),(R (R Z6992 u35 35) u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7602 u19 19) u35 35) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6258 u35 35),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7134 u71 71) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2892 u116 116),(R (R Z7801 u59 59) u101 101),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4904⟩,⟨⟨(R Z1039 u116 116),(R Z6626 u101 101),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2083,(R Z7317 u122 122),Z2083,Z2083⟩,(R Z3234 u59 59),Z5160⟩,⟨⟨Z1329,Z6847,Z1329,Z1329⟩,⟨(R u112 Z2279 112),(R (R (R Z7453 u35 35) u77 77) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3456,Z5412⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6040 u70 70),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R (R (R Z7034 u59 59) u70 70) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2508 113),(R (R Z7631 u19 19) u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3860⟩,⟨⟨Z735,(R (R Z6314 u35 35) u77 77),Z735,Z735⟩,⟨Z1845,(R Z7157 u71 71),Z1845,Z1845⟩,Z3026,Z5003⟩,⟨⟨(R u85 Z1126 85),(R Z6726 u70 70),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2144,(R Z7351 u59 59),Z2144,Z2144⟩,(R u112 (R u96 Z3310 96) 112),Z5211⟩,⟨⟨Z1394,(R (R (R Z6899 u59 59) u70 70) u71 71),Z1394,Z1394⟩,⟨(R Z2342 u101 101),(R Z7491 u19 19),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3557,Z5614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5658,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1400,(R (R Z6914 u70 70) u122 122),Z1400,Z1400⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7498 u19 19) u122 122),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3566⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6050 u19 19) u70 70),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),(R (R Z7045 u71 71) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z7695 u59 59),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3868⟩,⟨⟨Z740,(R Z6330 u77 77),Z740,Z740⟩,⟨Z1857,(R (R Z7172 u59 59) u71 71),Z1857,Z1857⟩,Z3044,Z5028⟩,⟨⟨(R Z1147 u70 70),(R (R Z6733 u71 71) u77 77),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2162,Z7361,Z2162,Z2162⟩,Z3325,Z5230⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5750,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),(R (R Z6941 u70 70) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2388 112),(R Z7539 u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3641⟩,⟨⟨(R Z538 u9 9),(R (R Z6110 u71 71) u77 77),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1631 32),(R (R (R Z7080 u59 59) u71 71) u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7730 u59 59) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4742⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6420 u19 19) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1934,(R Z7240 u101 101),Z1934,Z1934⟩,(R (R Z3130 u53 53) u57 57),Z5077⟩,⟨⟨(R u96 Z1235 96),Z6768,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2219,(R (R Z7403 u77 77) u101 101),Z2219,Z2219⟩,Z3378,Z5272⟩⟩,⟨⟨⟨Z320,Z5849,Z320,Z320⟩,⟨(R Z1488 u21 21),(R (R Z6966 u19 19) u70 70),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2434 112),(R (R Z7586 u19 19) u59 59),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3708⟩,⟨⟨Z605,(R Z6198 u35 35),Z605,Z605⟩,⟨(R u96 Z1654 96),(R (R Z7106 u19 19) u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 Z2822 119),(R (R Z7769 u35 35) u101 101),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4831⟩,⟨⟨(R u52 Z1005 52),(R Z6564 u59 59),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u48 Z2048 48),(R (R Z7294 u19 19) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3165,Z5139⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6815 u19 19) u122 122),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2241,(R (R Z7436 u77 77) u101 101),Z2241,Z2241⟩,Z3434,Z5349⟩⟩,⟨⟨⟨Z379,Z5962,Z379,Z379⟩,⟨(R u32 Z1533 32),(R (R Z7004 u35 35) u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7609 u19 19) u101 101) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3823⟩,⟨⟨Z678,(R Z6284 u122 122),Z678,Z678⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7142 u35 35) u71 71) u122 122),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2937 113),(R Z7832 u59 59),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4926⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z6652,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z2110,(R (R Z7323 u19 19) u35 35),Z2110,Z2110⟩,(R u119 Z3254 119),Z5178⟩,⟨⟨Z1339,(R (R Z6860 u101 101) u122 122),Z1339,Z1339⟩,⟨(R u112 Z2287 112),(R (R Z7461 u77 77) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3489,Z5479⟩⟩⟩,⟨⟨⟨⟨Z146,Z5715,Z146,Z146⟩,⟨Z1404,(R Z6921 u70 70),Z1404,Z1404⟩,⟨(R u48 Z2360 48),(R Z7514 u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3613⟩,⟨⟨Z517,(R Z6064 u70 70),Z517,Z517⟩,⟨(R u96 Z1599 96),(R Z7058 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u52 (R u51 Z2636 51) 52),(R (R Z7702 u35 35) u122 122),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3873⟩,⟨⟨(R Z773 u77 77),(R Z6346 u77 77),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1869 u116 116),(R (R Z7194 u77 77) u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z3050 u115 115),Z5059⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R Z6739 u35 35) u71 71),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2169,(R (R Z7368 u35 35) u59 59),Z2169,Z2169⟩,Z3331,Z5247⟩⟩,⟨⟨⟨Z262,Z5782,Z262,Z262⟩,⟨(R u96 Z1446 96),(R Z6948 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2404 48),(R Z7550 u59 59),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3666⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6126 u71 71),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z7087 u71 71) u101 101),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2774,(R (R Z7738 u35 35) u122 122),Z2774,Z2774⟩,Z4755⟩,⟨⟨Z922,(R (R Z6442 u19 19) u59 59),Z922,Z922⟩,⟨Z1967,(R Z7248 u35 35),Z1967,Z1967⟩,Z3137,Z5097⟩,⟨⟨(R u96 Z1244 96),Z6778,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2228,(R Z7410 u77 77),Z2228,Z2228⟩,Z3392,Z5298⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5866,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1501 85),(R Z6982 u70 70),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2456 48),(R Z7590 u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3724⟩,⟨⟨Z617,(R Z6226 u59 59),Z617,Z617⟩,⟨(R u96 Z1658 96),(R Z7121 u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7779 u35 35) u122 122),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4854⟩,⟨⟨Z1021,(R (R Z6590 u35 35) u122 122),Z1021,Z1021⟩,⟨(R u112 Z2064 112),(R Z7300 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3184,Z5144⟩,⟨⟨Z1307,(R Z6831 u101 101),Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R Z7443 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3445,Z5371⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z5977 u19 19),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1547 96),(R (R (R Z7014 u59 59) u70 70) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2480 112),(R (R Z7615 u19 19) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3832⟩,⟨⟨Z695,Z6292,Z695,Z695⟩,⟨Z1796,(R (R Z7147 u71 71) u101 101),Z1796,Z1796⟩,Z2959,Z4940⟩,⟨⟨Z1114,(R Z6708 u122 122),Z1114,Z1114⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7330 u19 19) u59 59),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u48 (R u32 Z3274 32) 48),Z5186⟩,⟨⟨(R Z1355 u122 122),(R (R (R Z6888 u19 19) u70 70) u71 71),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2311,(R (R Z7471 u77 77) u122 122),Z2311,Z2311⟩,Z3528,Z5516⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z5733,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1409,(R Z6927 u70 70),Z1409,Z1409⟩,⟨(R u48 Z2364 48),(R Z7529 u59 59),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3617⟩,⟨⟨Z522,(R Z6082 u70 70),Z522,Z522⟩,⟨(R u96 Z1603 96),(R Z7063 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u52 Z2646 52),(R (R Z7709 u101 101) u122 122),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6392 u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7218 u19 19) u35 35),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3101 u122 122),Z5064⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R Z6746 u59 59) u71 71),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2183 u122 122),(R (R Z7375 u59 59) u101 101),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3339,Z5259⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5808,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6954 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2410 48),(R (R Z7564 u59 59) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3675⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6150 u71 71),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z7096 u19 19) u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2778,(R (R Z7745 u101 101) u122 122),Z2778,Z2778⟩,Z4763⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6498 u35 35),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1977,(R Z7258 u35 35),Z1977,Z1977⟩,(R Z3152 u117 117),Z5116⟩,⟨⟨Z1255,(R Z6793 u19 19),Z1255,Z1255⟩,⟨Z2232,(R (R (R Z7415 u19 19) u77 77) u101 101),Z2232,Z2232⟩,Z3399,Z5306⟩⟩,⟨⟨⟨Z357,Z5872,Z357,Z357⟩,⟨(R u85 Z1510 85),(R Z6987 u70 70),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2462 48),(R (R (R Z7597 u19 19) u35 35) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3760⟩,⟨⟨Z634,(R Z6244 u19 19),Z634,Z634⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7128 u35 35) u71 71),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2864 u55 55),(R (R (R Z7794 u35 35) u59 59) u122 122),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4876⟩,⟨⟨Z1036,(R Z6610 u101 101),Z1036,Z1036⟩,⟨(R u112 Z2073 112),(R Z7311 u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3208,Z5152⟩,⟨⟨Z1316,Z6841,Z1316,Z1316⟩,⟨(R u112 Z2273 112),(R (R Z7450 u77 77) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3452,Z5389⟩⟩,⟨⟨⟨Z475,Z6028,Z475,Z475⟩,⟨(R u96 Z1557 96),(R Z7021 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2484 112),(R (R Z7625 u19 19) u59 59),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3849⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z6300 u19 19) u77 77),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7153 u71 71),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z2968 u50 50) u57 57),Z4988⟩,⟨⟨Z1121,(R (R Z6722 u35 35) u70 70),Z1121,Z1121⟩,⟨Z2139,(R Z7345 u101 101),Z2139,Z2139⟩,(R u112 (R u96 Z3300 96) 112),Z5198⟩,⟨⟨(R (R Z1385 u19 19) u59 59),(R (R Z6894 u70 70) u71 71),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2315,(R (R Z7487 u77 77) u122 122),Z2315,Z2315⟩,Z3542,Z5601⟩⟩⟩,⟨⟨⟨⟨Z186,Z5745,Z186,Z186⟩,⟨(R u32 Z1425 32),(R (R Z6932 u70 70) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2378 112),(R Z7534 u35 35),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3632⟩,⟨⟨Z532,(R Z6098 u70 70),Z532,Z532⟩,⟨Z1624,(R (R (R Z7073 u35 35) u71 71) u77 77),Z1624,Z1624⟩,⟨Z2749,(R Z7715 u122 122),Z2749,Z2749⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6406 u19 19),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1925,(R (R Z7225 u19 19) u59 59),Z1925,Z1925⟩,Z3109,Z5069⟩,⟨⟨(R u32 Z1218 32),(R Z6755 u35 35),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2212 u59 59),(R Z7397 u59 59),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3359,Z5264⟩⟩,⟨⟨⟨Z308,Z5814,Z308,Z308⟩,⟨Z1476,(R (R Z6961 u19 19) u70 70),Z1476,Z1476⟩,⟨(R u112 Z2430 112),(R (R Z7580 u19 19) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3701⟩,⟨⟨Z590,(R Z6174 u77 77),Z590,Z590⟩,⟨(R u96 Z1650 96),(R (R Z7100 u19 19) u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2783 u117 117),Z7753,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z4779⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6538 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2020 119),(R Z7265 u101 101),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3157 u117 117),Z5125⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6809 u19 19) u35 35),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2237,(R (R (R Z7421 u19 19) u59 59) u77 77),Z2237,Z2237⟩,Z3424,Z5311⟩⟩,⟨⟨⟨Z372,(R Z5923 u101 101),Z372,Z372⟩,⟨(R u32 Z1522 32),(R Z6996 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7603 u19 19) u35 35) u59 59),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6262 u101 101),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1749,(R (R Z7135 u59 59) u71 71),Z1749,Z1749⟩,⟨(R u113 Z2930 113),(R (R Z7809 u101 101) u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4908⟩,⟨⟨(R Z1040 u116 116),(R Z6628 u101 101),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2084,(R Z7318 u59 59),Z2084,Z2084⟩,(R Z3235 u55 55),Z5163⟩,⟨⟨Z1333,(R (R Z6848 u35 35) u101 101),Z1333,Z1333⟩,⟨(R u112 Z2280 112),(R (R Z7454 u35 35) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3460,Z5414⟩⟩,⟨⟨⟨Z501,(R (R Z6042 u70 70) u77 77),Z501,Z501⟩,⟨(R u32 Z1573 32),(R (R Z7035 u70 70) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R Z7632 u19 19) u59 59),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3861⟩,⟨⟨Z736,(R (R Z6318 u77 77) u101 101),Z736,Z736⟩,⟨Z1846,(R (R Z7165 u59 59) u71 71),Z1846,Z1846⟩,Z3031,Z5007⟩,⟨⟨(R u85 Z1128 85),(R (R Z6728 u70 70) u122 122),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2145,Z7352,Z2145,Z2145⟩,Z3317,Z5213⟩,⟨⟨Z1395,(R Z6903 u70 70),Z1395,Z1395⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7492 u19 19) u35 35),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3559,Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1401,(R (R Z6915 u59 59) u70 70),Z1401,Z1401⟩,⟨(R u48 Z2350 48),(R (R Z7499 u19 19) u59 59),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3578⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6052 u19 19) u70 70),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1580 32),(R Z7054 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7697 u35 35) u101 101),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3869⟩,⟨⟨Z748,(R Z6332 u77 77),Z748,Z748⟩,⟨Z1859,(R Z7179 u35 35),Z1859,Z1859⟩,(R Z3046 u115 115),Z5053⟩,⟨⟨Z1148,(R (R Z6735 u19 19) u71 71),Z1148,Z1148⟩,⟨Z2164,(R (R Z7362 u35 35) u101 101),Z2164,Z2164⟩,Z3326,Z5240⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5751,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),(R (R (R Z6943 u70 70) u77 77) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2389 112),(R (R Z7543 u101 101) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3661⟩,⟨⟨Z544,(R Z6114 u71 71),Z544,Z544⟩,⟨(R u32 Z1632 32),(R (R Z7082 u19 19) u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7731 u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4743⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6432 u19 19),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1943,Z7241,Z1943,Z1943⟩,(R (R Z3131 u53 53) u57 57),Z5083⟩,⟨⟨(R u96 Z1236 96),(R Z6770 u35 35),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R Z7404 u77 77),Z2223,Z2223⟩,Z3380,Z5280⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5859,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R Z1490 u21 21),(R (R (R Z6968 u19 19) u70 70) u122 122),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2435 112),(R Z7587 u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3710⟩,⟨⟨Z606,(R Z6202 u101 101),Z606,Z606⟩,⟨(R u96 Z1655 96),(R Z7118 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 Z2823 119),(R (R (R Z7773 u35 35) u101 101) u122 122),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4833⟩,⟨⟨Z1016,Z6566,Z1016,Z1016⟩,⟨(R u48 Z2050 48),(R Z7297 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3167,Z5140⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6816 u19 19) u59 59),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2248 48),(R Z7437 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3437,Z5353⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5964,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1534 32),(R (R (R Z7006 u35 35) u70 70) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7610 u19 19) u59 59) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3829⟩,⟨⟨Z679,(R Z6286 u59 59),Z679,Z679⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7143 u35 35) u59 59) u71 71),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2939 113),(R (R Z7852 u59 59) u122 122),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4928⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R Z6680 u122 122),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z2121,(R (R Z7324 u19 19) u101 101),Z2121,Z2121⟩,(R u119 Z3255 119),Z5183⟩,⟨⟨Z1341,(R Z6862 u101 101),Z1341,Z1341⟩,⟨Z2295,(R (R Z7463 u77 77) u101 101),Z2295,Z2295⟩,Z3493,Z5480⟩⟩⟩,⟨⟨⟨⟨Z149,Z5716,Z149,Z149⟩,⟨Z1406,(R Z6922 u70 70),Z1406,Z1406⟩,⟨(R u48 Z2361 48),Z7515,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3614⟩,⟨⟨Z518,(R (R Z6070 u70 70) u101 101),Z518,Z518⟩,⟨(R u96 Z1600 96),(R (R Z7059 u35 35) u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u52 (R u51 Z2637 51) 52),(R (R Z7703 u35 35) u59 59),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3874⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6348 u77 77),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R Z1870 u116 116),(R Z7202 u19 19),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z3051 u115 115),Z5060⟩,⟨⟨(R u119 Z1181 119),(R (R Z6740 u71 71) u101 101),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2171,(R Z7369 u35 35),Z2171,Z2171⟩,Z3333,Z5253⟩⟩,⟨⟨⟨Z263,Z5785,Z263,Z263⟩,⟨(R u96 Z1450 96),(R Z6949 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2405 48),Z7551,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3668⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6130 u71 71),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R Z7088 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2775,(R (R Z7739 u35 35) u59 59),Z2775,Z2775⟩,Z4757⟩,⟨⟨Z924,(R (R Z6444 u19 19) u59 59),Z924,Z924⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7249 u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z3141,Z5100⟩,⟨⟨(R u96 Z1245 96),(R (R Z6780 u19 19) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,(R (R Z7412 u19 19) u77 77),Z2229,Z2229⟩,Z3394,Z5303⟩⟩,⟨⟨⟨Z353,Z5867,Z353,Z353⟩,⟨(R u85 Z1503 85),(R (R Z6983 u35 35) u70 70),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2457 48),(R (R Z7594 u19 19) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3756⟩,⟨⟨Z621,(R Z6234 u77 77),Z621,Z621⟩,⟨Z1712,(R (R Z7125 u71 71) u122 122),Z1712,Z1712⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7780 u35 35) u59 59),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4871⟩,⟨⟨Z1023,(R (R Z6594 u35 35) u59 59),Z1023,Z1023⟩,⟨(R u112 Z2065 112),(R (R Z7304 u77 77) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3192,Z5145⟩,⟨⟨Z1309,(R Z6837 u59 59),Z1309,Z1309⟩,⟨(R u48 Z2260 48),(R (R Z7444 u35 35) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3446,Z5372⟩⟩,⟨⟨⟨Z459,(R Z5978 u19 19),Z459,Z459⟩,⟨(R u96 Z1548 96),(R Z7017 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2481 112),(R (R Z7616 u19 19) u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3842⟩,⟨⟨Z697,(R Z6294 u77 77),Z697,Z697⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7149 u71 71) u101 101) u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2962,Z4942⟩,⟨⟨Z1115,(R Z6715 u70 70),Z1115,Z1115⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7331 u19 19),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u48 (R u32 Z3280 32) 48),Z5189⟩,⟨⟨(R Z1356 u122 122),(R (R Z6890 u70 70) u71 71),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2312,(R (R Z7472 u59 59) u77 77),Z2312,Z2312⟩,Z3531,Z5537⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z5738,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1411,(R (R Z6929 u70 70) u122 122),Z1411,Z1411⟩,⟨(R u112 Z2375 112),Z7530,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3618⟩,⟨⟨Z529,(R Z6084 u70 70),Z529,Z529⟩,⟨(R u96 Z1604 96),(R (R Z7065 u71 71) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u52 Z2648 52),(R (R Z7710 u59 59) u101 101),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6396 u59 59),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7219 u19 19) u101 101),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z3104 u116 116) u122 122),Z5065⟩,⟨⟨(R u119 Z1192 119),Z6748,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2185 u122 122),(R Z7381 u59 59),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3351,Z5260⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5809,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R (R Z6956 u70 70) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2411 48),(R Z7566 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3677⟩,⟨⟨Z565,(R (R Z6158 u71 71) u122 122),Z565,Z565⟩,⟨(R u96 Z1647 96),(R (R Z7097 u19 19) u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2780,(R (R Z7746 u59 59) u101 101),Z2780,Z2780⟩,Z4769⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6502 u101 101),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1992,(R (R Z7262 u35 35) u122 122),Z1992,Z1992⟩,(R Z3153 u117 117),Z5120⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6797 u35 35),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2233,(R (R Z7416 u19 19) u77 77),Z2233,Z2233⟩,Z3412,Z5308⟩⟩,⟨⟨⟨Z359,(R Z5879 u70 70),Z359,Z359⟩,⟨(R Z1515 u77 77),(R (R Z6989 u70 70) u122 122),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2466 48),(R (R Z7598 u19 19) u35 35),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3761⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6250,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7129 u71 71) u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u119 Z2869 119),(R (R Z7795 u35 35) u122 122),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4878⟩,⟨⟨(R Z1037 u116 116),(R (R Z6618 u101 101) u122 122),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2074 112),(R Z7312 u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3210 u122 122),Z5157⟩,⟨⟨Z1317,Z6843,Z1317,Z1317⟩,⟨(R u112 Z2274 112),(R (R Z7451 u59 59) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3454,Z5410⟩⟩,⟨⟨⟨Z478,(R (R Z6030 u70 70) u71 71),Z478,Z478⟩,⟨(R u96 Z1558 96),(R (R Z7028 u70 70) u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2485 112),(R Z7626 u19 19),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3854⟩,⟨⟨(R Z723 u70 70),(R Z6306 u77 77),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1818,(R (R Z7155 u71 71) u122 122),Z1818,Z1818⟩,(R (R Z2970 u50 50) u57 57),Z4989⟩,⟨⟨(R u85 Z1122 85),(R (R Z6723 u70 70) u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2141,Z7346,Z2141,Z2141⟩,(R u112 (R u96 Z3306 96) 112),Z5202⟩,⟨⟨Z1388,(R (R Z6896 u70 70) u71 71),Z1388,Z1388⟩,⟨Z2327,(R (R Z7488 u59 59) u77 77),Z2327,Z2327⟩,Z3553,Z5603⟩⟩⟩,⟨⟨⟨⟨Z187,Z5746,Z187,Z187⟩,⟨(R u32 Z1426 32),(R (R (R Z6933 u19 19) u70 70) u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2385 112),(R (R Z7536 u35 35) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3635⟩,⟨⟨(R Z533 u9 9),(R Z6100 u70 70),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1627 32),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2750,(R Z7716 u59 59),Z2750,Z2750⟩,Z3884⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6410 u19 19),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1927,(R Z7226 u19 19),Z1927,Z1927⟩,Z3115,Z5070⟩,⟨⟨(R u32 Z1221 32),(R Z6756 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z7398 u19 19) u77 77),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3372,Z5265⟩⟩,⟨⟨⟨Z309,Z5815,Z309,Z309⟩,⟨Z1479,(R (R (R Z6962 u19 19) u35 35) u70 70),Z1479,Z1479⟩,⟨(R u112 Z2431 112),(R Z7581 u19 19),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3703⟩,⟨⟨Z591,Z6178,Z591,Z591⟩,⟨(R u96 Z1651 96),(R (R Z7102 u19 19) u71 71),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2784 u117 117),(R (R Z7766 u59 59) u122 122),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4782⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6550,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z7269 u101 101) u122 122),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z3158,Z5127⟩,⟨⟨Z1281,(R (R Z6810 u19 19) u101 101),Z1281,Z1281⟩,⟨Z2238,(R (R Z7422 u19 19) u77 77),Z2238,Z2238⟩,Z3427,Z5312⟩⟩,⟨⟨⟨Z374,Z5951,Z374,Z374⟩,⟨(R u32 Z1523 32),(R (R Z6998 u70 70) u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2473 112),(R (R Z7604 u19 19) u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3810⟩,⟨⟨Z671,Z6266,Z671,Z671⟩,⟨Z1752,(R Z7136 u71 71),Z1752,Z1752⟩,⟨(R u113 Z2933 113),(R (R (R Z7815 u59 59) u101 101) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4910⟩,⟨⟨(R Z1041 u116 116),(R Z6644 u122 122),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7319,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3236 u55 55) u59 59),Z5164⟩,⟨⟨Z1335,(R (R Z6853 u35 35) u122 122),Z1335,Z1335⟩,⟨(R u112 Z2281 112),(R (R (R Z7458 u35 35) u77 77) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3462,Z5436⟩⟩,⟨⟨⟨Z504,(R (R Z6044 u70 70) u77 77),Z504,Z504⟩,⟨(R u32 Z1574 32),(R (R Z7036 u59 59) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2554 113),(R Z7688 u35 35),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3863⟩,⟨⟨Z737,(R (R Z6320 u77 77) u101 101),Z737,Z737⟩,⟨Z1848,(R Z7166 u71 71),Z1848,Z1848⟩,Z3032,Z5022⟩,⟨⟨(R u85 Z1130 85),(R (R Z6729 u59 59) u70 70),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2146,(R Z7354 u101 101),Z2146,Z2146⟩,Z3319,Z5217⟩,⟨⟨Z1396,(R (R Z6908 u35 35) u70 70),Z1396,Z1396⟩,⟨(R Z2344 u77 77),(R (R Z7493 u19 19) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3560,Z5624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z5706,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1402,(R Z6918 u70 70),Z1402,Z1402⟩,⟨(R u48 Z2351 48),(R Z7500 u19 19),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3589⟩,⟨⟨(R Z511 u66 66),(R Z6058 u70 70),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1581 32),(R (R Z7055 u19 19) u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7698 u35 35),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z3870⟩,⟨⟨Z749,(R (R Z6338 u77 77) u122 122),Z749,Z749⟩,⟨(R Z1865 u116 116),(R Z7180 u101 101),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z3047 u115 115),Z5057⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R Z6737 u71 71),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2166,(R Z7363 u35 35),Z2166,Z2166⟩,Z3327,Z5242⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5760,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1444 96),(R (R (R Z6944 u59 59) u70 70) u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2402 48),(R (R Z7544 u59 59) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3663⟩,⟨⟨Z545,(R (R Z6118 u19 19) u71 71),Z545,Z545⟩,⟨(R u32 Z1633 32),(R Z7085 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2771,(R Z7732 u59 59),Z2771,Z2771⟩,Z4744⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6438 u19 19) u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1948,Z7243,Z1948,Z1948⟩,Z3132,Z5091⟩,⟨⟨(R u96 Z1238 96),(R Z6771 u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,(R (R Z7408 u77 77) u122 122),Z2224,Z2224⟩,Z3384,Z5287⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5864,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u85 Z1497 85),(R (R (R Z6969 u19 19) u59 59) u70 70),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2436 112),(R (R Z7588 u19 19) u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3716⟩,⟨⟨Z614,Z6214,Z614,Z614⟩,⟨(R u96 Z1656 96),(R (R Z7119 u35 35) u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 Z2833 119),(R (R (R Z7774 u35 35) u59 59) u101 101),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4839⟩,⟨⟨Z1017,Z6568,Z1017,Z1017⟩,⟨(R u112 Z2058 112),(R (R Z7298 u35 35) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3181,Z5142⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6817 u19 19),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2249 48),(R (R Z7441 u77 77) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3439,Z5357⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5966,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1535 32),(R (R (R Z7007 u35 35) u59 59) u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2478 112),(R (R Z7611 u19 19) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3830⟩,⟨⟨Z680,(R Z6287 u59 59),Z680,Z680⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7144 u35 35) u71 71),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R Z2942 u122 122),Z4932⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6686,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7325 u19 19),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3260,Z5184⟩,⟨⟨Z1347,(R Z6867 u59 59),Z1347,Z1347⟩,⟨Z2305,(R (R (R Z7465 u77 77) u101 101) u122 122),Z2305,Z2305⟩,Z3495,Z5505⟩⟩⟩,⟨⟨⟨⟨Z158,Z5720,Z158,Z158⟩,⟨Z1407,(R (R Z6923 u35 35) u70 70),Z1407,Z1407⟩,⟨(R u48 Z2362 48),(R Z7522 u35 35),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3615⟩,⟨⟨Z519,(R (R Z6072 u70 70) u101 101),Z519,Z519⟩,⟨(R u96 Z1601 96),(R (R Z7060 u71 71) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7704 u35 35),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3875⟩,⟨⟨Z777,(R Z6350 u19 19),Z777,Z777⟩,⟨Z1873,(R Z7206 u35 35),Z1873,Z1873⟩,Z3052,Z5061⟩,⟨⟨(R u85 Z1185 85),(R Z6741 u71 71),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2177,(R Z7370 u101 101),Z2177,Z2177⟩,Z3335,Z5256⟩⟩,⟨⟨⟨Z267,Z5801,Z267,Z267⟩,⟨(R u96 Z1451 96),(R (R Z6950 u35 35) u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2407 48),(R Z7558 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3670⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6138 u71 71) u101 101),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7093 u59 59) u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2776,(R Z7740 u35 35),Z2776,Z2776⟩,Z4760⟩,⟨⟨Z927,(R Z6446 u19 19),Z927,Z927⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7254 u122 122),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z3144,Z5104⟩,⟨⟨(R u96 Z1247 96),(R (R Z6784 u35 35) u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2230,(R (R Z7413 u19 19) u77 77),Z2230,Z2230⟩,Z3395,Z5304⟩⟩,⟨⟨⟨Z354,Z5870,Z354,Z354⟩,⟨Z1505,(R (R Z6984 u70 70) u101 101),Z1505,Z1505⟩,⟨(R u48 Z2458 48),(R (R Z7595 u19 19) u59 59),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3758⟩,⟨⟨Z622,Z6238,Z622,Z622⟩,⟨Z1723,(R (R Z7126 u59 59) u71 71),Z1723,Z1723⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7781 u35 35),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4874⟩,⟨⟨Z1027,(R Z6602 u101 101),Z1027,Z1027⟩,⟨(R u112 Z2067 112),(R (R Z7305 u59 59) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3193,Z5146⟩,⟨⟨Z1312,(R Z6839 u35 35),Z1312,Z1312⟩,⟨(R u48 Z2261 48),(R (R Z7445 u77 77) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3447,Z5381⟩⟩,⟨⟨⟨Z471,(R Z6018 u122 122),Z471,Z471⟩,⟨(R u96 Z1549 96),(R (R Z7019 u70 70) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2482 112),(R Z7617 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3847⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R Z6296 u77 77),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7150 u59 59) u71 71) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2965,Z4946⟩,⟨⟨(R Z1116 u21 21),(R Z6717 u70 70),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2136,Z7343,Z2136,Z2136⟩,(R u48 (R u32 Z3283 32) 48),Z5190⟩,⟨⟨(R Z1359 u122 122),(R (R Z6891 u70 70) u71 71),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2313,(R (R Z7481 u59 59) u77 77),Z2313,Z2313⟩,Z3533,Z5561⟩⟩⟩,⟨⟨⟨⟨Z184,Z5743,Z184,Z184⟩,⟨(R u32 Z1419 32),(R (R Z6930 u59 59) u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2376 112),(R (R Z7531 u35 35) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3619⟩,⟨⟨Z530,(R (R Z6090 u70 70) u122 122),Z530,Z530⟩,⟨(R u96 Z1605 96),(R (R (R Z7069 u19 19) u71 71) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2734,(R Z7711 u101 101),Z2734,Z2734⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6398,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7220 u19 19),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3105,Z5067⟩,⟨⟨(R u32 Z1209 32),(R Z6751 u19 19),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2188 u122 122),Z7382,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3352,Z5262⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5812,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),(R (R Z6957 u59 59) u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2428 112),(R Z7578 u19 19),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3680⟩,⟨⟨Z567,(R Z6166 u71 71),Z567,Z567⟩,⟨(R u96 Z1648 96),(R (R (R Z7098 u19 19) u35 35) u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2781 u117 117),(R Z7747 u101 101),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z4773⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6506,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z2002 u35 35) u55 55),(R (R Z7263 u35 35) u59 59),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R Z3155 u117 117),Z5122⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6804 u59 59),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2235,(R (R Z7418 u19 19) u77 77),Z2235,Z2235⟩,Z3417,Z5309⟩⟩,⟨⟨⟨Z360,(R Z5883 u71 71),Z360,Z360⟩,⟨(R u32 Z1520 32),(R (R Z6990 u59 59) u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2468 48),(R (R Z7600 u19 19) u35 35),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3762⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6254,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7130 u71 71),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u119 Z2870 119),(R (R Z7796 u35 35) u59 59),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4900⟩,⟨⟨(R Z1038 u116 116),(R (R Z6620 u101 101) u122 122),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u112 Z2076 112),Z7313,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3211,Z5158⟩,⟨⟨Z1327,(R Z6845 u122 122),Z1327,Z1327⟩,⟨(R u112 Z2275 112),(R Z7452 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3455,Z5411⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z6038 u70 70),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7029 u59 59) u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7630 u19 19) u59 59) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3859⟩,⟨⟨Z724,(R Z6310 u77 77),Z724,Z724⟩,⟨(R u52 Z1834 52),(R (R Z7156 u59 59) u71 71),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z2971 u50 50) u57 57),Z4992⟩,⟨⟨(R u85 Z1125 85),(R Z6724 u70 70),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2142,(R Z7350 u122 122),Z2142,Z2142⟩,(R u112 (R u96 Z3309 96) 112),Z5203⟩,⟨⟨Z1389,(R (R (R Z6898 u70 70) u71 71) u122 122),Z1389,Z1389⟩,⟨Z2333,(R Z7490 u19 19),Z2333,Z2333⟩,Z3555,Z5613⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5748,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R (R (R Z6937 u35 35) u70 70) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2386 112),(R (R Z7537 u35 35) u59 59),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3637⟩,⟨⟨(R Z534 u9 9),(R Z6102 u71 71),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1628 32),(R (R Z7075 u71 71) u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2754,Z7717,Z2754,Z2754⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6414 u19 19) u35 35),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1930,Z7238,Z1930,Z1930⟩,Z3121,Z5071⟩,⟨⟨(R u96 Z1229 96),(R Z6764 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2217,(R Z7401 u77 77),Z2217,Z2217⟩,Z3375,Z5266⟩⟩,⟨⟨⟨Z310,Z5816,Z310,Z310⟩,⟨Z1482,(R (R (R Z6963 u19 19) u70 70) u101 101),Z1482,Z1482⟩,⟨(R u112 Z2432 112),(R Z7583 u19 19),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3704⟩,⟨⟨Z593,(R Z6182 u19 19),Z593,Z593⟩,⟨(R u96 Z1652 96),(R (R (R Z7104 u19 19) u71 71) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2785 u117 117),(R Z7767 u122 122),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z4787⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6558 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),(R (R Z7270 u59 59) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3163,Z5133⟩,⟨⟨Z1284,(R Z6811 u19 19),Z1284,Z1284⟩,⟨Z2239,(R Z7434 u77 77),Z2239,Z2239⟩,Z3432,Z5342⟩⟩,⟨⟨⟨Z377,(R Z5956 u70 70),Z377,Z377⟩,⟨(R u32 Z1531 32),(R (R Z6999 u59 59) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2474 112),(R (R Z7605 u19 19) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3813⟩,⟨⟨Z676,Z6274,Z676,Z676⟩,⟨Z1755,(R (R (R Z7137 u35 35) u71 71) u101 101),Z1755,Z1755⟩,⟨(R u113 Z2934 113),(R (R Z7816 u101 101) u122 122),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4916⟩,⟨⟨(R u85 Z1070 85),(R Z6646 u59 59),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7321 u19 19),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 Z3248 119),Z5167⟩,⟨⟨Z1336,(R Z6855 u35 35),Z1336,Z1336⟩,⟨(R u112 Z2285 112),(R (R (R Z7459 u35 35) u59 59) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3465,Z5459⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R Z6046 u70 70),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1575 32),(R (R Z7040 u19 19) u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2555 113),(R Z7689 u101 101),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3864⟩,⟨⟨Z738,(R Z6322 u77 77),Z738,Z738⟩,⟨Z1851,(R (R (R Z7170 u59 59) u71 71) u122 122),Z1851,Z1851⟩,Z3035,Z5024⟩,⟨⟨Z1134,(R Z6731 u71 71),Z1134,Z1134⟩,⟨Z2156,Z7355,Z2156,Z2156⟩,Z3321,Z5224⟩,⟨⟨Z1397,(R Z6910 u70 70),Z1397,Z1397⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7494 u19 19),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3561,Z5636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22421 ok22421)
