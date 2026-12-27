import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29265 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 7822131135164449013776) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 1107962482066276364) (lf 11879702701) (lf 11879702701)) (node (lf 135254360342726) (lf 9076707893861119770646) (lf 135254360342726) (lf 135254360342726)) (node (lf 3309875) (lf 1126034055449444402) (lf 3309875) (lf 3309875))) (node (node (lf 97316511015053) (lf 82466190925846) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 738668407033200654) (lf 16711622839) (lf 16711622839)) (node (lf 16712081609) (lf 9076689881661633511450) (lf 16712081609) (lf 16712081609)) (lf 3506553)) (node (node (lf 102815008792731) (lf 8781343808202534502408) (lf 102815008792731) (lf 102815008792731)) (node (lf 499745) (lf 882790193923571732) (lf 499745) (lf 499745)) (node (lf 2023543) (lf 8781559996377811468324) (lf 2023543) (lf 2023543)) (lf 918823944650850332)) (node (node (lf 26940786663433) (lf 9002650696090946486284) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 134148204101652) (lf 13758980293) (lf 13758980293)) (node (lf 3219847) (lf 115454224252970) (lf 3219847) (lf 3219847)) (lf 954870335466537012))) (node (node (node (lf 109962438246537) (lf 7600770210677578252312) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339638579221) (lf 9002893890470824935436) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694811) (lf 7231862351899992031258) (lf 67626072694811) (lf 67626072694811)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661))) (node (node (lf 10182981059645553180693) (lf 107756703268897) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 138001394393243) (lf 9002758783581515202574) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389501005) (lf 9224480007033692536858) (lf 8389501005) (lf 8389501005)) (lf 3506559)) (node (node (lf 10478020867438799962124) (lf 747672312182259720) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 46734412161093) (lf 91262283989012) (lf 46734412161093) (lf 46734412161093)) (node (lf 13872528070710125068344) (lf 9224471005331995918372) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 878304192522305566)) (node (node (lf 6789194545579406164104) (lf 675616913275142156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405532717199) (lf 7453223278585886048278) (lf 131405532717199) (lf 131405532717199)) (node (lf 3490065) (lf 108858899480618) (lf 3490065) (lf 3490065)) (lf 927843788759089210))) (node (node (node (lf 3020136461) (lf 7379472335485979164702) (lf 3020136461) (lf 3020136461)) (node (lf 34638307680295) (lf 8781596011980690964492) (lf 34638307680295) (lf 34638307680295)) (node (lf 2072795) (lf 9076545766473557393434) (lf 2072795) (lf 2072795)) (node (lf 3162451) (lf 9002920943954426413126) (lf 3162451) (lf 3162451))) (node (node (lf 118208171548823) (lf 5239505895649074839560) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 1098956382189010958) (lf 12685107373) (lf 12685107373)) (node (lf 1144046262788374702) (lf 945846087204552740) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 734172511369134104)) (node (node (lf 87421510402190) (lf 74774038855688) (lf 87421510402190) (lf 87421510402190)) (node (lf 117661167575234) (lf 130849266024468) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204713140411) (lf 1125991174495420454) (lf 140204713140411) (lf 140204713140411)) (lf 981877088682983464)) (node (node (lf 846773498580074636) (lf 7748326142271943819276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823237144659) (lf 882787994900447254) (lf 185823237144659) (lf 185823237144659)) (node (lf 3375389) (lf 130849266565162) (lf 3375389) (lf 3375389)) (lf 954876383787122766))) (node (node (node (lf 5301985295) (lf 7896026214343152943150) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 78072573493262) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 1071941381091901466) (lf 8523603999) (lf 8523603999)) (node (lf 3244399) (lf 1098989367538319434) (lf 3244399) (lf 3244399))) (node (node (lf 101165338640520) (lf 639585916695986184) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228309023) (lf 1071934784022609934) (lf 4228309023) (lf 4228309023)) (node (lf 16846315731) (lf 7453367401470543560740) (lf 16846315731) (lf 16846315731)) (lf 954870333587488792)) (node (node (lf 810742502202319010) (lf 1098953083654602760) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50033081294923) (lf 1107993268392067092) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827243728991) (lf 7748542329347709157414) (lf 69827243728991) (lf 69827243728991)) (lf 1144008874291871788)) (node (node (lf 105015105872015) (lf 9224110704167666089996) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916741) (lf 7453367393773962166294) (lf 14295916741) (lf 14295916741)) (node (lf 3326247) (lf 909835981346619442) (lf 3326247) (lf 3326247)) (lf 1135043456478969976)))) (node (node (node (node (lf 22541666230281) (lf 5829873772398985314328) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 909804095509250060) (lf 11879686313) (lf 11879686313)) (node (lf 1108003719927611542) (lf 9076743922658138800150) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408183) (lf 8781541999571487998020) (lf 3408183) (lf 3408183))) (node (node (lf 96766755192968) (lf 1125984577425514522) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416524441) (lf 7453223274187839537166) (lf 12416524441) (lf 12416524441)) (node (lf 16644964552) (lf 9076707896060143026202) (lf 16644964552) (lf 16644964552)) (lf 3244411)) (node (node (lf 102815008776339) (lf 7231862342004387381256) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 1098962979258581012) (lf 1564861) (lf 1564861)) (node (lf 1684415537855774774) (lf 945846088949710884) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1080953531236483100)) (node (node (lf 101716168335525) (lf 738667307118788620) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 693636808805924886) (lf 1695823) (lf 1695823)) (node (lf 3482023) (lf 135247849472042) (lf 3482023) (lf 3482023)) (lf 981891933230809140))) (node (node (node (lf 221197) (lf 9150296712871999160344) (lf 221197) (lf 221197)) (node (lf 64324987412501) (lf 7748524300655548481548) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119123) (lf 738675008532152346) (lf 16846119123) (lf 16846119123)) (node (lf 3260743) (lf 1098986069003436100) (lf 3260743) (lf 3260743))) (node (node (lf 30238650343447) (lf 7248101409) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451571470490) (lf 909805195020812302) (lf 137451571470490) (lf 137451571470490)) (node (lf 69826572574799) (lf 7305658340891777351716) (lf 69826572574799) (lf 69826572574799)) (lf 734172510832263184)) (node (node (lf 12684861595) (lf 74770146476040) (lf 12684861595) (lf 12684861595)) (node (lf 954875284611965122) (lf 909818389160312852) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136905708437688) (lf 909818389160345638) (lf 136905708437688) (lf 136905708437688)) (lf 918841536971112478)) (node (node (lf 3959808043) (lf 7748308127873434304524) (lf 3959808043) (lf 3959808043)) (node (lf 130855776895118) (lf 9002749780780306956310) (lf 130855776895118) (lf 130855776895118)) (node (lf 3293461) (lf 1126008766681628714) (lf 3293461) (lf 3293461)) (lf 963877535123947578))) (node (node (node (lf 95118293082253) (lf 8043555122140730982430) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 1071933684510982156) (lf 65424633258007) (lf 65424633258007)) (node (lf 1745053) (lf 891797393312661530) (lf 1745053) (lf 1745053)) (node (lf 3293523) (lf 8781596043866528170054) (lf 3293523) (lf 3293523))) (node (node (lf 118209782210711) (lf 6124949611188743929864) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 7748515294555805351950) (lf 12685058205) (lf 12685058205)) (node (lf 13577380161132323242064) (lf 1107975676205809700) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 756694357796782104)) (node (node (lf 270367) (lf 8781532959386884407304) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 107756703334420) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372076526007534436538) (lf 882796793678037030) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 810742501865848876)) (node (node (lf 103365704188044) (lf 9224065668171392303116) (lf 103365704188044) (lf 103365704188044)) (node (lf 133605361344659) (lf 82470620184598) (lf 133605361344659) (lf 133605361344659)) (node (lf 3359007) (lf 1108016358136594474) (lf 3359007) (lf 3359007)) (lf 981901277938794580))) (node (node (node (lf 113811198713999) (lf 8043735281518988918842) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107986675685179542) (lf 7231799294908138962958) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990891) (lf 7305793443383040573466) (lf 1990891) (lf 1990891)) (node (lf 3457393) (lf 9224471026222716846154) (lf 3457393) (lf 3457393))) (node (node (lf 1269787) (lf 74769609424904) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 738672804676943892) (lf 8523341855) (lf 8523341855)) (node (lf 66528305913909) (lf 9002893903664964468772) (lf 66528305913909) (lf 66528305913909)) (lf 1134996726496591896)) (node (node (lf 1368103) (lf 5534662810227242549260) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 108858899480596) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204578889967) (lf 9076707902657212792870) (lf 140204578889967) (lf 140204578889967)) (lf 927848737299611694)) (node (node (lf 855780697969049742) (lf 7453232280287582666764) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134154714497220) (lf 9002893895968383074326) (lf 134154714497220) (lf 134154714497220)) (node (lf 3457321) (lf 945866977925742642) (lf 3457321) (lf 3457321)) (lf 6198790635077291409424)))) (node (node (node (node (lf 1188989886728896521) (lf 7895909108658213191704) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686377) (lf 1098955282677383180) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 1107967979624955926) (lf 8120901717) (lf 8120901717)) (node (lf 3408193) (lf 7748542345840383574084) (lf 3408193) (lf 3408193))) (node (node (lf 14161240211) (lf 90163309215777) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 9002749776382260445198) (lf 34638576115755) (lf 34638576115755)) (node (lf 136355549610152) (lf 9224317877447106904090) (lf 136355549610152) (lf 136355549610152)) (lf 3416479)) (node (node (lf 981871590655615122) (lf 738665112927502344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548465) (lf 882795691481792532) (lf 1548465) (lf 1548465)) (node (lf 1144050661371822294) (lf 9224317882944665042980) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 774708756708950046)) (node (node (lf 12416524455) (lf 882782497342128140) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 8781343815899115896854) (lf 61028197556295) (lf 61028197556295)) (node (lf 3211529) (lf 945863679390810154) (lf 3211529) (lf 3211529)) (lf 1144013272338382900))) (node (node (node (lf 352271) (lf 6862972505321892069400) (lf 352271) (lf 352271)) (node (lf 134702859460773) (lf 9224263826554996965388) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 747682203357724698) (lf 16846119067) (lf 16846119067)) (node (lf 3408201) (lf 9076870048736472842308) (lf 3408201) (lf 3408201))) (node (node (lf 1252030385236410391) (lf 107760797122610) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 1107963581577904142) (lf 4094124077) (lf 4094124077)) (node (lf 132507192090831) (lf 8781397866791225835556) (lf 132507192090831) (lf 132507192090831)) (lf 774708755769425936)) (node (node (lf 17044242358287) (lf 945830694041763848) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 1098969576328445972) (lf 1630279) (lf 1630279)) (node (lf 68727731871803) (lf 1107976775717437478) (lf 68727731871803) (lf 68727731871803)) (lf 981874339568369694)) (node (node (lf 59926403964965) (lf 9224047653772882788364) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 7231871356900223533078) (lf 5436465225) (lf 5436465225)) (node (lf 3277079) (lf 1098989367538040874) (lf 3277079) (lf 3277079)) (lf 1135009371618508858))) (node (node (node (lf 112160656195725) (lf 7896044219945569435678) (lf 112160656195725) (lf 112160656195725)) (node (lf 93696104730989123407855654) (lf 9003083041655174840332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135026967093543068) (lf 1071941381091835930) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3359067) (lf 1126008766681940038) (lf 3359067) (lf 3359067))) (node (node (lf 963870386419851410) (lf 7305541231908302716936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 9076680867865308987406) (lf 16980091037) (lf 16980091037)) (node (lf 13577380161132188794928) (lf 909817289648783396) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 783715955561054232)) (node (node (lf 1351843) (lf 9224263824355973709832) (lf 1351843) (lf 1351843)) (node (lf 12101460469257547055112) (lf 7248166932) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 14020102025499227553852) (lf 9224254833649393369126) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 927836092177694764)) (node (node (lf 34637770743847) (lf 7231862344203410636812) (lf 34637770743847) (lf 34637770743847)) (node (lf 8929206032956583854226) (lf 1125982378402332694) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3490079) (lf 891820483057057842) (lf 3490079) (lf 3490079)) (lf 1144030866671910996))) (node (node (node (lf 113261375783055) (lf 909801896485855240) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825655833) (lf 6125012664882062114830) (lf 3825655833) (lf 3825655833)) (node (lf 1990819) (lf 8781532969282489057306) (lf 1990819) (lf 1990819)) (node (lf 3211639) (lf 1108000964973789266) (lf 3211639) (lf 3211639))) (node (node (lf 6107144219) (lf 675614713715015688) (lf 6107144219) (lf 6107144219)) (node (lf 17114325179) (lf 82470620020756) (lf 17114325179) (lf 17114325179)) (node (lf 136905641320629) (lf 7748524313849688014884) (lf 136905641320629) (lf 136905641320629)) (lf 756694358065217564)) (node (node (lf 100617059377319) (lf 639588115719241740) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173263995074) (lf 1071967769371164692) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 140204511772910) (lf 9002956955159259398182) (lf 140204511772910) (lf 140204511772910)) (lf 1080971124630487086)) (node (node (lf 1071961176664227982) (lf 9224119711366920847372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 891795196839772182) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457325) (lf 1107996566926999602) (lf 3457325) (lf 3457325)) (lf 6862873421732043227152)))) (node (node (node (node (lf 110511187435657) (lf 6420178589958019465240) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 7453367388276404027404) (lf 168228903354419) (lf 168228903354419)) (node (lf 1794139) (lf 9224480004834669281302) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 9076707919149887209540) (lf 3522881) (lf 3522881))) (node (node (lf 46732801155093) (lf 945846087204503585) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 7305658328797149446158) (lf 32439015923739) (lf 32439015923739)) (node (lf 137454927306954) (lf 1125984577426128922) (lf 137454927306954) (lf 137454927306954)) (lf 3539325)) (node (node (lf 1286173) (lf 747672307753074696) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 90167201529876) (lf 1630403) (lf 1630403)) (node (lf 1144050111280234678) (lf 1125990074984267812) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 810737553727979550)) (node (node (lf 101716168319113) (lf 5682272791614206427148) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197523471) (lf 738672805079711766) (lf 61028197523471) (lf 61028197523471)) (node (lf 3391755) (lf 1107993268392067114) (lf 3391755) (lf 3391755)) (lf 963877534855512118))) (node (node (node (lf 614443) (lf 7896026204447548293148) (lf 614443) (lf 614443)) (node (lf 134153036538020) (lf 9002920912068589207564) (lf 134153036538020) (lf 134153036538020)) (node (lf 138003407790235) (lf 7453232287984164061210) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457357) (lf 9224480030123436720196) (lf 3457357) (lf 3457357))) (node (node (lf 87421443301523) (lf 1098989367538040865) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 909805195020877838) (lf 4094009373) (lf 4094009373)) (node (lf 132507191861423) (lf 90163309264932) (lf 132507191861423) (lf 132507191861423)) (lf 918823943845543952)) (node (node (lf 105014032031895) (lf 1107960283043020808) (lf 105014032031895) (lf 105014032031895)) (node (lf 179226167279687) (lf 108856349114388) (lf 179226167279687) (lf 179226167279687)) (node (lf 1702428837122097210) (lf 909818389160411174) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 810740302842593320)) (node (node (lf 90673421238059478307651596) (lf 693631311784656908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965201) (lf 747680008763654166) (lf 7583965201) (lf 7583965201)) (node (lf 3408153) (lf 1071972167417741354) (lf 3408153) (lf 3408153)) (lf 1080976071694614604))) (node (node (node (lf 2080514063) (lf 9371927861033094037534) (lf 2080514063) (lf 2080514063)) (node (lf 135802102669463) (lf 747675606019375118) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087583) (lf 882790193923768346) (lf 6376087583) (lf 6376087583)) (node (lf 3473761) (lf 9002956974950468698186) (lf 3473761) (lf 3473761))) (node (node (lf 84628054252200188107210772) (lf 8781280757807751200776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 9224263827654508593166) (lf 4228341807) (lf 4228341807)) (node (lf 16846332147) (lf 1098968476816916516) (lf 16846332147) (lf 16846332147)) (lf 837759151089598488)) (node (node (lf 3557105701) (lf 9076707886164538376200) (lf 3557105701) (lf 3557105701)) (node (lf 13490512009) (lf 945863679390810132) (lf 13490512009) (lf 13490512009)) (node (lf 16980549821) (lf 8781541983078813581350) (lf 16980549821) (lf 16980549821)) (lf 981879287706239020)) (node (node (lf 61026049777679) (lf 738667311950757900) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 945838390623223830) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211559) (lf 1071964470836232242) (lf 3211559) (lf 3211559)) (lf 1144031966183538774))) (node (node (node (lf 82209907356971112272592904) (lf 90168610816020) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 7453178238191565750286) (lf 8120639513) (lf 8120639513)) (node (lf 892965) (lf 7453376403172240179226) (lf 892965) (lf 892965)) (node (lf 3342711) (lf 1108019656671527020) (lf 3342711) (lf 3342711))) (node (node (lf 50031738740763) (lf 6125012661583527231496) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 738675003700232212) (lf 12819226783) (lf 12819226783)) (node (lf 1135043461982863540) (lf 9076689887159191650340) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 810737553593761820)) (node (node (lf 1384489) (lf 7453124193896525578252) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1071972167417741332) (lf 42336231399437) (lf 42336231399437)) (node (lf 1056895) (lf 1107976775717978150) (lf 1056895) (lf 1056895)) (lf 900818892459933748)) (node (node (lf 3288703017) (lf 909804095509184524) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164807) (lf 9224263832052555104278) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162419) (lf 130849266565170) (lf 3162419) (lf 3162419)) (lf 6420178585559972954128))))) (node (node (node (node (node (lf 1597587) (lf 7895918111459421437968) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 1125976880844193804) (lf 11879702697) (lf 11879702697)) (node (lf 118211594469526) (lf 945838392368316438) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326259) (lf 7453376426261984362564) (lf 3326259) (lf 3326259))) (node (node (lf 97316511015049) (lf 738675003700289562) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 738668407570071566) (lf 12416622761) (lf 12416622761)) (node (lf 16712081577) (lf 7748542322750639390746) (lf 16712081577) (lf 16712081577)) (lf 3539321)) (node (node (lf 120407194837147) (lf 6125057697579801018376) (lf 120407194837147) (lf 120407194837147)) (node (lf 466977) (lf 909811792090447892) (lf 466977) (lf 466977)) (node (lf 69826975031351) (lf 9002920925262728740900) (lf 69826975031351) (lf 69826975031351)) (lf 954852741669879836)) (node (node (lf 31338833174537) (lf 9076437672385918910476) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 137447141638164) (lf 112713566560397) (lf 112713566560397)) (node (lf 3285391) (lf 7248166954) (lf 3285391) (lf 3285391)) (lf 963869287243235380))) (node (node (node (lf 109962438312073) (lf 7822131139562495524888) (lf 109962438312073) (lf 109962438312073)) (node (lf 33538661834773) (lf 9076680866765797359628) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072629275) (lf 7305649328194964455450) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162439) (lf 9076743947946906239044) (lf 3162439) (lf 3162439))) (node (node (lf 1243039680132481045) (lf 108856349114401) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001528610971) (lf 9076545759876487626766) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389500973) (lf 747687700915863588) (lf 8389500973) (lf 8389500973)) (lf 3539327)) (node (node (lf 10478020867438799912972) (lf 8781397851398063046664) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5704851525) (lf 91262820859924) (lf 5704851525) (lf 5704851525)) (node (lf 16712130805) (lf 91262820892710) (lf 16712130805) (lf 16712130805)) (lf 900809546275553310)) (node (node (lf 32438747504683) (lf 7231799293808627335180) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 7748371183765775745046) (lf 131405532684431) (lf 131405532684431)) (node (lf 3178773) (lf 1071965570347876394) (lf 3178773) (lf 3178773)) (lf 954865386523361338))) (node (node (node (lf 24740957921293) (lf 7527046288075924013086) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161715) (lf 9002956940865608237068) (lf 65425170161715) (lf 65425170161715)) (node (lf 1794205) (lf 9224119719063502241818) (lf 1794205) (lf 1794205)) (node (lf 3195219) (lf 9076707920249398837318) (lf 3195219) (lf 3195219))) (node (node (lf 118209782161559) (lf 5534653800828964536328) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 1107963581577969678) (lf 12685107357) (lf 12685107357)) (node (lf 1080995317913600174) (lf 90167201579044) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 878287699444989976)) (node (node (lf 104464276209814) (lf 1071931485487251464) (lf 104464276209814) (lf 104464276209814)) (node (lf 117661570228418) (lf 134148203560980) (lf 117661570228418) (lf 117661570228418)) (node (lf 9372081034555501134042) (lf 7305793449980110340134) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 981891932425502760)) (node (node (lf 103365905588388) (lf 693631315676971020) (lf 103365905588388) (lf 103365905588388)) (node (lf 185823505580115) (lf 891795194289405974) (lf 185823505580115) (lf 185823505580115)) (node (lf 3391773) (lf 134148204101674) (lf 3391773) (lf 3391773)) (lf 963883583041880142))) (node (node (node (lf 43433863667727) (lf 9371783759039157452854) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096552431766) (lf 1098956382188765198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 778273) (lf 1098962979258777626) (lf 778273) (lf 778273)) (node (lf 3285391) (lf 1107996566927278154) (lf 3285391) (lf 3285391))) (node (node (lf 10268885128) (lf 639585917232857096) (lf 10268885128) (lf 10268885128)) (node (lf 8523341879) (lf 1098956382189486094) (lf 8523341879) (lf 8523341879)) (node (lf 2007157) (lf 7748515306650433257508) (lf 2007157) (lf 2007157)) (lf 963877532842246168)) (node (node (lf 94569275629730) (lf 1125974681821478920) (lf 94569275629730) (lf 94569275629730)) (node (lf 5302231115) (lf 1126007667169984532) (lf 5302231115) (lf 5302231115)) (node (lf 115457138711704186634616894) (lf 909818391442309158) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 810743601377476654)) (node (node (lf 131404458746023) (lf 747674506776330252) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443416787) (lf 7748515298953851863062) (lf 16443416787) (lf 16443416787)) (node (lf 3375401) (lf 108858899480626) (lf 3375401) (lf 3375401)) (lf 1144052854756982908)))) (node (node (node (node (lf 40134926082057) (lf 6346382606463792283672) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 945832893065084940) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 9224317875248083648534) (lf 5973401685) (lf 5973401685)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567))) (node (node (lf 96766755176584) (lf 1125984577896005658) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622825) (lf 7748371179367729233934) (lf 16711622825) (lf 16711622825)) (node (lf 16644964520) (lf 945840591391571994) (lf 16644964520) (lf 16644964520)) (lf 3342715)) (node (node (lf 120407194820755) (lf 7305649318299359805448) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 1125984577425457172) (lf 1564857) (lf 1564857)) (node (lf 140204444672215) (lf 8781596025174830497828) (lf 140204444672215) (lf 140204444672215)) (lf 1116982328255512604)) (node (node (lf 92919941079177) (lf 747674506507747340) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 693636809342795798) (lf 44535523139655) (lf 44535523139655)) (node (lf 3514795) (lf 137447141163050) (lf 3514795) (lf 3514795)) (lf 1080962877555081268))) (node (node (node (lf 352269) (lf 9297870665461944008728) (lf 352269) (lf 352269)) (node (lf 64324987297813) (lf 891789699281633292) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 9002749782979330211866) (lf 14698569883) (lf 14698569883)) (node (lf 3293511) (lf 1107993268392394820) (lf 3293511) (lf 3293511))) (node (node (lf 47830836387863) (lf 134148203560993) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705688218) (lf 945833992576647182) (lf 137451705688218) (lf 137451705688218)) (node (lf 69826438094895) (lf 7453232293481722200100) (lf 69826438094895) (lf 69826438094895)) (lf 734173610343907344)) (node (node (lf 12684861581) (lf 882780298319052808) (lf 12684861581) (lf 12684861581)) (node (lf 112163609419970) (lf 945847186716147732) (lf 112163609419970) (lf 112163609419970)) (node (lf 2056315) (lf 945847186716180518) (lf 2056315) (lf 2056315)) (lf 954852741804097566)) (node (node (lf 1342104577880981547) (lf 675616917167456268) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130855776862350) (lf 9076536757075279380502) (lf 130855776862350) (lf 130855776862350)) (node (lf 3326229) (lf 945866977925742634) (lf 3326229) (lf 3326229)) (lf 981886984287633466))) (node (node (node (lf 112710479126669) (lf 6715398556030482104350) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 1098955282677858316) (lf 34638307581975) (lf 34638307581975)) (node (lf 2072781) (lf 909811792090578970) (lf 2072781) (lf 2072781)) (node (lf 3342675) (lf 1071965570348187718) (lf 3342675) (lf 3342675))) (node (node (lf 819742003801809042) (lf 630578717441228808) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 882783599538503694) (lf 16980091061) (lf 16980091061)) (node (lf 13577380161132323242032) (lf 1125990074983727140) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 878294296514854936)) (node (node (lf 270365) (lf 9224254817156718952456) (lf 270365) (lf 270365)) (node (lf 44535120453641) (lf 108856349179924) (lf 44535120453641) (lf 44535120453641)) (node (lf 2072701) (lf 8781532975879558823974) (lf 2072701) (lf 2072701)) (lf 837764099630121004)) (node (node (lf 1433647) (lf 6125057699778824273932) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 1071939182068580374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3408159) (lf 1126030756914511914) (lf 3408159) (lf 3408159)) (lf 981901280086278228))) (node (node (node (lf 113811198828687) (lf 9298140900131284402234) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 7305586271203111387150) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925315) (lf 7453367395972985421850) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 9224480033421971603530) (lf 3482023) (lf 3482023))) (node (node (lf 2080612379) (lf 1125974681820758024) (lf 2080612379) (lf 2080612379)) (node (lf 12819325111) (lf 82466190835732) (lf 12819325111) (lf 12819325111)) (node (lf 8389566517) (lf 9076680879959936892964) (lf 8389566517) (lf 8389566517)) (lf 1144021517937393688)) (node (node (lf 161631296618535) (lf 5682236762817187397644) (lf 161631296618535) (lf 161631296618535)) (node (lf 129207314800843) (lf 1098987168514752532) (lf 129207314800843) (lf 129207314800843)) (node (lf 140204578889919) (lf 9224281855247157641254) (lf 140204578889919) (lf 140204578889919)) (lf 954870335063883822)) (node (node (lf 1071961176731410598) (lf 7748380185467472363532) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9076680872263355498518) (lf 1761367) (lf 1761367)) (node (lf 3195179) (lf 111057922768946) (lf 3195179) (lf 3195179)) (lf 6346364587667236257808)))) (node (node (node (node (lf 1188989886728962057) (lf 8043483061248158040088) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686353) (lf 1107962482066341900) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 1125982378402873366) (lf 5973385241) (lf 5973385241)) (node (lf 3440961) (lf 909834884116725828) (lf 3440961) (lf 3440961))) (node (node (lf 115459056910483) (lf 882795691481792545) (lf 115459056910483) (lf 115459056910483)) (node (lf 67624193450035) (lf 9076536752677232869390) (lf 67624193450035) (lf 67624193450035)) (node (lf 16846282987) (lf 1071941381092376602) (lf 16846282987) (lf 16846282987)) (lf 3441021)) (node (node (lf 981886983952629915) (lf 9002749773083725561864) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 891802890870751252) (lf 1515697) (lf 1515697)) (node (lf 1144050661371822262) (lf 1071946878650515492) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 878296495940796446)) (node (node (lf 11342766217) (lf 909804095509004300) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 9002704744784033169430) (lf 43435743043599) (lf 43435743043599)) (node (lf 3227913) (lf 107759387836458) (lf 3227913) (lf 3227913)) (lf 837769597188259894))) (node (node (node (lf 614415) (lf 7822230218754297856024) (lf 614415) (lf 614415)) (node (lf 103366442524836) (lf 7748542315054057996300) (lf 103366442524836) (lf 103366442524836)) (node (lf 138003407855819) (lf 747682203894595610) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424585) (lf 9224444001326417690692) (lf 3424585) (lf 3424585))) (node (node (lf 1252047977422454807) (lf 111055640870945) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124061) (lf 1125977980355821582) (lf 4094124061) (lf 4094124061)) (node (lf 132507192090799) (lf 9002758795676143108132) (lf 132507192090799) (lf 132507192090799)) (lf 878297594512916496)) (node (node (lf 86441664369572614550798358) (lf 74774038790152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 1107976775717404692) (lf 47834058006599) (lf 47834058006599)) (node (lf 69827243499579) (lf 1125991174495354918) (lf 69827243499579) (lf 69827243499579)) (lf 981891931754414110)) (node (node (lf 59926403964941) (lf 6051225687487578062860) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 7305658333195195957270) (lf 5436465169) (lf 5436465169)) (node (lf 3293463) (lf 1107996566926999594) (lf 3293463) (lf 3293463)) (lf 1144016570873266234))) (node (node (node (lf 112161729937549) (lf 8043618172535514284062) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407757334) (lf 9076897039547911536652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376087639) (lf 1098962979258712090) (lf 6376087639) (lf 6376087639)) (node (lf 3490139) (lf 9003083073541012045894) (lf 3490139) (lf 3490139))) (node (node (lf 1253401) (lf 7453115184498247565320) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 9224254820455253835790) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175194289) (lf 945846087204618276) (lf 16175194289) (lf 16175194289)) (lf 878297595049787416)) (node (node (lf 1368227) (lf 7748542312855034740744) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039078920) (lf 134148203626516) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14020102025498824900668) (lf 7453376409769309945894) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 954857689941966892)) (node (node (lf 25841409253391) (lf 7305649320498383061004) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 882787994900512790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3522847) (lf 909834881834975282) (lf 3522847) (lf 3522847)) (lf 981902377450422358))) (node (node (node (lf 113261375897743) (lf 738667307118895116) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825639465) (lf 693632410759413774) (lf 3825639465) (lf 3825639465)) (node (lf 133056612024482) (lf 9002893898167406329882) (lf 133056612024482) (lf 133056612024482)) (node (lf 3252619) (lf 1126015363751706706) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 7231799291609604079624) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 1071939182068416532) (lf 12819292335) (lf 12819292335)) (node (lf 139104933028021) (lf 891802893421166628) (lf 139104933028021) (lf 139104933028021)) (lf 774708756574732316)) (node (node (lf 95668787273890) (lf 639588116256112652) (lf 95668787273890) (lf 95668787273890)) (node (lf 1053962173398212802) (lf 1098989367538040852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140204511772862) (lf 9076743931454231822374) (lf 140204511772862) (lf 140204511772862)) (lf 1135014320159031342)) (node (node (lf 3288719401) (lf 76969169731596) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 8781541974282720559126) (lf 65426781003799) (lf 65426781003799)) (node (lf 3522861) (lf 1126010965704917042) (lf 3522861) (lf 3522861)) (lf 8043465042451602014224)))) (node (node (node (node (lf 110512261177481) (lf 6641539518842936737816) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 7748515293456293724172) (lf 168229171789875) (lf 168229171789875)) (node (lf 67626341195859) (lf 6125057707475405668378) (lf 67626341195859) (lf 67626341195859)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 90167201529889) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 7453232281387094294542) (lf 67623924949035) (lf 67623924949035)) (node (lf 68727060930637) (lf 9076870025646728658970) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)) (node (node (lf 15944730714125) (lf 747672308289945608) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1098968476816801812) (lf 1663171) (lf 1663171)) (node (lf 2039929) (lf 9003083054849314373668) (lf 2039929) (lf 2039929)) (lf 878300893987373086)) (node (node (lf 12416524453) (lf 6051207673089068548108) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 738672805616582678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3375377) (lf 1126007667169984554) (lf 3375377) (lf 3375377)) (lf 981884785264377910))) (node (node (node (lf 9814001136677396004876) (lf 9297996768450533867548) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 1499191) (lf 9076707888363561631756) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 7748380193164053757978) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359055) (lf 7748542346939895201862) (lf 3359055) (lf 3359055))) (node (node (lf 100615582834835) (lf 1098993765584617505) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 945833992576712718) (lf 8389107757) (lf 8389107757)) (node (lf 140203773485263) (lf 882795691481841700) (lf 140203773485263) (lf 140203773485263)) (lf 954852740864573456)) (node (node (lf 105014032031887) (lf 1125974681820938248) (lf 105014032031887) (lf 105014032031887)) (node (lf 179226167328839) (lf 111055640805396) (lf 179226167328839) (lf 179226167328839)) (node (lf 1702429936633724986) (lf 945847186716246054) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 837761900606865448)) (node (node (lf 90673421238059478307602444) (lf 7231817308207136849932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 9002758787979561713686) (lf 1728595) (lf 1728595)) (node (lf 3424537) (lf 1098993765584617514) (lf 3424537) (lf 3424537)) (lf 1117004868713644108))) (node (node (node (lf 43432789811215) (lf 7527109346167288709164) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015642742935) (lf 78068144308238) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054815) (lf 909811792090644506) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 9076743951245441122378) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210760) (lf 9076428662987640897544) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 909805197302775822) (lf 4228341791) (lf 4228341791)) (node (lf 16443662547) (lf 1107975676205875236) (lf 16443662547) (lf 16443662547)) (lf 878304192119652376)) (node (node (lf 3557138469) (lf 9224281838754483224584) (lf 3557138469) (lf 3557138469)) (node (lf 13490495625) (lf 107759387836436) (lf 13490495625) (lf 13490495625)) (node (lf 139105000128700) (lf 9002902911963730853926) (lf 139105000128700) (lf 139105000128700)) (lf 981891932693938220)) (node (node (lf 91277957943850287122137102) (lf 8781388846397831544844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 82470620250134) (lf 64327135158293) (lf 64327135158293)) (node (lf 3227943) (lf 1098986069003108402) (lf 3227943) (lf 3227943)) (lf 1117012567442522202))) (node (node (node (lf 82209907429036952849072140) (lf 2818842644) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 693632415188598798) (lf 12416639157) (lf 12416639157)) (node (lf 958533) (lf 891797395863027738) (lf 958533) (lf 958533)) (node (lf 3408249) (lf 1126034055449444460) (lf 3408249) (lf 3408249))) (node (node (lf 6107389979) (lf 693629112224530440) (lf 6107389979) (lf 6107389979)) (node (lf 17114325167) (lf 747682203089190932) (lf 17114325167) (lf 17114325167)) (node (lf 1117027414004367540) (lf 9224263839749136498724) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 819744752848519196)) (node (node (lf 26940786663461) (lf 7748272099076415275020) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 1098993765584617492) (lf 59928551710733) (lf 59928551710733)) (node (lf 1056893) (lf 107756703334442) (lf 1056893) (lf 1056893)) (lf 918833290969448500)) (node (node (lf 7583703085) (lf 945832893065019404) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 7748542320551616135190) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195187) (lf 134148204101682) (lf 3195187) (lf 3195187)) (lf 6641539514444890226704))))) (node (node (node (node (node (lf 13020446866) (lf 8043492064049366286352) (lf 13020446866) (lf 13020446866)) (node (lf 11879702673) (lf 882782497342373900) (lf 11879702673) (lf 11879702673)) (node (lf 135254360342678) (lf 8781596017478249103382) (lf 135254360342678) (lf 135254360342678)) (node (lf 3391797) (lf 7748524331441874059332) (lf 3391797) (lf 3391797))) (node (node (lf 97316510998665) (lf 84665214181402) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 7231862345302922264590) (lf 12416622745) (lf 12416622745)) (node (lf 16174882985) (lf 909811794372542490) (lf 16174882985) (lf 16174882985)) (lf 3187075)) (node (node (lf 102814874558611) (lf 738665108498317320) (lf 102814874558611) (lf 102814874558611)) (node (lf 401441) (lf 84669643309076) (lf 401441) (lf 401441)) (node (lf 1684415537923154006) (lf 9076707901557701165092) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954870333855924252)) (node (node (lf 89462576903014139050622984) (lf 9224011624975863758860) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13758980237) (lf 6051225692985136201750) (lf 13758980237) (lf 13758980237)) (node (lf 3350935) (lf 130849266090026) (lf 3350935) (lf 3350935)) (lf 963877534721294388))) (node (node (node (lf 900812294652559497) (lf 8043492068447412797464) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 29140480991253) (lf 9224254819355742208012) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002698) (lf 7453223280784909303834) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211591) (lf 9224317900536851087428) (lf 3211591) (lf 3211591))) (node (node (lf 1243039680132513813) (lf 111055640805409) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 104466222637210) (lf 78068681359374) (lf 104466222637210) (lf 104466222637210)) (node (lf 68726792233005) (lf 747687701452734500) (lf 68726792233005) (lf 68726792233005)) (lf 734170311808974864)) (node (node (lf 103914386186381) (lf 9076545756577952743432) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 882796790993436692) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16712130745) (lf 882796790993469478) (lf 16712130745) (lf 16712130745)) (lf 900827138461597726)) (node (node (lf 3154485291) (lf 7305586270103599759372) (lf 3154485291) (lf 3154485291)) (node (lf 130855776895174) (lf 738672809508896790) (lf 130855776895174) (lf 130855776895174)) (node (lf 3195157) (lf 1098987168514752554) (lf 3195157) (lf 3195157)) (lf 954870335869190202))) (node (node (node (lf 42333143965709) (lf 7822194193255813709854) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 9076743917160580661260) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745101) (lf 84665751126042) (lf 1745101) (lf 1745101)) (node (lf 3227987) (lf 9224281872839343685702) (lf 3227987) (lf 3227987))) (node (node (lf 100615985488019) (lf 5682227753418909384712) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091067) (lf 7305793436785970806798) (lf 16980091067) (lf 16980091067)) (node (lf 1144046262788145326) (lf 1071946878649974820) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 734173610880778264)) (node (node (lf 104464276209806) (lf 7453367386077380771848) (lf 104464276209806) (lf 104464276209806)) (node (lf 1646665) (lf 135247849406484) (lf 1646665) (lf 1646665)) (node (lf 9372081034555501134010) (lf 7453367402570055188518) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1134999476013858856)) (node (node (lf 96768634421388) (lf 8781343810401557757964) (lf 96768634421388) (lf 96768634421388)) (node (lf 185823505596499) (lf 909809593067323414) (lf 185823505596499) (lf 185823505596499)) (node (lf 3473693) (lf 135247849947178) (lf 3473693) (lf 3473693)) (lf 981897981551394894))) (node (node (node (lf 96217938927759) (lf 8855401025763917086774) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287311014) (lf 5682272792713718054926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 663585) (lf 1107970178647736346) (lf 663585) (lf 663585)) (node (lf 3408241) (lf 1126010965705195594) (lf 3408241) (lf 3408241))) (node (node (lf 12349284502) (lf 7231763262812585050120) (lf 12349284502) (lf 12349284502)) (node (lf 4228243487) (lf 1107963581578444814) (lf 4228243487) (lf 4228243487)) (node (lf 68727597867093) (lf 882795694166409252) (lf 68727597867093) (lf 68727597867093)) (lf 981874339165716504)) (node (node (lf 98967322140834) (lf 9224479997138087886856) (lf 98967322140834) (lf 98967322140834)) (node (lf 6107553867) (lf 909835981346619412) (lf 6107553867) (lf 6107553867)) (node (lf 115457138711704186097745982) (lf 8781559997477323096102) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 837765199141748782)) (node (node (lf 131403384938639) (lf 747674507313201164) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 882787997585014806) (lf 134704470319301) (lf 134704470319301)) (node (lf 3408169) (lf 1098987168514752562) (lf 3408169) (lf 3408169)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1188972293469110281) (lf 6420169582758764707864) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686381) (lf 76973062111244) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 1071939182069121046) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 90162772344865) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 738668411462385678) (lf 16711622809) (lf 16711622809)) (node (lf 16107765928) (lf 8781596019677272358938) (lf 16107765928) (lf 16107765928)) (lf 3375485)) (node (node (lf 120409073901723) (lf 7453223270889304653832) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 747687700647411732) (lf 1564849) (lf 1564849)) (node (lf 140204444672183) (lf 9002956954059747770404) (lf 140204444672183) (lf 140204444672183)) (lf 1134996726765027356)) (node (node (lf 11342766245) (lf 76968632680460) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806791) (lf 7453178242589612261398) (lf 61028331806791) (lf 61028331806791)) (node (lf 3547567) (lf 891820483057057834) (lf 3547567) (lf 3547567)) (lf 1116991674574110772))) (node (node (node (lf 614413) (lf 9371657641756916432920) (lf 614413) (lf 614413)) (node (lf 93091568025198314593222676) (lf 8781541968785162420236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16846119115) (lf 9076536759274302636058) (lf 16846119115) (lf 16846119115)) (node (lf 3342663) (lf 1126007667170312260) (lf 3342663) (lf 3342663))) (node (node (lf 47832447000599) (lf 135247849406497) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 78072573673486) (lf 1548349) (lf 1548349)) (node (lf 1648386740299874350) (lf 7748380198661611896868) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 878288798419763216)) (node (node (lf 103364630364300) (lf 891787497708011528) (lf 103364630364300) (lf 103364630364300)) (node (lf 116561655931074) (lf 91266713174036) (lf 116561655931074) (lf 116561655931074)) (node (lf 69827377979483) (lf 91266713206822) (lf 69827377979483) (lf 69827377979483)) (lf 954870333990141982)) (node (node (lf 1417261) (lf 8781325796003048243212) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 747680004334469142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3162391) (lf 111057922768938) (lf 3162391) (lf 3162391)) (lf 981891933633462330))) (node (node (node (lf 112711552868493) (lf 6862972508620426952734) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 1107962482066817036) (lf 65425170161703) (lf 65425170161703)) (node (lf 1679517) (lf 945840589646413850) (lf 1679517) (lf 1679517)) (node (lf 3391829) (lf 1098987168515063878) (lf 3391829) (lf 3391829))) (node (node (lf 963857191877664914) (lf 630578717978099720) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 8781532962685419290638) (lf 12684992669) (lf 12684992669)) (node (lf 111225898279995991998988336) (lf 882795691481907236) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 774708756306296856)) (node (node (lf 270361) (lf 7453376393276635529224) (lf 270361) (lf 270361)) (node (lf 48933166964745) (lf 111055640870932) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727732084845) (lf 9002893904764476096550) (lf 68727732084845) (lf 68727732084845)) (lf 900814494413422636)) (node (node (lf 26941189349415) (lf 738667307521572876) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 1098960780235456534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440927) (lf 1108019656671526954) (lf 3440927) (lf 3440927)) (lf 1117009268907638868))) (node (node (node (lf 95668115996815) (lf 9371927876426256826426) (lf 95668115996815) (lf 95668115996815)) (node (lf 1515577) (lf 675618016679084046) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 7748515301152875118618) (lf 1925283) (lf 1925283)) (node (lf 3506545) (lf 1071972167417954386) (lf 3506545) (lf 3506545))) (node (node (lf 32437673631771) (lf 6051207670890045292552) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 882787994900283412) (lf 12819325103) (lf 12819325103)) (node (lf 68727329169461) (lf 9224254832549881741348) (lf 68727329169461) (lf 68727329169461)) (lf 734173611149213724)) (node (node (lf 161631833489447) (lf 6051171644292049518604) (lf 161631833489447) (lf 161631833489447)) (node (lf 981897982156300482) (lf 945866977925742612) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140204578824383) (lf 945847188461338662) (lf 140204578824383) (lf 140204578824383)) (lf 963877534318641198)) (node (node (lf 1071953480082833550) (lf 747674511205515276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106587159) (lf 9224254824853300346902) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244331) (lf 1071967769371164722) (lf 3244331) (lf 3244331)) (lf 6420151563962208682000)))) (node (node (node (node (lf 9740205152083657228297) (lf 6198817661073102192664) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 32439284441139) (lf 1125976880844259340) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901705) (lf 9076870023447705403414) (lf 8120901705) (lf 8120901705)) (node (lf 3473729) (lf 8781560013969997512772) (lf 3473729) (lf 3473729))) (node (node (lf 29139004497941) (lf 891802890870751265) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 747675606287958030) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040943819) (lf 1098962979259252762) (lf 16040943819) (lf 16040943819)) (lf 3473789)) (node (node (lf 981886983818403986) (lf 9076536749378697986056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466222612656) (lf 909817289648668692) (lf 104466222612656) (lf 104466222612656)) (node (lf 1117028513516011702) (lf 1098968476817391652) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 783715955963707422)) (node (node (lf 97318121808009) (lf 76973061865484) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197556239) (lf 9076491721079005593622) (lf 61028197556239) (lf 61028197556239)) (node (lf 3260681) (lf 1071964470836232234) (lf 3260681) (lf 3260681)) (lf 918834390481076278))) (node (node (node (lf 352283) (lf 7896026202248525037592) (lf 352283) (lf 352283)) (node (lf 134153036562613) (lf 909804097791148044) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410684874907) (lf 7231871359099246788634) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457353) (lf 9076897070334237114436) (lf 3457353) (lf 3457353))) (node (node (lf 1252047979033067543) (lf 137447141163041) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 882783596854001678) (lf 4094074909) (lf 4094074909)) (node (lf 140203907735759) (lf 9076545771971115532324) (lf 140203907735759) (lf 140203907735759)) (lf 810737552788455440)) (node (node (lf 86441664369572614550798350) (lf 1071931485487185928) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 3355787284) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1702429936701104186) (lf 882796790993535014) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 1134996726899245086)) (node (node (lf 59926672416805) (lf 6125012663782550487052) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448841) (lf 7453232285785140805654) (lf 5436448841) (lf 5436448841)) (node (lf 3326231) (lf 1126010965704917034) (lf 3326231) (lf 3326231)) (lf 954875282128011340))) (node (node (node (lf 112161730035853) (lf 9297996769550045495326) (lf 112161730035853) (lf 112161730035853)) (node (lf 101717107859607) (lf 9224470992137856385036) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087631) (lf 1107970178647670810) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 945866979670638666) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 7748263089678137262088) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 7453376396575170412558) (lf 1564735) (lf 1564735)) (node (lf 16175186096) (lf 90167201644580) (lf 16175186096) (lf 16175186096)) (lf 810737553325326360)) (node (node (lf 1351717) (lf 909801898767892488) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 891820483057057812) (lf 13490512069) (lf 13490512069)) (node (lf 16980599029) (lf 7748524314949199642662) (lf 16980599029) (lf 16980599029)) (lf 954870334929666092)) (node (node (lf 61026049810471) (lf 7453223273088327909388) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 891795194289471510) (lf 1744981) (lf 1744981)) (node (lf 3178789) (lf 945863679390810162) (lf 3178789) (lf 3178789)) (lf 1080981571400237142))) (node (node (node (lf 1187857) (lf 76968632786956) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 7231817309306648477710) (lf 3825639449) (lf 3825639449)) (node (lf 958573) (lf 9076680874462378754074) (lf 958573) (lf 958573)) (node (lf 3277175) (lf 1099009158747635820) (lf 3277175) (lf 3277175))) (node (node (lf 3959676955) (lf 675614718144200712) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 1098960780235292692) (lf 12819292319) (lf 12819292319)) (node (lf 136905641074869) (lf 8781541981979301953572) (lf 136905641074869) (lf 136905641074869)) (lf 783715955829489692)) (node (node (lf 100066833784994) (lf 7231763265011608305676) (lf 100066833784994) (lf 100066833784994)) (node (lf 1679437) (lf 1126010965704917012) (lf 1679437) (lf 1679437)) (node (lf 140204511707326) (lf 9224317884044176670758) (lf 140204511707326) (lf 140204511707326)) (lf 819754099167117364)) (node (node (lf 3288719377) (lf 882782497342308364) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 9002902903167637831702) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359023) (lf 115455969345586) (lf 3359023) (lf 3359023)) (lf 9297843639466133225488)))) (node (node (node (node (lf 92369178460297) (lf 6862900447727854010392) (lf 92369178460297) (lf 92369178460297)) (node (lf 168229171806259) (lf 882782500026875916) (lf 168229171806259) (lf 168229171806259)) (node (lf 67626072694859) (lf 738675004102967322) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178821) (lf 945863681135755332) (lf 3178821) (lf 3178821))) (node (node (lf 1243022086335823893) (lf 91262283989025) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 7748380186566983991310) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930605) (lf 9076897047244492931098) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 7231871349203642138632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 1107975676205760532) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950812216) (lf 9224443983734231646244) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752982736926)) (node (node (lf 11342749833) (lf 6124994649384040972300) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717255) (lf 7231862349700968775702) (lf 131405532717255) (lf 131405532717255)) (node (lf 3408145) (lf 909835981346619434) (lf 3408145) (lf 3408145)) (lf 981891933365026870))) (node (node (node (lf 1155085) (lf 9371783744745506291740) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 9224281840953506480140) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794261) (lf 747682207786909722) (lf 1794261) (lf 1794261)) (node (lf 3408207) (lf 909835983628353606) (lf 3408207) (lf 3408207))) (node (node (lf 118207768879251) (lf 1126015363751493665) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 78072573739022) (lf 8389107741) (lf 8389107741)) (node (lf 140203773255855) (lf 891802890870800420) (lf 140203773255855) (lf 140203773255855)) (lf 954870333050617872)) (node (node (lf 105014031999119) (lf 882780298319118344) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 115454224187412) (lf 118211393167559) (lf 118211393167559)) (node (lf 140204713140467) (lf 91266713272358) (lf 140204713140467) (lf 140204713140467)) (lf 954855490918711336)) (node (node (lf 97318390243469) (lf 7305604284502109274124) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 9076545764274534137878) (lf 50033618231379) (lf 50033618231379)) (node (lf 3490073) (lf 1108000964973576234) (lf 3490073) (lf 3490073)) (lf 1135019267223158860))) (node (node (node (lf 3154370575) (lf 9371909854331165917228) (lf 3154370575) (lf 3154370575)) (node (lf 135802505322663) (lf 78068681179150) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604047) (lf 945840589646479386) (lf 8523604047) (lf 8523604047)) (node (lf 3539297) (lf 9224317903835385970762) (lf 3539297) (lf 3539297))) (node (node (lf 84628054252200188107194376) (lf 9224002615577585745928) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 9002920913168100835342) (lf 8523341883) (lf 8523341883)) (node (lf 16846348531) (lf 1125990074983792676) (lf 16846348531) (lf 16846348531)) (lf 918823944382414872)) (node (node (lf 1315079681447624741) (lf 945830695786921992) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 110514207752328) (lf 1071964470836232212) (lf 110514207752328) (lf 110514207752328)) (node (lf 2089087) (lf 9076689888258703278118) (lf 2089087) (lf 2089087)) (lf 1080958479508570156)) (node (node (lf 97318524477583) (lf 9002749775282748817420) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 1071939182068645910) (lf 64327135043605) (lf 64327135043605)) (node (lf 3260711) (lf 1107993268392067122) (lf 3260711) (lf 3260711)) (lf 1135026963804553306))) (node (node (node (lf 82209907429036952849072136) (lf 107760797122580) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 9076491716680959082510) (lf 12416639145) (lf 12416639145)) (node (lf 958501) (lf 8781541976481743814682) (lf 958501) (lf 958501)) (node (lf 3424633) (lf 1126035154961088620) (lf 3424633) (lf 3424633))) (node (node (lf 10404369013426501156891) (lf 7453178234893030866952) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325151) (lf 84665214124052) (lf 17114325151) (lf 17114325151)) (node (lf 1135041812513849524) (lf 7748542328248197529636) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 837759151358033948)) (node (node (lf 31338833174565) (lf 639588120148426764) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1126015363751493652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1056889) (lf 108856349179946) (lf 1056889) (lf 1056889)) (lf 927840490224205876)) (node (node (lf 3288670225) (lf 76973062045708) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164759) (lf 909809595349286934) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227955) (lf 137447141638194) (lf 3227955) (lf 3227955)) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1122313) (lf 9297870661063897497616) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 891789696731332620) (lf 16174686383) (lf 16174686383)) (node (lf 135254360244374) (lf 9002956946363166375958) (lf 135254360244374) (lf 135254360244374)) (node (lf 3359031) (lf 891820485607211076) (lf 3359031) (lf 3359031))) (node (node (lf 96766755192972) (lf 84671052791834) (lf 96766755192972) (lf 96766755192972)) (node (lf 16711622837) (lf 7305649321597894688782) (lf 16711622837) (lf 16711622837)) (node (lf 16711753897) (lf 9002920919765170602010) (lf 16711753897) (lf 16711753897)) (lf 3219847)) (node (node (lf 120407060603027) (lf 738665109035188232) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 1071941381091704852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1684412239320891446) (lf 9224281854147646013476) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 981874339434151964)) (node (node (lf 10920724719606218129416) (lf 693631310173995020) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13758931085) (lf 6125012669280108625942) (lf 13758931085) (lf 13758931085)) (node (lf 3449251) (lf 134148203626538) (lf 3449251) (lf 3449251)) (lf 981883685752750132))) (node (node (node (lf 122893) (lf 8855148807692109463576) (lf 122893) (lf 122893)) (node (lf 64324987412517) (lf 7453376395475658784780) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698569931) (lf 7748371185964799000602) (lf 14698569931) (lf 14698569931)) (node (lf 3227975) (lf 1071964470836559940) (lf 3227975) (lf 3227975))) (node (node (lf 1237015) (lf 115454224187425) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 882783596853936142) (lf 137451705696443) (lf 137451705696443)) (node (lf 1957999) (lf 7231871364596804927524) (lf 1957999) (lf 1957999)) (lf 878285499884830736)) (node (node (lf 10537361549) (lf 9224119709167897591816) (lf 10537361549) (lf 10537361549)) (node (lf 117111747322053) (lf 891803990382395412) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712114361) (lf 891803990382428198) (lf 16712114361) (lf 16712114361)) (lf 918823944785068062)) (node (node (lf 3959791659) (lf 7453160222693544607756) (lf 3959791659) (lf 3959791659)) (node (lf 113813011087502) (lf 8781388851895389683734) (lf 113813011087502) (lf 113813011087502)) (node (lf 3277077) (lf 1107994367903711274) (lf 3277077) (lf 3277077)) (lf 963872585778118714))) (node (node (node (lf 42334217805837) (lf 7895981169550786134046) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 9224317869750525509644) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072789) (lf 882790193923702810) (lf 2072789) (lf 2072789)) (node (lf 3277139) (lf 945864780647383110) (lf 3277139) (lf 3277139))) (node (node (lf 118208171532435) (lf 6051162634893771505672) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 7453367389375915655182) (lf 12685058221) (lf 12685058221)) (node (lf 1144045712696787118) (lf 1098968476816850980) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 878288798956634136)) (node (node (lf 104464276177038) (lf 882780301003620360) (lf 104464276177038) (lf 104464276177038)) (node (lf 48933166964805) (lf 137447141097492) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298289549712696230074) (lf 7748515307749944885286) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 783720904101576748)) (node (node (lf 103365905588364) (lf 9076491715581447454732) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410819158163) (lf 945838390623158294) (lf 120410819158163) (lf 120410819158163)) (node (lf 3490077) (lf 137447141638186) (lf 3490077) (lf 3490077)) (lf 963886881576763476))) (node (node (node (lf 113810124972175) (lf 9371909859828724056118) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 675618012249899022) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12987084340326780502048) (lf 1125984577425653786) (lf 12987084340326780502048) (lf 12987084340326780502048)) (node (lf 3441009) (lf 9003083075740035301450) (lf 3441009) (lf 3441009))) (node (node (lf 12349284488) (lf 639585921125171208) (lf 12349284488) (lf 12349284488)) (node (lf 8523341871) (lf 1125977980356362254) (lf 8523341871) (lf 8523341871)) (node (lf 68727597867061) (lf 8781532974780047196196) (lf 68727597867061) (lf 68727597867061)) (lf 981891931351760920)) (node (node (lf 98967590576290) (lf 639588114242846732) (lf 98967590576290) (lf 98967590576290)) (node (lf 1486237360290627659) (lf 945864778902454292) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 115457138711701987074490430) (lf 9002920926362240368678) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 918829992434565166)) (node (node (lf 131404458745999) (lf 7231871351402665394188) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 8781532967083465801750) (lf 16443416773) (lf 16443416773)) (node (lf 3424553) (lf 1107994367903711282) (lf 3424553) (lf 3424553)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1188989885655154697) (lf 6715317487938654404632) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879653521) (lf 1071933684510507020) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 1098960780235997206) (lf 5973385289) (lf 5973385289)) (node (lf 3375425) (lf 9224263857341322543172) (lf 3375425) (lf 3375425))) (node (node (lf 14161207443) (lf 90168610865188) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8781388847497343172622) (lf 1531963) (lf 1531963)) (node (lf 16644636840) (lf 9002956948562189631514) (lf 16644636840) (lf 16644636840)) (lf 3391869)) (node (node (lf 837756402579759250) (lf 7748371176069194350600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548473) (lf 90162772344852) (lf 1548473) (lf 1548473)) (node (lf 140204310192311) (lf 9076743930354720194596) (lf 140204310192311) (lf 140204310192311)) (lf 1144003926019784732)) (node (node (lf 11879653543) (lf 76969169551372) (lf 11879653543) (lf 11879653543)) (node (lf 52232104534087) (lf 693636813235109910) (lf 52232104534087) (lf 52232104534087)) (node (lf 3178761) (lf 909834881834975274) (lf 3178761) (lf 3178761)) (lf 1135006073083625524))) (node (node (node (lf 221199) (lf 6420241640352802766872) (lf 221199) (lf 221199)) (node (lf 134702591025317) (lf 9002902897670079692812) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698504347) (lf 9224110711864247484442) (lf 14698504347) (lf 14698504347)) (node (lf 3375433) (lf 9003083072441500418116) (lf 3375433) (lf 3375433))) (node (node (lf 47832447049751) (lf 107756703334433) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 1098956382188945422) (lf 4094124085) (lf 4094124085)) (node (lf 140203907735787) (lf 747687705345048612) (lf 140203907735787) (lf 140203907735787)) (lf 756694357259911184)) (node (node (lf 1302559) (lf 909801896485928968) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 1071947978161569812) (lf 116561924366530) (lf 116561924366530)) (node (lf 69827377979451) (lf 1098969576328478758) (lf 69827377979451) (lf 69827377979451)) (lf 963877533244899358)) (node (node (lf 24741897609229) (lf 9076473701182937939980) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 747680004871340054) (lf 5436465229) (lf 5436465229)) (node (lf 3211543) (lf 1071967769371164714) (lf 3211543) (lf 3211543)) (lf 1080966176089964602))) (node (node (node (lf 94568470151309) (lf 6863008537417445982238) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424633159703) (lf 1125976880844734476) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072733) (lf 84669643440154) (lf 2072733) (lf 2072733)) (node (lf 3359063) (lf 1107994367904022598) (lf 3359063) (lf 3359063))) (node (node (lf 963870386017198226) (lf 7231754255613330292744) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9002893891570336563214) (lf 16980091053) (lf 16980091053)) (node (lf 13577380161132323012656) (lf 891802890870865956) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 878296495538143256)) (node (node (lf 270353) (lf 891787500258377736) (lf 270353) (lf 270353)) (node (lf 99135164195684672269221896) (lf 115454224252948) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14020102025499227619388) (lf 9076680881059448520742) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 918828892922937388)) (node (node (lf 61026184060967) (lf 738667308058443788) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1107967979624415254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3473695) (lf 1126035154961088554) (lf 3473695) (lf 3473695)) (lf 1135023665269669972))) (node (node (node (lf 113260302041231) (lf 74769609531400) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825655861) (lf 6051225688587089690638) (lf 3825655861) (lf 3825655861)) (node (lf 1990851) (lf 882790196608270362) (lf 1990851) (lf 1990851)) (node (lf 3539313) (lf 1098993765584830546) (lf 3539313) (lf 3539313))) (node (node (lf 50029859676187) (lf 6124994647185017716744) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 945838390622994452) (lf 12819325087) (lf 12819325087)) (node (lf 7852433461) (lf 7453376408669798318116) (lf 7852433461) (lf 7852433461)) (lf 878288799225069596)) (node (node (lf 161631833538599) (lf 6124958620587021942796) (lf 161631833538599) (lf 161631833538599)) (node (lf 1053955576194228418) (lf 111057922768916) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140204310388927) (lf 8781596026274342125606) (lf 140204310388927) (lf 140204310388927)) (lf 981891932828155950)) (node (node (lf 1071961176731410574) (lf 9002758782482003574796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426781003847) (lf 7453376400973216923670) (lf 65426781003847) (lf 65426781003847)) (node (lf 3309867) (lf 1098989367538040882) (lf 3309867) (lf 3309867)) (lf 6641512492847125954576)))) (node (node (node (node (lf 92919001391241) (lf 6346391613663047041048) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436881971) (lf 7305793435686459179020) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8120901657) (lf 9076897045045469675542) (lf 8120901657) (lf 8120901657)) (node (lf 3506497) (lf 9002920942854914785348) (lf 3506497) (lf 3506497))) (node (node (lf 46731190542357) (lf 909817289648668705) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450027) (lf 7231871352502177021966) (lf 67624193450027) (lf 67624193450027)) (node (lf 16846250187) (lf 1107970178648211482) (lf 16846250187) (lf 16846250187)) (lf 3506557)) (node (node (lf 981886983952621714) (lf 9224110701968642834440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1614019) (lf 945846087204503572) (lf 1614019) (lf 1614019)) (node (lf 1144050661371592886) (lf 1107975676206350372) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 878297595452440606)) (node (node (lf 11879653541) (lf 1125976880844013580) (lf 11879653541) (lf 11879653541)) (node (lf 61029271330887) (lf 6125057705276382412822) (lf 61029271330887) (lf 61029271330887)) (node (lf 3293449) (lf 1098986069003108394) (lf 3293449) (lf 3293449)) (lf 954870335600754742))) (node (node (node (lf 614427) (lf 9371657643955939688476) (lf 614427) (lf 614427)) (node (lf 134152768102564) (lf 8781559983183671934988) (lf 134152768102564) (lf 134152768102564)) (node (lf 138003407855771) (lf 7305658335394219212826) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244363) (lf 9224471022924181962820) (lf 3244363) (lf 3244363))) (node (node (lf 1252047979033116695) (lf 945863679390810145) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 891790796242960398) (lf 8389107765) (lf 8389107765)) (node (lf 140203907735727) (lf 9224119724561060380708) (lf 140203907735727) (lf 140203907735727)) (lf 837759150552727568)) (node (node (lf 87421577519247) (lf 1098953083654062088) (lf 87421577519247) (lf 87421577519247)) (node (lf 179225630408775) (lf 107756703268884) (lf 179225630408775) (lf 179225630408775)) (node (lf 13946306041455445753914) (lf 891803990382493734) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 774711505823563816)) (node (node (lf 59926403915789) (lf 693631311247785996) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 7748380190965030502422) (lf 7583965261) (lf 7583965261)) (node (lf 3375385) (lf 115455969345578) (lf 3375385) (lf 3375385)) (lf 981896879892283468))) (node (node (node (lf 1171471) (lf 9371783745845017919518) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 693632409685622798) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604059) (lf 1125984577425588250) (lf 8523604059) (lf 8523604059)) (node (lf 3408225) (lf 8781596046065551425610) (lf 3408225) (lf 3408225))) (node (node (lf 31337759301653) (lf 630578721870413832) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341815) (lf 891790798793261070) (lf 4228341815) (lf 4228341815)) (node (lf 16577896691) (lf 1071946878650040356) (lf 16577896691) (lf 16577896691)) (lf 878300893584719896)) (node (node (lf 29140078370853) (lf 9002920909869565952008) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 909834881834975252) (lf 110514274869385) (lf 110514274869385)) (node (lf 139105067245757) (lf 891803992932794406) (lf 139105067245757) (lf 139105067245757)) (lf 963864889196724268)) (node (node (lf 61026049810447) (lf 7748371178268217606156) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158341) (lf 909809593067388950) (lf 64327135158341) (lf 64327135158341)) (node (lf 3162407) (lf 107759387836466) (lf 3162407) (lf 3162407)) (lf 1135024764781297750))) (node (node (node (lf 82208726765350394861289480) (lf 882782497342234636) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7305604285601620901902) (lf 8120639541) (lf 8120639541)) (node (lf 892997) (lf 9224254827052323602458) (lf 892997) (lf 892997)) (node (lf 3309943) (lf 1108016358136594540) (lf 3309943) (lf 3309943))) (node (node (lf 6107160603) (lf 6051225685288554807304) (lf 6107160603) (lf 6107160603)) (node (lf 17114325175) (lf 1125982378402168852) (lf 17114325175) (lf 17114325175)) (node (lf 1135043461982863572) (lf 9002902910864219226148) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878297595318222876)) (node (node (lf 100067236438178) (lf 7305550241306580729868) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928551710789) (lf 115455969345556) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204243271870) (lf 1098969576329019430) (lf 140204243271870) (lf 140204243271870)) (lf 837768497676632116)) (node (node (lf 7583703087) (lf 891789696731267084) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 9076689879462610255894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522863) (lf 1126015363751493682) (lf 3522863) (lf 3522863)) (lf 6346391609265000529936)))) (node (node (node (node (lf 109961364504713) (lf 7526983234382605828120) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 8781532961585907662860) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 738675004639838234) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293509) (lf 8781596042767016542276) (lf 3293509) (lf 3293509))) (node (node (lf 1243039678521868309) (lf 3355787297) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 747675610717143054) (lf 67623924883483) (lf 67623924883483)) (node (lf 62129722466349) (lf 9224470999834437779482) (lf 62129722466349) (lf 62129722466349)) (lf 3441023)) (node (node (lf 10478020867438799962132) (lf 7305658325498614562824) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613893) (lf 1125990074983677972) (lf 1613893) (lf 1613893)) (node (lf 13872528070710259286072) (lf 9076897052742051069988) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 837759151492251678)) (node (node (lf 12416524425) (lf 675616912738271244) (lf 12416524425) (lf 12416524425)) (node (lf 113813078204559) (lf 7305649325995941199894) (lf 113813078204559) (lf 113813078204559)) (node (lf 3457297) (lf 945864778902454314) (lf 3457297) (lf 3457297)) (lf 918836589504331834))) (node (node (node (lf 1946296333) (lf 9371927859933582409756) (lf 1946296333) (lf 1946296333)) (node (lf 31339772698647) (lf 945832894810177548) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794253) (lf 9002758790178584969242) (lf 1794253) (lf 1794253)) (node (lf 3539279) (lf 8781560015069509140550) (lf 3539279) (lf 3539279))) (node (node (lf 100615985504407) (lf 130849266565153) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 1071934784022134798) (lf 12685107381) (lf 12685107381)) (node (lf 1144046262788374734) (lf 909817289648717860) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 963877532305375248)) (node (node (lf 855771350710796430) (lf 909801896485994504) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 113263121064130) (lf 7248101396) (lf 113263121064130) (lf 113263121064130)) (node (lf 140204713140459) (lf 1098969576328544294) (lf 140204713140459) (lf 140204713140459)) (lf 954870334661230632)) (node (node (lf 103915460010125) (lf 7453178237092054122508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157846528083) (lf 82466727870486) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3244315) (lf 1126015363751493674) (lf 3244315) (lf 3244315)) (lf 1144026466477916236))) (node (node (node (lf 5301854223) (lf 6863008546213539004462) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322647) (lf 909805195020632078) (lf 135802505322647) (lf 135802505322647)) (node (lf 6375989279) (lf 84669643505690) (lf 6375989279) (lf 6375989279)) (node (lf 3211631) (lf 1071967769371443274) (lf 3211631) (lf 3211631))) (node (node (lf 101715094462601) (lf 6051171642093026263048) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 945833994321805326) (lf 4228309039) (lf 4228309039)) (node (lf 16577880275) (lf 7305793448880598712356) (lf 16577880275) (lf 16577880275)) (lf 954852741401444376)) (node (node (lf 99517413531813) (lf 1071931485487726600) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1098986069003108372) (lf 1663051) (lf 1663051)) (node (lf 69827243729007) (lf 9224263840848648126502) (lf 69827243729007) (lf 69827243729007)) (lf 1135001675037114412)) (node (node (lf 131403519221903) (lf 9076536751577721241612) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486509076) (lf 7305793441184017317910) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3309863) (lf 1126007667169984562) (lf 3309863) (lf 3309863)) (lf 1144034163059310682))) (node (node (node (lf 79724190736521) (lf 111055640731668) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 6125057700878335901710) (lf 12416639129) (lf 12416639129)) (node (lf 565285) (lf 9002902905366661087258) (lf 565285) (lf 565285)) (lf 3449251)) (node (node (lf 87421711769747) (lf 693629116653715464) (lf 87421711769747) (lf 87421711769747)) (node (lf 516129) (lf 84665750994964) (lf 516129) (lf 516129)) (node (lf 1135043461982617780) (lf 909817291930681380) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 900809546141335580)) (node (node (lf 22542605918217) (lf 8781289767206029213708) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386436) (lf 130849266565140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1056881) (lf 111055640870954) (lf 1056881) (lf 1056881)) (lf 954862087988478004)) (node (node (lf 7583703057) (lf 1098955282677317644) (lf 7583703057) (lf 7583703057)) (node (lf 135804116066455) (lf 9002920917566147346454) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277107) (lf 1108016358136594482) (lf 3277107) (lf 3277107)) (lf 7526983229984559317008))))))
set_option maxRecDepth 524288 in
private def p29265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf12335c3930675198e28483c50aba10642a4411d8296047232ec57b1e31196e0a588588cb3104c3364655829620fa1dac14b1d9907de2bf81f6869f0ed41a746518af63cea2cfc57d0b3d186e2bf8f308c1b09f474a45218afa148228fc57d0a3d04860a58120823f052c08f41238296048a2b2c5790ac901de0a7807680f3053c03c451d8afa147203dc14f00f5132e2bf84ca899315fc26440dd829a037206cc14d01b1036e0a680da8a9f15ec2a745538af6154a2a8c57b0aa113362bf84cc8bef186c2fb45f38c3617ca2e8c65b0ba1180e30686028b6b18342da45ab8c1a16aa2d9c6550b6516a632a85a88b2f19542cb46398cd618e22f8c66b0be118ce33f86328c1719fc305403b8d2200ea30bc69d0ca1169e33185a68b231a1c2c844678cba119a30ac65908cd0c1e30b83068b331854183403b8b3200ea2b1c57b08ae14b42b14f69862e0012099c149026504d60a4813480fb053c03e4f2f856e3cba436c14f10d93c461418f1086570c5c195436f86360dba1e7c31d079d0f3618e83cc87970c741e54329862e0ca21a0c31906810cfe18c833e87a30c741e843d3863a0f4a1b9c31b06e505ce0a9817286db0c6c1b6437186360dc20bac15302e905de0a9817682c705440b14e87811e3a1a0b0c15102c1059e0a881669e3b0c5c78e45e78cfe179a7b3c4791ca9183e30783068c330c1c30d86189ecb04dc0374f6387460d0a7b0c07f00a507c61f7841d1d6507b60f6830d03e13d7e26d84728beb1a742fa4f5d862e3c227adc34506713d6627084729eaf3a242fd4f5588420f0a7a9c23b07d63d0a7a8c3f506753d3e21083c48d4310d41b946258c4a1a1c2fd8eaa8ceb0cec28386290ca7198c33a4563884a158c329865b0d413ae675c816e8ce73d3c19d46618ce6198275ac41f1d693d3e313855f0ce619842564f4d8a761a241e24f4b811a04dc0684f49811a04dc08b4f038d0e3c0a324c6550c920f127a3c55f09593d1609b80728cbf1a1c32f4f439d7e05ba7a0c20b010d3cfe123829b02de17ae2f581aa899f15fc26741f783ee133279ec20b038d3cee15e85508187030c79cc27f01c93cde240848300410d3e2078321069d3cd60a582b301e6047a797c57b09da154a5a5c22704562d2a78dc1d11d9117862f0816c9d8f0e0c028466d812e3cba2d0c66d0cb61682436c1ff077201ea42ccf1b107a154a42bc31906ae0caa41fc2bd0aa6047c41ec6970b8f196c2e3483789ae11ca07cc857107e20f407c883690af216442b80ef10d9174e18c84728b1b16342e944d19d8e134242cc0f301da2162196c31906aa0cb2799c411029609e404b80dd0b86047a78cc2bd0a9e3c6428e45e98cd617a2797c14d1e5d184e04680048b770c1c06d86130cfe16ea340c0c50009181e34e86068b7b1a0432d85bc9e6307dc2684f1b857a048a2cfc4e71e3516262c4859e8b931a742e44f2f81ba170c0914f2d8a123cae2fd86718d0e19c2794c18b02c93c9e1e08f259d320862791c5dd0bfe0862790c19d02c93c7e20e868482cb05440b24f1d86b60caa2e1c5c30d2216e2334c5890cd118d633586348c3b18743114f1b856e154a78cc67b0d1f1a44347461f8caa187a75ececb0cf51a1614d8e9a802300442ebc5d70b1f1a142c745e18bc23af419c4f17848a160278ac09100093c4e20e83c29e2308240af81a086870c641a14105820a001232bc4670cae0f7a787c31d080519f6183867d0c253c361618f0b85d60c5273fc313061639fa784c4d908e53c1e10081c69e0b0c9c1ae4f038c4a0ce2197c317087a10fc197436986d20e9a308c611060d3c061f988349dff0c5c1964ef19de20c1a77ec15102a6068277dc317065d3be612488349def0c640024ef589ba1442779c29b04393a560b882628b5f3a542d7467d8a3e161e2c3867c823b162c08e46578cae1936348864c9de3183c34dc69d0d353bbe34385ae9ddb344420f8d068c0b1a443024eeb845a0c1c30286910c2116fe33985be9dd30a744f94ee7853a35ea772c56b0a2520a641584e710513b8e26e84728b17171c183858b0c2d3b866c184751b0d3b7e17582a49dbb348476dc4751a313b6659f847516853b5e1e28ead9d5a16ba76ac47519fd3b4e18b84729da311d45064eb187e23ac419c4ecd857a3b322b3c5230a2911762bc845d0acd3b3e2bc85669d9b15ec18381230c223b2e34885c29d9315fc2678ec7860e19a433586148d1319142d8c6730d11160e2d885830bba05b2327c69d0c9d18ee34e863a9d8b1774761c6630b613ae675c83368c5719543154ec18baa175a2c2c5850bc13afe2f0833b1d7b161431645818b0205ba75dc2471d263aaa75cc62b0caa177a75bceaf06753ad61f78eb386763ac61e28eaf8c4a3ab634386428c6f19cc31b4eab848e0872754c31b07060cba753c61d0c81168e34285a29d4b091c1f78e9a9d47086c74c83c29d43195432446478cc6191a74fc35509113a760bc816c9d370f1410e8e998c9219543004e9783b205ba74ac6870bf517660b685818bb216042fd821c842f085c749c16f1d233a142fd4e8f843217ec2c085d902d9175634285d49d1b087c10d45ff8cc617fa745c07f00e11876342861c9d131a1c31245ed8ce617b2743c46b08d20fec1e945eb8bd63a1634385d89d070e4419d4e8183aa05ba73fc15303d1) (ReplayFast.packedGroup 6 0x38e071883294c743ec5318225158143fe17d85748d0711842c68682a1fb157428950fb844e08ac52e50f9883e0a6475150f78ad2144a87acead016943ce0c98022873b0e741b9836f887e0dba878c43d088a0dc281ec33b207a0f12877d0ad208d43b61ac8340a1d73bbc05a48e782fe239a874c3ff0681439e1f890e5853a108474d50e3853a108475150e1887e0dca2ddc14d0b7513460a784d08cfb053433e50df85d6099a32dc2bd0cb542c60a890b0a1bb124c771440d84ea1032827c2bb209d19562bd865487bf105c1ef50a58926429228ec4170a39413613f904ca08f125c823505589ba4152350c31d0d411836179860ca1770bd485d50db85fa15ca86cc2fd028d435e14680e4a1ab001400f808d21a70a2407250178632405a330c39903b23d0a326c3f50671176e33085da8c0f08040f445b9850a08d22dbc20305e605c40f4451f86260c4411940db81b6094c30385b687bf09e428f40dd81ba0f7c32685b88b77105c13c85ba89a307fc1dc84d0a1a30fbc7ba453d8a7a3b4a854c3a12151433e2af85089e7f075479f50cd833a058a865c52309114326291848a9ee33dc419d50c787de407a33ec279082e19f2862c68f0aa13dae7b58520a1870e0c83c4f39832605d479c8022a18310fc74a50bfa17e2c6c1ec8ce8a17f0f5c1ed8b10a17b05340a483f1016542ee0648142a173082c04550b784c241d285ac2c7046542ce09880b0a16307143a750af87060db2856c4e1208942ae1ec83c2a15312541b9468987861a2429c50a786aa12321dfc33b1d5e0efa852c569097d428e1f882451d9942861a28179091d427e112821aa13b148c27c446188c20ba409a509b857a153a84cc523091d425e1c4806ea12b05e40ba509384fe05d2848c28304f605d2847c1371e920234846c443021d07261ac833e838b071418881c8a117080c103848a899f07fc1dc84cea1130c6418d84b50749421e18e83190801421618c831b074d147613c851ca10706f40df8314a1030e7c1b744c58686130c26284930a1d41fe24a83a106dd096e12d81769fdf0fc41e04fd383163f4c0b2901d02ea0bcc13d8feea0fb0bf40a2507b840a01a404350799df610f41b850778332059283ac1e502ed41ce0b182c702c941c60c68174a0df0afc0b3506d883a0f127f4cfe9141141ae1648054a0d30b0c02750678512032a009c0d500253eae2198faaa0cb064c0b9506385ea03240a3506184120b0418a505f867a14422d5c5ab0c9541761f88eb2a0b702dc19d90598b6a18b282bc38710ad41562b48510a0a71274266505189263c22206c095081a0362827c047094a048441e8550a09b02fc07244cd83f61332287c2f70a1e15ca825c28d01cd41261ff8342a08f10cc1b85045887e410e22283d095ff0154028820b01110aae0c8825702e90aa614d829f15fd08e61548309055508de11c830f046d41060268020a07f0c6c002503d88320e241b94f799ef206aa81dc153000940e61cd81350b1a18fa81bc3831e3940d61cf8372a067024421b8110a06301fc00f486d824221b42c485c4a05f0dd4029502d87d640ae11d85e0a05308ec2895027825e072c03950258abe3d32428c43506e102b6428884f015a2072811c38306dd40862c684668a0b157c282501f848e3d0a80ec18b02c53f860bc8fe0a03706b40d5501984ce05d280bc15308e540560628142a0270b340e35011840e1352807c2f902894036270843701220f42805c07300de4026102808aa00f146c28350059eae0862801c18d1fa605d40b2827b05e6099a800c13b03c201ca7ffc0e701953ff634786109ff708ec0ba4ff9892611ca7fbc43701223eaa7fac24904393de60d68f789fe708240e34f15863a3c527f8c14300e53fbe163820106293fb655a81e706293fae12382189fd30dec1bb8a049fcf0f5c5984fe5850a03927f1c20d09a93f8610f81649fbf194c2ee48e3956a0d244714fdd8b0e14827edce891eb53f661f9824f016d3f5e1f783389fab11d47104fd3831a05ca778cef10ac93f460cd8fcf845e05927e6c3eb07813f2e1a28fc987d60d027e3c3911ea13f161ad8efe9f870a042944fb980a63ee40284fc188ee338a7dbc4e11f6d3efe1e583eb04d73d6c77f426984d60c2c1344fbd85323aaa7ddc47517513ee616681c29f6f00047dacefb087e0f427d9c3e51dfd18d61aa832a8c2b0d4c31a86149f6300042394faf9a8e074c5644fad87ca3bea7d5c4e107a53ea60c881729f4f064412a81749f4b04940874fa39d123a0a548c47515213e862498f5c9f3f11d467b4f9d831e05ca7cdc12702213e661ed83c09f2f11dc6734f95840a07aa7c9c355067d3e46127816e9f1f3bbc05b45d18ba20c1a7c6c47715093e2e1aa83409f1311d46594f879dfe11141954f8588f232a27c1c477194d3e061e08f7f868a3df61ea8efe9ef701fc0104f7982f2058a7bbc18b02c13dd61958efb068a0f547b9c3391ee33abc1e04f6f87aa0f027b6c13700d915b60bb817302760a8e13e826685430a84151455789b2124c2a485470ada155c18a4099843202641e042a385460c527b5c67b0d1e153a79dc3871df53cc61f783f3173d3c660f281729d9b0f6c1148f269d2b13642aa854690b3124c18c869c907f0c640a886128d3b0544784469184321a1e2d780b48cff0c64309466d883e)) (q (ReplayFast.packedGroup 6 0x11dc0198dc7155a10747b190ab07d643d2925c4771a591a1e01c80311ac6399456d824505363d8c10e83eb0d0d478e23b91e3249546ae01c803100562b6c8d58a34a497492c926c0392491492e23f8cfe9cbf397c01c8dc0a49311fc661524788ee491623f8caea3c713748b383d910d2029c23b91c323c634b423d82451b86476c8ea8933043e490e06a82192483454405151e390d2459c001800121ba13748e183d9014e11dc01c8e5f1ac609140ea847b02de476c73085df23aa25542d491e2a42f476c499516790d2029c90b9166a47711fc6845167a47611dc8b3523f853a371a91dc001000648ec23984d7247311dc91c523b88fe48ea8c4c24523113dbe1f58f6ea47711dc91f8b1910d211dc8e18b2d048a48ec24a8b7f167e462614d9188a477091423b8b6f083a14ac24c923b167e3d8c1f58684a47f2e0c91ac003000247a491a523d88ee2e0a918c477225d48b65dc808d18792e3e23d8e6e90d321a45c7904908ee48b41cf8db700622b7a916c47710d2456401b8e54a40300d46db4869971e11dc001800110d211cc26e84d724024204916802f245f11ec571522d811a488e23b922ca403023423b914d245a48048719231006e08a4730520188f639ea434cb8f2092023423b831f000600049179223092a0e7c1b58239246e48ec1ec923d053a1084434920107d148f601a8dc6a4772cfc0188a60a46f313c0188a7aa4472e3c9179049011a488c23b9236a47311ec5c0523789320e8c01b8dad00622b6a91acb6f246700e459f5231806e2dba917c003000247a49159224a45b11ec64a522b88ee467a914c0371b59489e01c8b6ea44b0234911c47723512e3e90b922308ee000c0008b8f243e2ff48de8bc908f6303c90091cd005626aa90fc477243d488e000800323d211dc910cbfd243f00e45e4521d88ee30f290dc4771771486623d8bbaa42f03a40495215883e35aa909c22921c548461059106a41f0e7c824520d8006000490081c8a417098404952098c063faa8ddc2492375481e7c8805d1fb148069008836a2b7456c5db4b7d96fa0244585520596f202445835203967a024457e520188d247fc291833d230d47fe29190cb23fb123c10884d4a3f7190c3258e850c0605b47f08feaa3f330b40468baaa3ef112457f51f5892e0dca8f9cbad011a30c2625cbc5011a312a8f8c3f322063fd28f7c03900662a528f6cc1d011a2e628f5c4d723cd47a624b8ee2a3cf148c27d51e58006000486e8d84a3c7035410f80a2a0bf05b47f082188963000c0008837096212ec26b90cb0a46417a8f0c3450025477e2918510a3bb0d640c98173202212328edc19d06b2472488451d9848e433a875c5fb01aa43aa8ebd1c31a55475629184fb23a7111c27c51d1a38630ea8e7c55509f147361c2842f06d9472e1ac8f38a393435c24751c78536310a8e2c24f02d9470e0c691bea30f14548c38510a037059c0e5901a955700e40198aaa898b0e8c0f284c520e947061188166a37f05940b1907302ea05cc8488201038e0bcc841518f892e463a8dec495073946ee5ca8245188146e614c829d19953d6624b8f58a36f0b3409651b5845233da8d9c2fb097a15d28bdd17b175132368d9808d011e32328d9cb91012230128d8c229043146be161812ca35b0d042438514a3570d6486951a9a33232128d3c3dd1679469606a80a2a34700dc01a8d7ea34300dc01a8db0a33f00dc8cec0351b59466e21483e30795435686a8020a33300dc01c8c4ea32f10e41b85195805628228c9c07f00a1463e216918ea3233a8433b518f870a0dc28c6c2f303d1462e1228e96a31307542c0518785ee15d2870c249219d4206840839f21c146165eb808d18b5460e5e9808d18b146066f4809118b545fe8bf8091011e2e128bfcc27011a2e8a8becce3011e2e728bdc08d185545e65ce808d1841323e5d0808d18492bae575808d15f92e4e647808f172545de5e6808f1b7545d65e0808f1b2145ce7c7821ca2e3064c78c516f99fa024461245f58bea076a8b6c14b029a02728b5cb6d01222c0a8b4c091162d459e5bb8091160945966db808f179145668ac8091011e2e3a8b1cdb70122313a8b0cd09011e2e928afcd09012230a28aec02b006a26e28adc08d1875323e603808d191d4566601808d1915455e1158dfaa2ab317c0468bdaa2a7443c7578feea2a3168c2fc514f810e00728a4c3d9229145361ec83d71701452e1ed8feea2930f5c5a1514787ea092482d5145850e08d28a1c43906e5450613d8232a27f089459f513d9b3631dc14c8ddea2770ae4090513984f614527c7cf8f0bf544de03f801ca26b01fc0275133811a2be2898c62d0c9640f2894d129183d44be582808d15e144b606980a2a25731840468bdca25302345cd51279d123f5a892c349066d448e3218e9b1dde03d405b4f2d84923cb27fdc1931ff5448611480a28d17180c34550d380fe434a88fc3dd1cdd4476184830d2237070c88650d3a062434c010511981ca007288bc205062944561f8833aa2272c1c01a8b409d6f0fc475b8feea2230be40a1510f87e20ce2886c04f089a014a1fdc3fb0681442e044804ea2130d640115107858e070a882c3eb0a29440e74c83c0a0330c34189818f2031440617d8512a1f70d2419c42a382ee0a8c0b95067832605d2560c25520ce05d2419c2ed02ed) (ReplayFast.packedGroup 6 0x4a2c14d8ff5043a086c11d8245043e2c7480d9289165a05dc87f81cb035606b40b385231635406e0018001252620dc0bb901b16354a4e0018001106e2cc2948c5790af614d2944d28b092a4a2401c928fa3862c52944c039165143fe2348b3382ee43fc2894b1d963a2cca93dc41d07224172903c24520bd2c768018b1c8d1318ac750910f06463fba31ec5b50b0a481a304d27524f5088601a822108ee371a29dd27508ee3942110c03504410efe24a8836844308848e8425388ee3352110c03524e64a2414e927908424a1c271928b07b242ac87186890c861914325822104463a242d88603005e14ec10e82e308ee094c1f7855f0ac200dc1df833907620e6c947863c84a7138c0b482530c124a3e3478552a51b0fbc8125289806a492c01a927908420a74752928925160f648718689043e152c23b8dc5213b135c84e528b88ee2cfa944c035250f11ec23b8dc2a50b11dc6bb527381d20eec939528389ae148c27b5281806a369293fc4771bc549f623b8bf0a4f711dc5b4527988ee49d401a8da0a4ef107c6da52758776083a8c8c3f3232149c623b9270a4e7029c049527188f637ea937c21f242d47ee6fe84971bd5083e0718477041e360a8b2c24f07e63e447ef90ce841f47ec93791648113083c044526f814e024c07184771bd600c40158abd141a49b61cf91cca4c311dc5a8525589ae148c8c35191849e46428fdc0e323af00e48e8c4771b054596071847717b6360c0468687806a317a230c68b0a75038e23080e308ee4594053809301d2458a071c68701c611dc2309165006200e47368e5515be462484084971ce51a1e230847700721a1a8b2c46123a211dc8b251d188c2472e23b803522b1456e23b8e708d0f46f472a40e388fe038c23b84611ad9038e34380a708c2038c23b90031a113ef601a8d2a8d0f1a1c2308fbd006a475a7dec03519811a1e23080e322b645fc8e8808d2005187e10f81791d1d1746600808d191111868fd83d923961a1c071861f014e024c074926103e709141f983c10c86192c7778e850ce2180c7ec80b51f2205b42848feb1fea052416d80d700ba07cc2bc84610446174230fc47f24be495423b80370c3e18047de8cc28c3f11dc30f8cfea4d70a6c75d526987e616cc7508fd901ee0f12933c47b1965499623b8a8ca4b711dc68c524788f645ea8e5c68701c6496c8fd924708ee11fc661847f07b2029c930824907e60f04321864b1dde180c7fa829b24ca472c8d58916a4cb11fc12483f31d9a11dc68a84770006000426c8473092e494a931c00300024142930c47f24bf11dc68b525d88ee2c6292dc687246f48dc92cc47708fe495e01a8cc28c3f0f6423b861f1d4242ac7aa83c108320fac1a08345064a0dd41b884971a31495623b920ca4a700e467f524f972e023460d523788ee11fc906cba5011a30a28fdc68708ee11fc58c51098a86151c17882a49d2f04c40ec884a96ff091c74b4a61804e267a343d10901c611dc9068687237a29841ec91fb16fe371273bc16f035208725bfca6107b247ec23b8e770062462457292251cf9298623b8b3f08ee2dfc8c480311706489453046878d0e4832912c4972101487e8018d78a41b442490f9225249e48dc23b8035237a37040178aad21020e7c24b83431b8e0fac14e920ca46f0f6491b4e9d9d3a059291bc47723ba494c92a808d246d1a7624b869ca4ab00c45365253a1020e7c24b834307d60f0432586031d560a6c928cc99011a304a927d231247711dc01a8b3ea44b038c23b8dc5006a467290fd1c308ee34b45dc808d006a30f2906c42120491886325862121560f0420c83eb06e20d041ba83450649476e8ed8bfca3bb2f240468c4ea2134424071847723ba48341ec91fb1cc644248ee920d07b2487c8fdc3f323f60f0290fc0e308ee00e46e2520da41a11dc5b751fb848a47ea8c8c41d219e46441e2520d88ee48ca8eed1090d0f470c07184770d0e0f646bc824907e60f0432180bd1dde24848d5c0d501691a1e8e18686a33b325c0468c10a213442423b919d08ee46ac8edc08d190946ae23b8bfca2cf11dc6b15109806e489490f495f989e0754649486997920754606468788ee2cb205ed1db21da067405e910881c7257c071868710d2029c04980e908ee46f4000800323d239cc6b68e6d2312458a4afc0e308ee470c91d40e392be0004001868723d211dc8de80e308fe11ec488920d1a2943d668c91891a25257e8b38869014e1a1c8de8001000647a423b895f08f6476c6e1893301aa46aa4afd16723ba21a434391bd0002000c8f4847712be03548d5847b1aee39ec8c48e7492bf029c8ed847721ea257c8c48962a3bb11fc00080030d0e47a423b91c3237a47740718910a42f135c8ea46878d0e11dc72a868708ee21a4053809301d2485a2d7c5af0431485e01c91628d0f485c343847f249b11dc67f40e3a2ce0f644348477063e03548d583e9046e038c11282291a29485e343921681c7029c00380d501c5485e23b924ca3c700e46614979805625e28d5d16707b2135c29191d5230e087c1f580a30b5716ac1e050f588ee476c4904e5fa2a20862343d16710d2478c8e1868708ee397c0018001093220dc23d8dc29cbf00e472f8d6323123992343c0a70d0e035487a8477242d43d60538477007246ac4aa468788ee1a1c92582451b5a))) (q (q (ReplayFast.packedGroup 6 0x17fc1a3c585045b3fac2f78eaa83e73abc19c418783e608b41ec8fef0c863a240c383f101ae14ac23b8347092647ec7418df8868f08b41ec81f307e2035c0c38fef0c863a241a384ad08ee11fc23d8eb70ce23a140538a6b0956241c65244ab87e2000c00084ab1d0600e46fd90511b0912ae6f88def1f22093c8288509095637b2256c0d70a56000c00084771dc647ec7418003000243748f280391bd90d1e0f9822d07b2029c06b83bb1d6e0e246408092845b49840c3c1f307e249cc05380d70776182423d822d07b2024c75b91531fde0e241a386430c96061c23f847719023bbc3388603095a17a465a44ad849214242838219016e09dc02f86830a4108b60f983f108f6182405384ad08fe1a2458e86010cee09247fa8507043209dc157822d0c0a19ec29084150822454a65acd05200635a263ec497232d18260f980a701ae0eec23d860907b2024c75b915307120d141a4818708fe11dc6408c7d0bd300e42f48cc298fb140463e91c31ac5320624b91428c13035c23b9234895b07cc122847f0d12177c300816f240e08740d48b0e83e707cc93a84771b4200e471e41f3a4ea49fc23f80d7092e49cc0539275077618241ec8093087211dc23d84ad1c9e0fcc0f9824923e20f0414786430ce214242ae854909b2406a63ecd051956340c486852317ef064c2474bf588ee3682535c00300023c248018cd891db0fc489183c4895b000c0008ee2844313f427b821f0a360864795850681af088406b84ad08ee494229dc3ef11da0f04321864b1d0a180c2f78fea895b035c25684771bf912b62568a6b07b2454c1a48345030e029c06b847f0a7529ae06b923c924f141c1a2851b091d14ee29d91c31e72245a29dccb7124e06748e48022895b14ec06bc22101ae12b4434c47722a912b606b8221095a32d414d847f08ee21a44afc03923b523be0ea865e90d3125490691c3245a197c434808d12bd13c60a584f08bdf087c10a8e9c89e3053404f44ad895a32d414d80d70bde0f64110847f08ee11ec278808d14d623bc001800117ea20dc5fb83ef0782190c3258e890c0643ec10d821f02ca06740c688f897ef470c6204bf5a38630fa477c8ef18360fbc1e086430c963a2430190fb18fa0872535c29b11da000c0008c95106e325a477c003000245ec41b8c2c89e317bc06b8cb5053612b423d847707b208842788a6b000600045fa883720062ef41f783c10c86192c744860321f6086c6bc88ee97eb470c5dd4a6b853623b40018001181e20dc8ce48ed87de440c755465f8cbe087c10d85fb0bfa3a142f68f7902d5197e0b2816702f206b42f5816a89e311ec23f8003000245ec41b91f907de0f04321864b1d12180c87d8eab043a23b47fd924e895b32d406b822124ea12b401c8940895b49d411080d70bde32d414d847f2042000c000847b09e2023463f88372386320461b80311d5612b453b44f1a4ea0a6c23f9021000600045fa883723862fdc5d980311d5629ac256c5fb0c02197c75090ab08320dcc1c483a109e2157c0ea84aca043308c0468b9e9af3087c7904cb581ae088423b91dc98fb3fec47b4bf3a4ea24524a0cbef011a31e248ac47711bf2fc40468c7a8ac331240468bc289e32fcc0468c7c81af17bc1ec80d709e2237c018802b08ee2af45069153068a0d2423f8cd50ac2250246fc0d723a113c648a80d789e2029c2f783d901ae3fbc322864b0bda180c0c3847f11be0a6c8f8821d043608ec10f8229196a059c0d681ab039605dc23b8d7708d2475490f4cb588ee11a468b91d51a29237e2f184770bd3470c69645e388ee330a0c3c3d91fde192c30186431d0a3bbc74483f1048a0ce40b7816d016a086405b8eb7068a0d240e5806102f2034c10f8225025e0e24011816500e6237a06bc47f01ae11dc0c3418982ca059c0c490828b3309740f08176839b039489b4187a4ea061c8e18d56830f49d467940d788fe17bc1ec822124ea07cc1228477196a0a6c8c4821d0b0217ec30085fd039a07447778e850b523a842d8863d02da42ac9488179083633cc0b2821f0146029406b80d5030e178c2f4869b0b323b3c15e8534996b11dc93a8da08c7b05240a680b08ac306747bd44f1996a17bc1ec847f0ac2029c001800109e211dc23d91531bf60d141a488370c7a241e8018d3c8c7b241c79c8ca489e332d42f783d91fde190c7448e851dde192c1f8847f0ac2000c00083391d6e0d141a4838908ee11ec6fd88370c7a000c0008941033a059424784f108e518f666d863d1fb23e448138a82996b158448ad27524fd158605385ef07b2088423f847708f64a241f88fef0d123adc8a986430c0219dc1d88345068e0d2477790bd0ac235e414d821d0436091410f90ff122a32d26bcc0a7252643fc48a8d788ac309248f88509016e0a4c2bc856100be408409a4915a006245287fc003000220dc87f8d76a5270e2430085df048a05b40b78219016e05e40e58061043e04bc0b2807315014a2623d847708fe029c2f783d924ea000c000928925260a6c8f8929519f2400c6ae5295906e406a949c0a70006000472688371aae400c65e528988f611dc2f783d9044249d40f980030002393441b8e4e996b32d47908924922b3ce448a50ffa3863ce4489501b9ab6470c67b45ef844211dc897847716a2182434486010bde029c23d847708fe) (ReplayFast.packedGroup 6 0x40bc2f3c2ff04fe053c0a484cd0d561ab42b2c0c901c90bfe0a6814f02921f9c266814f029205343f380a108ca0c1418182ff08c6001c40b8edf103a068c40c85b705e608140f781e9102a129c0b485f3062a0b44164882b1036055c0c285e71eee220c34f8667053e1594829882d096e209a2f9c149029a205c050827b203a206c0ab888305322242266c0491e8106ee050814d029206ec24fc1a3103106ee050849f029e05240a687e7040a41ec01e804b0376207a24fc14f029205343f38311059a0b0c16882c9010e205c40e882b1036012c0d1881f103212942db881502c2226a0ddc465060a0c040a681490b6e0bcc0f781e90972205418a84a72122209c40d849f099a055c33785f30375417e03f905e82070bd40818681028541de00e827d2425417e17a8681027d3f7640a889b82ae226a794cfdd0d25397e13d9076916f05cc131481386420ef445b4811818609fc22180e501760f322c1c2c904650d5e3568004819302ec00240a1829e05242c188a706ae220405083d51cbe032405f887b07b2228418b8eff00321aac00240c98b06229c1ab888101420f540a6814b10f60f644508efb1e5203242268811077a10fc4094f29829a052c0a4844d1011397e0a6814b0292035c06280bb114220242268efa81430d5c440814d0296052405080c50176208c2248808814308ec44f8e5f029a052c11d889f1e52087c10c80a110f53ca62c188a7113e054482f88ad1e52485444e4e5f911a397c43d521fa106058a90ac53b1dee228a82fc357110208ec130889f113a417c43d5213859a0c5410491faa0270824809505f9cbe223427885a50b523a14300905e9cbf089472f84f0a41b040476fc2c31dbd028630085a9014147ee105801c86af160c453823b06ae21ea7bec3f307810d5e31e85ad1d86168c31484f107aa0f644508eff068a0d5c88788a290533df47f745f19fde443c7bf88a08b0708ec44f88290be247ec440887b044a22347948165113a05e42c1863ca3f717c444f831d011e21ec1128e9d111947e64548477114117c644f823b0be120a644f823b043e17c643d814d0296397c04e41fb829a0524414881a83ef0f8c8c541b983f617c433481b903aa07da172c2e502693c2e13d8f0aa3d307540b551e787b608a492091b0a3cb0f6c909425b83c6096a8edc26102e946a68d491c9a392107c2108e1aa39338942118e10a35331dc636841d18d53bb67768c2f184e10746124eed9dda108c2108cfca34f3cc41f88cf89aeb469c6ba8c3b084635828d3d1a70842107461c51a7a42a310a8cdc4b920213b5e76b80b69fcf3f9c6a38d4d07b62c927f3d19b1fce2caa8cdc3dd07b235c2351c14300d917de2fb86a2a32f084c043518b89b60f428b9c2190bf63a24326515585e6081c18a514389b60f941e7512388f234b2881c1531a5a054c0a88479194543fe11c82a705de044287ec2bf046543d614e8d32a17b0e0c195501b9b2a07646924e7787ae469a38ec477145519ee23b89328c4311dc46b45e3873e32021cec39d01ae054481f439d8cf611fc1ce8497092a178c23b90f4873b11fc1ce85ef21023ce21cec47f0c420e742f7462188fe17bc58783d921021c743104689804e273233dc67b048a1a242ef86011ced1c762c2871c8aff13848cd44d18afe13427fdc1531dc53f660a988369eb30c6c7ac4f79a33e46a27aac43f1df5196e2bd865a9e7311dc0188a8c9dd7060c0c08eea9e57106408b4f17950e3abe0188cbc8c3f059c30f81629af311dc4884d6388ee2b5a65bc31b23d1305e0e98f1697e7054441b48ed85820a9238eca8123163312345c035005e2a5207ac0f5245514de01b8c1681f711dc72640f581ae21a423b80f501f600d469640f58a6e0c6c23d847f0d1603d438e8d79092e2fcc78440f59ac603d401a8d268d171a2c9408cb71af114de18d847708fe23b492b815123d200d46e384210a6d2fce07480a708da42040a0803517e523b618d847b08fe035c4768e9d82a20012476c035198d03ee1f8824511da03ec07b91729bf300d45594d878636054c24b8f089af303d41f9824921ca00d469940f587e649a43008ff501ea03ec76b471d814e09a438e80351a611c7601a871d006e36ca38ec035048a0c6407480a71af2373c24b8f092102050455881310e3935e601a824521ca00bc1f586831561358e01a8da681eb03d47ec4cb7805e125c01a9081155d32d601a8db48d1700d46e645378a6e0f5414e868a993b0d648ff4c17806a36725f9d1bd03da05446628ca3150204c40ec87148a6f148c26b829d08423d5487186450c96087c2d88603213a08742a5823b21fa14da58ec1310e651a2e26b91e72506087c2a5853984361a2c29c486982a640fa341c39f0685061e64e808d182d035e06b8683030e11dc8ed803923b9035e06b8683030e21a206bccb523862fcc65a8b1d07b21a0c0c3847701ae14ec91640d78002000c06b8497030e1a0c23b8ee323392fce341818717e532d606b84970d06061c001800108fe3c249234b1d8d06061c918468388ee00d43414a6b806e35fa341c6831b05241e23e8d868d0711dc01a922908ee49648e1803524f2035c24b925924760f6400180011dc634b429d8dc48cf711dc924460987de3322302c035197917be23b8cf28bd30c8c7eb44ad87123dc2255c6290c5a)) (q (ReplayFast.packedGroup 6 0x17ec3008e891d4207ea256cea920460f5425645e587ce0cb22dbc3551f0d159623f847918dd156e26d83e51f6913fe6428479184912e623b8d08895f11fc6c8449f99220a6c62e446588fe311a231c34922a5109675f816a86ff419c1bf90f286af013485c4305826e3d2c066830384fe039a180c38922290bfe18b8fd885a3180c89842b389c20f2a12ac3d522a507ee7c08fd683df0d1477f41bb89ba1452008c17f002205b20c5c17f02d5061625c81ea82e3144c0b0c4af091104b60a88ef6820f09842004105a0b20ce2081c19723f64332064c55b088207da050c29f0536307a041c3090465012e15c82b310b50126025904d0292052c024804b0dda1bbc1bf8004809701240a6814b0292202417a804b028e01240a5814d0292202436086c30d01012e0a5814d00921b040a488090d861a040a5814d0092012c405814f0fca05244048065101a0694050404b829605340a780490fca01fc025830f0375012e0a5814d0092052440482f5029e1f94032807f04c622dc0c581c48093012c17a808300960bd402482c904f60c5408180c904160284906816106ad040e0b0804b059205340a780a1241a0bd413d831508ca484c0fd404982c2012402580a1060a0c0c180814d029e001c0f7812d02d2054c7bb810505860b4408381710d4e1fbc3f587f10fd21fd417f8157020606143f985e50a6243120b8c255020a0b0c2124107820a0b0c09681ef02c202840a68171020d095608282c3062207bc0b080a1029a09542db810684ab0584024914e825b012402582f504aa118c24f812d026e098a24fc46302c205340a782c3084a1a9c3528004884b07bc0b0804b084a0282231c1ef02c202840a6810506220b0c8c68106820b012c12a81ef02c2012417a80a1029a118c18a80bb020a0814232c203003909560f781610092012c0508313061e09f48a7825508c70404096425584aa10960328357829a041e05d8105820a041c0024255829a053c3f581a70fe107ee3f687eb03461fc20f7c1610092012c17a82cd242606ee1898e5f03810586826804a8093012c826804b05ea05340a7804900fe1a9c35280050107031407f81428093012c17a8083010a012418a812502890126050804b01060214906804920c60bd40a6827b04fa05840dd80ff017607bc0028f1506321b8c36786cb0dae04140ab81e9112a226412b825507e23cc45d541ef9cfe041a0ddc08505ea02840a6813f018a09548c680bb020a417c083c6cd03461b42082c6cf03461b4a05dc6d90db60012041c04b05ea02840a6814f20ee00743f585b70fda068c90687f08097053405d8149029e1f9c0f7804b103e012440b808500fe020c09286c70d8a02840838105104a20740d181bb103220841b682f3019207a41b0827b203a21fc459881b044a225a0f7c14f0292053405d87e703de205c1668f3c83df05240a680bb0d8e1b1404180a103de041440e8425093d07be0d681630292053405d86c70d8a020c05081ef03f6205c17f835705860b2440e881b034620647ee84258c2618321abc083017605240a686c70d8a04140508083017605240a681ef03f6205c0a787e70d8e1b1440e81a31032032413d827d103620540ab81071e2a045c44c80d7089a179c2248efa83f70b340e041ef829e05240a680bb0fce02841058205102e20640d1881d010605240a680bb0d8e1b1408240c985e6445a05dc1ef002e0d5c224816503f607bc00c80c901063bfc061827f089a110c09480e501760f34212820b038110960a488471082210c424881310890d5e0f78017019209fc16482331e7a058a0fdc1ef002e09fc0d681fb0592058c11941fb83de032413f80a1089a112407280bb03f507be13f808301ca05240a786ad0d56184a083c10700090326041827f029e05240f7808304fe0d5c0648125014205240428f0d062a0bcc212872103461c5a212c149014209fc07280bb0c261a7c0d1871481930524388871301910d5e041827f029e052402481ef8d561ab4064c61301c9020e0a7814903de020c1ab842500fe01b43fb81cb04020b34064442581060d5c13f8149025a0b342b24357810605340a781490fce205c02491b6810707bc0d68083059204b42268f60810707bc0a6814f0292020c03f87e706ae0dfe13f866e86af053c0a4835681071134224808304fe02840a7814901ca02ec0fd83578d560d5a0fdc1ad0292005c00c81610652179c0fd837f06421c9c394800486ff1cb4395800483f71c8c3928004810707bc050814d029e05243f3881b010646bc40e81a310320bcc83d81fb08921134411881f02920534168882b094a3cbc34686950c2e18e41ba8149029a0b44415882108ca118c221836d104a0d84298887f084a0f641bf41fb82920534410844d08860c5440f836d104a1124227828106c213fc0fd88b88bcf21dc0d7889285ff06c40d9887283df0bfc0f785e704fe02840a485f3010a3c3433380e501761a7c0d187110e26001234fc71f0e4200122b2c7110e261592337c0bb01c9199e0f785f305fe021409580c984fe052418a82f301ca1c5c38a80c88be704b4188808683df179c17f827f0142053c0a487f70be6030c096880306120c4416182d10592112422187fd100e1fec4008811100a068c27683bd0a621fe445e88bb0aae07ba2f9c14f029217cc22687fe8be7) (ReplayFast.packedGroup 6 0x126c3ae8213010e1352199c3330b760de41be8d831b8e36b414e842f189d0df61be8dfd1bd60a7c2178c5e86fb0a6c14c8c99085e3992199c42d08620ccc1a786ad053231bc1bc8c84869f375c1bc8dea86670df41bd8d8f1ba60a6463541b58d9e0024032875f0b061bcc15e84a10e9607fc3a9874f08da01542288efb08e21b4c27b828709c606d4295854521361a4c34b86330b8e048409180ed0d86025c388849b0cde1b343ae84d521ae039c0608481096a001c3ab874d0ea20ccc1a741b5857a15f40da849d01d210bc09085c70d2e153c14d8fe8893b08f450a8299139108f614f829b137106d63528a0280cb128436780090b0601540ff84511df6019438687bd0f62011c0da8307085e10b411e867d053e1a92183c151052606c44fa837713f10a4e4e8837713a908f60a8804b136506d62be86c308620b5a032c4a10d9e160c02a81ff1df60544355879f00ca06d42be851d047a0a6c0d78cd4847b054434041b580ca1284355879f0b061c040ff80090da6138c36780550d820aec2bd847109ee00040a8849d0f7206d436d81b703661ae465c8ccb232e0a7460e8523021e04ec2b941b58f3e054433e86af0f3e19f41498701029600040a89103139a27cc0da829d0096048408785c721b60c1c286823d0f29019625086ab0f3e160c38081ff00121b4c27186cf00aa11443608efb0862128c0a882d701da1c9c83e86c30db61ae4032876703461a063408cc28d87283414c89fc8d571b3c004858300aa07fc2288efb094a1b1c21686c30d551b1e36984e3094a087c0ff80090b061b3c02a845108321284360855d1df61b2436386fd008e2834230821a8d8f15f4361842f05ae0a7414f8d828d830aec238846d0a8a1b1c25285530d2e171c36486c10e1e1ecc023857c8d83129415d852f0dfa011c36081208d93147452780470df91b1e0a8879f0f7e14bc28e867d036e06cc665451d82a215f428e8d188d8300d44fe44a1857e00240ff815108e2128436946bb88ee32ea355c1510d55160e238800903fe1b4c27b828702a2160a357c1b10536273a352c9f513e60ddc14e89f9085e26da149c297052627ca33ec15113c206c450140878e9e0544022837d06f61ac4043907f0d8d16ee7168d930536375a2beca4f141a0a6c4fe42d782a2012c61442b1893e31320fcc151193230bc0d88c56817703cc64f8c530536318a004c151046e110422581ff089e0b2c367815109e6155400482328097012c0db81af189d012e4e181b1136d002602a846d06e23bec238800107a20c2c189826d05060a1413d82a7022a00243ac86e50f921edc3838097008e264c4ca83771321002602a815302a23bb46ba80090de61c2c37886c10df61bf42be81f902fe0b5c158867d049e16ea004cefb23520024045800701761a9435787bb0dba012c3cf80f31e651abe023837906fa1b3404b8b6e8d4b1d4c02387b481771b4405d87a301e6196623b89c28177000404b83d9017603cc4e0400982a635d40a88eed003a002435886b90d761a9435782b9008e05fc32c40099df646a40a98d7502a23bb436d86d10d921e8c36f873d01e6002446246c9812e0f64364817f11a91b6e02180450e9d1b464c989970846261a367c1510da61b3c225844f0da11b3e16381ff08e20544250c4f7050e08ca126c151038907fe0a886cf049a00f40e281fe849b128412646d988fe4722250c449088a054425086d18da20712369c151046d06160a98184849b1124222824d0da30544028921100a9093623690f104991b3e0a883e7046d07fe0ff84490de611143a780450d62128421e875900aa00040a986cf06f20d846a48d930ea241ec3a381d31596019c388811101de31ba367c15108da43c422284a103fe1d3c35386cb88fe384a250c1ff088e11143a784a10ebd1b1e23c8ce083ff05440ff82368d8b11dc4e846c382a21a9c0d786ad9b5a0de46c946a799ca0de467f468188fe364a126ca35007227f2121c47d149507fe2368447088a112402a843d21e20f5410f800109c613d40ff83e30d4e090c15682bf1d2a045412686810f7a1f743d8804701e6270a340c1510aa61a5c2e38639008e1edc3cf8eed0a6214760d78dc6849b000408a81510e0e3bb423f91a884871a9c27a84e3088e11240a98151046609b4141828504f61a04386870b0de21b0437d857b0576154c0fc814d0d261a6430c85870a3a09341218d3c8d031a9c1f184f503fe138c2368447088a112402a843d21e20f5410f82b90d5a154c34b85c70c72011c3db86810f751ab60a887bd008e1aae50e847f13b11a9e27a81ff09c6111c222844900aa054433382b90d4e1ef43f080470d560afc119830b04da0a1415286e901d2105c0908ebd0a411aae21e84470fba11143de83e3089211b487880011d2a04543d891a901e60ddc4df46a7888a111c224866705720f8c27a84e308da015421e90f10002054425287b70f761a0415f8e95022a1e7c776853101e606dc4e4468182a208cc185826d050a1b7420b8f6b0a5614c4153879e8cdf054428f46678e1a12943804639946a28fc50689fd21f204820ffc47107ce3bec22584f680fb07fc03e461786220c4c11a4303819a0c0c068460d826e03322f9c11105860a9a2f3c16f1d8a02da0ddc343068205dc0ba8487037646cc28b40998bf6190c04c41fb87de)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc25a87470ea2074c0e88455075e0d8430c863f0735085e25382b7076e132c764866503a21a3c3a38553097a089c3a883611bd5084e0a984d503d61d743a383b703aa3c6a0ffc15105820934028811d8416070a076c47108da1d1437882b701da04740c282c1038214ac2a1855105e21a5c15285c701d204820e0c00121fd061602a8a0c823b00f40d7824d0e6d02ee0a2843d00ca0024238800108da151c08a80bb0e721d14378873b0e8203cc2988c6701db089411380ec8177000421e811508da11c42a38445001205ec0be80bb00aa04740ab875f0de61d2c3ac81c101e614c41128c66823b1ddc3a481af0af902ee0be817b087a002405d81590f1e1be43bb82bd030a0a4408e41c1800210f408a846d08e2151c157811d05320a6c585411d8002045423684710a8e07e408e857b030a1c1c2988551116a3ff20c2c57b029618443478ecb0ca20a7c08f411d8e1a1f740a580f31e6a221c2c540bb887a05ec0be811d0002045423684710a8e43c400481850f1e1c343d887dd044a08ac0798c5b18ce02ec20e83e318b906160be817b000210f408a8445001215ec0da814b057a06143bb878701e614c43288c670d320a4430c41858af605f40bd8153044a08ac2a9868d0d2a1a6431d86690c3207440fc87ab0f3e1d940e086070402129c02b84cb0f5e06143d08455075e0d841cd41f9852a0a5c63341b5800210f408a846d21e2002437c86fd0e0e089411585311be6319c700841f07c637da08ec46d08e2151c00482d5049a00f408e81b50af607e437c86fd0e0e0adc112822b0a6222d47fe855283f315ec004814b057a18443478ecb0aa61944090822b053e1dda0dac001022a00243c7870d0f621f7415a8225029603cc443858b02410476000811508da11c42a38009036a1e3c38687b10fba0ad4079811d11160a6c44341b580020454004857b076a1be437e8707056e14c42a886990c3222d414c8888828b11f40328009028a06d439c86f101361cf20dac00902f605f40da81f90f1e026c3e741f9829600242bd82bd0aa61a6430c81d103f208941208291042d07e623884fd1bf507060a9820103d506d6004847109fa1be41128dfa828b002423884fd1701046e1ac90e881db05443a286f101da196c0748299007a06bc39d873705820a9418681c081e30b0408a406588fa0192041c0090ef61e3c15e852b209e19443a48697049a171c01e812080cb01940a9808301e2046c1128d3f07ce04ce23f8d34823700243c786f9057a154c34b85c7024200f40d7824d0e9103c6004847102a604ca041c065001211c40a980e90106089414c86f90eee046c078813389fa35da078c23908e2054c2368445087a150c17882a5058201544f6408382a634f2032c47d001211c40a98b3109fa0f9c23f8b24801311c4236815103fe002436984f7050e0194109808281db1d1432a86f0815f1aec66140879f0632ba041c065087e160c057808301e203b42988707010e0a7414f811b1669021e032843f0b0602bc00081b5022a021c025c03d02a2012a076c0f10b06019421f8087036a02bc041813301da00f4000811508e241140a886fd00861adc0a2804b85ae012c0d98c1c828b1eac000846d0846108408d80ef0d3e41f4033837316d903b600081150e1e1f7c3d980f30a6203b2099c0830b06019421f81b501e214bc29687aa81e3021c05780010b06019421f81b5022a054407680f10dfa046c5a381b3035e3462078c03d02a203c466581b70a3903c60a881af05323372076c15101d9020e05780010b06019421f81b5022a021c00481510e1a1ec43ee80f301061f8c29980ed98ae06bc6174083801207fc3e78065087e1f740008583036a045423890450f621c3407982b1077a1f5c36984f7050e054428580830ae502be000858300ca10fc0da8115010e11c4822800903fe1b4c27b80af0e1a1f3c3d887dd057203cc09082b101da170420d83bd0a6617243eb87e30a1610142b990db014e0b540998734815f160c032843f036a07fc07880af0f461f24079853101d903c6000858300ca10fc0da8115010e11c482281510dfa1c1c29880ed06660e1477680f124ee36fa078c299036237f2076c0010b06019421f81b5022a07e404340af810e0aec032843f08e200240ff86d309ee0a1c0a880f1028a08cc18483f70a6214bc39887df05b603b42b981210a1614342e087d30f36172422d80af02650fde0a88471001207fc36984f7050e03c40a282330612021c15d858300ca10fc0da87ab0e3e14b422c80ef0f6604842b985c10a02142c286864f0f4e1e4c1de80af08160fda0a2c0f100ca10fc00481ff0da6126c298852f028a1f7a24dc58300ca10fc0da800903fe1b4c3d5852d0f66051694190da824708f477440f1810e0aec000858300ca10fc0da811508e200240ff86d309ee0a1c27186cf02a2426c34b85c70242048c04b8233061203c43d586e501da039c3988145226a0cce24e8a02810f019421f85830da6138c00486cf0ebe1bcc3ac82bd0666021c0da874b01e614c41bec121107a426a0dac00103690cce004806508e207fc36984f7050e11b40a88213a1fa4302043c001010e1d2c0dac2bf21fd021e3ac86f300020a3c0798531022a00ac62b40658b06002436781ff1df6114402a84a100ca1d3c3af86f30e9606d402286b10666) (ReplayFast.packedGroup 6 0x3ce022800908e20004236815108961104223844f1df60dc43c383d10efe08242aa85591dda070408a4019808a0024238800102a2061427e877f003211342218efb07a20822025d1091dd9006600481850efe11c427e804502a203cc10b8019065e10a41044019830a03cc10b852b0012000437c877f08e213f43c7804502a21e1c1e8845104120e1c77f81c50e92010c04b86d50032044438c80ef009626ca00cc0450012054c0a8904d00321dd4136828d0f1a1394208865d1966091c66c4043963206cc4c44019808a00240a880e501ce030400c87830d6a0ef402189d6842f0024000877f08e213f43c7804502a208e410b83d1038208241878241163e34841ed8d108483002437c877f008a054412086d5012e2c6c2a68b1884833f140734217808a0544197842b041103ce00481850efe11c427e804502a21ddc079832f041210a42158213814207e2104d0bf19c634341ee8b1683f3054466e91b9185d03ce00487770df21e3c0228471000211b40a88787022a151c0798531185d0616022800908e200042368151087a11240e88777030a04542a38299053630ba0e8c0090f1e002422486f9088a1dec022815103fe1d2402a84a5008e27620dcc471000211b40a881150a8e3bb20c2c7770df21e3c238800108da1e1c08a854701e614c4633417b884605ea08ec151089e015402882cf023905f63a9809b0de505ee14f87aa828b10b41b8404588f20112064c47f1af501160228083227e360a041c00901061dfc2388001028a370c27e85550896156459f80c91df636dc1ec8d92828b0024041877f08e200040a283d11f6a10a421582390eee05ec1ee8afd168e0a7459a417b9af6366c14e8c46828b0024041877f1b6e0f6c59f40ed9cee36441ed8b36810700242228447089210f43bd86f90176020c3a48055008e27f205dc7870df21e3c238800108da1ddc2a3811501e614c462b4065a292365a022c04508e21124004844f09fa05f4022844d088611c4224800107a23bec004844f09fa1dfc0328213229a447a032ce1d1c520f6c5ad40458012054402280bb00ca03b40bd877f037208240e281c31e760c3c1608efd028a10fc3bd8051030a006c36a8779012e0c845ad41b9801203b40bd877f000211c405d806509fa1e3c0228749035e06e482281d11cde292c5c083d91e7638a20e8c77f09ca1e342438eff04260f741ed8e1c83733bec02a8a1d14960f744ca417b8176019400480ed0f1e111421e814501061d2402a81af048611b487883d5057a138c1f185530d2e171c31c41458f0e1e3c238800108da1ddc2a3811501e614c464c408388e211b416081c10a860bc404140ed8002002405d8065008a11c4236815102f605f48788445087a13e41f3828b01da0154028820903863bf4160807f1d2a04540a28225036b00c455e40ed81da08945ad8b6f132a06bc1bc90b0830b0a2402a80510412005c77e40ed941a06bc1a790b08177011400486f901da02ec3868483090a1c2c37f841504ee167c2738f2881db002437c80bb0e1a0adc384804508da05ec8788445087a1c040768707076e0c24188830f1dfa3c740da86650d1e15442a98531044e1bf41a782c1030906d60a984c90c36129c0f586f482f711c427e817c81db1c2438083b700121be405d870d056e0114238815308da05f427184fd09f2154c21e828b0d2a03b42a3854305e2418418a80550de6080c0d786f5037227b2076c43d08da43c400081c1022a06d40a240bb80121be4238800108da1104223844b07a20dc438387031df607440be8559038204548d48145044a0f646fa4045801200040a880450882019437c86f103a2055c13986f3059e070408a86fd055e02ec076870909a2047435440ed859e054410681c281770a440fc4065888e112c77d8009000211c422083d102f61dfc3c38065061a0c4418980ed0aaa02ec152854102221e4410980970daa039482680c10eea1e0c28c8503077a39c2109cb5b229a2dda05dc44100121e1c223877f08963bec00081150eee03cc05d40ed888200243c384470efe112c77d800108da0dc423883d1038204543bb91a901e603b20bdc44103a205ec16281c082f700040e88441022a05ea0e8c55502fb05f4112915682fb2d441138b8082f7111c225846d08820dc40a28225013637f462f829f0f4505165828b6f1706108c15487aa80cb111c2258efb00120004236844106e211c41e8877f0f0e019408a877701e602ec8d480ed893e0f6458240bb8aaa325463783dd1609019600484470efe0004238844107a2112c0a882c5038215540e180550e9206bc4ca8a4b07b628fa022c009000211b4032814521e2111421e80bb008a1e3c37c87390ef61e1c15e814b02f605f40bf80ed03a208e40e080e902220b0402a8749035e28d409083610b8a00c43be858900ee25f403386b483a300243c7857b08e2054c236852b0a86154417886950d3219a430c81d10ec607ac25384b709961e2a076c0090df20c3418881c101070a940748082808b02ec0a2843d088a11b4878806501da05ec0be815703fe1d7c379874f0eb215ec15b814b042e0bc4109831103820a9429580e90aa21a5c34c85c70c3204840e880450e8e081435842178eb21d7c238846d0ec2150c29682391bfa03a411282270ca9084e15b857b05e2084c25382170eba)) (q (ReplayFast.packedGroup 6 0x36ea1b0cae108ee2b321a7d00f087601ac1b74333826e0234199831505423e92199c1df010201b2190c2bf1e15047e04a82b5081a170c08f431189aa122a183cfc5088a215a16bc35507f20d02166c52309ae461c19e91fe85770aec6e1830705ae36dc06b8d93059a0c441f583f11f163682188c2cd062209146c1431185ae36dc1ea83c10c863bbc16680b501a6190c74282d71b6e035c6c982cd02da05e459f80d512660d6c01142d78576370c16683d505ae0c1e69691c308fa330a16bc47b1b262cfc6c182290776458c12291b1248617ec4998eef1d0a00a40b689fd02f20d6c1dd9163014e434c0118aad01a642ca15dc2bb07c636da15dc2cd07aa2cfc6c182d71b423fbc321864b1d0a180c18382bb1a590c1e12292070432089466142bb81ae364c16682bb12660d6c1bf42d781ae17946c942cda3ba467c5e4808f1b6e360c59f91dd059a370c8f28dc7092e43c2166c003059a0b5626c84971f610b365e4808f1b6e035c6c98d83167e47741ea8dc721c6087c1128cc3005205944fe8447070642f483c8469090e13e215dc0a70776024c07482bb044a0b5215dc2cd02f20aec8df8cc2859b2cfc8b191dd059a46942d285a30b2219040098fef07820d147e48da0859b458c06b8d9323ba2cfc1ea83db1b863bfc1a280130b1e188c16642d5a386330a166d16301ae364c8ee910f0bca368215cc219248617ec1ea859105710aee59f8d83044a458c06b8d9323ba03540bc81750476479c10c8dc30bf617947778da107e202d215cd1e11dfd0ade8a891a485630c5c1ad837f20750aa6184831103d10a5e0b38163043e05e48d28f7f00250a567a88f571fe90a4e22681108523039401141478222051c08a42878712320213bc623067109ce7a883f50c52194c870426d85fa050a126c569092613020a2c4970289090e2bc82af0a663bc20edcecf0bee076a120c35507ce0e04194423d936e08f44e4422387c23bea10bcc23042711e463d420988f232120ffc479138507e60bf82470089074674f90a7051614a203ec4cf0b4201f204bc095012e1e020e0c2770a4106e6707829b1b19051e177814683673d84166805080fb0ee403e4185836606146d081b713ed06ce67989d3036632f20c2c1b1035e28aa0bec2bf05da0c520bdcea9087a42ba091c4952185047612783f5016903ce7968ff4817704dc065408384920914492404b97662ef41f78bb6808f00645d54045844a3a3a00cc47f17d500262368151008a00242228447089243c4025808300aa006405d87bd0ebe011c4ec80f3052500662368009088e11140258083089201548788019008a054438086f30cce33544ec86a707ce34541148b18817700640228151024602ec2758cc68177048c08e8019008a054405d84eb1a2902ee025808308da00248788445003201140a881b30e9e0dec05d4123801205441f38045015e00ac08ec009088a012c041844900aa01140a889d90d8a03ce00484450892012c0418055008a05441f381d080970024223843d008a11c423681510a8e012c08e812301e605ec2118cb923721eaa079c001001210f40fb846d21e203ca091c001001210f402581f708e211b42238547003201140a88cdd163e08a4690411d8002002421e804b03ee112408a8019008a054460f8c2b04522be2041c009089211140ff404b88da00248788449088e10f402284710002054408a854703721eac10981f919720a7460e4009808a11c400081510012112c2208efb07a2012c10480830ea604740e240838012112c0a880451df60004227847108820f4402582090f6a1c0c0d6804700aa0742025c4710002002422083d108da112c1b88efb089e01140a885550ab204740e081c5022a3bb438387b70eb21eac023830705ae048c364400980320114004847102a213f402581851636085c111817d0106082479d81c4810700640a880090002012c23884fd008a061458d82170136020c1e8842b085208e410986fc84470614004847109fa01140a88d15003205440048001009611c427e8045030a2c6c10b809b010606cc33389dd208a3cec1044217803201140a88471001213f40c28cd90002012c58d822301061f3c38182171a2a06cc25289dd0f6a10fc82283850f923434681841d083e0df210bc151001211c427e8045030a34543a98151001211c427e8045030a071479d847719d1061600c8151008a0904004847109fa061479d8209042d09060418019008a11c400083d1085610a411c82130f6213b43d1421382a2084a0c2c083009600640c2821789d61f3a0c2c019008a0544276870d01360714021875e809711c400484fd003201140a8844d1df6012c6668ce904522c42025c4710002110c1e8844d1df6002427e804502a2061410487b50f920de402581d183a22772025c46d088611341b8804508e2054409581270095074600c804502a2262411489ce830b11b4221844d06e211c400484fd01e7006402281510177334468182291629020e238800909fa006402281511972331c1148b0e80330114004846d02a203cc00c80830176113422184490ef63bec1b88cbb06ee32fa05dc0f30032020c004878f008a11c40a880bb09fa1dfc6638b0f0a9a0f6c0c28ccb19823edc65d40bb81e60064004843d03a202ea0c2c0f300320114004847102a20f541ee84fd198d) (ReplayFast.packedGroup 6 0x35432085a31dfe0f5404f91a5056a0482115c6431d120ce41a281cf1dfe091412583d5166a19042d186431dde035404f91a501660ad42de403b80760e241f886410b46190c7778e8903820ce41a2834b1dfe0f540e7824b04a208ac06a809f0166117c075903884a33a14777805f00c202cc005816a8457190c1f88e890672073c1228345000e16b20e7ce851dde02d4005816c83830e241f881c116522cbc24a9023131600ac59041c18c863bbc2c880d5016a02cc22f805f03820e6c1a583b3001d070617086410b46190c744863f0b1a04d4075809f07aa09aa01dc3890c863a241f886410b4619c477780071d060e641cb838d221e0d141a68eff07aa0ebc01d81cf01aa027c8d280b5016609bc112822b05c203ac69c81350b9a161c30581c104a214146a08479190230f20e7cb290b56296201dc6431d0a05fc8f4816b0396073c0398a5b0c82168c3218eef0b22035404f80b3001a03ac01f807b007616721d7c6431d12443c1a28eff07aa0fc474186410b463bbc2ca83af0b4e035404f91a5016a02cc15a824b01d616f609a85cb1d9604822d3c5a7162a42f44c445a7800e169c2d645bba17a26322d6ca5d169a16ae039806f217a40221d7c6431d12443c1a28eff07aa0d341f8802b00520ebc5878b350b4f192c30186431d0a481a1d7c02b0c8619042d18eef0b22035404f91a5016a02cc01f821f0496003409a81790b1a05941d745959dfe0f5432085a30c8616442d38a590b2a29fc06a809f234a00fc7f0800c8b4f0cac32085a30c861644003807300de08141ab808b217a2ca414b8caa8b4b160c2ca807300de077404590bd251d16866a291c319c1167e23a8d028b2b164c85e896f238625b22c9ca8923862a6a2c5ca5f217a259a2c1d1c3162115f606b8b5c8af708cc27d457988f22ab22b3c479153d15660ea8ae08aa725b411289728a9f153c566455183aa2cda2a7c1d5154d13b62768de51696333a2a3ccdb08fe37722a2c3a1190114f61ec84628a6700e46824531919614be01c88d284f33e5c68940d984f20362021c043035e06c44ca452d82fe235a290c0391c75147e678847f1c0914760bc80448a1b1394687404b809614346ae83f11ae514361f983f51aa9142e5c38247172913c623c8bb889db13b4112822716d513b68da8b1289d732e4274c4791b05139e5e9847f1735139623f8e2289c70bec176854484430924110417d80e601bc102817c89a311fc5ef43df974611fc5f140d987be105c2de80d884bb097412b831488c311847fa44cf8a7e14f2265d21b1762132678e835b219a3c840ce804d096b3f9401244a5862e128e90d8bb0894348645d8449b80fe1a8a0a9c1530632038c00244718512038222dc43510a211a41e88449028d10b6123816c882b0fd4127866088274a0c2258efa87bb11dc506407180de444403843d787ae2bd45f483d9180d0f5e1eb8aef07ba2f8a205cba9173608a457443d787b60f5c57642e981f20b7417482e710990fde18c831b00ce0e9a076c2eb1065019607680651b750f3e58b8b7b044e2d3a1e6c44b25050ef633d892a84230f9c75441a18a46432c247821103410ee61f2918a84ef144c0f7c2f10ae9054623a8936829f147c190414d88f224ca0a5c46909f5037620980dc82930f9c77f4049880a0d02008d1f900923f140088149114d01264378011114e01240a4c3e50771012600888a700922204047814907d6450c1dc414983de05340a78276809305340a48eff068a012443a8ea9114a052c08280b28297004445383eb07ea22b426f83cf012200dc44240498022229c0a6814f0292003c2ca8ec3016600a401683eb110a22940488435079900460a68049110200440a4849b114602cc77786431d8618a420585f081fb443c04ec34510510126008849b1146102c450889f00920544446887b029a052c1128415013a0f542d28fdb1dfd012624d88a30022102c450845b011a3dd44428037114a0e0c0148874802b125481140118936228c1f583f107de2204456801104c20054446847d085900568e180118022102c7c388a0802322741a2801504760124008886e802b102c450835b10de0d1444e814d029e004400a8593001d00460a78011111a0ef40bc80fc877b05340a7847102d900562df8345113a0054437817902fe223407ec165043e21ec0a6814f22da003c2c885a4802b0d140a6886f029e005424d88a307de22b41fb83eb0936228c1f8888107de22b444f85950b4e05340a581490a2a21ec825809f22da033c1de8215011a03f4442449b881616dc45044718bae0052236c31708cf0024002445b88163da4450445182fe011220ac14d029616ac04f4411873e3e4a205c14d029e1054437887b07b210442d285a30b221904228840b11451146437814d029e003c1a28fcd068109de007858f04ed105643d83d90822168c3208fcd082a228c43d83d90822168c320841b115a012423d842d9156107e26b856688370fbc1e0441590f610442d1864110f60f641e083eb21d910461ec84f0881b163c2d6440b8692003a1fbc4d7077322ac23a88a8876f0fbc33a833b1ee213a480243b589264294263820723190ebe447888d08cd0dfe23b847b12c10df6488847512250dee17582f5021d0de6123866086ef138418e8ff886e711ec73a437180722b1a1b7cdb708ea))) (q (q (ReplayFast.packedGroup 6 0x1a5e23f8dd287a3137c87883d0853f0a7c34a923f189d1a5614d829919310a7e6c18dfd053e317a211c22708451a4e7a28f951ec915de17b85770ae90c0621a885106da3a1c180437780120dda159c4290565185e30b82c7858e071a347c3e509b60f2a346c245248515de65b857685a708dc16946818d020e0419e83e106511a061c0842706d901c6213836d070a4114048807086030e7c1804147889a051a33ec29b01e519d61f08f3a881b46ac20680128cdf19dc335c5b3235519a61aa838a8a130d547d9408b83aa1422038c071011640241868ff08ccf002478446659bbe157c6ec4639853e18e2330d0d90029197623b8c288cb711e4627465587863a9c192465188ee2f22327cbe508f22e7231fc3c51d5a46aa31dcc7308ea31ba31cc4211e9918ce3058c588c3711dc73d45d782c641cc2eb461988ee2e3a308c4771ad9183e23b8c0281df215441d80ef10d5183689e860d053e0a6c62c460d9dce311a305c29b182d14261278f911fbe1422303c47708ea11e467445f79b2217c623b8db68bcb00c401a8a6e8baf3c1c0e3820d0985173e11883148b9b0d540e041b380fe06ca2e5d07f087e42a22e3c3ef0cd51716017896e8b8702fc03645c1812243ba2dfc3ef226116f60bf91e88b770fc405b45ad801243720a1c439022d030606081428b570c6478745a7802e032a026c04d1e811696556829b157901862348fa70a4a017e201851480bb01742f3806120b5017602e862d00be0cea02ec58500ba05ba2cec10f0886045a0bdc3831d5205ec1b68857073e47da0bdd0c306d605ea2cac3ef1ee5164e01480351399164601489d68b1b035c25c458b88ee2e9214ac28f052914e604885391841162625c8ce28b0f497c675458380622a122a9d0e10cee19c42a7c5b30a9b026405a4539806a32ea16ac00305a9149e24b8f5c8a1700c465d4423853a153421185388a0b307401c8c24893b00d401589bc89170e0c83f448994e200dc54d445f8512424a22dcb93011a024460343bf8582044a1d7c23b24850e8e637808d17c90e6e5f5808d18e90e5e1c4800e81670914059438f87b6490a1c6c0d722b10e2e8fe848883af075c2a78a9683af406c0e981d71a950d36269848a867f0bd480a423d893a08f44f9829d14050816100820522190c1605a8ec502dd0b9e13080d084e3148c1ae848e83b70b9c0ed40db84e2036a128c2510a150c06048845a85c3023418242b5814e469a128c0a72375092e18d83be847f135c8ef41e3811a18320e7c0031f6107061d1833e80230044451418982fe3baa09ac4d9239d048629184d709ee0b2c8f540898322149c245401b80360222075cd4908f2329a059c2491a9d027e74481cf067101d601a80391871005620185188003190c1f88eef000204bc05b80b301aa078c00a8075013e00ac090409f931609144c7407583c600543218eef07e2000409780b301aa3a2406b910f068a470c03a898908f2265203ac02b166e2c3c77f805988f20aea01dc47916dd005606b864307e23bbc000812f016e02cc01d807501aa027c02c801507e2190c7778001025e02dc05980d5026a3a240759114826b00e4090cb21048a2cd2075c0d70c860fc47778001025e02dc059807501aa07041228b4c813f03541f88e851d123a0c8878345001642f459491e9167501d606a8121164900ee3218eef07e2000409780b301aa035c09a86431dde0fc4000812f0166035405b823b1d1200ec19c405985c2444c08590ae8077190c7448345217a00ec1708e8316de470c23c8b14807741d402c400187e2190c7448f5b047e00040f1803b00ea016411f90bd007a00040f1803b02d2190c74483f1000e035c02b800f05c23a0c5b784790b4901d6003900b00b30ad4128403b8c860fc432085a31dde164406a80b5016608ec78183451dfe00ec1ea809f234a05d40bc800d00ea016401f806f2386154a01dc03d0c863bbc1f880d5016a08ec05986410b46164477f90bd07aa469410f803b001e05d40bb8179001a01640c4822508f22ae401c8aac8077035432085a3013e46943218eef07e202d405980eb04763a24125833b00be0e5c01d424b8b22092c03a805900de470c55f8225151d078e3218e89060106260b4907503c6164c0c4834b80722a02170cb4100722dc215ac031007200ac2c5425194b600cc01385bb167508fe3218e89060200043218e8907e23bbc2c8823f01aa02d40598251056a017c88a42b581ae470c54282ad88f22b2a128c23b00de01d4125d095001908fe06b81358b0611e45ad400f83ca01ca000c3f10c863a247ad800f0c863a241f880a71d0a3bbc00380d70776000419c81cf048a08fc127824b067609441c480931692238c4588ddd115e03a406a807300de02cc0e5820508be05ac09a817903021724247848d0c1e14941568fed202109be01a8d8e8003190c1f886410b463bbc06b8b2501aa02d41158d45000234d2135c07b1869000606b83bb000600041248d4f04d6432c29183bf23f909ae5928fe722423532115c0d703fb00e46924121848a2d2203dc0351a49003e3218e89001e445201dc6410b46190c77780d5013e469405a80b3056a0b842de400f87e2190c7778591007600b401c803700660e2c1c7822b1642035405a80b305c204d42e585cf1d96162409083450026003c0fe807a8243) (ReplayFast.packedGroup 6 0x1e6a3ddc47f092e430c636474585261eec63e878d0e8a0a4c3dd80310fbd1dfe3f0877e8fbf31f43c6877c8f771e1c3ef87bb00621f7e3c38a730f0e009c4db478d812242b2149d18f05251cf623f87628b2711fc6c6454587b22be221ccc69237a31c2168cc49237a3142149c31b05261cf416884390b2632042a2861307121e7c01589db0fce266a2c9c593052610e43bbc02b136510e63bb8c7d07020a4c1688777197231f421c8cbb01ae0e743f28b9883c70fac0f147778526164c60e42d185260b443c6829300560b4239ec2930e7a1ddc91287dd8056274a3bbc73d05261ddc3c6c03112d91dde015873d85261cf43bb8c81073e32f23bbc59305261cf424b908118451cf614982d18d122a02149c7dd05260b4464085450e7a1e341c4849700561ebc3bb8479149a29240ea90c68f1b1cf414984970f5e11e46c18dc50f1a2cfa39ec7dd244a1cf4015874e8e7b1f74912846588f23682168c5930fbe07fe01581fe85271f74232873d19020e2421c854518fa125c23f82d1052602340158a1f140a268c3f3c1d50fc50a4e1c48293025e04dc0158a050fce268a168cb371af608943f48293011a2f0412283f105a208623f4c12f026e2f043f3c24507e2416a39ec4650fba32041cf873d0fba1194640839f08fe00ac6c647e5826e0a4a3f0c4970636199a232c5930fc200ac2c984648fc709141f88f428fc311fc4dd47df8b26196a3eec7dd0f0600c43ae47dd8056009c2bc47cf8f9e00c401589748faf00c462347d380622b123e7caa7004e27d23e4c03115691efe0158a048f7700ac4b545938f76164c3dec49721851eee01a8787015d1ee62f78cde8f6f2a4454647b5892e1c023d9ca87237a2a3a3d8ccbd237a33123d7c4dd0e011eae750862b07de40f22c9c7870b251e9e01489cc8f4700bc01a8a808f4332e43cfc02b139d1e6e23f879588f238723c9c47f08f22f923c8c47f0f1f11e46eb478d844a48242df47878f0e125c861847f006a1d8a3c5c47f08f238aa3c3c03500521e0e23c89fc8eff11f4710477d88f236da377c6ef08351dee23c8abc8ef311e4526477788f228323bac70b14451d9e23e8dba8ecb11e46e2476388f2364a3b0c47916ed1d7e0db898c8ebb11e44be475987aa3f123abc031156d1d4e23e84791c991d46014874f88f228aa3a6c47f0e8d1d2e23c8de28e9311e456b474788f2381a3a2c47915bd1d065fa8d8c8e7b11fc50b473b888a101c159473988fe38321b3c4791be90cae1a2836706ea0caa39bc08f08d91cd60ec8f468e6300b401c89b68e5b135c2918b328e570fcc836472988ee31ea393c3d5024107760ee8f9c8e4b11dc53d448d832641941ac81c923361232262c1c1098a121478c47239d124492390c4db0ba51c7e1fc92548e330c5c37d453f862e135c2398ef50a7e0f9c27b471786b63e1a38ac30706aa0682389c4dd0a460f94090928323d608cc267827b0a251c4629184d70e22135c2e9904907fe12ec11f471187fe461a2bbc2250431002600485768e1f00247af45278012149a267c009099d1c360048fa084970024125470b80123b8a384c0091eb11c1e0048cb68e07002486a470180123b4a37fc00920a11bf60048f148cff002433f46fb801220da309c0090c251be60048ef68dbb08ec07246db872207c2282c475185113fe28284ff000919be23c8c8a89ff11e48cc448f8ce2123a045c55f0115123e80380e484bb1974610400589fe470c002418f87e608320bbc6410b4646920b9c52309ae05cc155818f02ee0f9c090420d8cde433a0b9cf9302e6466c853417784ba0c54880817684130fbc87d40058412001427f819d04190016642848f0df230e400286db0dba13fc26b852323aa0524788835518b631e430f823b0a2a0fac1f383cd1ee9123e64286f9041b1b6c36e84ff02ca087c839816309ae3f3c864852318b608342478315068a0d547f1856f18f208fc28983eb0476401419c46f988ea321a37ac3f1048a1782379c3f1048a3c9a0d0c009062e135c29188370342123c185827d0506144c0b8909d099e15d236dc005191230e436e84ff18b61bc436d8c788de312ac29d86ef9efe3f5a376c3f3049e46ac76291c4884b0e640ec84248dd308941ec8f268ba700242e946d38a461b4c11f40058dba320c00286d5041111ce00484728dcb0fd4326905923551b56347843f1f590ff61249172800b13fc8e1800487c7048411991ea800b30e40028209990e11d464240e59d123a1419c90a102d90016641800519120394635810387ca104a072cc8307c600146448209184a1b6c1f58c8318b60ff45c682450daa06748668c79024247ac11780e500ba29e400e810300fe071a36ac31f18f223f4138834902f21782002c0091906136c36d8c79063a1b5463583e51f8a3d540028b0311fa3efc0478629171a3b0c36fc0d502391b7636a8c6a8db71b542db8c6a8dab11dc64246d38a2a0bdc7e882628da30fac92a46cf84c2419a366c42903ed1b26004903e8d8f05b42ef85970b66004c7e591aa8d8b0a6c2ec46c388f23702360c13b00e51aee01c8b148d73418c35bd0d90a211ad601c8d688d63340401c8cc48be717cc08b46af861a0a9a356c02b11ad1aae23b829e8d533afc0b646a7806e36d2352c47f0c191a7e14c91c6835f06c40d78a0c8d330bf483e83a10ae9)) (q (ReplayFast.packedGroup 6 0x410a4dcc47f110526de23f8e1a932f00d465c47b180621ec24c5c0351841261e1298ccc92e300d4638450b8a1610ac23f82ad0a1725c428586f908ee0eec017915e92e311fc37c809112d700c40178c4692cf0894594495992222a22270c49709c2405a492c7ef124a244a49bd24d19c12496018870292272b1c23b8ada922300c465f48fd88ea3522471c2291965089e5868227166122f66ee8c591bb234d41278e969177074c32f484b816604c4425415182a224ca45ccb1b08ea2c6245bc2470c3d22d645a8acb08ea2b3a45ac477245d22ce23b897c8fdf00cc41585090fdd20ae019882a8fdf00e43f78aac916325f423a8980915f2f2423a8bcc914b49c445248ad96b611d45af48ab9c6a11d471548a99c5e11d4713437388ee0dca453c1652026059a452cddb08ea375a1a5c0330695161e3c585869143228401880ae9147497458848a188fe11e40188d92913f3664420c4771b891f7e24c84728e6311dc73c43e1812221ca16bc2d70c0d095e12b8f8a865b0f8419646078c0e1cc43ef8ce48e6311ec23f8d148e2b00b4019803912e11a060198039154d04b61af812c891311f4607412d8066122205ec0bd02590ed601c8b98874700bc27f42dd8ad20ed2121c2dd0485095e340884080c3095c030417188d205c20b9c1730e290e361c683a28e1f00dc39842238702088a22bc31d0e1d052e0aa814a8487115c121489da4ce329a0e8c1d10cd21354189852891374a146a64891a4963492099c1331949220e23c8e2c8fd700cc3f5487f9b2e11d46c9487788ee2a7a43ac47f10b711e46a44849a4b633b2215cf8d151905d62948fc3032205d20fbc091085607da420c3a91f250ca6048835507c20ca421581468fef11e469e47e99d4203f22a6c6291d123b0c2a6476387aa44b23acca3508ee2862006c0d500191c4e09d81168d5311e45e4414d96ce038c5ac414b8eb2052c44887e90526220c0a6803709fe02440468039006e480c5e38245008a05e40bf893106b63dec01689fa829b220c38987590296224401c8763048a0fc4324817f02b21aa40a64763806e11e48ee47138e2616dc0a5803908c91c4e448829310ee13fc048875902961c4c01c87628fcb0f947e247639b3e038c6c84759829600e427447139122035c3b147038eb2363a0a5c14b11220a4c40b870309fe023438b87e48e0700d43fb46ed806a13fa2e8cdeb099f11dc6e9414b829622441498849099e3d9c04884ff0e260c9a267c14b0dda22441498247099e21d427f916b012201140bf8952899f1bb442484cf0296224400187e905263f141ad85d107ca13fc6d58703005601fc51945d190b6023c01a824716762f14112804507fa05e40148840899f0a4c43f8848864f00d46d9414b85262244376889b000613640b486cb113a227c2e886fb0a4606841a2853f07d63dd419c83270c52052c94185ff043e133c81482188ba30a4c6d9895902fe00d42e88479048a01145b7489f85261bb444d86cb103a089401d489d8526210c365489b8d9621fe2db886e8ddb224414986ed10fd226606a830490ff468c8c046ed9122000c37f829302d2226c44c889d10fe03a48c28b4d1bda24fc6bf83f102fe47a437685df1be218ac7ad81a0913b1c5c44c489b852622642db8de091330a4c44880d71ba5225e0b58ec102b9202623c847f16b5201e7f190c88fcb1f9444b880902fe01141228806912f11f45b9489580721b2a449c0391bd122462368882911f00e459b4889807224aa3b1c7631111223601c8d7a91171bfc6ec488985261eea443c15902d922161c881d51e85220e424888188fe1d8e01c87628237285c4d1811b144521de149887690ff0a4c43dc4ff10ef00dc43ac0350fe921ce01b84fe90df11e471e45378a6e13fa435c4ff006e216e01a8daa90af00ac519426f806e09ba42ac035005227e2428c47908fe389a36ec5690a461b72424c2930d9711e436545d389b2174a423c3ef07e22faa422c4791c4d210e1ad814890830d147bd89f88eb311dc6d646a98eb23c9a324c16d0d52177c1b28648907b0f9480647e188fe1f8241dc12f1e5520de23f8a1890670c5c309482988f220a2416c4771af520a623e8dfa8fd320a43f4482b80722ab423b8aa6905300cc413c0390af120965e484771781208e23c847d1b851fa614987e9052600c43fa482188f22da240fcab508ee2af240ec1fb1fd5206e534847714d9206623b8aac902f11f423f8e16902b0c742d6481388fe2f82408c47f16ad20368e88d7a9017148c11f8f530a25202623e8956900f11f45ff4805807235f2401c4751ca5200623b8e6c8fff124c38047fd88fe38423fdc47f1c311fe623c8dea8dbb415428983eb0db91fde23e8db08feb11e46d647f188f21fc23f9c47d1cb11fc623e8e6e8fdf11d455747ed88f211f457147eb88fe0ab23f4c47915b51f9e23e8adc8fcb11f46f747e188f228723efc47d1c511eee23c8e128f0f11dc51f429385261d1487782928eff0e04823474589c2125c0e742938e8a0a4c3bf878705261d1401589d68f1b343423a8d088f0f1d141498cc08eff342424b90c31f811d1623f874518fa1e3414983810efd1d163a2849706361e1c21990ef208e40d4047870b0e751e1e3c382930cdd1d163c387450f7643bc8238091070615923ddc2930f0e1d143dd8c7d0706) (ReplayFast.packedGroup 6 0xcec0b7811d0712072c7a28b9893230f94754898d939a21341dcc091086a0ee2471c8e31a2d258e45e8cc2924b3eec5d248e388ea347a45ec475198d22468a98cdb07de157c31c91290d91218e85e8ea9068a095242fc035184d09de291827690ab00ac4ed467387ea022a0ecc39903b219ca39ac3990e69214e01a8776909f00ac4b6484d80523072425c035185920961c490ae903740247b247f79a261fbe23a8d1a8e433e24657457f889613f20c7c249031d12c6016803913191236325906c85d33d241744443805a00e4465435980120d641b543f988f235b21acc03906b10dae01c8cc086b300243be43418556135c29192170a2608cc164814f024210f408a4049817a012411a8cd1046a012423f83071ba508d618380bd00920d0427f86f9011a08d406b8359005a00cc50290d3156908d60248009046a3752024c0bd060e0124004831907f20dac67043ff805627521fcc6cb00930c1c02483a9863200241b5c0e308cd046e01689cc809302f4246844307f201241d483ff0a020cc41b5802d144a264408d90ed083a089412283eb1e4a0f121d4c31908ce184c1ac81c921a60ea4258860687ff0024876835907fe00cc0168ac921a6286a024c3190886184c0048359009113861128fea891b00e41fc80bd029632ea1fcc48d07f211dc2704443868202f427f43f9891a02f40754341860e0d021a3c035197d0d063908035006e02f465f42d7887e110c8c94025a1da0d640e4802520cd0ace3018346846b11fc669419b88f611fc681408186be21ca004c009011e1be2038c48704690026004807107f2137c7b180810d060c643ef408180e20fe40048f6309be0acc2bf8449088a0b5c8e1819b02ca020430b8162810305940288055010206fc8a2831083370d048d6819b090e098c2b5851085af01c41fc857f05ad1f9e01689fe8e1f1c3c42a80048faf1cf401c802d13c51cf64f4802b1a511c960c68a190056363a0c6c03903191c8601b86ca8e3f093c10646cd99c200e465d46b58072243234fc129022919a601c8ba08c6700e468045638072386a012c19320ca030c012450b8ff23342284c7f71949128623a8a4c88c311e44b1436b93a200b467043278072203203ac0391ba501c603a807081ef11fc652407180e216dc07b80390ba103de2db880c80eb01d403880f703a31bf419640f780e200242e686fd0e0603dc23b8037189d01d603a807103a200e419383618dfa00120e8c461113d01d6038807506d60d840fb81d10072142a1b0c36106d701d42db882480eb01d41238071094214240fb81d106d600e42b1847b1cd2462473345639c36462470a450986c2128603886fd0b6e1c0c2db80f708ee3de207bc037188d01d607b80751a6201c435a44618a12074203ac0f700ea11840fb81d1094111860388bb5006e2e1a03ac07101ee118403a81f703a20d0c01c89be844f089c11288e280eb03dc23080750ae2092403882690d3e08e443180391aca157c6b54075849201d41b5cff7201a0dac1f58449051e40cc7fa812f1f1d01d6384807489c302f4922446181ee16dc44843cb8072468c002436b812210dc806844902290d0e01c8d44832b06540b140f78012131407b86fd00e20d0c1b0c07106590d0e6d7803718a10cb601c8301806a001212bce150072365207bc4a704ae03da038c009073e42040e4807085d31c4c13342d1807246520c8cd8f031b00b44fa4175807200ac51d40f781ee06340ba84a709321c8480c82d0831b0244004908108d226f207bc17501ee129c0049019091a06341cf908100e311a4038418d89fe12640c6907108ae0ba20bac0f7094e138480c900309fe024421b900d0d9a05d422481150542064418842e99f860c42168c1750622063430340f7894e03dc12bc50902ea19a20a3c0c9197101a623d847f198d0096034802481ef400c077c035015f1cf405740ada50e21fa004c0ef00120cb405682230e0e46f438f88b4815b16dc0568009028e1c9453a40ad8b6e00240568035154902b6004832d237a0d84004825704d20b4440d80090a5603a411c80ad1546462455840ad853a14ac2af80ad01ee1182168c009065a1c246fc40f38abe03ca004c5b7001103e65dd8475177102b6124855f109e436c4314009805e002405680ef865a023c36440ad828e00c45c440098fce029c0a38257001202b423b8031189d02b661a8c470c6631da004c0a7028e0b441fc84df06020cb48de87e704ae07b409887d7014e051c1fc84df0602140411c832d237a1fbc1dd831908ee461c1a1847321ae0dac14f8853079602b42248447001203e4174856301dd1f5e0f6823903ae18344264301a0fa04fc17a851885a3029c0a387e7065a46f412b82d1005e310464d8c551942462463242d186620cb48de87e704ae029c0a387d704d207b401782d100623112168c23904920c0416886ab10bd0b460ec81d305a10c060188c30828f0cb40488301086a051a3ebc0a704d205043eb4257a386095a3f3c70906591f5e0f681d70a0222f442587d6865b0cb4492450b8a162f8211ac16520e6149411a43fb87f6142e23d84771cc10fee70984751c2d0e8e70c84771cc50ca68b38d4484af142c12b83290a161fbc54485090fcd0ca628582570a160d541fd83290745095e8de8256939311d46f549bf88f6359a4dec301086a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe246408ce08cbb018404487350b0700d48bc4539811201842c18539015e00d4048865c8b07022403085830b1b339c06b8d0a8b0702242c6806101121cd401a806101121cd42c18ce30e4e30848bc808d0d2600ac4e8885f121222160c982ab0399217e044806100023fbc1ea90bf10170aac1f147359976035c66047278e4e035c6888cd301ae343c14d80f3006a45fa079c3f501e51c9e6718ccd19da1c84675829b01e6157c31c91788bb72dfc2ed87348d272e746668ced2312329a323c1d5203d179e1fa88c68b170c743094089829e022213cc1d51d75053e18e8466811309e403080890b11028601c8ce081130184057814f014201840448039083e094c018802b0b160fc43648cab151227540ea82450bce01fc3f1812f212d162e3648ba0883f2e746668ca707e209148c4888519da0a4c6704089807202840a78061083e1b245d0847b1a06419c0c9906501120aac84c90c9068a455439391528113419c83282f304ce404404442e780622a0a0cdd06705022fda0a7c14f19821b24299414f833601842c5814f006e30720a7ccbb07222c3c1ec82e71ee233241f5806909ae148c0198515150209641f19217087a053c7a442e787de0b9a2c5c03903350b9e1e08fa30c85066e173819b0d920cb22a2c3eb1ee5066e2a280a10d9233442c58d05006200ac54489d5026e184c03f846f00de01b41c481cb0d9e32ac0cd85231016422c17d81ea8b170fbc018802b1512275409b807f117a01bc03683450712072c7bd90c7032632aa2a2c061083f1b2467040a1814209e6030827881430284173c061015d028601c806105ce02844c5885f083e00d45c2854508c502861738061065a217c4c580a1083f00d447b40a18b160fac1f78647006a306c60f8c2d0526075461780a108f61604615823b083d191e2c583ef07d600d4616826123b6033c14480e68b170d2419c8629006a191c2a283c085cf01842c58ce119fa24340188a8905ce2e84451846285cf01842c58ce1121a0d2467e82e7121a0d2445e42e7826e0fac1f782e71e963414655823b04be075475c83890d2522f619c86290c8e0f04451c3d916290b9e1f583ef05ce34122c5c0610c6622f425c8d790b16118c1ec88a2918f0a6c07948bd8636338c6668b9d07e222f414984971902329c1c491151ff633ac124854d162122f66718b9d07e23334676829b231203cc6538ceb19ca11d467488918556148c1f183d522a621561a2838a90a700ac4e8484d8062213a425cf390b051c8667183ef19d518ce18d8612820f447424d406180c23314083863280c301843908cb88e3f0fd438f47ef80723342390c03900c2041c668436b9daa340a030c10706d632fc030859f87c211b21b5c061020e07421a3c36b19f901860308cc1020e14ca030c061020e0d1c65f8ca30e42167c5cc472187220fc412291150a9a2c3a2cfc107197e00dc4198c1c868f00e40308107195607541a38ba107e209141828e811d0a026458a4347820e0c5c309834700090bfe18b81d98c260cb2030c1d9198622f40ec8cc10b3e041c65f83910e42332403082fe8e4332fc1c8831707de3ad474184ff0c262e6458782490a99167e0838cbf062e12646658fd90db633220ecc1d9020e167c083925283b3041c29981d9020e00e439040618662018429183e307aa14fc1f58f708e4300ac4ea87210a4614fc1f58387870e3dd23d0c33100c2148c0a4853f07d63dd478283e28e4334141c390d083b3041c24c81d924a6167e01c859e83b30c5c7ec81d90a6700e467e41d9828a0c5c299829b07de409407986db1dda184c5d041458072341a083c1d9020e331468981450fde0f947548854828b1fbc01589db217a0d1475483d50e42342a083c1450422041a390d1530706361c18b8f7507d60fbc92a8bab0c26212a083c1d90e421e840a2884d00560ac446389d71b0e27844c4803112da2644083872d0a0a08ec4cd8ef307e243aa083c989118e275c19889df07de08344cd8fa7011a041a426c3e507723aa442941458f421c8418b8891109a3454684802b13b20e0c75490bd07aa0d148a98ba50c262c64614814523ca3462426c8910f42213423a90bd068a3aa41ea8d0d22a61b2401a917a91231e84448802b0cea2762448c7a10cea213623a802b13b91e8666187a108ea084466347f787aa3aa23d0ccc30e42273423a8cc7131a33043d0802923da0fc41c08f748f4333040ec8d8719960ac44828b0f062e0cc41f387a117320fc41068cc90df601841f1420d849208323d0c1d9056227341988fa7004e2a04426810781ce04dc170810701951c8665c8cd503b21e841c190bd1d520d141ea847519b2361c7d68cdd19a6454c5cd88910a0b098439641d983b21414390821110a91c8628281d90e4200ac10889ca8e4314140ec8721052600ac10889e08e43076428287210fee08444294991806a26ca3fbc1d90a0a00ac10881d9231220cc4cd4721805608444e745058fee1c840ec8991052626f476d9189124a20cc28249bd852634848c48925106600d4615499199b211d466a4505806a14120ecccc308ea331c0ec8c1d005208444e641d99972328c6628293161e332c6618475198e264466081d919921c5c0d083450cee20cc5cc4677848a443c1f8854c83b3091c1f781d9219e2a0433b86790ce218ac2d985850132) (ReplayFast.packedGroup 6 0x2f1a106c19b07e2098414a841d24f6118c10682491b9103b623680ed083210047a5823b095e08361d7820d16822d1c36d8b44841b083423185770c023a8483690ab07de3662231cd850db63622106cdcf1b1608346cd43af9b662cec6bf8d8f041b0fbc37441e182ea07c443481e120ea08ec10690b7075e2cf46c08931178e0894921847d07aa202c6dd43af8d520fc41338365166a2d1c20e82c31d3604bc147859c86cb0fc41b2841d20da18fc32589290c0615da1b2c3f11b1624ec2a6863f06ca4452133cb3b125e35fc8d582250b5d083613381e182ea07c4434820d03c2118c59e8d8112622f1c112847d1b76202c39683d5075d118e434820d060707840ba81f108c60fc41818563967635fc112847d1b62202c39683d504763c9a231c47f08da2f02181c29524f611fc2368d94852b11fc2368d9a841b05d44348303052a36f46dc8b3d1b7e3604498820d178d0a560cd83f104c20a5420e927b126a2d046e48d85049218fa14acdcb1b9e362c1c8829484c336bc6d98db51676154c6bf419b978a2f3c5e886db179505d60ba81e520ca05d40f8886908c642dc1308f1902f241d40f28fa908da00e44db81dd0335118e133817488bf00e442b43ff88f22ff2133c1e51f5241d41818641054505d60ba886903e2098601c846d0ff903b609b80ed1e91078609b85e504c2476c2d38193874a01ba0bac175055621a40f881e108da064c36781cd007200ac41b41e182ea21a40f880390bca11b44db88110d2e0a6c4098225043618047508fef07aa202c40b419b8476066c5eb8b4d127e374c1f883490819066e11d8ef30bf63bbc40983f1016e1a14097841907fd05d6434846303c207c444e856d08da064c833823b04ce117c0cd8345226e21242b18175083a1a5a2b6c46d0ada1fec01c86968ff700e43fd8249102523de06a88348adb158c23f856d083a38546e988bd96ae2f8470c818f1289158e23f8562914700e450441759de617ec8938174913b077409b8fa7060611b4833823b07fe1064424c47f0adb158c2b68dd31bba1b6c6ec456d8d0a0fbc01c8e1888c7419418183a50ad90c0e09b830283e321a41a3806110d2118c6658cbf083a2c3c83a823b03ca4194482863f173242dc0f8463f87e218fa0f8ccc903e20e247a2856c88c7018443484628c83437c17a864088c7079442490b720ca11b4303880b00720f544868ce108c62e82424c7ef03ca419483a823b08da161c1f788491de63c7c2fd890d19c23a24104485f93fa00a462741ff806a07fa429c479006a32622f3c0610bce21423afc4792402322a034c06919e919361fa89270c99041608291aa8087010c3af8b3e909700ac52547b98056293a3d1c3d510151e2e303889117c9179e23f8479015e1e443c58be50bce38b2390c47905cd1aee23e8479181d15b62b680728aeb08c427e42c387e23b5a076c111058603b415343ff822e3c34088430388020c0a1dac03907fd0d661da8ba085cf129c034408b87e6022a110c39f060e05ec805406980d2002403086bb06b101a636882e700d21b441a540698d7615d40348221126e125c14985d3113908862ba86bb0da201a449b918f04410c160ea83048da315d403486bb015e489401c89368d7716dc2bac061197a01a403085750f71179609b826115823ffa2bac0610c0a125c86187dc86b30d6466f423588ea33ca034c0690012018411a8cdf00d201841acc0090bdd08d6034825d00c2002411a425d812211b2034c25d00d21e8c2f28c1c84bb01a412e8997183d09761ac806901de09721acc5750d760d642088cfc8d7701a4368857508223bb439086bb161d1c8627f829d23ca3e2c01b83eb1a0640940b98d048da315d466580391a0e0e7c7c988488d2732f4302c03919dd15d60308069046b1814611422182a61c8454241bb87e60882034c061037601a41af8235068101a60dd834b10a615d40dd869310960d6442f841d00722c3c4828ca3197642ac3218eef0ce201a44518b992322091466486d12355228e38882e119920fac8ec485f8072332a429c1bb10961a4c2ba81bb0072054c65d484b807232e2349c5b70ae9190684682e88aeb06ec0308341807232f20ddc1bb12b20d04057884b068301841a08f1685cf0b9c65c434186822a04013817b13990d060bd884c8377217c0dd898711460d0439a808d01c61a4a1a0c6f9114506ee42f806110a633bc65f8cfd19a22c546838ce100920a6c07183d9121a19fc5d091f101aa34142cc857506820f041f581bb0476479c11f8d0286832c5466886410b4644841a08d0290a7228c93686c90e6a083c42948a380c21ee240dc81b1e89217e030885f0b6e33ba42fc06110be05ec7548cf307ce3e7a42fc41110771f7465e43c98792073a3a2c31d0b1b023c23343d1812210d41e8420d87ea083214ac2950b191c9e1a483d91ee5154e12485528e43009c4e8465d8df6181a2c6d05d1076451a139c39104e514e601b8cfc8143108414e928c80c3022429c80610142024460e87450b0700dc65f441f80fe2432050c03501221d1427f4061811201842c680610112028466680d719a5028603080890e6a14e405080d708f6343416a85328143018467180890e6a14e4001865d0b06029c20f8ffb092e028232ec06119c6022439a85390e4233ac32e824913162c442a691151d06)) (q (ReplayFast.packedGroup 6 0x77603081e5001e3c64233846f03ba42dc1268569090616ac28841dd90d20cb4007886900c2119c1da81dd20ea08ec0f28fa905420ba420c820b06b210241f8876d03523a6a105c1e51f52096c19941c5801e361c3f8412987de198a084cd870c0d03b623b8e72801f03b4007812902121e6c66980e319c50426094800f0f3603b4105833f0212071427f420b801e04a43cd85e4825316dc094417585ce342a094c00f025205d443541c5801e14e20bac129001e03b419f875f0bc904a6007810906ce05d478c817920ea08ec076800f011a042409481ff167a2f1c11282b9056224c20bac129001e05d44498d8082eb03b40078109025207140ba808d03fe2cf45e3822508fa36ec396880b056208ec1ea9243126107fe01c8f6682eb05d404681ff1b7236ac5e382731b7907fe046829b0072395c5fd80f31cb507166df80391cb904a6084800f03fe1df423c802b147d042607680e9001e1794660833f007245ba03ac2e719cd00963328ddc801f03b4007820b01ae00941d780ae804b035c4c58734801f082c00784c501da035c012810900ea035c04684c502520714057804901ae0a6c01c8b5717c22514112821b0c0216a48d283d507b6202c70b41c59c3600e46cd41298092035c09481c500eb01d46bd41c5910222f412b41299102386a084c6d119cd0096076800f041a00941cf900103ba0aac8e68315085e0714805812906da0424222844b10160b4a106c0ed001e1a0c0468404841716dc00740ef85ce3472050c26f09fd010e0f08cfa80771d3466f400f808603b406b800f014200ec6c680391c0500ee07680d70076363c6bd8d9b10e6035c0468b3717820fc493d906d1b2a192c83a8603047615da01dc0ed01ae00e43dd400f808603b405080ef20ea3c6411d8179001e00ec6ce8d7d006e2ce42b08225057219b201dc0430416003e07780a1008603b401d800f14d603b400790750476083487283ef07e200dc5e290b71b65083683a80ed1b6a03a4905820d1b9d003e83a823b09fe023413090750476099c20e829507e20b0c836812f0c8619140078e890c6e0e241958334852b0234354426798960fc4158826684c32d1c5e88db505620d9204ec3f10002027420640ef814203bc23280ef0086082e050819b807221ba077c0ef0142010c01d819b14d60a5401b8640833700ec0778043014203b427f808d041609840cd8bbe84c30fc493d906d00020ac449a419b95d6066c23e8bcd0b321cb41ea823b1e263a642bb420b98960fc42b18260807700d40778043014200ec0d8c0390ff100ee02181b1053600e401d8225043617ec30081f19d121fa20d8c04301da06c404684fe836300e41ff414588f244ba077c0a1035e010c05080390ad90286021869301da010c03490750476051405080ef197207c430490e481df03a4021832c814341d411d81e509fe02340508cbf17321074161812f072e4172050c7ef076a3bcc2fd8eef01420fc42dd8f1f016a04bc58a80d5083e01b2050c039191d016607785648087028405780a100861a1c07680591d51028634380ed014206c410580d7075d082e3c880d70e8e0a6c23c808d01d20cfc06b8845071a03cc3c58e2a83ff3aa41c1844900aa0144217820b239a070c03383be836303b40218687036208443a941b1806a06c423e84791d520f9c64a41b1811a42f41a28ea907aa11f48a9847907ce303a050c68701da035c441868703c203b402190bd068a3aa41ea868710a602348a984791825010e34381ff09d21a1c0ff84650d0e03b419f81ff035e010c05080ed0d0e07fc0d840a18d8611e462780a11b8907fe02181ff0d0d06de01a89c2830b0fbc1f889ae80871a1c0c2804301da06c623e8479057616646e141af88f2371a0c2c04301da1a1c015874f067e11f40c284791122292a0c2c08d08f226aa021c0ed0d0e0cfc3538571035e023420487650f061b0c0e2808d0abe06141f7804310ba06dc6c14185838a06145e183f310b9010e2af81c501d20fbc42e8043036e154c8ee41af81da0cfc2b886a70d0e071401581b10ef2023420486db0abe06ba0d8c479149106be42e81b1035e19f44d546db81d20fbc1f9847911bd1a9e076808d0d0e035c3538b471b52366c6e78d8b17a21b3e112824903f60862353c687005611e4527468781da01a419fc1e520ea42a41d0807302160cfa0a2c145199519b6158892c8c8336746d780a11b6517960308cf08b4f10fc02845998b3207741558121062901a603080688adb11e4732452180721482076c6f901d91486015899288c711e434343af88f200d4637430388f22e0a0bac5211b3d03b60ba80ed197a11fc2368d8c83c311e4728417590d203b4302803908fe11b470140ed90d203b427f81e102ea00dc6d541e181da21a40f084ff02ea07c414ac6a7006e108459d8d7f053a08948f28ea30f4636c20f8c061199632e483a90b70476439c5cc41e183c205d43be8cc083c303b4434817503c213fc0f8803708fe0ac46c741f190d203b40ba84ff006e07c2106c3ef0cda192c301823b041a4394274420d968e15dc6c541f19b6636d4002892f07de3d3c3218e8908da08246c741e182ea21a40768583183905d6434832d01db07c40ba846d095e07848b880ed10d20c0a076c17503c211b40f8886922e203b41068dab1b7a36e46df8d8104e6) (ReplayFast.packedGroup 6 0xac601882b0841f002410742b9801e32b2064c0c9005d0206040802e81c70024071400f801e00ba0f2c2b915020ae40f28a8b076e136c0048a8700c20c7401c82e91511079615c842b05720794543806115020edc1a58a89092a092c54983ef095a213a1dbc2b90f6d079615c8a8106620b9c3d981e4866b125c2e942b9866a3abc15c833500660b9c3d88d00857346f415c43af848e3a4c7f5439785ce346a19ac0331142244419a806086e318ac3f4436d848e0eda1b2c31d092a0d6626f8472868f0f9479d4341974600245cf433582460cd219fc2e7174d0b0e00481e084e711e423e8b80805f0cfc01782c3067e00bc932833f005e2a14139806115021254861884c867f228419f8341005e0ae21a0c273005e048c030433f805e0cd6018868886570244364425584aa3bea126c62d0c961bba017c02f049a209a017c24d065600bc19a847908fe2b6c1dc8aca866b09340178273066a11e423f8acb08f22b6c23c8adf062e00ac4be90bd1d520d141ea861322a629b219ac579049b00c4126802f08f211fc12e8d92849b00c401984791b6e02bc23c824d1b5a1254861802713f90936195824d08f209cc6d68dc1066a0fbc1f88dc50a0a2f2219ac3991ee2009c1ea8ea913f9093623c824d1b590cce37d8dbc86571fb4018882285a711f416942a39116377a017c02f054600bc01a857885d31254239402f805e00c432d42d388f22582151c47914f509ce13982a305720b0e0f28a80857300cc48842a384e60a8c17387b085470b9c3d9427384e60a8c3a442b7a1e2462a156c3e51d510a8e1398479006236820a6c14d01ae2d52139c27305460ab42db847f06e10ac601c8978855b09cc15182b108fe05ec15642b180561d72151c03104e50a561f990e084e716dc057426f804e27e20f2c0391511074623c847f128d04260168d7e8193003c084826f03a227cc0f2867501910746137800f03a202440848029188909be00781d101220424137814f079509be030800f03a202440848462846b11dc50241d183a204246c181d108f207960848cb883a300e40e88109029e142a0e8c10900c221a423686968213003c084870903a2024427f803703ca003c0408109102a1c2411a41e5801e042438481dd03a3003c084870903ca13fc01b8081001e042438481d1102a08d63fa806083cb003c0408109102a01840e8800f03ca02ba0ffce83067224d41a48d9483cb40341f2882283a3003c0408109102a0184007846d0e122252084c00f03a2042404881e5029e21ea0f2c00f0212079411a808083cb07940ff80ae83cb020408481e5001e08d626f8499039d0796040800f0212023c0e88223046a0a6c3c9802b0fc2003c0478479110a079211ac00f03a2088c4dc420d88ee293a0ffc223001d079623f8607128e16641ea8b5b044a0adc84f41d1801e01840a781d107c201840e8814f08da1b3423b91e2823700e408d41d183a201820eec0910659027623e84791cf5020604e80810dfa003a079c137021d027604e80f308fa3b52079c14f001e002423e80610469027604e80f31a0611e473040f3801e0024084808f01e61cec82340f3801e042404780910012053c0ee8829001211e473d8e751c9a39e414f80f3181d07760308cf6813b077404e8d87001e11e43658dad07ca403437641dd813a361c007800919de0ddc030409d813a053c0ee907503ca003c0ff808f05460c248a086cb09b60f942bf8fac83ff02740ee814f0419077604e81d1829e32fc0e8800e829f0cfc434409d813a053c00784db063a1f7a0a7c00f04460024084808f0bce1d32084c14f001d0276007800900d1003e084847f03ba0274007922503fe364c01c8e1283ff11e408441dd8b6e02720e2c43105421a7a0cdc2e719ad0426007809d244a131417386b0813b077404e81090336003c93187f083370cfc1a34109813a17943be81c503fd02760ee800f02120274931819b120e32e20cdd263067e20a43f7409d83ba003c084809d067e498c00185ad20ea08ec3a98cef19ee00dc8108b13056a3b3204ec00f20ea08ec04e9263000616b44118cc719920fbc7668b0e813b003c04e833f065a000c2d69263011a11f423c86070d7639e43678b80813b003c00185ad24c63c640bc907504760cfc471860705621ad40fd8219043a0a6427f808d117202742054109821209bc274810904de06c4007847d08f2361c6fd4109821207740cd827308ca0a5405742ab89622cea14ac47910460aec6e08dad0b320e446e28eb503f62cfc8ee82490aed09ce084800f033609366c388228337018465e410980d204240cd810900d222540848069049a11f423c80391cc1093608481dd00d2003c0018035049a3fec15887a0849b11e44af922700721b3c7314109801e01a408484972186361c23c847d1095077612681dd04e633042578cc1001e1c343b3427384e609340ee886908fe00e40078e110e1a1fca139c1dd10d214ca126c1dd0bca21a40ff877c83bb0774434800f04e6093401c84ea849b0934668427383ba09bc43484e90072142a137c061199d099e01b825684c300e459c425b88ca32f20eec86903ba095c1a0846510d2077401c825790de33ba126c47d08f21b2c3868e6083bb077423680ae83bb00e443481dd041b11b436541dd83ba01840078cc3041711d4663870d015d))) (q (q (ReplayFast.packedGroup 6 0x368a1b8c1690aea091430f862506e20efa312cda70496201c78892168aeb0c5c3098bcf093b135c291814906660f9c77d433388963c1427b411d82d22cf46cf8613178e09141df80d50c3e16cc08e83331b7a485c24a8f11100d0ff60148c5486af0adc1ab855b01221c3a1abc0fd056e0c5c38782310c2612c40168a0313ee27ec4cf841d047b091431f40fd856e03f426d83e50ab63eb477f8091011e112c1a284fd0aea13dc10f8523090e058c1ab82c71e0e00d418686a3006229f453283fd14ed03f615b853d062e00c401a802b093a188407e86250c2608f447789c481fb0efc3158ea101fa291c8c48a408c4b26c420289ac8c4312541c09078893b00ac518849d12ee0a6c309865f134a07542ec8a2d02f212541d085d68a7b0c5c01c802b065a289c4c98a330c26269c22bc24507e215343f483be856f0adc08c853d08ad18760148c4688af115c0c845d3805600d44dd453d8c6e115e18d869c87bb1bfc70a42b782320adc192ca05005635ea15bc119056e0c944fa802903ee311a1bac49508ad0c9601a802b0f9e18dc4dd8a25086a162c85489a32312287a15bc119056e27d459b8d8d1b2200b40148d8f188e0c6c309818517810ade08c82b70056289450d829b0c6e0c944778a1f092a092c3d58a22864b0a6c300821b1d56087c90b8a22856f00ac50b42b18a463b92118cdab0e1e367459d8613178a061612283f10cd60efa09ccc0b0c26324208cc139030a0464118802b08f600c424b90810ba6260208cc119036f00ac38e4185823204e40c283dd0e3a188400482b1148e06dc33242b1a37a0a6c01882b7073a06dc4bf82b103aa3aec4c1847b0e2226020dbc39f073a11dc0db881b13550ade018829b237a00244bd8a41073e07548c489a91d7641245224185805604e63368325023204e40048bf482734744014847702720c6c3098c4e827319446db411982320adc09c8375119614bc2e0818486eb00ac33d8139856e046409c866d0a7a228c1a48039065a264c7fb858b07d60dd44d3453d8b821962117c62b077d04e601582b7023247441a4822f005a1c3c59d858b1fee04e45e242b7856e14f430e8621863e00e43ac461d8cda14f601582b7064b11dc1924375848a041215bc11906ea0adc29e88cd11ba00c4460818507a310d42c590a91186462446c42b786ea046429e83dd0cb2024421a847b08ee187435083d1056e0e2452a8a53224a0a6c312461d892a293c52491890b1626aa29ec02b06eb19b433d811923a208be1dd822f08ee00a48b1422f88ee0d24014847b167e370c26d8c4f0b1610d45e483d3027309141f581048233046409c80d70a7904e608c80d70be1046608c8621045d0466117853d023208bc09c823188ee10aa0dac477036904e611883d902721a1a117c5f1023219ec3368477045e0c960168dac845f0d2418d8497167e0f6423d8595027200a411741398692320463e838906ea449430e83248233046429e81388233046433e8138823304643438138830b00d446241198272046434b81850d3f00ac2974185869214841ec847b1ee600ac2ca80310072061490b8a388d2f1a5c09c46218056188234bc39d08ee00ac34b418587d6061417089828d2f0c6c30989aa827304e42f8422f845e314a09cc477023224cc94583d90692165494392171b89046609c81190d0d127e14c849e8d0f00ac32cc0350cb1046609c81190a7b00ac3c34119827214f4168852107b200ac137803902320a6c51e453d827214f433ec02b07b914f61ce823107b200ac29e8119051e0a6c84789b08233087c10d8ea30c0210642d480a50232045408882bf02760a9a332c031130914f601888b2846300ac23b8994827304e4118432393f600a4626423188ee217a117c6fb18a904e63328687043e19f4118822f027214f419189fb005a36aa191c3230432091434443238bf63a2434486f30646443a344c99f005a2f12343d1d10cca4a1c118822f027217c4328c39d0ca104e684786af027114f659a8d81125214f45df4139862a04e42ce83211ffd19f623d85788ccb1994336c47713f9199623b80271559198e0b190731e7a0072320c435215118de01c802b14310d6618e83588c3738dc23a8e2c8c130e4c1ca8e08841f083c37c45d9848a17622f3c0d70d9116666cc8bc11b3645946ca45838ab22b422bfc47b0c3515e63f38db086f335ec6ca8aa706f236622b8cdd3237a37622b6ce11237a387a2b2c03310310ac61588031005625a2158ca6114cd09be158826e86ff11dc7234209856618b4104837e8a67079c09e806c85bb13640b485690a46144c1d382dc81f714cc07d45638a66382a2b0c47b0e61157e01888b48ab30acc2df45539faa3872299c47b08ea381a285cc490c262f0a282c5b7079513a64018e4a87970f2c6d044df9cb211d472a44c58de23132257cdab0de236ca218c4311b410f861f08e3c876f0edc6f144ad98fe11d463d4473939237ba232c32d0b05118e1c487e2886300c456b442f977e49ec6c2442b805600e451a441f9b5a00cc556440b8cbe22ec2ac426f8e2a09bc5544405853623ba148c19d06b60a421ffcdcf1b521bc46df43e188ea39021e5c4751b490efe2ef8601240d0ede23a8de486fb11d45ff41c5861e0712169c2d306f903ce04680f286971fb43db409d813a3b720a9c00902a5) (ReplayFast.packedGroup 6 0xb1e1be8bfc856f255c23a895482ef0f6c0bb914a84df107c5b9425586921b920f1cf7908ea468462941b780720fea0cac315210606520c8c3811df50196006802103c6064403281b7001a1d14110c19d1e423f94331420d833a201c86641b7836e1b2406b832283c7064438741b78c3a27d2026c19d219a3c841ad8f1d009a12d20c8c0fd00ca00340c88633015a06748668fd120e63cf488c419180ca0034056819d219a3f448398f071e7a09bc085c06d026e4462032c06501fb0034010c19d219a0d6c8398f3d0041019600680bd021601940068f21043e03f40158a1f03aa0ebc51187070c6d03f6006810b00ca03f437f831b0c6d019601581b70216003401a806503220c740f184970b8210cc877870b138a47d404789c7071226641fa864683233c8410f803503221b2410680d7048a29047918e80841b0c6c36480d71382184c4d44191807228dc22f85210e1e09bc47783d9051e1bcc84789a680cb00340ce90731e4243340b4849306ee03f40328fd10dfe0c6c1638f3d0bae0c3488c826508020e9c7a5870e831f035c646410b8056042c015818f032208320f1c6fd0e1d0646006829b11de00d423b81910dfa27120c8c0fd06ea10aa0c7c02b031e042e512829b11de22ec32f8a1f12ea072c31b80350d9242a41d089bb021601ca0c7c02b031e00e40c88a470bce28f20c8c00d1e42087c01c829b11de086c2fd8e8908ee28fc06b81c70322019452441c78bd214ea0c8c6c91475063e51480d70d9200e4513406580ca03f20c6ce8d1e41046600680fda19a185c7904065833a43342919073069a071a006c00d00ca24a401588cc80cb003408c806501fa24ac0c6877f088624ba0c6c8cb031a110c4979225004e23820c6c931125a1bc449c84dd005a1ed449740fd80ca003408c818d01fa1dfc34f418d80ca003408c80fd005623540c688d10886234c91280311181063618b86f111b616b446c81d5007200d446988c50c26320423188c281fb00ac4674065801a046403280fd031a110c111892e831b003407e88cb023201940c68443004e24bc20888e0831b24c44748317125a00a447d861308ae23c207ec00d01fa00ac46e829b11762304221803511a60f4446240fd801a046403280fd0056237401888c1031e23648c488c3031a14ba0c7d1bd0a6106363648221018e1a0a07ec0650056234446e88d505361bc447788db0a7a236412582b680cb233c015892a807f0f942ad8fad011e10fc34783cd080d003600680fd1dc2063c006c03f001a03f408c806510fe0426198850480cb16dc12a8108807f003408c803f0b6e064201fc5b70c6d003607e800d007e3b82006c11901fa003403281e30efe125c0c687af071e00a41b68b3d16721bc45a2438f93ee27ec3788a0086db1dfc1188317071e11c4640861307120db4851836e86db2f1c1b68bce88e3131462a438f8452142c6cf8245071d08c66d28dcd0de236ea0c6c77f092e0c5c015870b04621284123818d236211d43008a2b0f5628fa118ca2f14861bc452941e3823203f40068065062e11c438782ab0462184c806857903c61a22238c5210e1e0c5c3098039005614f451c89a7201a078e114824507aa490a032c7250f9e11c46c689f50c3a2cdc6cb82290b8201946c886f303c62f02238c5d3092e0c6c2e08c81071211c40158a1714360db43ba4471805628821ffc3ff16d5107e23a8b6e87ff11d45b4437195ea184c584400d81fa0034770800d031f03f401fc02b1da22842006c0fd031e0ffc1b880fd02d2029c122861f0c2e0594453817908e23fcc0b68309061e177c2ee82630b2e17fc00691b108ea2cfa006cb4313fe0354006803f101d0dc61b888af0636184c23a885e86e30dc44ff41e39b2e2cdc114858b00ca364420f86010b523a8489083c101a6078a20fc21b051e423a1ffc18f02321c3c0c883170dfa08c21b8cbcd0636184c0148c5285a30b4423a841e85a32abc0198db0831f03f4015818f06e20a6c16843718cbe075452884751491063e15b818e85a3295423a8a4e856f00ac01885cb1161063e0158039147211d4215418d88ea265207ec0fd031e046415b85b713ea1f3c0c680291b1e178c62342b78b6e095601a802b0f9e18dc2f189ba831f03f408c818f04aa16dc6bd4255823203f40c787bf006200e40158a09082225ca0c7c2550b6e00246c889f51b362cdc0148c47005a363c8de8d950f9e0e7c15b8d99031e206c5e042b7873e2cdc824868317820fac12292172356087c2d742558b6e18dc084d1bd0056289450f829b006207548c48ebb12ea268c9078a2281fb0adc07e82550a4e0b44084425581fa0adc18b83711b162cd44f98d7d021200a462283b90c2636045df82551b12188438f8d84821304244f9437181fa0adc18b83710056457450a898f140e0ee43098a0b1342095450986210e3e283a12ac4d70a4605241a2833304a90dc616880fd856e03f4293837107fa0c5c118c70f0462184c258802d13ee27ec0c2899e86e30dc41fec4d907ca156c7d6808f087e155434784f70a46101a1b8c5270a790d5e64b824b192503f615b835701fa04761c08fac81fb0d5c07e82b7023a27dc4fd86f11402135c125852302920ccc7ba83eb230d047608e802918923134378849d07f904760148317023a0dc428086f107fe2ce42858621031e)) (q (ReplayFast.packedGroup 6 0x19c0088099007203ec0b18fd10246060c0ce8f21043e00cc01b8181113e091c10c85fb1d123a140b781cb0186071c2f840c3806e1a040618c46830306040c28564830703f407980670022026401c80fb02c63f440918033006e060c2fb83a11b320fbc159862d03fd060e1dd831d030211dc8b18e9c83030c345538c47086e0244150871282c7019c26c8523041a15ac085851307d608ec094817902da177c31581ff0e8104a6403816281f7019c07e80f3002200e404c8fd1024605a418b80fb025206044968da7048e00dc624850b107a184c06a8d9f01c210241348f0083030c5c0c0803708e2184c0c186f11b722f1c1178fc6830736f422b8bce8303019c26c83e5107a10a47df86290c5a17fc2c28037045a3152094c30d09aa136429181490a7e15ac864834507d6144c0bc823b04be17845e1840d1259042e2b5823e818701fc08540999fa2420c90f8167032e173a008c06701e613643ff80390e82019c07e80f3007213643ff83771fa2048c008817105ba15946c88aa71b3212ac2e3401180ce03f40798039002213643ff8377024617dc04c847707b224cc29d8349036e371204cc06709b21ffc2498fd1125600dc62380991b32091c15988b70c9619e40de82a10251026603386ff094e13642918569030e08fc28985fb0c860fac11d80c3043a19241e282190132060c0c082430dd5048e40280fd01e6048c19341b78a4613642b4905504e2144c1f581792055061e03384d90db9048e03384d90ffe03ec18b8fd1007224a46c28391234631143098bbf107a36041f891150c4618a42c785a31d860a5c36f91ab2106362411d82b081f743340ce8f211f8a0d6c7f180fa81e7078c07980390e8103ce091882b01e6054407e412380ce03f407980ad00fe43340ce81712106073409e819281e7048c07e8187036e03cc01c81d904122aac0198aa707b207ba104c033156503ce07e8123030e06dc01c80f3063e11dc2fb83d91b8e07be1a4841d1e26195432183630e4503ce0c38123007203cc6df8d9b08ae00dc18b8bd10c26315a079c18701fa048c0db803900ce078c6c8841d006e311c11e8bc103de03cc6cc41ef87de0acc24640f3a42e087c0f7864b0c06086c147812701e507be83683eb05c1078e07e81d980ce06fe1f38f3a836f00e449883bd1276019c18b86f108ae24e447892171e76184c10f83d521c623ea0c3c12301fa19d40db8119037e00e423b8bc90692019c7e882450c3e1b940828841030e420a0dfc0390cf506de08c80671fa2222401c8bc1048a187c1df90830b661b7c8d58d99030f0fac92a856f047d048e0918804830b04640e64123a3ae048c4464171a19a420c110807f0a65048e07e812302a33c74866819d06b64102091c675062e019c8d18039188a362c4948d810c2610bc20e8bbf1d6218fc1a2823b049e362426b87010a4605c207ec06501f9044e72a810987b214ea07ec10901fa1742084c06501fa00b411a8a0c81f713d424840ad83323f3a038c47716ad019e033810901f60194038817b015901c6033810901f6019403887bd015901c603380ad0246042407d80650226019c1c18ea9217a41e41ea834508d21b2415d8475046236ec6d2854500e1048e033842b0159044e033810901f60ebc03240fb9dc2019e08980fb00ca019c084836d070618d41ff411381f60194033810906da1ef4091818681f70f6c033c15100ce044c18f83a901f5044e0848113092e019c18f815100ca0c6c01888b50e1607642b08209006a0f442e092228227019c0a881090226179c30c411380620c7c2bf88b5053623bc01a83730c82488a033c15100ca04240c280670f7a125c2af90810ac5019e0c2815100ca042403381bf237a158a033c3831d52048c1978449215e3b1c0db839f00ce00d42568113051e197c0ea84e8836f0eac82b8afe830b04240a88065063606140db84970f7a0f442ac870b115506de0a88065021206dc0c381bf86fa0a6c47788a8830f0e0c85e81bf20f218a4316862b08d217fc2c28035077e08b436481e31eea0fac038818708ea4672038c071230d078e22d847522b106fe85e8345065e209419b41b782a20194084812306fa0a6c45d85cb11690616084815100ca06142e087bd071d06160a88109030a088c0d5837d231222a20d5c74504462f9c2028bec830b054403281090246157c8548435071d054645283b702a204241c18ea9030a112402a81bf035a41e419790af07123b1c23490bd068a1ef40918331066e0eac313862900fe019c2f68ec30d9206ac01a8c5f08ea318a0d5c33101d218cc0898403051e07bc15381ab05d6075428c894322561b7c6ff4185885622920a8c0fd1149046618e826e821306dc0568119036e042208cc119036e0b4208cc1b71db204640c281d902a106160db83ca82a306dc163842b062e054430981e282a306dc1b78151030a22ba163c1b71dc10ade63b867f17d907660ce8f2120e616e489b41b783b206da137c08f1d39076638b842b083e00e413784df0b6e0f8418b81d9058e061415b442b8cea046220fc03908e50ede2db83b687f70c742c684c887b72d4423a8b5287a318642a94221833a073411043a187b211dc49983a11b890ebe09180ac871f00d41c743a1869216521c7d2230c750df62bf861a86db48e4456434d80622b22191c4210009) (ReplayFast.packedGroup 6 0xd414d80ed18322bdc084813881db00141ce80ec830b060c60a8af3021230120c1c005073a2002032c11300ca004a089c00d000a463c03380050026030c0c38113030600d43944183830a060a0c3c11909b610d4048840707a5061635588ee8307019c0028fd1023208841ba816903ee00d41288c9b17222c1c12a89008227030c009927f00ce001408c837503ee044c01a8c61171619cc6334181800a0c6c724812381ae3a72061c067000a004c18f824b041a0092032c00506360c7c23b80c31d390096291824b06ba0e2a009c025000a019407d80130246060424b87d3000a060c2ac834c830700c4568418181f60094032801302461f4c00281690216075c0e98faf092a160a009c067000a0c6c0a880fb00ce00140068211004a172c0098e0d1c1206e413c4013800a0c6c00986130c1a23bc4b8401380ce3f4411080130302060c0d688b68307060c5f68f3f17cd060e12383bf07ea16cc04f91ab0bf63bcc5b1418180e22faa0bed10b089e112494140fb80ce0014125800d041a08441ae91fe80cb0034002831b00ce0ab4032803518d2024474e406580ca019c0028375001a0ab4012831b02d203ec0eb810b02a3125c333410b8cbe0a6c0188ad281f70014006918f00ce00140068fd1023208841ba82ad002606ac1df85b300e21b7c5ae867316c501c671c91891c610196033800506ea0034012812900ca485c0af8067000a0dd430f82450355009607d8071004a1d5c3e4800d000a3aa485e83d5068a00c45618595157500960388067001a001401282111ba1009600680050636019c012852b092e1ef41518dd51bba07542df8585006a3e4462c863317a50096002831b0216048c6ea8dd91bbe377401283ef011618e48c18e9c824707640064113806a3192085c5cb000903f61c190bd0036014a038c067000a092c006812906361bec24b921702be0264186810b0a46135c0b1820d1fa208445a48dd9127a01c40ea861317a6038406a882f034e20c207dc067000a0034156832b00e103ce57385a5081502b6056908323820652072c57d16f1030e6eb80d71be901c601a8c5880cb0e148234013929623cc4a49189125500468de8acd241e2f9a006c065001a008419291d1001a008433e8324800b00440028b6f03c601c2008c00524660044002803908ee2cda008c1d900ca001401c8b34800b0014004801300920c6403380c30022039438183a901e620fc18040f3928a38441238be101e603541f9830507b903ce70889451c362f8477983f321d5030e00280130022030c6f883a91c31030e0098703000a019c072852309ae030c04c80f310b215ac0948513242e08ec0af861e81e70014009806706322fcc061803101ca026426b852302c6126490b856f047e144c11d82f50c3e057c84c833d00e6244a072c5d10027030c00980050092019c01c80e509b221642db80fb075203cc01b803900ce02641868c470cfe2f04122861f0d8e05e40b288070622366427a84f3037503ee49984771111039601c80e5075216dc0798039006e019c3408d9b188e19fc5e082450d8e05e40b2821f043217ec3008eef1d4246ac39583eb1b323d8c09440f3807200241d48d9081cb24cc23b85b71111030e00280490019004e19380118b6e001600880051c7a03cc0618011000a36746f080131c86091c07e80671fa205a407d80a7006a039207dce3b1c862fbc2048269099203841f988f71299030e00280111b3a38f406180f388ee380a002c06701fa02647e88011002605a407980fb024605441238035000a00c40c081131c222b1c159853b0276192c33c83d503060fbc31683c50a0e0234309833b0832146c2378389022e05f427d4183881209a411080e10305044e0a880f301f6004423b8112830738444238be111ee25120c0c011002603cc07d812302a203f401a8005062e1bc430984c917f6254c0b8c6df0b660efa0a8c011002603ec72d80f302460e8c22b82ff1801048e0088dab1b6612bc29d83d91b1d03ee0798011002603f403380fb1b5a36cc12384771b1e156c1f283fb011e3bfc4978bc5068a1b9207dc011006a0d82079c011002603f46f58d7f1be203cc6f484771ba60c5c12680fb02a224fa07dc5b500221b7c01a91851d3903ce0088deb099e030e03381dd0ab5004e00880f31b3a00440798067018608344a68e3f1c7a04a40bc803523d200142ef84770b2e380c18b81490c260d140098bee81e7019c07e8099018604a40bc80fb01e6019a07dc0110186019c10680fd025203ec09185d109ae0264291830d242e12640af810b039e187c11d85150a260fac17e859d000a00d46c7892f0e4e36aa091c0c301fa0d64091849882c70bcc880412380ce04a40bc809901e7148c42a80f28217135c190827681f7019c07e80c3025205e404c84d70e0205241a2849901e7148c26b856b021640b428940e5928211b2061c06709ae004407e80c31bc236747e880990a460c342b785130a2208ec175825f05e60fac5f780e51c8a16b438683770aae380c71d8419087a0f6474d81a90ed5039607e80671fa200446f08d9d1de6182c2fd8ad51dde05c48d5894c8187019c07e84d70132148c2b785130a2208ec1f580e50c8617ec1f5806701fa08ec0089217043e030c10c85d081870d1c79d83d504320f046f44011807203ec3a080fd01e6)))) (q (q (q (ReplayFast.packedGroup 6 0xbe0a7802e832f0a6414e8db481eb2f146bf8d8f01ea36aa0c7c29921e9041e0838d26830f34ac06b8d24830b00ac6184183850a0a240b240bb811a02ea0c0c005052505f66b780d71a9505ee1738cb082e7089c099417187d2058e2048fe700961f1a04ac237001e44dc00e81e5099a052c7f387810dc21c141138095164505867e9800e826f04dc0afc2d71f3503f6002824503ca221c10c40f3a3de34a40188a9a807f001419880f31982330c0578475007e331a079c00502be33240918ccb00c207940b4841d015e03f4759816307120d140b087192196068407984b31d150586002896281fb01841af83eb07e22e6407e89630e32148c0b0823e81fb2c3c66581e501fa331c8f2835b05c213fa07ec3e701f9058e0f9906c82bf0014057800502be33040b183f50e6e2e620b1c00502be33040918ccb06be00145878247091e17ec75591b1053a331c0fb84fe82bf091c0918005199610741f783c5091e190a09cc5b700e9048e002814b1986048c1058cc482470014173409d86aa048c183846106aa048c09c809d03f2054607681ae813b0d540918005013a05cc0a1c4791cf904e61aa83030247001406181c103c90276002809c822711d461e4107800a32f40a58da8818f2ecc2db84a2818b30c45d680f51a4902e605c80c500fe044a062c3a51d1502e603f831b0d92041c309811300da3a2c06380b9018a44dc81884870e0e1a6428b41078d92041c03f8093024601b407f83852325048e08c81eb0612070c1c28f6082330c4c10181cc820f01fc18e86fd08ce023c0838113840a07ac184911a821711f423c8d76821311e46ab40fd89ae47ac1f185232271009e07e8a71004e26d207ec0290b8903ee00280ae81e7001408d40ef873e46f40e48f93129103b6076847f01da1e3c2db807081db00140cd800500e246f43f740e383ca002468585cd19c5030e00280ee817b00141cb408b800a17ba038c07108fe01c4002825280e300c400280710ef60792044c031000a1d240f2407180e202240458790811306c4038c005199a333c030808900e1022e23c802b141a3aa41f388288113122c3cf4071800a1fba033c41d06450196002878c802742a41e38190801b022466f400580260014032808b00ce0014006801300e202f40bd8009004a0cd48de81691b22075c5538599107e25aa05ec07100ca019c0028013066a003401291bd0b6e083c3418d991b2a366c1f58247219e0acc33c407180ca004c00280710117038c364407180ce0014006801300e205ec0328335237a05a40eb810a80e3019400280130b6e083c912868307d601c4123808b03aa00d49358013017a2d8c15b88991295022e045806500e2091c00980050d060fac00685b700ce489410791bd073e0cc404c8e330536439432f843903961b02045c0130b6e00140329225041e00241af856d080a3892038c013000a489400686f9041e16dc0338025237a01c401a839a80cb0014006801300ca360c0bd882c80cb0014009800d00ca05ec018881e80cb019c002800d00260094004835f0b6e083c37c92250ae2377c6ea8ddd006a022c8c14025817a46f404c830d09ae148c09481630e0e0b3490b871102be05f400486f900e604ec0494013802600945fa80f300260194012810901f6030c012c06500ce001400680f3004a0844076402580ca004c0338005001a009426b824b0a4604a40bc921702be03f430f8d8d154e365411d9105084903ce033800506360544012811900262fd403380050026009408c80f306ea044c23b8aad1b8e176c6e04113804a04640338005001a044c061411980ce0014006811301e60dd415683bb002636346cc8379154e365420a85db07d645d47d58d9a82270dd404c830d041a04a490b815f02f903ce0338005001a0ab4009880c804b004c0338005001a0c6c012806501f6084407680f30246367a079c06501e6009407d8067000a003410880ed0026042623b8db702122cfa079c02500ca03ec0338005001a084406180ed800a004c6c88d8d1b32091c2ac83ef0566125c24a86791b36433c6ca40658026019c002800d1b060844416402580ce00347e88005055a0dd408c8221004a01948c78013018611dc4998bc91b8e370459f871f1b41030e009884080cb01940098b371b1a2f0449581711b3101960098b351af635f45df89290692362412786e4804b3f4408c8221055a0092009c0ed022601940618013000a03cc24b80310286358a079c0c301da044c0328013027200140188143092a03ca0a1c00508ee2b7c2ac8ae48227019c002831b02a203b40328113002504e623b8430822700c4002806706ea03ce23b80f281db01940da801280cb004c002831b022601940768181000a0e741bf40ed800a0c6c00980ed014e3a7406b91ca81db004c0618113000a0c6c03380ed0dfe125c032818303aa003404c830d09aa05a41348409006a23bc1478139028615643074143972a302409d80d7028504e6033800d013200141ce813922b5060e002831b0306061474e4139849e0fd44308f4310ca0bec254886681db044c0618013000a0c6c032813901da029c0c0ce9d006a2452076c013000a044c2e58065018604e40c081d50cbe0a6c0768bf88273001418d85cb0272029c74e861301ae061424f88ee830b00d40c74139800a0c6c2e5818511de) (ReplayFast.packedGroup 6 0x2e4253801902c20c5c23584c11e6e04b40a78fe7027e1dac3e386bd0fa21e5c22981f50a06076a060c0db008e01ac0b98019063a0584237846b210a01fc036813d0202130407880c1217644dc241851282030c6c27f831d062e15a421d823901ef35d43d6860d031e03da078c07f08de11ac2608f370a21036e023806b01b6068484240db8636011c27f806b02e6129c00c831d02c20c6401e8007081209a4025876d01b6015c03f807681b70c6418e804b0812129400d813102821cba05cc04700d60c2c05c849b210902e61858047061e0a94035817300320c740b0831b000e029c06f80510a02096429280b9087635d43ed876f0f5a1e74373841705b2036a028c1932109011e18c831b036e01440358173094e006418e816108de0c6401e8007210a015c0368f6d0276011c1318077002a15a40784077863a0c64204804b0d7e1e640fa807705be17d42cd4047863a05842378129008e03d408691d302ad01460018051020206ba086c31d02c204a402380f5028d040616b908480a3006418e81610636014403f80f280a301ac0b98051024e000c0af811080a303a418c846b063600f41fb82ef021a0404359804f00a21bdc16082a7074e015c0dc84c10ee2150443682bd0ee506e6237846b2112112c2a1415f86320144036836880d7057c18c831b00d60e9a0afc3190636057c0dbc07f074d057e18c831b074e06dc001815e836f05cc25e8319063608141d38fb905ae006418e816108de11ac18d844d088a112c89a910709fa150c0d8cd75027d05ce0b9817b86320c6c1d2417380320c740b0817b02e606ae18e816100fe3a2c03782f9040a07aa0cdc19b1aa60e546ac419b87320e4c6b2417388fe07b418c831b075a006c18b8d4503ae18243b44171863a0c6c21d8d75033504d66ba813482c7259c69c4157863a0c5c18c8170828f0c7418b846f063213ec0b1413f863a0c5c7f383e90f9504d600d84a5027e2c7204ac31d062e025409a83e8812b006418e8161062e11bc27d8fe7012a1e0439f81570ea9033e20080ce826f05cc3c040b988de096429290f680cf01846544019803203b418b8146803306ac05c801900060c6c16b813709fe08e40d88037032e1eb40338cb48363006405c8003026e0c6c27f81b108fe0c7418b831b006e38420d8c317063a16220d5c1ab01720064001813683570c6c27f814b08c9067618e800306321004068419380fe0c740b08003226e421c067811f009a09920a7c46f015615ea096c31d062e11bc1f48449088a111c02a90b509f1047e00180df04fa033a05cc1e5062e0c6c3f586ca815711bc27d82cb09ed006605c830b061e006407a814f0a4a02ac096827b04fe06ac2d58193063a0c5c18d843b087a03a4093921707ae1c143c087c7023e1b820c9c14f03ca000c18d85f3054e064c27f40ab81720064292831d08de0c6402f831d0632100c05c827f003203d429281ab04f608ec0ce80ab03ca0c7418d921714c601741f883cf006608946f441ab88de1ae20cec0b90032149407a846f0b561adc096827f04f60c642d5921709da02ae3c2871b01561b5a096c525063a11bc18c805e81eb0c742378319008e04b402f404785160a3489b4019863a058418c840904d2006407a8019063a0584134831707be0c7418c8409062e06aa00cc317008e0c740b08269063210240ce81b71bce33e412280190f31067618e83170a1902e618e8161062e0c6405c840904d206740d8850d06320c6c0db8e430072369a0dbc31707e21e64122854683630c5c023419d863a02e40b082690632102418b80f5033a06ae0d584d1173d06ae18b83ef0f32091c273419d863a0c5c1ef40f5863a0c5c18c824f0f320fd41f9851e80330c7418b801909ca0c5c18c83f10e71006618b801881730c740b0846f063203d40ce81ab03ca01fc036813b04c600540788569017103c603f800301e106ae0ce80f50006052c0d5807f00da04ec078c1b101e201fc0d88003054e06be09381148357067418e8161000606ac131812706f506ae0a5819d063a000c23783190cc206ac0d78315010a17cc0d8c1270b4d06be0018125021e044416081ad887e01520d5c31d08de0c64330819d000616741788014833b03d40d081e5029e06720d0c31d08de0c6403f849b00da01341368014833b0c6c18e843b09fe08e40c9c193033a1eb20c9c3170d49046618e816106320c6c0c9807f0231067618e831706361b6207ac0f503270c740b081ed032607a404282032231064e18e846f06320bcc2b7801481eb0c740b08319063601fc07a8119833a046409d8192823304640f5419d8006077c0f382d7062a03c609280f1226903d618d832d063613fc18e8317006e03d20cdc7890e86055c3ad414980fe170c24d412d84fe09f489b4129850a0a0c89b4053859244d2026c2f305ea01b2013c3f30361006e0cd804d10ee2a5c0ce81af153e11e40f28027025a2a8c26b8523049604a40a4921700360ccc7888a9500a60682096c04d10ee2a5c54c81ab153a43441c181b6809b06740d7887704822a5a013c027009a06b2013c833025a009c81b8a9a836f25bc0158a94836b0fd412481048363092434841af869600148e18aa0835b159c0f241ab835602443458a70835747bc3648a9a834300ac4b7419d88ea2a7a0cdd1ef1535053e002814b03c9)) (q (ReplayFast.packedGroup 6 0xee41568c43005227c203bc04300d6156c0488037188501be01a8c3680db30cc5c3825115f6041447c406b80120ff2021c009000a010c0a5837700d1010e004800500860f94036806b00de01ac002859e80df3f144ad406d800a0f94037806d1d521bf46838037185d01be002810300d61bf427f803716ea39ac0fc8df280d7136c1f282ad00d618b42138fbe80db136c002831700ed01ae00284db062e180c3f2810300d601b4037807781860ba41da8cca80df16140bf842d028501b600288eb12ca138448b406b82a203b40028cca80b703b469b4057807a11ec47e405588ea00f2023cf851aad00f601e8d71008e226a01ecd2f007a014e01c8018807b014c00d8d2f007a2eec44d84111ab63e1c015834513de1fdc8a9403d9a5e18cc01e4053806234ba026c0370031011e697802b0cea27ba01ec035187d006639e83291a5216dc6a980190659007e01e87d68033006437e8d60803b148c28a82f7047d006619483170c262ed41f88386802f102477c401588ce0c6c18e8161002a001400b8199030644dc0794017802a001418e816106320c6c023801d00321024025801f0036005c86c82f9074e0c64235831b0f86131c0cd4017802a001418e8161003e006c18c80470032012c204801d09961cbc02687c300c6016c3b686bf05e61e6405486e3002e3f940b2404da10a007e18c801d003e01fc00e804d00ae0c64023831d02c2005400280190096102401e80071d161db403b84a702f5006600e8047003201fc029806d02760682029c019003a0c6400fc31b03ce007a028c6111a8d013e23b8d56803b011c00a8005063a0584001831708de0c640569083032a0074027816705520b240ab83e91fce098c3b587a50eaa19840d1810f1a4603146954047803201fc0238533009f0054841819500a6059a023c31b0632006400fc3a50355007600a908320de065200cc31b063a058400a800501e5005618e816108de11ac00c8173008e007c00a8057003a131c25f82a9040e07a418582f905da08cc02785490882138a027c31d00060c6c027908d0875013e18d831d0006045c6ba9217027d007600f81730ade013c042805100de0c5400e8569002a015c0238019063a0584001831b025601ac02a811520fa35d43e2876f00c61cca02ac12b00ae079418e831708de0c6418d82c1057e0b1404a805480d7015c0f2831d062e11bc18c831b087e10f4220806b00f901be18e846f0632037c292827f00bd01460b9801f0ad215bc00a805700320c740b0800300a20c3c153806f04b243642ce831d063613fc21d813480df007c0b985690ade014418782a70a4a013c042801500ae0c74001846f0632145420180cb20fa070c09381ad0229014600f81730ade013c042831500a208dc03584450241014600f81730ade013c042831500a2008c2358047003a130c2b4801500ae079400c831d02c20c5c18c831b00de025c02a82cf090242740968078812f015c0f2831d062e11bc18c831b08960256222807d89fa01e67f387810f8213b41c9816280df0494266817080d742d48354051803e05cc2b7804f010a067c18a846b008e007426184830a02006418e8161025601ac028826280d7007c0b9856f009e02140cf8315025611ac023801d0986120c2808019063a058423785150b560146053831d062e04b40a78fe7046e1c143e686e1012e0362027c17308d6011c00e84c3003e15a400c831d02c23cdc2698fb9063a000c237831b089610fc222844d09ee013c0e182c1022a06c200ec173003e15bc00a8057063a05840f48201010a443200ac01f008e05cc00c831d02c2006c03f8e8b00de00547b28051002a05cc023807f00de11ac25f806b017e0072035c46b02e6011c25f807f003e11bc79b851280a30c6c27f831d062e11ac2b48239069e03da00ac173008e3a2c0f3807f00de007c18e816108de0c6407a8263002a0464136401f808e05cc2538019063a058418b8319007a001c00f805700fe3a2c02884a5081209a402587c30f321afc1d980790b361a6c03587d9096e01f43ea406b85c61174124813280a305cc023801f1d16079c0ef807f00320c740b0831708de11ac18d8f650326037c18a81b300a212fc79b844b025a02ac7f382d70f96150c6ba4051803e05cc0238e8b03ce077c0c980df062a06cc03f806f1eca006418e816108d6436c0788529025643044769134803f011c0b9846b003e134c10284c2803f01ac028831d00060c6400f80df0802025417e82f701a1025618e8319080205840018265062a034483e81c521b5007e035831d00060c6405c80cf00a2436c001806b003e079418e816104ca0a0413d9063023e025205cc00300a201ac00f81e5063a058406580cd04ca0a0413d850f033e025200fc2fd05ee032a00ec01f090a0072035c05100320c740b0801b008e0c64204804b21b21f0c397806300b61db435f82fb010a07a2028c019063a0584023817308d6131c25f82a9040e46340f482ed06160c740b0801b03ca0c6418d823300a2102402587c30f321ea43c2821502c60e4c69b405185f20672023d08501b6011c06080b900d6006418e816108d601fc036813d05ae01442b980f10a523a544769069054903c618e8317025a053c7f38237026d014606d8047018201440b982d706320c74200806b00fe01b409e814900ae) (ReplayFast.packedGroup 6 0x1d848b44065809a014404684b900ca338a046c051010a2cac02682b880db135c00e80a70da50146042800500a2470c6b6805500da0844695802b13d501b60298d2a80cb0164036807f00c901b600e8245000a016403f81750e1a3444046821d0bf619c47428e8900da243c1838cf102da05e41ad864d2132343a036c059000a0b9c036801d01aa091410e85fb1dde02c4097800502ea07942c081cb013e0fac039808f0dbe343a047c003047e12ec37d408d8536330203fc005001201a40f28013012213fc021803706d50166026807700b201fc021801d048a01140bf8179044a055410c86010b5200a4169407f808600243a9804302aa032408540598122016203dc01d048a08642c385fb07ea123a02cc15500b101de0268791008620a2026c367009a01da02fc5b7003a029c26b852300bd01de0aa800f07f101363cd801d048a01140bf8179044a086430084790b522574014c35b1f8a1d8c011401d80fe00140268029003a023c03b879522f901de03f8005246d01360148077003a0234047807b012e013400e808f005202343374097809a00d4014801d011e1df2026c005003a023c02685b7005245fc2f281e509161642026c029003a0234047804d00fe001429c84fe80ff00a403b801d011a023c03dcfbd1875013600e808d02aa13fc01b8029003a023c7b34029805216dc06b801d011a01ec00280a101ae01ec0028029237a01d4026807b006a03ea03dc07701ae00740468c3501ae01ea01dc0d710b500a60558077005202fc00c4029817202ac04b807f00ee00ec01489e2807700ec03b80ab00fe025c59080d71a4a1ef475483831a66063c1ea90d1084247947518d3124de00f205cc0ab00fe01dc69140ad90fa195a055c09700fe02e4535807f007602e405e814b012e035c05f8d8f032e02ac05640bf806e025a05ec005197e00fc65c40b98076001404b807f01ae02e465d81e500c2122c3d340b9830200ec04b807f01ae007404680b9017a11e46c1829f015502f66bd8d9b0c1a108475240b980fe001405780ad88f2208c15d84131b89025e03f801d011a025c002865b23d9025e03f807723e501fe056803b012e035c03b801d011a00d461a8c3d00fe3aa423a83e7187d01fe03b801d011a00ec04b807e815b0074046832c812f00d404b40ab83f63aaa04bc005003a025c0a29132812f025c002801d011a02ac27f81e500c2122c3bb40ab812e03b400e808d0296089423c847d103a1a540768225011a00ac10d832d138617ec7428c95206e0d5c2de88fe812f001406b801d011a00d4610804d88f20e3201dc03b006a01dc00e808d009900ee03b801d011a00ec026cc37000a085a01dc0d700ee01346a180d7000a00ea026c077009a0014693404d80ee32f40848cbd0e96013404b818103c1025e0268821044a438c1ea8ea90ea101361338077000a013203bc01d011e021200ec0970172007405583bb00ee11e45cb80c9068101de055801d0086031200ec0ab00860eec002801d0912458200ec0ab003a024400284ff006a02ac00e8091000a13fc0b4807700860eec5e2917702462e642118bd0815702ac00280b9015a02e40558005003a11e433440b9803a4882056c479173102ae00e80ab176a00e45d640ab815a470c0604077975e03b45df401d817a01dc04b80ab092a430c8de801d18222f6c5f889ab01722e945788029044a20748ac40bd817e01de00e8077012e02ac24a90c3017a00144ce802b018502f6055809708f207941c0907e8157025c055811d018e11d4065809701560474063803d08f202f2065c01d00ed031e6068c0f08fa0b9c05fc00523862ee2055c085003a025c0558005176e031c5de90d1070626740158bac815702ac04b801d017e2e945dc8c1118062bc411281f9103a23d41838bf0817f11e419f40ab97ba2f6c0428baf000a1c8200ec0bf0156025c00e8009023a0d940628068803b02ac05f80c1018600ac05580bf0182025c2db91c317662edc5dc899d21860e0c2348f7507d611d400e803c818b470c07c40c3a3862eb2060c00f172d02fe0558155015a002423c80b9977203245f840ad82aa003c27840ab812e06040558479015a303435d8c1315e22f6c42188f5179205fc14d91e91d22427a056c0ab04961aea055c00505ce2e9c125892481330eec0424097813202ac04b80d7018e001423f8340812f02ac04b8bb0815702640558bdf00120212055c09901ae02ac0a9927c81572f640048bd48133026405480ab176200143c9917c815702a404c847f08ee45840028bb88153470c064409981ae0eec04b80851761025e002864e812b09cc45c4085a386003a00ec01d0131020623a8d5680ff06144da4071800a01c465c407d9a76035c69a406d81c633c2035c4751659010e08e804300d600148e180190072348a035c043023a09748d184fe80870f947e28fad023a1b541f583e50012010c002855b1dfe023c0488345238600641e6803700da30da021c675023a01ac021807d0fae0aac344824500fe32fc228892e80ff091408d8451088501f67d684db00f9010e7d684db008601f60479044808701ac08e8043053601f401587d70072269c469817f0bb101f608e83b480d70f94035407990422c4a035c80b0101010e021806b0012470c06482c319f501de8e180808087010c03580770032))) (q (q (ReplayFast.packedGroup 6 0x434c4e58381003d008e00d800b002600740538fd10522008c00c80391231008e00e800b0026006c2db80a71fa20a4448f8023119200ac48c40378026006c2db800b1abe00dc00c802313e200ac69940378026002c01c8d32805b007400483f10036002c00980299fde41b41ea819100310096012800b0026448a012c01b0b6e002c0098109002600ac00580390032008c23c89ec8047006c00488630039006e009800b001200ec009800901ae002c1dd81870686004c00580090776061c01183310036019c00e83f102fa008406b80251aa2231c14d8d4f00523fbc32580010c06063448e402980460cc4005801300120eec00e80a7007e3f9a012c01300160b5402b40238016002406b8013004607f46a240238016002406b801301d6004c00580090776061c06b80291a9e350c01589e7004a008a014c00b0012035c00980291aa20eec00d817d004200741f988c7030d00a6009800b0012035c01482d5004500a6009800b0012035c014401b8016002406b80130036350c8de80298456351200dc00901ae004c0058021077600741f8802902aa00b46a88187006e00e434285a1083200c4854801a806f00dc014833100120eec009802101ae007405380b3007f100c03640378026002c02b402d8012035c009800b164a008400e80030b5a1bfc0598ecd007900a600480d70026002c075402380aa3522005c029005a002c014802d000a002406b8b110042008c00e8245001211f40a585dd0bfe086410f8653005a00a406b8b6316be0a5490b8b60804700a40168021003a091400480d702de1544005c00b0042002406b83bb029a03948de888f16ad002e010801d048a001400480d7006e05bc0b6800b0c0208640ac8b10801705e40e5801d00120fc4010824501ae18ac2d98339222a16ec05a8345071204bc03180d3001601cc01188e4806f007400483f10042091406b85df0bba18ac2d98ea10bfe0ce488a863d0b763fbc1e28219081e0ec422c84ef015900b6010801d048a002401683f1006e177c742854e806f0014016803f003a002401090a301ae00a467481e5048a0fc42a6833b071219dc1a283bb014e024c01b8331002605bc0b681cb02f201cc84c80ff04d2102403d809b107100fe0108009003a19dc12283f10a9a0cec1d883bb014e024c01b840f00ba03a406b8577007e17ec30083531dde3a14750862f0b7605bc1e285c908b20b92016c0290042007412280050012035c01685770bf619c401f847d08f201040218049128d010e23c814b0052002406b8e2d237a11e401480210012035c00e88511c52251c14a8c9d1c55010600280290e9a00b201fc021003a0914228402d8012035c66f8139237a1b32014c021001200b400e803f0cee16dc12280410aee089423c80450c0205e40bf85a90052253a020c021001200b400e803f0cee16dc00280a703ca0104485835b21a620ea020c0050b6e01a40108009005a007401f8677048a000c06a91e719ee1bfc67d8041056a092c349404180420074122800523563bbc2fd8ef3197900fe0168009003a0084122800501ae00fc1f880370dea0ce43148ec30bfe18f42dd80b50432087416d827509de056415780dd10f2062201fc5b7000a01e2016c01d0b6e00841228005068a3bfc1ea8037005a08641f384ec805b001400483451dfe0f5401b85b7005a180475083c30832010441080050b6e0d14016800900423bfc1ea86011d420f0c20c8041003a0f041f68f7d0bf217541dd80a7012600dc2d480e901ae089434680a506a218c4765803f02ba1d4c23c81792132393a020c1e5215201a201fc041227500b600e8eff07aa00dc2db8021048a00140168b6519de15dc11286010d1a16a44a6851d005100b677f83d5006e16dc0168260806f008400e824500120fc47f78eb70c86192c1c48eef1d0a180c05b816f204e03f2016c039005900ce0108003044a13b403486ff19f500b677f83d50b6e00740028009004200cc01686f3044a046a016c1231dfe0f542db8005197a008400e8245001215dc3008ea1005a3c4c518403382460f540028037197a008400e8245001215dc112860100661a342d48ea101463c4c069895120622b6201bc3d50012008400e86f3044a02f2010c021005f001407684ea8043004c2848013005e007405380370042246a01bc0131a4600bc2db805b00120074015800113ca3fbc1ea8ea900a500be00480d7077635ec076808500f9004e04c8009805e004c076804d001201c403b8b34802700bc002804d001200dc03481e5002642a424a83c8802700dc009802f000a01340048cbd007e32fa01bc059005e001402680431011004e0178005009a024401b8013006a2be2021c0430129004e01a802f029600dc002804d0122007427f8b7d2312182c23f920514ae004c580403780b200bc026807f000a024401a8c2108ee457a017c037009a0144054802e80cb11d449040218992008201bc04d01220194021803d022600dc111801880cb0134032806f01224872037c03524950196026809104d500be004806500de0234034802f0c0902368e1806f80ca0244004806e80cb002469391c319790146028804d02aa032404880090a6e0194111859280cb00d41094051809a0244028805915f5014601a805916410136028806519a601345a7406580ca014400e80a70126) (ReplayFast.packedGroup 5 0x6fc00b8001044a09ca014c017003a1b140064027800e008e0e880008023008c0008017001a007414d803108fe009c112815902b6176400881d50bd647a2008c00108fe16dc0088b56804f005c0068001003a11e414d821b0bf617e474285d5004a05ac0d2815c804b16dc000800d02fe251a011c001003226e4006809d003300340a58000802f00bc006c019001a0002007c1550003001c000400581ce02ea000c0012386007400080050026014a000c00b0002003c04340018016162400e802301da0084670818119da0a6c18d80250006000400b849508323a9432e8cea804b46f403a402380264934010c0390039007e005879a803b007400f91c30039007e002924b003e00640038d25000a32ea00fc155003b001c057400d800e21d2001c01f00720074005800d0006003c084401d801a007412b400d800a001c8e1800c803f2fd40038d8c8007002c001401d800a0074044801f0116337c034848b0fb9007e23c847f000e381a00ec00504b5006e1f7862b1d423f5c19d841b078a103c1d884550c290066042800b863a002a00bc1e52152018200ac009144900360278d4280030004006401380021b22005c00108cd00260008014800f00042364003801e32a2000c01f003616dc0058013004200241dd801d014e005c01e80010096008c00182291d9a05dc04140038026002c00b806b00790006009800b002e00f400483bb003a029c0498007000616b43838019004a0fc40008f9900722c82012c00b0026001c38380190a56006c2db8039020d005e00d85b70016004c00b80230052011a011c01d0016004c00f801b0b6e247c59380d5000e14ac00480210776029c134804b1aba10241248027106a00cc0c180e0802f006c004801d0776029c049800700061bfc0008fef07aa3bfc1a283f1003e002c0098017003200e4011805f12322c8411d81048047002c00980190072006c0048021003a001c00186ff00023fbc1ea8eff068a007c48c8b21036a34c200bc01b001200741dd80a70126001c00186ff00023fbc1ea81908003007400483f1003e001c00580130c86000474489231d0644541438018800f005c009800b000e00f4032801f8e2e006a00bc0130016001c01e8009003a005c1f880011f3201aa00bc0130016001c01e801b0b6e0202003c01b0b6e002c009802100120eec00e80a7003e001c0118fd101ce009459380d5005209a402580171ab900a600e80090776029c00d85b7002600fa012c009003a006c00f80370016004c1f880010051008e01b8025003616dc00580130012007465480010059007e012801b0016004c00e80a7004607944818f1d06b6)) (q (ReplayFast.packedGroup 4 0x5c005800d001e0a6c0038eab0bfa16c49488601048e00a40bf800908f200e44a98871004a006c0014007803a001401c8011000e3862008c001000a004423c847d1c56084473c401180020074002800908f200ac5268017003a0004006800f08f200ac123852d00510026000801d08f200ac00380091439003e000847900322e0c0008019000a11e423f8011001e39f2008c01d003200ac0038014801f005c000800d003207e42304005800e000400f8021000a0024000847f003a00ac009800714310016000800d003a003c0028479002205fc3564011802e0034122802900210016011801d00020034015847d08f200c401a89c31356235c4be8a4b02fe00a411d800501760a140164023800211e4008c01d00321ee2007c017003a0034000847f0022009c0bf8023044a011411d800f043606a40d38896804700640038b628023005c00e8001001a00840088003053600bc12285d91de605fc2fd860103e2008a017c01d002e0004006802702fe00a411d829b08fa00d4007909f005e0c5c0df8370805f007400b80010536086c10f909f06da00b600e801709ae0a6c291909d005e144c2a586450aba16c429a400f801a0074000800f004e05fc2fd86010bf23a1475085d5031606940ae821f005a181c017c4d70a4647ac7b78514805b) (q (ReplayFast.packedGroup 2 0x400e800d002e001400784790062000c0038029048e2b92003c01d00020034001800908f200c44734003802e0004006800b0012003c23c8007048e00a40bf895d002e0074000800d001e0a6c0038ebb03aa091c014817f002203bc0018eab0bfa16c494886030c0211e42df801b092a22fa008c001003a) (ReplayFast.packedGroup 0 0x108fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29265 : (runProg 6 (evenMask 217) (s29265,get4 s29265 0) p29265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h67 h74 h85 h89 h110 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s29265 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4777,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),(R Z6980 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7375,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3560,(R Z7731 u89 89),Z3560,Z3560⟩⟩,⟨⟨Z382,(R Z6245 u85 85),Z382,Z382⟩,⟨(R u96 Z1446 96),(R Z7083 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u116 Z2671 116),Z7459,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3863⟩,⟨⟨Z647,Z6789,Z647,Z647⟩,⟨(R u32 Z1634 32),(R Z7192 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2999,Z7542,Z2999,Z2999⟩,Z4154⟩,⟨⟨Z995,Z6898,Z995,Z995⟩,⟨(R u110 Z1955 110),(R (R Z7284 u74 74) u118 118),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3320,(R (R Z7636 u85 85) u89 89),Z3320,Z3320⟩,Z4444⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4929,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1310,Z6998,Z1310,Z1310⟩,⟨Z2314,Z7401,Z2314,Z2314⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩,⟨⟨(R Z482 u9 9),(R Z6453 u85 85),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1502,Z7104,Z1502,Z1502⟩,⟨(R u50 Z2751 50),Z7488,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3885⟩,⟨⟨(R Z695 u46 46),(R Z6813 u118 118),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1723,(R (R Z7215 u74 74) u85 85),Z1723,Z1723⟩,⟨(R Z3078 u52 52),Z7565,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4212⟩,⟨⟨Z1036,(R Z6921 u89 89),Z1036,Z1036⟩,⟨Z2019,Z7312,Z2019,Z2019⟩,⟨Z3397,(R (R Z7655 u85 85) u118 118),Z3397,Z3397⟩,Z4522⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5212,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z1371,Z7018,Z1371,Z1371⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7421,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3697,Z7773,Z3697,Z3697⟩⟩,⟨⟨Z545,Z6713,Z545,Z545⟩,⟨(R u96 Z1547 96),(R Z7125 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2835 u115 115),(R Z7505 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4050⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z6834 u89 89) u118 118),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7234 u74 74) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3135,(R Z7587 u89 89),Z3135,Z3135⟩,Z4294⟩,⟨⟨(R Z1142 u85 85),Z6939,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7333 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3451,(R (R Z7678 u85 85) u118 118),Z3451,Z3451⟩,Z4624⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5526,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1406,(R (R Z7048 u74 74) u118 118),Z1406,Z1406⟩,⟨(R u48 Z2411 48),(R Z7440 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3821,(R Z7809 u118 118),Z3821,Z3821⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z6736 u85 85),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1578 32),(R Z7163 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2936 113),Z7523,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4096⟩,⟨⟨(R Z931 u114 114),(R Z6875 u118 118),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1873,(R Z7255 u74 74),Z1873,Z1873⟩,⟨Z3223,Z7605,Z3223,Z3223⟩,Z4366⟩,⟨⟨Z1191,Z6958,Z1191,Z1191⟩,⟨(R u110 Z2167 110),Z7354,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3506,(R Z7697 u89 89),Z3506,Z3506⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨Z158,Z4904,Z158,Z158⟩,⟨(R u96 Z1238 96),(R Z6984 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2241 u111 111),Z7381,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3574,Z7737,Z3574,Z3574⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6345,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1456 96),Z7087,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7466,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3869⟩,⟨⟨Z656,Z6796,Z656,Z656⟩,⟨(R u96 Z1643 96),(R Z7199 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7547 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4174⟩,⟨⟨Z1017,(R Z6903 u74 74),Z1017,Z1017⟩,⟨Z1977,(R Z7295 u85 85),Z1977,Z1977⟩,⟨Z3335,(R (R Z7641 u85 85) u89 89),Z3335,Z3335⟩,Z4452⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4934,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1317,Z7002,Z1317,Z1317⟩,⟨(R u110 Z2327 110),(R Z7406 u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3647,(R Z7760 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z518,(R (R Z6473 u85 85) u118 118),Z518,Z518⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7110 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2795,Z7492,Z2795,Z2795⟩,Z3978⟩,⟨⟨(R u110 Z707 110),(R (R Z6818 u85 85) u89 89),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1759 u114 114),(R Z7219 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7570 u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4220⟩,⟨⟨(R u5 Z1056 5),Z6925,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7317,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3418,(R Z7659 u85 85),Z3418,Z3418⟩,Z4532⟩⟩,⟨⟨⟨Z287,Z5217,Z287,Z287⟩,⟨Z1376,(R Z7027 u118 118),Z1376,Z1376⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7425 u85 85),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3704,Z7778,Z3704,Z3704⟩⟩,⟨⟨Z557,Z6718,Z557,Z557⟩,⟨(R u96 Z1557 96),Z7130,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2861 u52 52),(R Z7510 u85 85),(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z4058⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6844,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,(R (R Z7238 u74 74) u89 89),Z1822,Z1822⟩,⟨Z3157,(R Z7592 u118 118),Z3157,Z3157⟩,Z4318⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6945,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2128,(R (R Z7338 u85 85) u118 118),Z2128,Z2128⟩,⟨Z3460,(R Z7683 u85 85),Z3460,Z3460⟩,Z4654⟩⟩,⟨⟨⟨Z336,Z5733,Z336,Z336⟩,⟨(R Z1410 u89 89),Z7058,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u113 Z2515 113),Z7444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3829,Z7816,Z3829,Z3829⟩⟩,⟨⟨Z618,(R (R Z6752 u74 74) u85 85),Z618,Z618⟩,⟨(R u32 Z1582 32),(R Z7174 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2962,Z7528,Z2962,Z2962⟩,Z4114⟩,⟨⟨Z936,Z6885,Z936,Z936⟩,⟨Z1899,(R (R Z7260 u74 74) u118 118),Z1899,Z1899⟩,⟨Z3248,Z7610,Z3248,Z3248⟩,Z4392⟩,⟨⟨(R Z1195 u85 85),Z6963,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7359,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3512,(R Z7705 u89 89),Z3512,Z3512⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4915,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R Z6989 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R Z7390 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3615,Z7741,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z450 65),(R Z6357 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1477,Z7092,Z1477,Z1477⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7473,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3875⟩,⟨⟨(R Z666 u69 69),(R Z6801 u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1649 96),(R Z7205 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z3046 u115 115),Z7551,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4194⟩,⟨⟨(R u116 Z1024 116),(R Z6907 u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1989,Z7303,Z1989,Z1989⟩,⟨Z3352,(R Z7645 u85 85),Z3352,Z3352⟩,Z4466⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4968,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1351,Z7008,Z1351,Z1351⟩,⟨(R u110 Z2331 110),(R Z7411 u85 85),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3653,Z7764,Z3653,Z3653⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6495 u89 89),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R Z7116 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2816,Z7497,Z2816,Z2816⟩,Z3990⟩,⟨⟨Z735,(R Z6822 u85 85),Z735,Z735⟩,⟨Z1765,(R Z7224 u74 74),Z1765,Z1765⟩,⟨Z3115,(R Z7576 u85 85),Z3115,Z3115⟩,Z4234⟩,⟨⟨Z1102,Z6931,Z1102,Z1102⟩,⟨(R u48 Z2035 48),Z7322,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3427,(R Z7664 u85 85),Z3427,Z3427⟩,Z4546⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5262,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1382,Z7031,Z1382,Z1382⟩,⟨(R u110 Z2399 110),(R Z7430 u85 85),(R u110 Z2399 110),(R u110 Z2399 110)⟩,⟨Z3733,(R Z7790 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R Z564 u67 67),Z6722,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z7135,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2866 u52 52),(R Z7514 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4066⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6855,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1842 u52 52),(R (R (R Z7243 u74 74) u89 89) u118 118),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z3182 u46 46),Z7596,(R Z3182 u46 46),(R Z3182 u46 46)⟩,Z4338⟩,⟨⟨Z1159,Z6949,Z1159,Z1159⟩,⟨Z2134,(R Z7342 u85 85),Z2134,Z2134⟩,⟨Z3465,(R Z7688 u89 89),Z3465,Z3465⟩,Z4672⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5997,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z7069,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2519 113),Z7449,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3852,(R Z7825 u118 118),Z3852,Z3852⟩⟩,⟨⟨(R u5 Z627 5),(R Z6767 u85 85),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1602 96),(R (R Z7183 u74 74) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2976,Z7532,Z2976,Z2976⟩,Z4126⟩,⟨⟨Z967,(R Z6889 u85 85),Z967,Z967⟩,⟨(R Z1922 u69 69),(R Z7268 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7615,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4408⟩,⟨⟨(R Z1200 u85 85),Z6970,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2204,(R Z7365 u118 118),Z2204,Z2204⟩,⟨Z3531,(R Z7710 u89 89),Z3531,Z3531⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨Z185,Z4923,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6993,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2295,Z7397,Z2295,Z2295⟩,⟨Z3619,Z7746,Z3619,Z3619⟩⟩,⟨⟨Z475,Z6373,Z475,Z475⟩,⟨Z1483,Z7098,Z1483,Z1483⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7482 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3879⟩,⟨⟨Z671,(R Z6806 u85 85),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7210 u74 74) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z3051 u115 115),(R Z7560 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4202⟩,⟨⟨Z1029,Z6917,Z1029,Z1029⟩,⟨Z1996,(R Z7308 u85 85),Z1996,Z1996⟩,⟨Z3363,(R Z7650 u85 85),Z3363,Z3363⟩,Z4492⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5132,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7013,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2341,Z7415,Z2341,Z2341⟩,⟨Z3675,Z7768,Z3675,Z3675⟩⟩,⟨⟨Z539,Z6617,Z539,Z539⟩,⟨(R u32 Z1533 32),(R Z7120 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2823,(R (R Z7501 u85 85) u89 89),Z2823,Z2823⟩,Z4014⟩,⟨⟨Z762,(R Z6827 u85 85),Z762,Z762⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7229 u74 74) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7580 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4262⟩,⟨⟨Z1119,(R Z6935 u89 89),Z1119,Z1119⟩,⟨(R u48 Z2050 48),(R Z7327 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3433,(R Z7669 u85 85),Z3433,Z3433⟩,Z4606⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5306,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1396,(R Z7040 u74 74),Z1396,Z1396⟩,⟨(R u48 Z2405 48),(R Z7434 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3761,Z7800,Z3761,Z3761⟩⟩,⟨⟨Z588,Z6727,Z588,Z588⟩,⟨(R u32 Z1574 32),Z7144,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2924 113),(R Z7519 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4078⟩,⟨⟨(R u50 Z898 50),Z6861,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1854 116),(R Z7250 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u110 Z3203 110),Z7601,(R u110 Z3203 110),(R u110 Z3203 110)⟩,Z4350⟩,⟨⟨Z1167,(R Z6954 u118 118),Z1167,Z1167⟩,⟨Z2145,(R Z7346 u89 89),Z2145,Z2145⟩,⟨Z3500,(R Z7693 u89 89),Z3500,Z3500⟩,Z4692⟩⟩,⟨⟨⟨Z375,(R Z6179 u74 74),Z375,Z375⟩,⟨(R u32 Z1432 32),Z7074,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7453,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3857,(R Z7846 u118 118),Z3857,Z3857⟩⟩,⟨⟨Z634,Z6780,Z634,Z634⟩,⟨(R u96 Z1606 96),(R Z7188 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2994 u114 114),Z7537,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4138⟩,⟨⟨Z989,Z6893,Z989,Z989⟩,⟨Z1931,(R Z7274 u74 74),Z1931,Z1931⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7625 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4430⟩,⟨⟨(R u32 Z1212 32),(R Z6974 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2229,Z7369,Z2229,Z2229⟩,⟨Z3553,(R (R Z7723 u89 89) u118 118),Z3553,Z3553⟩,Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1232 96),(R Z6981 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7378 u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3561,Z7733,Z3561,Z3561⟩⟩,⟨⟨Z385,Z6293,Z385,Z385⟩,⟨(R u96 Z1450 96),(R Z7084 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u116 Z2672 116),Z7461,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3864⟩,⟨⟨Z648,Z6793,Z648,Z648⟩,⟨(R u32 Z1637 32),(R Z7194 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z3018,Z7543,Z3018,Z3018⟩,Z4162⟩,⟨⟨Z997,Z6899,Z997,Z997⟩,⟨Z1957,(R (R Z7286 u74 74) u118 118),Z1957,Z1957⟩,⟨Z3324,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3324,Z3324⟩,Z4446⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4930,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1313,Z6999,Z1313,Z1313⟩,⟨Z2315,Z7402,Z2315,Z2315⟩,⟨Z3642,Z7752,Z3642,Z3642⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6457 u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1508,Z7105,Z1508,Z1508⟩,⟨(R u50 Z2752 50),(R Z7489 u85 85),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3886⟩,⟨⟨(R Z697 u46 46),Z6814,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u50 Z1726 50),(R (R Z7216 u74 74) u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 Z3080 116),(R (R Z7567 u85 85) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4214⟩,⟨⟨Z1044,Z6922,Z1044,Z1044⟩,⟨Z2022,Z7313,Z2022,Z2022⟩,⟨Z3412,(R Z7656 u85 85),Z3412,Z3412⟩,Z4526⟩⟩,⟨⟨⟨Z261,Z5213,Z261,Z261⟩,⟨Z1373,Z7019,Z1373,Z1373⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7422,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3699,Z7774,Z3699,Z3699⟩⟩,⟨⟨Z548,Z6715,Z548,Z548⟩,⟨(R u96 Z1548 96),(R Z7126 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2836 u115 115),(R (R Z7507 u85 85) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4052⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6835 u89 89),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7235 u74 74) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3152,Z7588,Z3152,Z3152⟩,Z4296⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6941 u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7334 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3452,(R (R Z7679 u85 85) u118 118),Z3452,Z3452⟩,Z4628⟩⟩,⟨⟨⟨Z320,Z5662,Z320,Z320⟩,⟨(R Z1407 u89 89),(R Z7050 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2460 48),(R Z7441 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3823,(R Z7810 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6737 u89 89),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1579 32),(R Z7164 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2946,Z7524,Z2946,Z2946⟩,Z4100⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z6877 u118 118),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u5 Z1875 5),(R Z7256 u74 74),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z3234,(R Z7607 u118 118),Z3234,Z3234⟩,Z4370⟩,⟨⟨Z1192,(R Z6959 u85 85),Z1192,Z1192⟩,⟨(R u110 Z2168 110),Z7355,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3508,(R (R Z7700 u89 89) u118 118),Z3508,Z3508⟩,Z4730⟩⟩⟩,⟨⟨⟨⟨Z161,Z4906,Z161,Z161⟩,⟨(R u96 Z1241 96),(R Z6985 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2243 48),Z7382,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3575,Z7738,Z3575,Z3575⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6347,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1457 96),Z7088,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7469 u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3872⟩,⟨⟨Z657,Z6797,Z657,Z657⟩,⟨(R u96 Z1644 96),(R Z7201 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3031,Z7548,Z3031,Z3031⟩,Z4178⟩,⟨⟨Z1018,(R Z6904 u74 74),Z1018,Z1018⟩,⟨Z1978,(R Z7296 u89 89),Z1978,Z1978⟩,⟨Z3337,(R (R Z7642 u85 85) u89 89),Z3337,Z3337⟩,Z4454⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4935,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1327,(R Z7004 u118 118),Z1327,Z1327⟩,⟨(R u110 Z2328 110),Z7408,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3649,(R Z7761 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z519,(R Z6481 u85 85),Z519,Z519⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7111 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2807,Z7493,Z2807,Z2807⟩,Z3982⟩,⟨⟨(R u110 Z717 110),(R Z6819 u85 85),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7220 u74 74),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z3105,(R Z7571 u85 85),Z3105,Z3105⟩,Z4226⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6927 u118 118),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7318,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3420,(R Z7660 u85 85),Z3420,Z3420⟩,Z4534⟩⟩,⟨⟨⟨Z288,Z5223,Z288,Z288⟩,⟨Z1377,(R Z7028 u118 118),Z1377,Z1377⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7426 u85 85),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3706,(R Z7787 u118 118),Z3706,Z3706⟩⟩,⟨⟨(R Z559 u67 67),(R Z6719 u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),(R Z7132 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2862 u52 52),(R Z7511 u85 85),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z4060⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6847,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1825,(R (R Z7239 u74 74) u89 89),Z1825,Z1825⟩,⟨Z3158,Z7593,Z3158,Z3158⟩,Z4326⟩,⟨⟨Z1148,Z6946,Z1148,Z1148⟩,⟨Z2130,(R Z7339 u85 85),Z2130,Z2130⟩,⟨Z3462,(R Z7684 u85 85),Z3462,Z3462⟩,Z4656⟩⟩,⟨⟨⟨Z346,Z5745,Z346,Z346⟩,⟨(R Z1412 u89 89),Z7059,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u113 Z2516 113),Z7445,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3830,Z7817,Z3830,Z3830⟩⟩,⟨⟨(R u5 Z620 5),(R Z6763 u74 74),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1599 96),(R (R Z7176 u74 74) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 Z2964 50),Z7529,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4120⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6886,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1911,(R Z7262 u74 74),Z1911,Z1911⟩,⟨Z3250,Z7611,Z3250,Z3250⟩,Z4396⟩,⟨⟨(R Z1196 u85 85),Z6964,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2189,Z7360,Z2189,Z2189⟩,⟨Z3519,(R (R Z7707 u89 89) u118 118),Z3519,Z3519⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4916,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),(R Z6990 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R Z7391 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3616,(R Z7743 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6361,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1479,Z7093,Z1479,Z1479⟩,⟨(R u113 Z2718 113),(R Z7479 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3876⟩,⟨⟨(R Z668 u69 69),Z6803,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1652 96),(R Z7206 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z3047 u115 115),(R Z7557 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4196⟩,⟨⟨(R u116 Z1025 116),(R Z6909 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1990,Z7304,Z1990,Z1990⟩,⟨Z3353,(R (R Z7647 u85 85) u118 118),Z3353,Z3353⟩,Z4470⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4984,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7009,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2338,(R Z7412 u89 89),Z2338,Z2338⟩,⟨Z3654,Z7765,Z3654,Z3654⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6501 u89 89),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),(R Z7117 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2817,Z7498,Z2817,Z2817⟩,Z3996⟩,⟨⟨Z747,(R (R Z6824 u85 85) u118 118),Z747,Z747⟩,⟨Z1770,(R Z7225 u74 74),Z1770,Z1770⟩,⟨Z3121,(R Z7577 u85 85),Z3121,Z3121⟩,Z4236⟩,⟨⟨Z1105,Z6932,Z1105,Z1105⟩,⟨(R u48 Z2039 48),Z7323,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3428,(R Z7665 u85 85),Z3428,Z3428⟩,Z4550⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5263,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1385,Z7034,Z1385,Z1385⟩,⟨(R u48 Z2402 48),(R Z7431 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3739,Z7791,Z3739,Z3739⟩⟩,⟨⟨Z565,Z6723,Z565,Z565⟩,⟨Z1570,Z7136,Z1570,Z1570⟩,⟨(R u116 Z2873 116),(R Z7515 u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z4068⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6856,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1844 u52 52),(R (R Z7245 u74 74) u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z3184 u46 46),Z7597,(R Z3184 u46 46),(R Z3184 u46 46)⟩,Z4342⟩,⟨⟨Z1160,Z6950,Z1160,Z1160⟩,⟨Z2135,(R Z7343 u89 89),Z2135,Z2135⟩,⟨Z3467,(R Z7689 u89 89),Z3467,Z3467⟩,Z4674⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6045,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),(R Z7070 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7450,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3854,(R Z7826 u118 118),Z3854,Z3854⟩⟩,⟨⟨Z628,Z6769,Z628,Z628⟩,⟨(R u96 Z1603 96),(R Z7184 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2985,(R Z7534 u118 118),Z2985,Z2985⟩,Z4130⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z6890 u89 89),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1923 u69 69),(R Z7269 u74 74),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7616,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4416⟩,⟨⟨(R u32 Z1206 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,Z7366,Z2205,Z2205⟩,⟨Z3534,(R Z7711 u89 89),Z3534,Z3534⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨Z186,Z4924,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6994,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2307,Z7398,Z2307,Z2307⟩,⟨Z3620,Z7747,Z3620,Z3620⟩⟩,⟨⟨Z478,(R Z6381 u118 118),Z478,Z478⟩,⟨Z1484,Z7099,Z1484,Z1484⟩,⟨Z2748,Z7484,Z2748,Z2748⟩,Z3880⟩,⟨⟨Z676,(R Z6807 u89 89),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7212 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3052,Z7561,Z3052,Z3052⟩,Z4204⟩,⟨⟨(R u116 Z1030 116),Z6918,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2001,(R Z7309 u89 89),Z2001,Z2001⟩,⟨Z3392,(R Z7651 u85 85),Z3392,Z3392⟩,Z4494⟩⟩,⟨⟨⟨(R u5 Z218 5),Z5146,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨Z1360,Z7014,Z1360,Z1360⟩,⟨(R Z2347 u111 111),Z7416,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3680,Z7769,Z3680,Z3680⟩⟩,⟨⟨Z541,Z6641,Z541,Z541⟩,⟨(R u32 Z1534 32),(R Z7121 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2827,(R Z7502 u85 85),Z2827,Z2827⟩,Z4022⟩,⟨⟨Z764,(R Z6828 u85 85),Z764,Z764⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7230 u74 74) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7581 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4270⟩,⟨⟨Z1121,Z6936,Z1121,Z1121⟩,⟨Z2083,Z7329,Z2083,Z2083⟩,⟨Z3434,(R Z7670 u85 85),Z3434,Z3434⟩,Z4610⟩⟩,⟨⟨⟨Z309,Z5455,Z309,Z309⟩,⟨Z1403,(R (R Z7041 u74 74) u85 85),Z1403,Z1403⟩,⟨(R u48 Z2408 48),(R Z7436 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3763,Z7801,Z3763,Z3763⟩⟩,⟨⟨Z590,Z6729,Z590,Z590⟩,⟨(R u32 Z1575 32),(R Z7147 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2927 113),(R Z7520 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4080⟩,⟨⟨(R u50 Z901 50),Z6862,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1860 116),(R (R Z7252 u74 74) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z3206 u118 118) u128 128),Z7602,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4352⟩,⟨⟨Z1173,Z6955,Z1173,Z1173⟩,⟨Z2146,(R (R Z7348 u89 89) u118 118),Z2146,Z2146⟩,⟨Z3501,(R Z7694 u89 89),Z3501,Z3501⟩,Z4700⟩⟩,⟨⟨⟨Z377,(R (R Z6185 u74 74) u85 85),Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z7077 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7456 u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3859,(R Z7847 u118 118),Z3859,Z3859⟩⟩,⟨⟨(R u5 Z638 5),(R Z6781 u85 85),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1607 96),(R Z7189 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2996 u114 114),Z7538,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4142⟩,⟨⟨Z990,Z6894,Z990,Z990⟩,⟨Z1934,(R Z7275 u74 74),Z1934,Z1934⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7633 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4434⟩,⟨⟨(R u32 Z1216 32),(R Z6975 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2230,Z7370,Z2230,Z2230⟩,⟨Z3555,(R (R Z7724 u89 89) u118 118),Z3555,Z3555⟩,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4779,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u96 Z1235 96),(R Z6982 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7379,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3564,Z7734,Z3564,Z3564⟩⟩,⟨⟨Z391,(R Z6301 u85 85),Z391,Z391⟩,⟨(R u96 Z1451 96),Z7085,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u116 Z2673 116),(R Z7463 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3866⟩,⟨⟨Z650,(R Z6794 u85 85),Z650,Z650⟩,⟨(R u32 Z1639 32),(R (R Z7197 u74 74) u118 118),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7544,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4164⟩,⟨⟨Z1010,Z6900,Z1010,Z1010⟩,⟨(R u110 Z1959 110),Z7293,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3328,(R (R Z7639 u85 85) u89 89),Z3328,Z3328⟩,Z4448⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4932,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1315,Z7000,Z1315,Z1315⟩,⟨(R Z2316 u46 46),Z7403,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3644,Z7753,Z3644,Z3644⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6461 u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7107 u85 85) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2754,(R Z7490 u89 89),Z2754,Z2754⟩,Z3974⟩,⟨⟨Z705,Z6816,Z705,Z705⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7217 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z3087 116),(R Z7568 u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4216⟩,⟨⟨(R u5 Z1045 5),Z6923,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7315 u118 118),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3413,(R Z7657 u85 85),Z3413,Z3413⟩,Z4528⟩⟩,⟨⟨⟨Z262,Z5215,Z262,Z262⟩,⟨Z1374,Z7020,Z1374,Z1374⟩,⟨(R u112 (R u110 Z2385 110) 112),(R (R Z7423 u85 85) u89 89),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3701,Z7775,Z3701,Z3701⟩⟩,⟨⟨Z550,Z6716,Z550,Z550⟩,⟨(R u96 Z1549 96),Z7128,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2838 u115 115),(R Z7508 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4054⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6840,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1818,(R (R Z7236 u74 74) u85 85),Z1818,Z1818⟩,⟨Z3153,Z7589,Z3153,Z3153⟩,Z4306⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6942,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7335 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3455,(R (R Z7680 u85 85) u118 118),Z3455,Z3455⟩,Z4632⟩⟩,⟨⟨⟨Z334,Z5694,Z334,Z334⟩,⟨(R Z1408 u89 89),Z7053,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2469 48),(R Z7442 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3827,(R Z7811 u118 118),Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6738,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1580 32),(R Z7165 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2958,(R Z7526 u118 118),Z2958,Z2958⟩,Z4102⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z6883,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u5 Z1886 5),(R Z7257 u74 74),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z3235,Z7608,Z3235,Z3235⟩,Z4378⟩,⟨⟨Z1193,(R Z6960 u89 89),Z1193,Z1193⟩,⟨Z2170,(R Z7357 u118 118),Z2170,Z2170⟩,⟨Z3509,(R Z7702 u89 89),Z3509,Z3509⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4907,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),(R (R Z6987 u89 89) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R Z7388 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3613,Z7739,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z443 65),(R Z6353 u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),(R Z7090 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7470,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3873⟩,⟨⟨Z660,Z6798,Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z7202 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3032,Z7549,Z3032,Z3032⟩,Z4182⟩,⟨⟨(R u116 Z1019 116),(R (R Z6905 u74 74) u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1983,Z7299,Z1983,Z1983⟩,⟨Z3339,(R Z7643 u85 85),Z3339,Z3339⟩,Z4458⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4936,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1333,Z7005,Z1333,Z1333⟩,⟨(R u110 Z2329 110),Z7409,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3651,(R Z7762 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z522,(R Z6485 u85 85),Z522,Z522⟩,⟨Z1519,(R (R Z7113 u85 85) u118 118),Z1519,Z1519⟩,⟨(R (R Z2813 u51 51) u53 53),Z7494,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3984⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z6820 u85 85),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7222 u74 74) u118 118),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z3108,(R (R Z7573 u85 85) u118 118),Z3108,Z3108⟩,Z4228⟩,⟨⟨Z1095,Z6928,Z1095,Z1095⟩,⟨(R Z2029 u111 111),(R Z7320 u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3422,(R (R Z7662 u85 85) u118 118),Z3422,Z3422⟩,Z4536⟩⟩,⟨⟨⟨Z289,Z5224,Z289,Z289⟩,⟨Z1378,(R Z7029 u118 118),Z1378,Z1378⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7427 u85 85),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3708,(R Z7788 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R Z560 u67 67),(R Z6720 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z7133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2864,(R Z7512 u89 89),Z2864,Z2864⟩,Z4062⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6848,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1827,(R (R Z7240 u74 74) u89 89),Z1827,Z1827⟩,⟨Z3163,Z7594,Z3163,Z3163⟩,Z4330⟩,⟨⟨Z1149,(R Z6947 u85 85),Z1149,Z1149⟩,⟨Z2131,(R Z7340 u85 85),Z2131,Z2131⟩,⟨Z3463,(R Z7685 u85 85),Z3463,Z3463⟩,Z4664⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5746,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1413,(R Z7063 u118 118),Z1413,Z1413⟩,⟨(R u113 Z2517 113),Z7446,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3831,(R Z7823 u118 118),Z3831,Z3831⟩⟩,⟨⟨Z621,Z6765,Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z7178 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2965,Z7530,Z2965,Z2965⟩,Z4122⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6887,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u69 69),(R Z7265 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3252,(R Z7613 u118 118),Z3252,Z3252⟩,Z4400⟩,⟨⟨(R Z1197 u85 85),(R Z6966 u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2193,Z7361,Z2193,Z2193⟩,⟨Z3521,(R Z7708 u89 89),Z3521,Z3521⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z4921,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1255,(R Z6991 u89 89),Z1255,Z1255⟩,⟨(R u48 Z2259 48),Z7393,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3617,Z7744,Z3617,Z3617⟩⟩,⟨⟨Z471,Z6365,Z471,Z471⟩,⟨Z1480,(R Z7095 u85 85),Z1480,Z1480⟩,⟨(R u113 Z2719 113),(R Z7480 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩,⟨⟨(R Z669 u69 69),Z6804,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7207 u74 74),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z3049 u115 115),(R Z7558 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4198⟩,⟨⟨Z1027,(R (R Z6912 u74 74) u118 118),Z1027,Z1027⟩,⟨Z1993,Z7305,Z1993,Z1993⟩,⟨Z3355,(R Z7648 u85 85),Z3355,Z3355⟩,Z4478⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4996,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7011 u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2339,Z7413,Z2339,Z2339⟩,⟨Z3656,Z7766,Z3656,Z3656⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6529 u89 89),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R Z7118 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2821,Z7499,Z2821,Z2821⟩,Z3998⟩,⟨⟨Z748,(R Z6825 u85 85),Z748,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7578 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4246⟩,⟨⟨Z1108,Z6933,Z1108,Z1108⟩,⟨(R u48 Z2041 48),Z7324,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3430,(R Z7666 u85 85),Z3430,Z3430⟩,Z4594⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5266,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1394,Z7035,Z1394,Z1394⟩,⟨(R u48 Z2403 48),(R Z7432 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3756,(R Z7798 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z567,Z6724,Z567,Z567⟩,⟨Z1572,Z7137,Z1572,Z1572⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R Z7517 u89 89) u118 118),(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,Z4070⟩,⟨⟨Z883,(R Z6858 u118 118),Z883,Z883⟩,⟨(R u116 Z1847 116),(R Z7248 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u110 Z3190 110),Z7598,(R u110 Z3190 110),(R u110 Z3190 110)⟩,Z4344⟩,⟨⟨Z1161,Z6951,Z1161,Z1161⟩,⟨Z2136,(R Z7344 u89 89),Z2136,Z2136⟩,⟨Z3488,(R Z7690 u89 89),Z3488,Z3488⟩,Z4680⟩⟩,⟨⟨⟨Z353,(R Z6053 u85 85),Z353,Z353⟩,⟨(R u32 Z1425 32),Z7072,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7451,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3855,(R Z7843 u118 118),Z3855,Z3855⟩⟩,⟨⟨(R u5 Z632 5),(R Z6774 u118 118),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1604 96),(R Z7185 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2988,Z7535,Z2988,Z2988⟩,Z4134⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6891,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1924,(R Z7271 u74 74),Z1924,Z1924⟩,⟨(R (R Z3261 u111 111) u128 128),Z7617,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4422⟩,⟨⟨(R u32 Z1209 32),(R Z6972 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2209,Z7367,Z2209,Z2209⟩,⟨Z3536,(R (R Z7713 u89 89) u118 118),Z3536,Z3536⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4926,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6996 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2312,(R Z7399 u85 85),Z2312,Z2312⟩,⟨Z3632,(R Z7749 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6401 u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z7100,Z1485,Z1485⟩,⟨Z2749,Z7486,Z2749,Z2749⟩,Z3881⟩,⟨⟨Z692,Z6808,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7213 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3075,Z7563,Z3075,Z3075⟩,Z4206⟩,⟨⟨(R u116 Z1031 116),Z6919,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2015,Z7310,Z2015,Z2015⟩,⟨Z3393,(R Z7652 u85 85),Z3393,Z3393⟩,Z4496⟩⟩,⟨⟨⟨Z247,Z5147,Z247,Z247⟩,⟨Z1362,Z7015,Z1362,Z1362⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7418 u118 118),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3682,(R Z7771 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z542,Z6649,Z542,Z542⟩,⟨(R u32 Z1535 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2833,(R Z7503 u85 85),Z2833,Z2833⟩,Z4024⟩,⟨⟨Z767,(R Z6829 u89 89),Z767,Z767⟩,⟨Z1796,(R (R Z7231 u74 74) u85 85),Z1796,Z1796⟩,⟨Z3132,(R (R Z7583 u89 89) u118 118),Z3132,Z3132⟩,Z4286⟩,⟨⟨Z1133,Z6937,Z1133,Z1133⟩,⟨Z2084,Z7330,Z2084,Z2084⟩,⟨Z3437,(R Z7671 u85 85),Z3437,Z3437⟩,Z4614⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5498,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1404,(R (R Z7042 u74 74) u89 89),Z1404,Z1404⟩,⟨(R u48 Z2409 48),(R Z7437 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3764,Z7802,Z3764,Z3764⟩⟩,⟨⟨Z591,Z6730,Z591,Z591⟩,⟨(R u32 Z1576 32),Z7149,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2930 113),(R Z7521 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4086⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6864 u118 118),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7253 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3211,Z7603,Z3211,Z3211⟩,Z4354⟩,⟨⟨Z1180,Z6956,Z1180,Z1180⟩,⟨Z2156,(R Z7349 u89 89),Z2156,Z2156⟩,⟨Z3503,(R Z7695 u89 89),Z3503,Z3503⟩,Z4702⟩⟩,⟨⟨⟨Z378,(R Z6195 u74 74),Z378,Z378⟩,⟨(R u96 Z1444 96),Z7080,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7457,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3860,(R Z7848 u118 118),Z3860,Z3860⟩⟩,⟨⟨(R Z641 u9 9),Z6785,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7190 u74 74) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2997 u114 114),Z7539,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4146⟩,⟨⟨Z991,(R Z6896 u118 118),Z991,Z991⟩,⟨Z1943,(R Z7277 u74 74),Z1943,Z1943⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7634 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4438⟩,⟨⟨(R u32 Z1218 32),(R (R Z6977 u85 85) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2231,(R Z7372 u118 118),Z2231,Z2231⟩,⟨Z3557,(R (R Z7726 u89 89) u118 118),Z3557,Z3557⟩,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨(R u96 Z1236 96),(R Z6983 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7380,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3572,(R Z7736 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6307 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1452 96),Z7086,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u116 Z2674 116),Z7465,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3868⟩,⟨⟨Z651,(R Z6795 u89 89),Z651,Z651⟩,⟨(R u32 Z1642 32),(R Z7198 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7545,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4170⟩,⟨⟨(R Z1015 u52 52),(R Z6902 u74 74),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u110 Z1968 110),Z7294,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3333,(R (R Z7640 u85 85) u89 89),Z3333,Z3333⟩,Z4450⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4933,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1316,Z7001,Z1316,Z1316⟩,⟨(R u110 Z2326 110),Z7404,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3645,(R Z7759 u118 118),Z3645,Z3645⟩⟩,⟨⟨Z512,(R Z6465 u85 85),Z512,Z512⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7108 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2787,Z7491,Z2787,Z2787⟩,Z3976⟩,⟨⟨(R u110 Z706 110),Z6817,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1749,(R Z7218 u74 74),Z1749,Z1749⟩,⟨(R u116 Z3093 116),(R Z7569 u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4218⟩,⟨⟨(R u5 Z1050 5),Z6924,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7316,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3417,(R Z7658 u85 85),Z3417,Z3417⟩,Z4530⟩⟩,⟨⟨⟨Z267,Z5216,Z267,Z267⟩,⟨Z1375,Z7021,Z1375,Z1375⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7424 u85 85),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3703,(R Z7777 u118 118),Z3703,Z3703⟩⟩,⟨⟨Z551,Z6717,Z551,Z551⟩,⟨(R u96 Z1556 96),Z7129,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2839 u115 115),(R Z7509 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4056⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6843 u118 118),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1820,(R (R Z7237 u74 74) u85 85),Z1820,Z1820⟩,⟨Z3156,Z7590,Z3156,Z3156⟩,Z4314⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6944,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2116,(R Z7336 u85 85),Z2116,Z2116⟩,⟨Z3456,(R (R Z7681 u85 85) u118 118),Z3456,Z3456⟩,Z4652⟩⟩,⟨⟨⟨Z335,Z5697,Z335,Z335⟩,⟨(R Z1409 u89 89),(R Z7056 u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7443 u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,⟨Z3828,Z7812,Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6743 u118 118),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1581 32),(R Z7166 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2959,Z7527,Z2959,Z2959⟩,Z4104⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z6884 u74 74),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7258 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3236,Z7609,Z3236,Z3236⟩,Z4386⟩,⟨⟨Z1194,Z6961,Z1194,Z1194⟩,⟨(R u110 Z2179 110),Z7358,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3510,(R Z7703 u89 89),Z3510,Z3510⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4909,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R Z6988 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2253 48),(R Z7389 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3614,Z7740,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z447 65),(R Z6355 u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1466,Z7091,Z1466,Z1466⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7471,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3874⟩,⟨⟨(R Z665 u69 69),Z6799,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1648 96),(R (R Z7203 u74 74) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3044,Z7550,Z3044,Z3044⟩,Z4186⟩,⟨⟨(R u116 Z1022 116),(R (R Z6906 u74 74) u89 89),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1988,(R Z7302 u118 118),Z1988,Z1988⟩,⟨Z3351,(R Z7644 u85 85),Z3351,Z3351⟩,Z4462⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4952,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1348,Z7006,Z1348,Z1348⟩,⟨(R u110 Z2330 110),Z7410,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3652,Z7763,Z3652,Z3652⟩⟩,⟨⟨Z531,(R Z6493 u89 89),Z531,Z531⟩,⟨(R u32 Z1520 32),(R Z7115 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2815,(R Z7496 u118 118),Z2815,Z2815⟩,Z3986⟩,⟨⟨Z724,(R Z6821 u85 85),Z724,Z724⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7223 u74 74),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z3109,(R Z7575 u85 85),Z3109,Z3109⟩,Z4232⟩,⟨⟨Z1101,Z6930,Z1101,Z1101⟩,⟨(R u48 Z2032 48),(R Z7321 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3424,(R Z7663 u85 85),Z3424,Z3424⟩,Z4538⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5247,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1380,(R Z7030 u118 118),Z1380,Z1380⟩,⟨(R u112 (R u110 Z2390 110) 112),(R (R Z7429 u85 85) u118 118),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3716,(R Z7789 u118 118),Z3716,Z3716⟩⟩,⟨⟨(R Z562 u67 67),Z6721,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z7134,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2865 u52 52),(R Z7513 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4064⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6851 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1840,(R (R Z7241 u74 74) u89 89),Z1840,Z1840⟩,⟨(R Z3181 u46 46),Z7595,(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4334⟩,⟨⟨Z1155,(R Z6948 u89 89),Z1155,Z1155⟩,⟨Z2133,(R Z7341 u85 85),Z2133,Z2133⟩,⟨Z3464,(R Z7687 u85 85),Z3464,Z3464⟩,Z4666⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z5981 u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z7068,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2518 113),(R Z7448 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3832,(R Z7824 u118 118),Z3832,Z3832⟩⟩,⟨⟨Z622,Z6766,Z622,Z622⟩,⟨(R u96 Z1601 96),(R Z7181 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u50 Z2966 50),Z7531,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4124⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6888,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1920 u69 69),(R (R Z7267 u74 74) u118 118),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3255,Z7614,Z3255,Z3255⟩,Z4404⟩,⟨⟨(R Z1198 u85 85),Z6968,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2203,Z7362,Z2203,Z2203⟩,⟨Z3524,(R Z7709 u89 89),Z3524,Z3524⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨Z184,Z4922,Z184,Z184⟩,⟨(R (R Z1275 u9 9) u17 17),Z6992,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2261 48),Z7395,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨Z472,Z6369,Z472,Z472⟩,⟨Z1481,Z7097,Z1481,Z1481⟩,⟨(R u113 Z2724 113),(R Z7481 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3878⟩,⟨⟨(R Z670 u69 69),Z6805,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7208 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z3050 u115 115),(R Z7559 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4200⟩,⟨⟨(R u116 Z1028 116),(R Z6916 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1994,Z7307,Z1994,Z1994⟩,⟨Z3357,(R Z7649 u85 85),Z3357,Z3357⟩,Z4488⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5072,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7012,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2340,Z7414,Z2340,Z2340⟩,⟨Z3665,Z7767,Z3665,Z3665⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6541,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z7119 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2822,Z7500,Z2822,Z2822⟩,Z4006⟩,⟨⟨Z761,(R Z6826 u85 85),Z761,Z761⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7228 u74 74) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z3128 u57 57),(R Z7579 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4254⟩,⟨⟨Z1114,(R Z6934 u85 85),Z1114,Z1114⟩,⟨(R u48 Z2044 48),Z7325,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3432,(R (R Z7668 u85 85) u118 118),Z3432,Z3432⟩,Z4602⟩⟩,⟨⟨⟨Z300,Z5267,Z300,Z300⟩,⟨Z1395,(R Z7038 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2404 48),(R Z7433 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3759,Z7799,Z3759,Z3759⟩⟩,⟨⟨Z568,(R Z6726 u118 118),Z568,Z568⟩,⟨(R u32 Z1573 32),(R Z7140 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2921 113),(R Z7518 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4072⟩,⟨⟨Z894,Z6860,Z894,Z894⟩,⟨Z1848,(R Z7249 u74 74),Z1848,Z1848⟩,⟨Z3191,(R Z7600 u118 118),Z3191,Z3191⟩,Z4346⟩,⟨⟨Z1164,Z6952,Z1164,Z1164⟩,⟨Z2144,(R Z7345 u89 89),Z2144,Z2144⟩,⟨Z3498,(R (R Z7692 u89 89) u118 118),Z3498,Z3498⟩,Z4686⟩⟩,⟨⟨⟨Z374,Z6061,Z374,Z374⟩,⟨(R u32 Z1426 32),Z7073,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7452,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3856,(R Z7844 u118 118),Z3856,Z3856⟩⟩,⟨⟨(R u5 Z633 5),Z6779,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1605 96),(R Z7187 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2993 u114 114),Z7536,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4136⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6892,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1930,(R (R Z7273 u74 74) u118 118),Z1930,Z1930⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7624 u118 118),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4426⟩,⟨⟨(R u32 Z1210 32),(R Z6973 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2212,Z7368,Z2212,Z2212⟩,⟨Z3543,(R Z7717 u89 89),Z3543,Z3543⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4928,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,Z6997,Z1307,Z1307⟩,⟨Z2313,(R Z7400 u89 89),Z2313,Z2313⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6449 u85 85) u89 89),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,(R Z7102 u118 118),Z1486,Z1486⟩,⟨Z2750,Z7487,Z2750,Z2750⟩,Z3883⟩,⟨⟨(R Z694 u46 46),Z6809,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1712,(R Z7214 u74 74),Z1712,Z1712⟩,⟨(R Z3077 u52 52),Z7564,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4210⟩,⟨⟨(R u116 Z1035 116),(R Z6920 u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2016,Z7311,Z2016,Z2016⟩,⟨Z3395,(R Z7653 u85 85),Z3395,Z3395⟩,Z4518⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5186,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1368,(R Z7017 u118 118),Z1368,Z1368⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7420,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3688,Z7772,Z3688,Z3688⟩⟩,⟨⟨Z544,(R Z6673 u118 118),Z544,Z544⟩,⟨(R u96 Z1546 96),(R Z7124 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2834 u115 115),(R Z7504 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4028⟩,⟨⟨(R Z771 u80 80),(R Z6831 u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7233 u74 74) u85 85) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3133,(R Z7585 u89 89),Z3133,Z3133⟩,Z4288⟩,⟨⟨Z1138,Z6938,Z1138,Z1138⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7332 u85 85) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3445,(R Z7672 u85 85),Z3445,Z3445⟩,Z4618⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5521,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1405,(R Z7045 u74 74),Z1405,Z1405⟩,⟨(R u48 Z2410 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3820,(R Z7808 u118 118),Z3820,Z3820⟩⟩,⟨⟨Z599,Z6734,Z599,Z599⟩,⟨(R u32 Z1577 32),(R Z7153 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2933 113),Z7522,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4094⟩,⟨⟨Z920,(R Z6874 u118 118),Z920,Z920⟩,⟨Z1871,(R Z7254 u74 74),Z1871,Z1871⟩,⟨Z3222,Z7604,Z3222,Z3222⟩,Z4362⟩,⟨⟨Z1184,Z6957,Z1184,Z1184⟩,⟨(R Z2162 u46 46),Z7353,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3505,(R Z7696 u89 89),Z3505,Z3505⟩,Z4706⟩⟩,⟨⟨⟨Z380,(R Z6201 u74 74),Z380,Z380⟩,⟨(R u96 Z1445 96),Z7082,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7458,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3861⟩,⟨⟨Z645,(R Z6788 u118 118),Z645,Z645⟩,⟨(R u32 Z1630 32),(R (R Z7191 u74 74) u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2998 u114 114),(R Z7541 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4150⟩,⟨⟨Z992,Z6897,Z992,Z992⟩,⟨(R Z1945 u46 46),(R (R Z7283 u74 74) u118 118),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7635 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4442⟩,⟨⟨(R u32 Z1221 32),(R Z6979 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2235,Z7374,Z2235,Z2235⟩,⟨Z3559,(R Z7728 u89 89),Z3559,Z3559⟩,Z4775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29265 ok29265)
